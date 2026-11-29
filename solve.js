// A fast line diff that answers exactly what makefun-diff 1.0.0 answers, written from the published rule:
//
//   * A text is cut into lines after every "\n" ("\r" stays part of its line); a final line without "\n" is
//     still a line, and it differs from the same text with the newline.
//   * The longest common line prefix is kept, then the longest common suffix of what remains. The middle is
//     settled by Myers's greedy search: for d = 0, 1, 2, ... edits, each diagonal k keeps the path that gets
//     furthest into the old text; a deletion and an insertion reaching the same point go to the deletion;
//     moves past either end are not candidates; no edge diagonal is pruned; every run of equal lines (a
//     "snake") is followed to its end. The first path reaching both ends is the edit script.
//   * The patch is a header line, then hunks: each run of changes with up to 3 kept lines around it, runs at
//     most 6 kept lines apart sharing a hunk, deletions listed before insertions inside a run, and a line
//     that ends its text without a newline written with one plus a "%" line after it.
//
// Where this implementation wins its time: lines are interned to small integers once (an open-addressing
// table whose hash samples a line's length and a few character positions, with full string compares
// settling collisions), so every equality the search asks about is an integer compare; the search runs on
// padded Int32Array rows (row d holds diagonal k = j - d at slot j + 2, so both parents of a cell are the
// two reads prev[j] and prev[j + 2] and the edge diagonals read padding zeros instead of branching);
// values are stored as x + 1 so a zero-filled row needs no initialisation pass and 0 reads as "no path";
// the insertion candidate's validity folds into one per-row constant (limIns); the frontier rows come
// from a module-level pool reused across calls, so the ~D rows a search needs are not allocated and
// zero-filled fresh every time; and the winning path is recovered by replaying the same choice rule
// backwards over the stored rows, so no per-step objects are ever built. If a middle's edit count ever
// grows past the point where keeping every row is reasonable (far outside this task's generator regime),
// the search restarts in a checkpointed mode that stores one row in 64 and recomputes each 64-row
// segment while walking back: same path, bounded memory.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

const KEEP = 0;
const DEL = 1;
const INS = 2;

/** Past this many edits, keeping every frontier row costs more memory than the checkpointed mode. */
const STORE_ALL_MAX_D = 10000;
const CHECKPOINT_EVERY = 64;

/**
 * A text cut on "\n": the parts, how many of them are lines, and whether the last line is bare (ends its
 * text with no newline). Every line but a bare last one carries a "\n"; the empty text has no lines, and
 * "\n" has one, an empty line.
 */
function cut(text) {
  const parts = text.split('\n');
  const bare = parts[parts.length - 1] !== '';
  return { parts, count: parts.length - 1 + (bare ? 1 : 0), bare };
}

/**
 * Give every distinct line (across both texts) one integer id, so equality is an integer compare. A line
 * is its content plus its newline or the absence of one; only a text's last line can lack it, and that
 * line's id is the bitwise-not of its content's id, which no newline-carrying line can share.
 *
 * The table is an open-addressing hash table keyed by the line strings themselves, sized to at most half
 * full. Its hash samples the length and up to six character positions (both ends, the middle, the
 * quarters) instead of reading every character: collisions are always settled by a full string compare,
 * so the sample only steers placement, never equality. This is several times faster than a Map here,
 * whose per-line cost is dominated by hashing fresh split strings in full.
 */
function internIds(cutA, cutB) {
  const total = cutA.count + cutB.count;
  let cap = 1024;
  while (cap < total * 2) cap *= 2;
  const keys = new Array(cap);
  const vals = new Int32Array(cap);
  const mask = cap - 1;
  let size = 0;
  const fill = (cut) => {
    const ids = new Int32Array(cut.count);
    const parts = cut.parts;
    const lastBare = cut.bare ? cut.count - 1 : -1;
    for (let i = 0; i < cut.count; i++) {
      const s = parts[i];
      const L = s.length;
      let h = L | 0;
      if (L > 0) {
        h = Math.imul(h ^ s.charCodeAt(0), 0x01000193);
        h = Math.imul(h ^ s.charCodeAt(L - 1), 0x01000193);
        if (L > 2) {
          h = Math.imul(h ^ s.charCodeAt(L >> 1), 0x01000193);
          h = Math.imul(h ^ s.charCodeAt(1), 0x01000193);
          if (L > 4) {
            h = Math.imul(h ^ s.charCodeAt(L - 2), 0x01000193);
            h = Math.imul(h ^ s.charCodeAt((L >> 2) + 1), 0x01000193);
          }
        }
      }
      let slot = h & mask;
      let id;
      for (;;) {
        const k = keys[slot];
        if (k === undefined) {
          id = size++;
          keys[slot] = s;
          vals[slot] = id;
          break;
        }
        if (k === s) {
          id = vals[slot];
          break;
        }
        slot = (slot + 1) & mask;
      }
      ids[i] = i === lastBare ? ~id : id;
    }
    return ids;
  };
  return [fill(cutA), fill(cutB)];
}

/**
 * One step of the greedy search: row d of the frontier, from row d - 1 (`prev`, slot layout as below).
 * A row for edit count d holds, at slot j + 2 for j = k + d in 0..2d, the furthest x a path of d edits
 * reaches on diagonal k, stored as x + 1; 0 means no path reaches that diagonal. The two padding slots at
 * each end stay 0, so the parents of an edge diagonal read as "no path" without a branch: the deletion
 * parent of the cell at j is prev[j] (diagonal k - 1 of row d - 1) and its insertion parent is
 * prev[j + 2] (diagonal k + 1). Returns the row, and the j at which the path reached both ends, or -1.
 */
function forwardRow(a, aLo, oldLen, b, bLo, newLen, prev, d, cur) {
  const twoD = 2 * d;
  // The insertion parent sits on diagonal k + 1 with x = addV - 1 and y = x - (k + 1); it competes only
  // when y < newLen, which with k = j - d folds into the per-row constant: addV - j < limIns.
  const limIns = newLen - d + 2;
  let winJ = -1;
  for (let j = 0; j <= twoD; j += 2) {
    const remV = prev[j];
    const addV = prev[j + 2];
    // The deletion's stored value after its step is remV + 1; the insertion's is addV. The reference's
    // tie-break (the deletion when both reach the same point) is: the insertion must be strictly
    // further to win, so it replaces the deletion's mark only when addV > remV + 1.
    let best = 0;
    if (remV !== 0 && remV <= oldLen) best = remV + 1;
    if (addV !== 0 && addV - j < limIns && addV > best) best = addV;
    if (best === 0) continue;
    let nx = best - 1;
    let ny = nx - j + d;
    let ai = aLo + nx;
    let bi = bLo + ny;
    while (nx < oldLen && ny < newLen && a[ai] === b[bi]) {
      nx++;
      ny++;
      ai++;
      bi++;
    }
    cur[j + 2] = nx + 1;
    if (nx >= oldLen && ny >= newLen) {
      winJ = j;
      break;
    }
  }
  return winJ;
}

/** The d = 0 row: the opening snake from the first lines, and whether it already reaches both ends. */
function firstRow(a, aLo, oldLen, b, bLo, newLen) {
  let x = 0;
  const minLen = oldLen < newLen ? oldLen : newLen;
  while (x < minLen && a[aLo + x] === b[bLo + x]) x++;
  const row0 = checkoutRow(0);
  row0[2] = x + 1;
  return { row0, done: x >= oldLen && x >= newLen, snake: x };
}

/**
 * Walk the winning path back over rows held by `rowAt(d)` (the stored row for edit count d), appending
 * the middle's runs to kinds/counts. At each d the same choice rule as the forward search is replayed
 * over row d - 1 to learn which move the winning path made; the snake it then followed is the gap
 * between its landing x and the move's end.
 */
function walkBack(rowAt, winD, winJ, oldLen, newLen, kinds, counts) {
  const segKinds = [];
  const segCounts = [];
  let cx = rowAt(winD)[winJ + 2] - 1;
  let ck = winJ - winD;
  for (let d = winD; d >= 1; d--) {
    const prev = rowAt(d - 1);
    const j = ck + d;
    const remV = prev[j];
    const addV = prev[j + 2];
    const canDel = remV !== 0 && remV - 1 < oldLen;
    const canIns = addV !== 0 && addV - 1 - (ck + 1) < newLen;
    const byDel = canDel ? remV - 1 : -2;
    const byIns = canIns ? addV - 2 : -2;
    const deletion = byDel >= byIns;
    const moveEnd = deletion ? remV : addV - 1;
    const snake = cx - moveEnd;
    if (snake > 0) {
      segKinds.push(KEEP);
      segCounts.push(snake);
    }
    segKinds.push(deletion ? DEL : INS);
    segCounts.push(1);
    cx = deletion ? remV - 1 : addV - 1;
    ck = deletion ? ck - 1 : ck + 1;
  }
  if (cx > 0) {
    segKinds.push(KEEP);
    segCounts.push(cx);
  }
  for (let i = segKinds.length - 1; i >= 0; i--) {
    const kind = segKinds[i];
    if (kinds[kinds.length - 1] === kind) counts[counts.length - 1] += segCounts[i];
    else {
      kinds.push(kind);
      counts.push(segCounts[i]);
    }
  }
}


/** Rows of the store-all search are kept in a module-level pool and reused by later calls: allocating
 * and zero-filling ~D rows per call is measurable work, and a diff driver calls run() once per case.
 * A pooled row reads as all-zero outside the slots its own computation writes: cells write the even
 * slots 2..2d+2 (dead cells write an explicit 0), the two tail padding slots are zeroed on checkout,
 * and slots 0 and 1 are never written by any cell. */
const rowPool = [];
function checkoutRow(d) {
  const need = 2 * d + 5;
  let row = rowPool[d];
  if (row === undefined) {
    row = new Int32Array(need);
    rowPool[d] = row;
  } else {
    row[need - 2] = 0;
    row[need - 1] = 0;
  }
  return row;
}

/**
 * The edit runs of the middle slices a[aLo, aHi) into b[bLo, bHi), appended to kinds/counts as
 * (kind, count) pairs with consecutive equal kinds merged.
 */
function middleRuns(a, aLo, aHi, b, bLo, bHi, kinds, counts) {
  const oldLen = aHi - aLo;
  const newLen = bHi - bLo;
  const { row0, done, snake } = firstRow(a, aLo, oldLen, b, bLo, newLen);
  if (done) {
    if (snake > 0) {
      kinds.push(KEEP);
      counts.push(snake);
    }
    return;
  }

  // First attempt: keep every row, the search loop inline (it is the hot path of the whole program),
  // two diagonals per iteration: the second diagonal's deletion parent is the first's insertion parent,
  // so each prev-row value is read once and carried in a local. Abandon this attempt for the
  // checkpointed mode if the search runs long.
  const rows = [row0];
  let winD = -1;
  let winJ = -1;
  for (let d = 1; d <= STORE_ALL_MAX_D; d++) {
    const prev = rows[d - 1];
    const cur = checkoutRow(d);
    rows.push(cur);
    const twoD = 2 * d;
    const limIns = newLen - d + 2;
    let won = false;
    let j = 0;
    let remV = prev[0];
    for (; j + 2 <= twoD; j += 4) {
      const addV = prev[j + 2];
      let best = 0;
      if (remV !== 0 && remV <= oldLen) best = remV + 1;
      if (addV !== 0 && addV - j < limIns && addV > best) best = addV;
      if (best !== 0) {
        let nx = best - 1;
        let ny = nx - j + d;
        let ai = aLo + nx;
        let bi = bLo + ny;
        while (nx < oldLen && ny < newLen && a[ai] === b[bi]) {
          nx++;
          ny++;
          ai++;
          bi++;
        }
        cur[j + 2] = nx + 1;
        if (nx >= oldLen && ny >= newLen) {
          winD = d;
          winJ = j;
          won = true;
          break;
        }
      } else cur[j + 2] = 0;
      const addV2 = prev[j + 4];
      best = 0;
      if (addV !== 0 && addV <= oldLen) best = addV + 1;
      if (addV2 !== 0 && addV2 - (j + 2) < limIns && addV2 > best) best = addV2;
      remV = addV2;
      if (best !== 0) {
        let nx = best - 1;
        let ny = nx - (j + 2) + d;
        let ai = aLo + nx;
        let bi = bLo + ny;
        while (nx < oldLen && ny < newLen && a[ai] === b[bi]) {
          nx++;
          ny++;
          ai++;
          bi++;
        }
        cur[j + 4] = nx + 1;
        if (nx >= oldLen && ny >= newLen) {
          winD = d;
          winJ = j + 2;
          won = true;
          break;
        }
      } else cur[j + 4] = 0;
    }
    if (!won && j <= twoD) {
      const addV = prev[j + 2];
      let best = 0;
      if (remV !== 0 && remV <= oldLen) best = remV + 1;
      if (addV !== 0 && addV - j < limIns && addV > best) best = addV;
      if (best !== 0) {
        let nx = best - 1;
        let ny = nx - j + d;
        let ai = aLo + nx;
        let bi = bLo + ny;
        while (nx < oldLen && ny < newLen && a[ai] === b[bi]) {
          nx++;
          ny++;
          ai++;
          bi++;
        }
        cur[j + 2] = nx + 1;
        if (nx >= oldLen && ny >= newLen) {
          winD = d;
          winJ = j;
          won = true;
        }
      } else cur[j + 2] = 0;
    }
    if (won) break;
  }
  if (winD >= 0) {
    walkBack((d) => rows[d], winD, winJ, oldLen, newLen, kinds, counts);
    return;
  }

  // Checkpointed mode: one row in CHECKPOINT_EVERY, then each segment recomputed as the walk crosses it.
  const checkpoints = new Map();
  checkpoints.set(0, row0);
  let prev = row0;
  for (let d = 1; ; d++) {
    const cur = new Int32Array(2 * d + 5);
    winJ = forwardRow(a, aLo, oldLen, b, bLo, newLen, prev, d, cur);
    if (d % CHECKPOINT_EVERY === 0) checkpoints.set(d, cur);
    prev = cur;
    if (winJ >= 0) {
      winD = d;
      checkpoints.set(d, cur);
      break;
    }
  }
  let segment = null; // { from, rows } covering (from, from + rows.length - 1]
  const rowAt = (d) => {
    const hit = checkpoints.get(d);
    if (hit !== undefined) return hit;
    if (segment === null || d <= segment.from || d > segment.from + segment.rows.length) {
      const from = Math.floor((d - 1) / CHECKPOINT_EVERY) * CHECKPOINT_EVERY;
      const segRows = [];
      let p = checkpoints.get(from);
      const upto = Math.min(from + CHECKPOINT_EVERY, winD);
      for (let dd = from + 1; dd <= upto; dd++) {
        const cur = new Int32Array(2 * dd + 5);
        forwardRow(a, aLo, oldLen, b, bLo, newLen, p, dd, cur);
        segRows.push(cur);
        p = cur;
      }
      segment = { from, rows: segRows };
    }
    return segment.rows[d - segment.from - 1];
  };
  walkBack(rowAt, winD, winJ, oldLen, newLen, kinds, counts);
}

/** makefun-diff's patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('the input is { old, new }, two strings');
  }
  const cutA = cut(input.old);
  const cutB = cut(input.new);
  const n = cutA.count;
  const m = cutB.count;
  const [a, b] = internIds(cutA, cutB);

  // The kept prefix, then the kept suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const kinds = [];
  const counts = [];
  if (prefix > 0) {
    kinds.push(KEEP);
    counts.push(prefix);
  }
  middleRuns(a, prefix, n - suffix, b, prefix, m - suffix, kinds, counts);
  if (suffix > 0) {
    if (kinds[kinds.length - 1] === KEEP) counts[counts.length - 1] += suffix;
    else {
      kinds.push(KEEP);
      counts.push(suffix);
    }
  }

  // The change runs: stretches of deletions and insertions between kept lines, each at old line o and
  // new line p; consecutive stretches that touch are one run.
  const chO = [];
  const chP = [];
  const chD = [];
  const chI = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let r = 0; r < kinds.length; r++) {
    const kind = kinds[r];
    const count = counts[r];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    const last = chO.length - 1;
    if (last < 0 || chO[last] + chD[last] !== o || chP[last] + chI[last] !== p) {
      chO.push(o);
      chP.push(p);
      chD.push(0);
      chI.push(0);
    }
    if (kind === DEL) {
      chD[chD.length - 1] += count;
      o += count;
      deleted += count;
    } else {
      chI[chI.length - 1] += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = []; // [firstChange, endChange) index pairs into the change arrays
  for (let c = 0; c < chO.length; c++) {
    const h = hunks[hunks.length - 1];
    if (h !== undefined && chO[c] - (chO[h[1] - 1] + chD[h[1] - 1]) <= 2 * CONTEXT) h[1] = c + 1;
    else hunks.push([c, c + 1]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  // A line as the patch writes it: its op, its content, a newline, and "%" on a line of its own when the
  // line is its text's bare last one.
  const emit = (op, parts, idx, bare) => {
    out.push(bare ? `${op}${parts[idx]}\n%\n` : `${op}${parts[idx]}\n`);
  };
  for (const [hFirst, hEnd] of hunks) {
    const firstO = chO[hFirst];
    const firstP = chP[hFirst];
    const lastO = chO[hEnd - 1];
    const lastD = chD[hEnd - 1];
    const lastI = chI[hEnd - 1];
    const lastP = chP[hEnd - 1];
    const oldStart = Math.max(0, firstO - CONTEXT);
    const newStart = firstP - (firstO - oldStart);
    const after = Math.min(CONTEXT, n - (lastO + lastD));
    const oldEnd = lastO + lastD + after;
    const newEnd = lastP + lastI + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let c = hFirst; c < hEnd; c++) {
      for (; at < chO[c]; at++) emit('=', cutA.parts, at, cutA.bare && at === n - 1);
      for (let i = 0; i < chD[c]; i++) emit('-', cutA.parts, chO[c] + i, cutA.bare && chO[c] + i === n - 1);
      for (let i = 0; i < chI[c]; i++) emit('+', cutB.parts, chP[c] + i, cutB.bare && chP[c] + i === m - 1);
      at = chO[c] + chD[c];
    }
    for (; at < oldEnd; at++) emit('=', cutA.parts, at, cutA.bare && at === n - 1);
  }
  return out.join('');
}
