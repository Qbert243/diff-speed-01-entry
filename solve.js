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
// Where this implementation wins its time: lines are interned to small integers once (a Map), so every
// equality the search asks about is an integer compare; the search itself runs on Int32Arrays (one row per
// d, storing furthest-x plus one, so a zero-filled row needs no initialisation pass and 0 reads as "no
// path"); and the winning path is recovered by replaying the same choice rule backwards over the stored
// rows, so no per-step objects or linked lists are ever built.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

const KEEP = 0;
const DEL = 1;
const INS = 2;

/**
 * A text cut on "\n": the parts, how many of them are lines, and whether the last line is bare (ends its
 * text with no newline). Every line but a bare last one carries a "\n"; the empty text has no lines, and
 * "\n" has one, an empty line. Line contents are the parts themselves: interning and the patch both work
 * from them, so no per-line strings are ever built outside the hunks.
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
 */
function internIds(cutA, cutB) {
  const table = new Map();
  const fill = (cut) => {
    const ids = new Int32Array(cut.count);
    for (let i = 0; i < cut.count; i++) {
      const s = cut.parts[i];
      let id = table.get(s);
      if (id === undefined) {
        id = table.size;
        table.set(s, id);
      }
      ids[i] = cut.bare && i === cut.count - 1 ? ~id : id;
    }
    return ids;
  };
  return [fill(cutA), fill(cutB)];
}

/**
 * The edit runs of the middle slices a[aLo, aHi) into b[bLo, bHi), appended to kinds/counts as
 * (kind, count) pairs with consecutive equal kinds merged. Positions inside are counts of consumed
 * lines: x old lines and y = x - k new lines on diagonal k.
 */
function middleRuns(a, aLo, aHi, b, bLo, bHi, kinds, counts) {
  const oldLen = aHi - aLo;
  const newLen = bHi - bLo;

  // rows[d] holds, for each diagonal k of that d (index k + d), the furthest x a path of d edits reaches,
  // stored as x + 1; 0 means no path reaches that diagonal. A fresh Int32Array is all zeros, which is
  // exactly "no path anywhere", so rows cost no filling.
  const rows = [];

  // d = 0: the opening snake from the first lines.
  let x = 0;
  while (x < oldLen && x < newLen && a[aLo + x] === b[bLo + x]) x++;
  const row0 = new Int32Array(1);
  row0[0] = x + 1;
  rows.push(row0);
  if (x >= oldLen && x >= newLen) {
    if (x > 0) {
      kinds.push(KEEP);
      counts.push(x);
    }
    return;
  }

  // The greedy search. A deletion extends the path on diagonal k - 1 by one old line; an insertion
  // extends the path on diagonal k + 1 by one new line (x unchanged). The candidate reaching further
  // into the old text wins, the deletion on a tie; a candidate that would move past either text's end
  // (or whose diagonal holds no path) does not compete.
  let winD = -1;
  let winK = 0;
  for (let d = 1; winD < 0; d++) {
    const prev = rows[d - 1];
    const cur = new Int32Array(2 * d + 1);
    rows.push(cur);
    for (let k = -d; k <= d; k += 2) {
      const remV = k > -d ? prev[k + d - 2] : 0; // path on k - 1, as x + 1
      const addV = k < d ? prev[k + d] : 0; // path on k + 1, as x + 1
      const canDel = remV !== 0 && remV - 1 < oldLen;
      const canIns = addV !== 0 && addV - 1 - (k + 1) < newLen;
      if (!canDel && !canIns) continue;
      const byDel = canDel ? remV - 1 : -2; // x the deletion's path sits on, before its step
      const byIns = canIns ? addV - 2 : -2; // x the insertion's path sits on
      let nx = byDel >= byIns ? remV : addV - 1; // after the step: deletion lands on remV, insertion on addV - 1
      let ny = nx - k;
      let ai = aLo + nx;
      let bi = bLo + ny;
      while (nx < oldLen && ny < newLen && a[ai] === b[bi]) {
        nx++;
        ny++;
        ai++;
        bi++;
      }
      cur[k + d] = nx + 1;
      if (nx >= oldLen && ny >= newLen) {
        winD = d;
        winK = k;
        break;
      }
    }
  }

  // Walk the win back: at each d, replay the same choice rule over row d - 1 to learn which move the
  // winning path made; the snake it then followed is the gap between its landing x and the move's end.
  // Segments come out last-first and are merged into runs as they are reversed.
  const segKinds = [];
  const segCounts = [];
  let cx = rows[winD][winK + winD] - 1;
  let ck = winK;
  for (let d = winD; d >= 1; d--) {
    const prev = rows[d - 1];
    const remV = ck > -d ? prev[ck + d - 2] : 0;
    const addV = ck < d ? prev[ck + d] : 0;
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
    const lastKind = kinds[kinds.length - 1];
    if (lastKind === kind) counts[counts.length - 1] += segCounts[i];
    else {
      kinds.push(kind);
      counts.push(segCounts[i]);
    }
  }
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
