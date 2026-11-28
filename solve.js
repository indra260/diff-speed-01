// diff-speed-01 v2: a faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of { old, new }, exactly as
// makefun-diff 1.0.0 returns it: the common prefix of lines is kept, then the
// common suffix of the lines left, and between them Myers's greedy search with
// make.fun's tie-break (a deletion wins over an insertion when both reach the
// same point), rendered as hunks with 3 kept lines of context either side.
//
// v4 (same search, same script, same output again) removes work inside
// the search's step: every snake first answers a single equality test —
// most snakes are empty, and the test keeps the bounds arithmetic (one
// remaining-length limit for the four-at-a-time walk) inside the snakes
// that are not; each diagonal's insertion furthest point is carried in a
// local as the next diagonal's deletion point instead of being read back
// from the previous row; and the two search arrays are module-level
// scratch, grown and reused like the furthest-points buffer.
//
// Speed over v1 (same search, same script, same output) comes from removing
// work around the search rather than changing it:
//   - the line strings for the patch are rebuilt from the split parts only
//     when a hunk actually prints them, instead of concatenating one string
//     per line of both texts up front;
//   - the furthest-points array is one module-level scratch buffer, grown as
//     needed and reused across cases, instead of a fresh 64 MiB zeroed array
//     per case;
//   - each snake walks with distinct end sentinels on the two integer
//     arrays, so the loop tests only equality, four lines at a time, with
//     no bounds test per step, and the walk is inlined at each of its four
//     call sites instead of paying a closure call per diagonal.
//
// A text is cut after every "\n" (a "\r" is part of its line) and a last line
// with no "\n" is a line too; two lines are equal only when they are the same
// code units, newline or its absence included. The interning keeps the two
// kinds apart with two maps: one for lines that end in "\n", one for the
// single last line that does not.
//
// Nothing is kept from one case to the next except the scratch buffer, which
// every call rewrites in full before reading: every call interns its own
// texts, searches, and renders from scratch.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** A diagonal no path has reached at some d. Furthest points are counts of
 *  old lines consumed, 0 and up, so -1 can never be a real one. */
const UNREACHED = -1;

/** End sentinels for the snake walk: distinct from every interned id (0 and
 *  up) and from each other, so a snake stops exactly when either side runs
 *  out of lines. */
const END_A = -2;
const END_B = -3;

/**
 * The furthest-points scratch: one flat Int32Array, grown by doubling and
 * reused across calls. Every myersRuns call writes each row it reads before
 * reading it, so reuse never leaks a previous case into this one.
 */
let V = new Int32Array(1 << 20);
let Vcap = 1 << 20;
function ensureV(need) {
  if (need <= Vcap) return;
  let nextCap = Vcap;
  while (nextCap < need) nextCap *= 2;
  // Copy: rows written earlier in THIS call are read back by the
  // backtrack, so growth must keep them. Growth happens only until the
  // buffer first reaches the largest case; later calls reuse it as-is.
  const grown = new Int32Array(nextCap);
  grown.set(V);
  V = grown;
  Vcap = nextCap;
}

/**
 * Both texts interned into one id space: { ids, parts, n } per text, where
 * ids holds one small integer per line and parts the text split on "\n".
 * Lines equal as code units share an id, and only then. The patch's line
 * strings are rebuilt from parts at render time; nothing is concatenated
 * here.
 */
function internPair(oldText, newText) {
  const withNewline = new Map();
  const bare = new Map();
  let nextId = 0;
  const intern = (text) => {
    const parts = text.split('\n');
    const last = parts.length - 1;
    const n = last + (parts[last] !== '' ? 1 : 0);
    const ids = new Int32Array(n);
    for (let i = 0; i < last; i++) {
      const part = parts[i];
      let id = withNewline.get(part);
      if (id === undefined) {
        id = nextId++;
        withNewline.set(part, id);
      }
      ids[i] = id;
    }
    if (parts[last] !== '') {
      const part = parts[last];
      let id = bare.get(part);
      if (id === undefined) {
        id = nextId++;
        bare.set(part, id);
      }
      ids[last] = id;
    }
    return { ids, parts, n };
  };
  return [intern(oldText), intern(newText)];
}

/** The line at index i of a split text, newline included when it had one. */
function lineAt(parts, i) {
  const last = parts.length - 1;
  return i < last ? parts[i] + '\n' : parts[i];
}

/**
 * The edit script of A into B as parallel arrays of kinds and counts, in
 * order: the runs of Myers's greedy search over the two integer arrays,
 * with make.fun's tie-break. A and B are the lines left after the common
 * prefix and suffix were trimmed, so their first lines differ (unless one
 * side is empty) and the opening snake is empty. A and B are extended here
 * with one distinct end sentinel each, so the snake loop needs no bounds
 * test; the sentinels are never read as real lines.
 */
/** The search arrays' scratch, grown as needed and reused across calls
 *  like V: only the first N + 1 / M + 1 entries are live in a call, and
 *  every live entry is written before it is read. */
let Xbuf = new Int32Array(1 << 16);
let Ybuf = new Int32Array(1 << 16);

function myersRuns(A, B, N, M) {
  // The search arrays with their end sentinels.
  if (Xbuf.length < N + 1) {
    let cap = Xbuf.length;
    while (cap < N + 1) cap *= 2;
    Xbuf = new Int32Array(cap);
  }
  if (Ybuf.length < M + 1) {
    let cap = Ybuf.length;
    while (cap < M + 1) cap *= 2;
    Ybuf = new Int32Array(cap);
  }
  const X = Xbuf;
  X.set(A);
  X[N] = END_A;
  const Y = Ybuf;
  Y.set(B);
  Y[M] = END_B;

  // d = 0: the opening snake from the first lines. One equality test
  // first: most snakes are empty, and it keeps the bounds arithmetic
  // (a single remaining-length limit) inside the runs that are not.
  let x = 0;
  if (X[0] === Y[0]) {
    x++;
    let lim = Math.min(N, M) - x;
    while (lim >= 4 && X[x] === Y[x] && X[x + 1] === Y[x + 1] && X[x + 2] === Y[x + 2] && X[x + 3] === Y[x + 3]) { x += 4; lim -= 4; }
    while (X[x] === Y[x]) x++;
  }
  let y = x;
  V[1] = x;
  V[0] = UNREACHED;
  V[2] = UNREACHED;
  if (x === N && y === M) return { kinds: [KEEP], counts: [N] };

  let D = -1;
  let kEnd = 0;
  for (let d = 1; d <= N + M; d++) {
    const rb = d * (d + 2);
    const pb = (d - 1) * (d + 1);
    if (rb + 2 * d + 3 > Vcap) ensureV(rb + 2 * d + 3);
    V[rb] = UNREACHED;
    V[rb + d + 2] = UNREACHED;
    const W = V;
    let pp = pb;
    let wp = rb + 1;
    let k = -d;
    let done = false;
    // Two diagonals per iteration; a lone tail diagonal, if any, runs
    // alone. pp, wp and k advance by one per diagonal, always in step.
    // Each diagonal's prevIns is the next one's prevDel (the same
    // previous-row slot), so it is carried in a local instead of being
    // read back from the row.
    let j = 0;
    let carry = W[pp];
    while (j + 1 <= d && !done) {
      {
        // The two (d-1) diagonals this one extends: k - 1 by a deletion,
        // k + 1 by an insertion. A move past either text's end is no
        // candidate, and a diagonal no path reached is none either.
        const prevDel = carry;
        const prevIns = W[pp + 1];
        carry = prevIns;
        const canDel = prevDel !== UNREACHED && prevDel < N;
        const canIns = prevIns !== UNREACHED && prevIns - k - 1 < M;
        if (!canDel && !canIns) {
          W[wp] = UNREACHED;
        } else {
          // The candidate further into the old text, the deletion when
          // both reach one point: a deletion consumes one more old line,
          // an insertion leaves the count where it was.
          let xx = canDel && (!canIns || prevDel + 1 >= prevIns) ? prevDel + 1 : prevIns;
          let yy = xx - k;
          if (X[xx] === Y[yy]) {
            xx++; yy++;
            let lim = Math.min(N - xx, M - yy);
            while (lim >= 4 && X[xx] === Y[yy] && X[xx + 1] === Y[yy + 1] && X[xx + 2] === Y[yy + 2] && X[xx + 3] === Y[yy + 3]) { xx += 4; yy += 4; lim -= 4; }
            while (X[xx] === Y[yy]) { xx++; yy++; }
          }
          W[wp] = xx;
          if (xx === N && yy === M) {
            D = d;
            kEnd = k;
            done = true;
          }
        }
      }
      pp++;
      wp++;
      k += 2;
      j++;
      if (done) break;
      {
        const prevDel = carry;
        const prevIns = W[pp + 1];
        carry = prevIns;
        const canDel = prevDel !== UNREACHED && prevDel < N;
        const canIns = prevIns !== UNREACHED && prevIns - k - 1 < M;
        if (!canDel && !canIns) {
          W[wp] = UNREACHED;
        } else {
          let xx = canDel && (!canIns || prevDel + 1 >= prevIns) ? prevDel + 1 : prevIns;
          let yy = xx - k;
          if (X[xx] === Y[yy]) {
            xx++; yy++;
            let lim = Math.min(N - xx, M - yy);
            while (lim >= 4 && X[xx] === Y[yy] && X[xx + 1] === Y[yy + 1] && X[xx + 2] === Y[yy + 2] && X[xx + 3] === Y[yy + 3]) { xx += 4; yy += 4; lim -= 4; }
            while (X[xx] === Y[yy]) { xx++; yy++; }
          }
          W[wp] = xx;
          if (xx === N && yy === M) {
            D = d;
            kEnd = k;
            done = true;
          }
        }
      }
      pp++;
      wp++;
      k += 2;
      j++;
    }
    if (!done && j <= d) {
      const prevDel = W[pp];
      const prevIns = W[pp + 1];
      const canDel = prevDel !== UNREACHED && prevDel < N;
      const canIns = prevIns !== UNREACHED && prevIns - k - 1 < M;
      if (!canDel && !canIns) {
        W[wp] = UNREACHED;
      } else {
        let xx = canDel && (!canIns || prevDel + 1 >= prevIns) ? prevDel + 1 : prevIns;
        let yy = xx - k;
        if (X[xx] === Y[yy]) {
          xx++; yy++;
          let lim = Math.min(N - xx, M - yy);
          while (lim >= 4 && X[xx] === Y[yy] && X[xx + 1] === Y[yy + 1] && X[xx + 2] === Y[yy + 2] && X[xx + 3] === Y[yy + 3]) { xx += 4; yy += 4; lim -= 4; }
          while (X[xx] === Y[yy]) { xx++; yy++; }
        }
        W[wp] = xx;
        if (xx === N && yy === M) {
          D = d;
          kEnd = k;
          done = true;
        }
      }
    }
    if (done) break;
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the rows back down: at each d the step into this diagonal came
  // from the (d-1) candidate the forward search picked, so recomputing
  // its rule from the same rows picks the same predecessor. The snake
  // between the step and this row's point is kept lines.
  const kinds = [];
  const counts = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const top = kinds.length - 1;
    if (top >= 0 && kinds[top] === kind) counts[top] += count;
    else {
      kinds.push(kind);
      counts.push(count);
    }
  };
  let cx = V[D * (D + 2) + 1 + ((kEnd + D) >> 1)];
  let ck = kEnd;
  for (let d = D; d >= 1; d--) {
    const j = (ck + d) >> 1;
    const pb = (d - 1) * (d + 1);
    const prevDel = V[pb + j];
    const prevIns = V[pb + j + 1];
    const canDel = prevDel !== UNREACHED && prevDel < N;
    const canIns = prevIns !== UNREACHED && prevIns - ck - 1 < M;
    let del;
    if (canDel && (!canIns || prevDel + 1 >= prevIns)) del = true;
    else if (canIns) del = false;
    else throw new Error('makefun-diff: backtrack lost the path');
    let xPrev;
    let kPrev;
    let xAfter;
    if (del) {
      xPrev = prevDel;
      kPrev = ck - 1;
      xAfter = xPrev + 1;
    } else {
      xPrev = prevIns;
      kPrev = ck + 1;
      xAfter = xPrev;
    }
    push(KEEP, cx - xAfter);
    push(del ? DELETE : INSERT, 1);
    cx = xPrev;
    ck = kPrev;
  }
  push(KEEP, V[1]);
  kinds.reverse();
  counts.reverse();
  return { kinds, counts };
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a
 *  line of its own when the line had no newline of its own. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input: its own patch of the
 *  two texts, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;
  if (oldText === newText) {
    // Identical texts are the first line alone.
    let n = 0;
    let idx = -1;
    while ((idx = oldText.indexOf('\n', idx + 1)) !== -1) n++;
    if (oldText.length > 0 && !oldText.endsWith('\n')) n++;
    return `makefun-diff/1 old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }
  const [a, b] = internPair(oldText, newText);
  const n = a.n;
  const m = b.n;
  const A = a.ids;
  const B = b.ids;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const mid = myersRuns(
    A.subarray(prefix, n - suffix),
    B.subarray(prefix, m - suffix),
    n - prefix - suffix,
    m - prefix - suffix,
  );

  // The runs of the whole patch: the prefix kept, the search's runs, the
  // suffix kept, with neighbours of one kind joined.
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const top = runs.length - 1;
    if (top >= 0 && runs[top].kind === kind) runs[top].count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, prefix);
  for (let i = 0; i < mid.kinds.length; i++) pushRun(mid.kinds[i], mid.counts[i]);
  pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between
  // two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const oldParts = a.parts;
  const newParts = b.parts;
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', lineAt(oldParts, at)));
      for (let i = 0; i < c.dels; i++) out.push(written('-', lineAt(oldParts, c.o + i)));
      for (let i = 0; i < c.ins; i++) out.push(written('+', lineAt(newParts, c.p + i)));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', lineAt(oldParts, at)));
  }
  return out.join('');
}
