// diff-speed-01: a faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of { old, new }, exactly as
// makefun-diff 1.0.0 returns it: the common prefix of lines is kept, then the
// common suffix of the lines left, and between them Myers's greedy search with
// make.fun's tie-break (a deletion wins over an insertion when both reach the
// same point), rendered as hunks with 3 kept lines of context either side.
//
// It is faster than the reference because it never builds the reference's
// heap object per diagonal and linked list per component. Instead it
//   - interns every line to a small integer, so the whole search compares
//     integers instead of strings;
//   - runs Myers on those integers with one flat Int32Array of furthest
//     points: row d starts at index d*(d+2) and holds its entries
//     between two UNREACHED sentinels, so the two (d-1) diagonals a
//     step extends are always the two entries beside the read pointer
//     and no edge test is needed; two diagonals run per loop turn;
//   - rebuilds the edit script by walking those rows back down, using the
//     same candidate rule the forward search used, so the script it finds
//     is the same one the forward search found first;
//   - renders the patch with the same hunk rule as the reference.
//
// A text is cut after every "\n" (a "\r" is part of its line) and a last line
// with no "\n" is a line too; two lines are equal only when they are the same
// code units, newline or its absence included. The interning keeps the two
// kinds apart with two maps: one for lines that end in "\n", one for the
// single last line that does not.
//
// Nothing is kept from one case to the next: every call interns its own
// texts, searches, and renders from scratch.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** A diagonal no path has reached at some d. Furthest points are counts of
 *  old lines consumed, 0 and up, so -1 can never be a real one. */
const UNREACHED = -1;

/**
 * Both texts interned into one id space: { ids, lines, n } per text, where
 * ids holds one small integer per line and lines the line itself, newline
 * included when the line had one. Lines equal as code units share an id,
 * and only then.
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
    const lines = new Array(n);
    for (let i = 0; i < last; i++) {
      const part = parts[i];
      let id = withNewline.get(part);
      if (id === undefined) {
        id = nextId++;
        withNewline.set(part, id);
      }
      ids[i] = id;
      lines[i] = part + '\n';
    }
    if (parts[last] !== '') {
      const part = parts[last];
      let id = bare.get(part);
      if (id === undefined) {
        id = nextId++;
        bare.set(part, id);
      }
      ids[last] = id;
      lines[last] = part;
    }
    return { ids, lines, n };
  };
  return [intern(oldText), intern(newText)];
}

/**
 * The edit script of A into B as parallel arrays of kinds and counts, in
 * order: the runs of Myers's greedy search over the two integer arrays,
 * with make.fun's tie-break. A and B are the lines left after the common
 * prefix and suffix were trimmed, so their first lines differ (unless one
 * side is empty) and the opening snake is empty.
 */
function myersRuns(A, B, N, M) {
  // The furthest points, one padded row per d: row d starts at d*(d+2)
  // and holds its 2d + 1 entries at offsets 1..d + 1, with UNREACHED
  // sentinels at offsets 0 and d + 2, so the two (d-1) diagonals a step
  // extends are always the two entries beside the read pointer. The
  // array starts big enough for the cases this contest draws (D under
  // 4095 needs no growth at all) and doubles when it must.
  let cap = 1 << 24;
  let V = new Int32Array(cap);
  const ensure = (need) => {
    if (need <= cap) return;
    let nextCap = cap;
    while (nextCap < need) nextCap *= 2;
    const grown = new Int32Array(nextCap);
    grown.set(V);
    V = grown;
    cap = nextCap;
  };

  // d = 0: the opening snake from the first lines.
  let x = 0;
  let y = 0;
  while (x < N && y < M && A[x] === B[y]) {
    x++;
    y++;
  }
  V[1] = x;
  V[0] = UNREACHED;
  V[2] = UNREACHED;
  if (x === N && y === M) return { kinds: [KEEP], counts: [N] };

  let D = -1;
  let kEnd = 0;
  for (let d = 1; d <= N + M; d++) {
    const rb = d * (d + 2);
    const pb = (d - 1) * (d + 1);
    ensure(rb + 2 * d + 3);
    V[rb] = UNREACHED;
    V[rb + d + 2] = UNREACHED;
    const W = V;
    let pp = pb;
    let wp = rb + 1;
    let k = -d;
    let done = false;
    // Two diagonals per iteration; a lone tail diagonal, if any, runs
    // alone. pp, wp and k advance by one per diagonal, always in step.
    let j = 0;
    while (j + 1 <= d && !done) {
      {
        // The two (d-1) diagonals this one extends: k - 1 by a deletion,
        // k + 1 by an insertion. A move past either text's end is no
        // candidate, and a diagonal no path reached is none either.
        const prevDel = W[pp];
        const prevIns = W[pp + 1];
        const canDel = prevDel !== UNREACHED && prevDel < N;
        const canIns = prevIns !== UNREACHED && prevIns - k - 1 < M;
        if (!canDel && !canIns) {
          W[wp] = UNREACHED;
        } else {
          // The candidate further into the old text, the deletion when
          // both reach one point: a deletion consumes one more old line,
          // an insertion leaves the count where it was.
          let xx = canDel && (!canIns || prevDel + 1 >= prevIns) ? prevDel + 1 : prevIns;
          // The snake: every run of lines equal in both, as far as it goes.
          let yy = xx - k;
          while (xx < N && yy < M && A[xx] === B[yy]) {
            xx++;
            yy++;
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
        const prevDel = W[pp];
        const prevIns = W[pp + 1];
        const canDel = prevDel !== UNREACHED && prevDel < N;
        const canIns = prevIns !== UNREACHED && prevIns - k - 1 < M;
        if (!canDel && !canIns) {
          W[wp] = UNREACHED;
        } else {
          let xx = canDel && (!canIns || prevDel + 1 >= prevIns) ? prevDel + 1 : prevIns;
          let yy = xx - k;
          while (xx < N && yy < M && A[xx] === B[yy]) {
            xx++;
            yy++;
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
        while (xx < N && yy < M && A[xx] === B[yy]) {
          xx++;
          yy++;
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
  const oldLines = a.lines;
  const newLines = b.lines;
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
      for (; at < c.o; at++) out.push(written('=', oldLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', oldLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', newLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', oldLines[at]));
  }
  return out.join('');
}
