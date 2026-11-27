// Faster drop-in for makefun-diff 1.0.0: same patch, same edit script (Myers greedy search,
// deletion wins ties), computed with interned line ids and typed-array furthest-point tables
// instead of per-step path objects.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const CONTEXT = 3;

/** Lines of a text, each keeping its "\n"; a final line without one stays as is. Empty text: none. */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const idx = text.indexOf('\n', start);
    if (idx === -1) break;
    lines.push(text.slice(start, idx + 1));
    start = idx + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/** Intern both line arrays to shared integer ids so equality is an integer compare. */
function intern(a, b) {
  const map = new Map();
  const ai = new Int32Array(a.length);
  const bi = new Int32Array(b.length);
  for (let i = 0; i < a.length; i++) {
    let id = map.get(a[i]);
    if (id === undefined) { id = map.size; map.set(a[i], id); }
    ai[i] = id;
  }
  for (let i = 0; i < b.length; i++) {
    let id = map.get(b[i]);
    if (id === undefined) { id = map.size; map.set(b[i], id); }
    bi[i] = id;
  }
  return [ai, bi];
}

/**
 * Edit ops for a[lo..hi) into b[lo..hi) as parallel arrays (kind, count) runs in order.
 * Myers greedy search: furthest x per diagonal, deletion preferred on ties, no edge pruning.
 */
function editRuns(a, b, aLo, aHi, bLo, bHi) {
  const n = aHi - aLo;
  const m = bHi - bLo;
  if (n === 0) return m === 0 ? [] : [[INSERT, m]];
  if (m === 0) return [[DELETE, n]];
  const max = n + m;
  // trace[d] holds furthest x for diagonals -d..d (step 2) at index (k + d) / 2; -1 = unreachable.
  const trace = new Array(max + 1);
  let x = 0;
  while (x < n && x < m && a[aLo + x] === b[bLo + x]) x++;
  trace[0] = Int32Array.of(x);
  let foundD = x >= n && x >= m ? 0 : -1;
  for (let d = 1; d <= max && foundD < 0; d++) {
    const prev = trace[d - 1];
    const v = new Int32Array(d + 1).fill(-1);
    for (let k = -d; k <= d; k += 2) {
      const xDelPrev = k - 1 >= -(d - 1) ? prev[(k - 1 + d - 1) / 2] : -1;
      const xInsPrev = k + 1 <= d - 1 ? prev[(k + 1 + d - 1) / 2] : -1;
      const canDel = xDelPrev >= 0 && xDelPrev < n;
      const canIns = xInsPrev >= 0 && xInsPrev - (k + 1) < m;
      if (!canDel && !canIns) continue;
      let cx;
      if (canDel && (!canIns || xDelPrev + 1 >= xInsPrev)) cx = xDelPrev + 1;
      else cx = xInsPrev;
      let cy = cx - k;
      while (cx < n && cy < m && a[aLo + cx] === b[bLo + cy]) { cx++; cy++; }
      v[(k + d) / 2] = cx;
      if (cx >= n && cy >= m) { foundD = d; break; }
    }
    trace[d] = v;
  }
  // Backtrack from (n, m) at foundD, mirroring the forward tie-break.
  const ops = [];
  let cx = n;
  let cy = m;
  for (let d = foundD; d > 0; d--) {
    const k = cx - cy;
    const prev = trace[d - 1];
    const xDelPrev = k - 1 >= -(d - 1) ? prev[(k - 1 + d - 1) / 2] : -1;
    const xInsPrev = k + 1 <= d - 1 ? prev[(k + 1 + d - 1) / 2] : -1;
    const canDel = xDelPrev >= 0 && xDelPrev < n;
    const canIns = xInsPrev >= 0 && xInsPrev - (k + 1) < m;
    let prevX;
    let kind;
    if (canDel && (!canIns || xDelPrev + 1 >= xInsPrev)) { prevX = xDelPrev + 1; kind = DELETE; }
    else { prevX = xInsPrev; kind = INSERT; }
    const prevY = prevX - k;
    while (cx > prevX && cy > prevY) { ops.push(KEEP); cx--; cy--; }
    ops.push(kind);
    if (kind === DELETE) cx--; else cy--;
  }
  while (cx > 0 && cy > 0) { ops.push(KEEP); cx--; cy--; }
  ops.reverse();
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === op) last[1]++;
    else runs.push([op, 1]);
  }
  return runs;
}

/** A line as the patch writes it. */
function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;
  const [a, b] = intern(aLines, bLines);
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  for (const r of editRuns(a, b, prefix, n - suffix, prefix, m - suffix)) runs.push(r);
  if (suffix > 0) runs.push([KEEP, suffix]);

  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r[0] === KEEP) { o += r[1]; p += r[1]; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r[0] === DELETE) { c.dels += r[1]; o += r[1]; deleted += r[1]; }
    else { c.ins += r[1]; p += r[1]; inserted += r[1]; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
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
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}
