// Nonogram solver: exact line solving by forward/backward DP over block
// placements, queue propagation between rows and columns, full probing
// (try both values of candidate cells, keep contradictions as forced cells),
// and depth-first branching on the probing candidate whose two sides force
// the most cells. The search budget is counted in deterministic work units
// (line-DP table cells), never in wall-clock time, so two runs on the same
// set produce byte-identical output.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const WORK_TOTAL = 1200000000;
const RESERVE_PER_CELL = 25000;
const ABORT = { abort: true };

// ---------- parsing ----------
function parsePuzzle(text) {
  const lines = text.split(/\r?\n/);
  let first = 0;
  while (first < lines.length && lines[first].trim() === "") first++;
  const dims = lines[first].trim().split(/\s+/).map(Number);
  const width = dims[0];
  const height = dims[1];
  const need = height + width;
  const rest = lines.slice(first + 1);
  while (rest.length > need && rest[rest.length - 1].trim() === "") rest.pop();
  while (rest.length < need) rest.push("");
  const clues = [];
  for (let i = 0; i < need; i++) {
    const parts = rest[i].trim() === "" ? [] : rest[i].trim().split(/\s+/).map(Number);
    clues.push(parts.filter((v) => v > 0));
  }
  return { width, height, rowClues: clues.slice(0, height), colClues: clues.slice(height) };
}

// ---------- solver state ----------
function makeSolver(puzzle, cap) {
  const W = puzzle.width;
  const H = puzzle.height;
  const lines = [];
  for (let y = 0; y < H; y++) {
    const cells = new Int32Array(W);
    const perp = new Int32Array(W);
    for (let x = 0; x < W; x++) { cells[x] = y * W + x; perp[x] = H + x; }
    lines.push({ len: W, clue: puzzle.rowClues[y], cells, perp, slack: W - puzzle.rowClues[y].reduce((a, b) => a + b, 0) - Math.max(0, puzzle.rowClues[y].length - 1) });
  }
  for (let x = 0; x < W; x++) {
    const cells = new Int32Array(H);
    const perp = new Int32Array(H);
    for (let y = 0; y < H; y++) { cells[y] = y * W + x; perp[y] = y; }
    lines.push({ len: H, clue: puzzle.colClues[x], cells, perp, slack: H - puzzle.colClues[x].reduce((a, b) => a + b, 0) - Math.max(0, puzzle.colClues[x].length - 1) });
  }
  const maxN = Math.max(W, H);
  const maxK = Math.max(1, ...lines.map((l) => l.clue.length));
  return {
    W, H, lines, cap,
    work: 0,
    nodes: 0,
    probes: 0,
    rootUnknown: -1,
    solved: false,
    best: null,
    bestKnown: -1,
    vals: new Int8Array(maxN),
    zeroPref: new Int32Array(maxN + 1),
    fwd: new Uint8Array((maxN + 1) * (maxK + 1)),
    justEnded: new Uint8Array((maxN + 1) * (maxK + 1)),
    bwd: new Uint8Array((maxN + 1) * (maxK + 1)),
    fwdMask: new Int32Array(maxN + 1),
    justMask: new Int32Array(maxN + 1),
    bwdMask: new Int32Array(maxN + 1),
    fillDiff: new Int32Array(maxN + 1),
    canEmpty: new Uint8Array(maxN),
    canFill: new Uint8Array(maxN),
  };
}

// Solve one line exactly. Returns -1 on contradiction, else the number of
// newly forced cells; onSet(cellIndex) fires for each forced cell.
function solveLine(P, grid, line, onSet) {
  const n = line.len;
  const clue = line.clue;
  const k = clue.length;
  const vals = P.vals;
  let unknown = 0;
  for (let i = 0; i < n; i++) {
    vals[i] = grid[line.cells[i]];
    if (vals[i] < 0) unknown++;
  }
  P.work += (n + 1) * (k + 1) + n;
  if (P.work > P.cap) throw ABORT;
  if (unknown === 0) {
    let b = 0;
    let i = 0;
    while (i < n) {
      if (vals[i] === 1) {
        let j = i;
        while (j < n && vals[j] === 1) j++;
        if (b >= k || clue[b] !== j - i) return -1;
        b++;
        i = j;
      } else i++;
    }
    return b === k ? 0 : -1;
  }
  const zeroPref = P.zeroPref;
  zeroPref[0] = 0;
  for (let i = 0; i < n; i++) zeroPref[i + 1] = zeroPref[i] + (vals[i] === 0 ? 1 : 0);
  const stride = k + 1;
  const fwd = P.fwd;
  const justEnded = P.justEnded;
  const bwd = P.bwd;
  const tableSize = (n + 1) * stride;
  fwd.fill(0, 0, tableSize);
  justEnded.fill(0, 0, tableSize);
  bwd.fill(0, 0, tableSize);
  // justEnded[i][b]: block b-1 ends exactly at i, so cell i may be its
  // separator. fwd[i][b]: first i cells done, first b blocks placed, cell i-1 empty
  // (or i = 0), so block b may start at i.
  fwd[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let b = 0; b <= k; b++) {
      if (!fwd[i * stride + b]) continue;
      if (i < n && vals[i] !== 1) fwd[(i + 1) * stride + b] = 1;
      if (b < k) {
        const e = i + clue[b];
        if (e <= n && zeroPref[e] - zeroPref[i] === 0) {
          justEnded[e * stride + b + 1] = 1;
          if (e === n) fwd[n * stride + b + 1] = 1;
          else if (vals[e] !== 1) fwd[(e + 1) * stride + b + 1] = 1;
        }
      }
    }
  }
  // bwd[i][b]: cells i..n-1 can still place blocks b..k-1, block b free to
  // start at i.
  bwd[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let b = k; b >= 0; b--) {
      let ok = 0;
      if (vals[i] !== 1 && bwd[(i + 1) * stride + b]) ok = 1;
      else if (b < k) {
        const e = i + clue[b];
        if (e <= n && zeroPref[e] - zeroPref[i] === 0) {
          if (e === n) ok = b + 1 === k ? 1 : 0;
          else if (vals[e] !== 1 && bwd[(e + 1) * stride + b + 1]) ok = 1;
        }
      }
      bwd[i * stride + b] = ok;
    }
  }
  if (!bwd[0]) return -1;
  const canEmpty = P.canEmpty;
  const canFill = P.canFill;
  canEmpty.fill(0, 0, n);
  canFill.fill(0, 0, n);
  for (let i = 0; i < n; i++) {
    if (vals[i] === 1) continue;
    for (let b = 0; b <= k; b++) {
      if ((fwd[i * stride + b] || justEnded[i * stride + b]) && bwd[(i + 1) * stride + b]) { canEmpty[i] = 1; break; }
    }
  }
  for (let b = 0; b < k; b++) {
    const len = clue[b];
    for (let s = 0; s + len <= n; s++) {
      if (!fwd[s * stride + b]) continue;
      const e = s + len;
      if (zeroPref[e] - zeroPref[s] !== 0) continue;
      let suffixOk;
      if (e === n) suffixOk = b + 1 === k;
      else suffixOk = vals[e] !== 1 && bwd[(e + 1) * stride + b + 1] === 1;
      if (suffixOk) for (let j = s; j < e; j++) canFill[j] = 1;
    }
  }
  let changed = 0;
  for (let i = 0; i < n; i++) {
    if (vals[i] >= 0) continue;
    if (canFill[i] && !canEmpty[i]) {
      grid[line.cells[i]] = 1;
      changed++;
      onSet(line.perp[i]);
    } else if (canEmpty[i] && !canFill[i]) {
      grid[line.cells[i]] = 0;
      changed++;
      onSet(line.perp[i]);
    } else if (!canEmpty[i] && !canFill[i]) {
      return -1;
    }
  }
  return changed;
}

// Bitmask version of the same line DP: fwdMask[i] / bwdMask[i] hold the set
// of block counts reachable at position i as bits, so a whole table row is
// one integer. Falls back to the scalar DP when a clue has over 29 blocks.
function solveLineFast(P, grid, line, onSet) {
  const n = line.len;
  const clue = line.clue;
  const k = clue.length;
  if (k > 29) return solveLine(P, grid, line, onSet);
  const vals = P.vals;
  let unknown = 0;
  for (let i = 0; i < n; i++) {
    vals[i] = grid[line.cells[i]];
    if (vals[i] < 0) unknown++;
  }
  P.work += (n + 1) * (k + 1) + n;
  if (P.work > P.cap) throw ABORT;
  if (unknown === 0) {
    let b = 0;
    let i = 0;
    while (i < n) {
      if (vals[i] === 1) {
        let j = i;
        while (j < n && vals[j] === 1) j++;
        if (b >= k || clue[b] !== j - i) return -1;
        b++;
        i = j;
      } else i++;
    }
    return b === k ? 0 : -1;
  }
  const zeroPref = P.zeroPref;
  zeroPref[0] = 0;
  for (let i = 0; i < n; i++) zeroPref[i + 1] = zeroPref[i] + (vals[i] === 0 ? 1 : 0);
  const fwdM = P.fwdMask;
  const justM = P.justMask;
  const bwdM = P.bwdMask;
  fwdM.fill(0, 0, n + 1);
  justM.fill(0, 0, n + 1);
  bwdM.fill(0, 0, n + 1);
  const blockBits = k === 0 ? 0 : (1 << k) - 1;
  fwdM[0] = 1;
  for (let i = 0; i <= n; i++) {
    const mask = fwdM[i];
    if (!mask) continue;
    if (i < n && vals[i] !== 1) fwdM[i + 1] |= mask;
    let m = mask & blockBits;
    while (m) {
      const low = m & -m;
      const b = 31 - Math.clz32(low);
      m ^= low;
      const e = i + clue[b];
      if (e <= n && zeroPref[e] - zeroPref[i] === 0) {
        justM[e] |= 1 << (b + 1);
        if (e === n) fwdM[n] |= 1 << (b + 1);
        else if (vals[e] !== 1) fwdM[e + 1] |= 1 << (b + 1);
      }
    }
  }
  bwdM[n] = 1 << k;
  for (let i = n - 1; i >= 0; i--) {
    let mask = 0;
    if (vals[i] !== 1) mask |= bwdM[i + 1];
    for (let b = 0; b < k; b++) {
      const e = i + clue[b];
      if (e > n || zeroPref[e] - zeroPref[i] !== 0) continue;
      if (e === n) { if (b + 1 === k) mask |= 1 << b; }
      else if (vals[e] !== 1 && ((bwdM[e + 1] >> (b + 1)) & 1)) mask |= 1 << b;
    }
    bwdM[i] = mask;
  }
  if (!(bwdM[0] & 1)) return -1;
  const diff = P.fillDiff;
  diff.fill(0, 0, n + 1);
  for (let s = 0; s < n; s++) {
    let m = fwdM[s] & blockBits;
    while (m) {
      const low = m & -m;
      const b = 31 - Math.clz32(low);
      m ^= low;
      const e = s + clue[b];
      if (e > n || zeroPref[e] - zeroPref[s] !== 0) continue;
      const suffixOk = e === n ? b + 1 === k : vals[e] !== 1 && ((bwdM[e + 1] >> (b + 1)) & 1) === 1;
      if (suffixOk) { diff[s]++; diff[e]--; }
    }
  }
  let changed = 0;
  let cover = 0;
  for (let i = 0; i < n; i++) {
    cover += diff[i];
    if (vals[i] >= 0) continue;
    const canFill = cover > 0;
    const canEmpty = ((fwdM[i] | justM[i]) & bwdM[i + 1]) !== 0;
    if (canFill && !canEmpty) {
      grid[line.cells[i]] = 1;
      changed++;
      onSet(line.perp[i]);
    } else if (canEmpty && !canFill) {
      grid[line.cells[i]] = 0;
      changed++;
      onSet(line.perp[i]);
    } else if (!canEmpty && !canFill) {
      return -1;
    }
  }
  return changed;
}

// Propagate forced cells until fixpoint. initLines null means every line.
function propagate(P, grid, initLines) {
  const total = P.lines.length;
  const inQueue = new Uint8Array(total);
  const queue = [];
  const enqueue = (lid) => {
    if (!inQueue[lid]) { inQueue[lid] = 1; queue.push(lid); }
  };
  if (initLines === null) for (let i = 0; i < total; i++) enqueue(i);
  else for (const lid of initLines) enqueue(lid);
  let head = 0;
  let forcedTotal = 0;
  while (head < queue.length) {
    const lid = queue[head++];
    inQueue[lid] = 0;
    const changed = solveLineFast(P, grid, P.lines[lid], enqueue);
    if (changed < 0) return -1;
    forcedTotal += changed;
  }
  return forcedTotal;
}

function unknownCells(P, grid) {
  const out = [];
  for (let i = 0; i < grid.length; i++) if (grid[i] < 0) out.push(i);
  return out;
}

// Pick probing candidates: unknown cells in the most constrained lines.
function pickCandidates(P, grid, unknowns) {
  const rowU = new Int32Array(P.H);
  const colU = new Int32Array(P.W);
  for (const idx of unknowns) { rowU[(idx / P.W) | 0]++; colU[idx % P.W]++; }
  const keys = new Float64Array(unknowns.length);
  for (let i = 0; i < unknowns.length; i++) {
    const idx = unknowns[i];
    const r = rowU[(idx / P.W) | 0];
    const c = colU[idx % P.W];
    const slackSum = P.lines[(idx / P.W) | 0].slack + P.lines[P.H + (idx % P.W)].slack;
    keys[i] = (slackSum * 100000 + Math.min(r, c) * 1000 + r + c) * 8192 + idx;
  }
  keys.sort();
  let limit = unknowns.length;
  if (unknowns.length > 2600) limit = 96;
  else if (unknowns.length > 2200) limit = 400;
  const out = [];
  for (let i = 0; i < limit; i++) out.push(keys[i] % 8192);
  return out;
}

// Depth-first search over a propagated grid. Returns a solved grid or null.
function search(P, grid) {
  P.nodes++;
  for (;;) {
    const unknowns = unknownCells(P, grid);
    const known = grid.length - unknowns.length;
    if (known > P.bestKnown) { P.bestKnown = known; P.best = grid.slice(); }
    if (unknowns.length === 0) return grid;
    const candidates = pickCandidates(P, grid, unknowns);
    const forced = [];
    let best = null;
    for (const idx of candidates) {
      const y = (idx / P.W) | 0;
      const x = idx % P.W;
      const sides = [null, null];
      const gain = [0, 0];
      for (let v = 0; v <= 1; v++) {
        const copy = grid.slice();
        copy[idx] = v;
        P.work += grid.length >> 4;
        P.probes++;
        const forcedCount = propagate(P, copy, [y, P.H + x]);
        if (forcedCount >= 0) {
          sides[v] = copy;
          gain[v] = forcedCount + 1;
        }
      }
      if (!sides[0] && !sides[1]) return null;
      if (!sides[0]) { forced.push([idx, 1]); continue; }
      if (!sides[1]) { forced.push([idx, 0]); continue; }
      if (forced.length >= 8) break;
      const score = gain[0] * gain[1] + gain[0] + gain[1];
      if (!best || score > best.score) best = { idx, sides, gain, score };
    }
    if (forced.length > 0) {
      const init = [];
      for (const [idx, v] of forced) {
        grid[idx] = v;
        init.push((idx / P.W) | 0, P.H + (idx % P.W));
      }
      if (propagate(P, grid, init) < 0) return null;
      continue;
    }
    if (!best) return null;
    const order = best.gain[1] >= best.gain[0] ? [1, 0] : [0, 1];
    for (const v of order) {
      const result = search(P, best.sides[v]);
      if (result) return result;
    }
    return null;
  }
}

function solvePuzzle(puzzle, cap) {
  const P = makeSolver(puzzle, cap);
  const grid = new Int8Array(P.W * P.H).fill(-1);
  let result = null;
  try {
    if (propagate(P, grid, null) >= 0) {
      P.rootUnknown = unknownCells(P, grid).length;
      P.best = grid.slice();
      P.bestKnown = grid.length - P.rootUnknown;
      result = search(P, grid);
    }
  } catch (err) {
    if (err !== ABORT) throw err;
    result = null;
  }
  P.solved = result !== null;
  const finalGrid = result || P.best || new Int8Array(P.W * P.H).fill(-1);
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let row = "";
    for (let x = 0; x < P.W; x++) row += finalGrid[y * P.W + x] === 1 ? "#" : ".";
    rows.push(row);
  }
  return { text: rows.join("\n") + "\n", stats: P };
}

// ---------- main ----------
function main() {
  const inputDir = process.argv[2] || "/input";
  const outputDir = process.argv[3] || "/output";
  const wantStats = process.argv[4] === "stats";
  const ids = [];
  for (let i = 1; i <= 10; i++) ids.push("i" + String(i).padStart(3, "0"));
  const jobs = [];
  for (const id of ids) {
    let puzzle = null;
    try {
      puzzle = parsePuzzle(readFileSync(join(inputDir, id, "puzzle.txt"), "utf8"));
    } catch {
      puzzle = null;
    }
    jobs.push({ id, puzzle });
  }
  // Pre-write a format-valid fallback for every instance, then overwrite
  // each one as its real answer is computed.
  for (const job of jobs) {
    if (!job.puzzle) continue;
    const dir = join(outputDir, job.id);
    mkdirSync(dir, { recursive: true });
    const row = ".".repeat(job.puzzle.width);
    writeFileSync(join(dir, "solution.txt"), (row + "\n").repeat(job.puzzle.height));
  }
  const order = jobs
    .filter((j) => j.puzzle)
    .sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height || (a.id < b.id ? -1 : 1));
  let remaining = WORK_TOTAL;
  for (let i = 0; i < order.length; i++) {
    const job = order[i];
    let reserveLater = 0;
    let areaLater = 0;
    for (let j = i + 1; j < order.length; j++) {
      reserveLater += RESERVE_PER_CELL * order[j].puzzle.width * order[j].puzzle.height;
      areaLater += order[j].puzzle.width * order[j].puzzle.height;
    }
    const area = job.puzzle.width * job.puzzle.height;
    const fairShare = (remaining * area) / (area + areaLater);
    const factor = area <= 2300 ? 3 : 1.15;
    const cap = Math.max(RESERVE_PER_CELL * area, Math.min(remaining - reserveLater, fairShare * factor), 500000);
    const { text, stats } = solvePuzzle(job.puzzle, cap);
    remaining -= stats.work;
    const dir = join(outputDir, job.id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, "solution.txt"), text);
    if (wantStats) {
      console.error(
        job.id, job.puzzle.width + "x" + job.puzzle.height,
        "solved=" + stats.solved, "rootUnknown=" + stats.rootUnknown,
        "nodes=" + stats.nodes, "probes=" + stats.probes,
        "work=" + stats.work, "cap=" + cap
      );
    }
  }
}

main();
