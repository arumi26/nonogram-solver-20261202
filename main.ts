// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (written from scratch for this competition):
//   1. Exact line solving: for each row/column, a forward/backward DP over the
//      block placements consistent with the cells known so far settles every
//      cell that all placements agree on. Lines are re-solved to a fixpoint.
//   2. Placement probing: when propagation stalls, take the line with the fewest
//      consistent placements and try each placement in turn; placements that
//      contradict are discarded, a lone survivor is forced.
//   3. Depth-first search over the surviving placements of the most constrained
//      line, with full propagation at every node.
// Budgets are counted in work units (line solves), never wall clock, so two runs
// write byte-identical files. No dependencies, no network, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget for the whole set, in line solves. Calibrated so the practice set
// finishes in ~30s on 1 CPU, inside the 60s wall with headroom for a slower
// grader CPU. The 60-70 tier does not solve within any affordable budget (the
// kit's own reference search fails it at 3M line solves), so the budget is
// sized to reliably clear the six smaller tiers, whose cost runs 250-650k
// work on hard fresh draws, and give each big instance a fair bounded share.
const TOTAL_WORK = 1300000;
const RESERVE_PER_LATER_INSTANCE = 20000;
const MAX_WORK_PER_INSTANCE = 600000;
const MAX_DEPTH = 400;
// Probe caps per search() call (work units): shallow nodes get a deep probe
// (their deductions steer the whole tree), deep nodes a cheap one. Tuned on
// fresh draws: 5000 deep costs less per node than 15000 without starving the
// probe, while 15000 shallow is what cracks the hard mid-tier instances.
const PROBE_CAP_SHALLOW = 15000;
const PROBE_CAP_DEEP = 5000;

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n').map((l) => l.trim());
  const [w, h] = lines[0]!.split(/\s+/).map(Number);
  const clue = (l: string): number[] => (l === '' || l === '0' ? [] : l.split(/\s+/).map(Number));
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]!));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]!));
  return { w, h, rows, cols };
}

/**
 * Exact line analysis. `line` holds UNKNOWN/FILLED/EMPTY per cell.
 * `forced` receives, per cell, FILLED/EMPTY when every consistent placement
 * agrees, else UNKNOWN. Returns false on contradiction (no placement fits).
 * Scratch buffers are reused across calls.
 */
class LineSolver {
  private pref: Uint8Array;
  private suff: Uint8Array;
  private emptyPref: Int32Array;
  private filledPref: Int32Array;
  private diff: Int32Array;
  private canEmptyCell: Uint8Array;
  private canFillCell: Uint8Array;
  private maxN: number;
  private maxK: number;

  constructor(maxN: number, maxK: number) {
    this.maxN = maxN;
    this.maxK = maxK;
    this.pref = new Uint8Array((maxK + 1) * (maxN + 2));
    this.suff = new Uint8Array((maxK + 1) * (maxN + 2));
    this.emptyPref = new Int32Array(maxN + 1);
    this.filledPref = new Int32Array(maxN + 1);
    this.diff = new Int32Array(maxN + 2);
    this.canEmptyCell = new Uint8Array(maxN);
    this.canFillCell = new Uint8Array(maxN);
  }

  // Fill pref/suff for this line. Returns false when no placement fits.
  private build(line: Int8Array, clue: number[]): boolean {
    const n = line.length;
    const k = clue.length;
    const W = this.maxN + 2;
    const { pref, suff, emptyPref, filledPref } = this;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
    }
    emptyPref[0] = 0;
    filledPref[0] = 0;
    const canEmpty = (i: number): boolean => line[i] !== FILLED;
    const canFill = (a: number, b: number): boolean => emptyPref[b] - emptyPref[a] === 0;
    // pref[j][i]: j blocks placed, boundary at i (cells [0,i) resolved, cell i-1
    // empty or i==0, or a block ends exactly at i==n).
    for (let j = 0; j <= k; j++) for (let i = 0; i <= n; i++) pref[j * W + i] = 0;
    pref[0] = 1;
    for (let i = 0; i < n; i++) {
      for (let j = 0; j <= k; j++) {
        if (!pref[j * W + i]) continue;
        if (canEmpty(i)) pref[j * W + i + 1] = 1;
        if (j < k) {
          const b = clue[j]!;
          if (i + b <= n && canFill(i, i + b)) {
            if (i + b === n) pref[(j + 1) * W + n] = 1;
            else if (canEmpty(i + b)) pref[(j + 1) * W + i + b + 1] = 1;
          }
        }
      }
    }
    // suff[j][i]: from boundary at i with j blocks placed, blocks j..k-1 fit in [i,n).
    for (let j = 0; j <= k; j++) for (let i = 0; i <= n + 1; i++) suff[j * W + i] = 0;
    suff[k * W + n] = 1;
    for (let i = n - 1; i >= 0; i--) {
      for (let j = k; j >= 0; j--) {
        let ok = 0;
        if (canEmpty(i) && suff[j * W + i + 1]) ok = 1;
        if (!ok && j < k) {
          const b = clue[j]!;
          if (i + b <= n && canFill(i, i + b)) {
            if (i + b === n) ok = suff[(j + 1) * W + n] ? 1 : 0;
            else if (canEmpty(i + b)) ok = suff[(j + 1) * W + i + b + 1] ? 1 : 0;
          }
        }
        suff[j * W + i] = ok;
      }
    }
    // suff[k][i] for i<n: remaining cells must be empty-able.
    for (let i = n - 1; i >= 0; i--) {
      suff[k * W + i] = canEmpty(i) && suff[k * W + i + 1] ? 1 : 0;
    }
    return pref[k * W + n] === 1;
  }

  /** Analyse the line; write forced cells into `forced`, return false on contradiction. */
  solve(line: Int8Array, clue: number[], forced: Int8Array): boolean {
    const n = line.length;
    const k = clue.length;
    const W = this.maxN + 2;
    if (!this.build(line, clue)) return false;
    const { pref, suff, diff, canEmptyCell, canFillCell } = this;
    // Cells that can be filled: any block placement covering them.
    for (let i = 0; i <= n; i++) diff[i] = 0;
    for (let j = 0; j < k; j++) {
      const b = clue[j]!;
      for (let s = 0; s + b <= n; s++) {
        if (!pref[j * W + s]) continue;
        if (this.emptyPref[s + b] - this.emptyPref[s] !== 0) continue;
        let sufOk: boolean;
        if (s + b === n) sufOk = suff[(j + 1) * W + n] === 1;
        else sufOk = line[s + b] !== FILLED && suff[(j + 1) * W + s + b + 1] === 1;
        if (!sufOk) continue;
        diff[s]++;
        diff[s + b]--;
      }
    }
    let run = 0;
    for (let c = 0; c < n; c++) {
      run += diff[c];
      canFillCell[c] = run > 0 ? 1 : 0;
      // Cell can be empty: either a boundary sits at c and the line completes
      // after skipping it, or c is the separator cell right after a block
      // (the block transition jumps over the separator, so no boundary state
      // at c exists for that placement).
      let ce = 0;
      for (let j = 0; j <= k; j++) {
        if (pref[j * W + c] && suff[j * W + c + 1]) { ce = 1; break; }
      }
      if (!ce && line[c] !== FILLED) {
        for (let j = 0; j < k; j++) {
          const b = clue[j]!;
          const s = c - b;
          if (s < 0) continue;
          if (!pref[j * W + s]) continue;
          if (this.emptyPref[s + b] - this.emptyPref[s] !== 0) continue;
          if (suff[(j + 1) * W + c + 1]) { ce = 1; break; }
        }
      }
      canEmptyCell[c] = ce;
      if (line[c] === UNKNOWN) {
        if (canFillCell[c] && !ce) forced[c] = FILLED;
        else if (ce && !canFillCell[c]) forced[c] = EMPTY;
        else forced[c] = UNKNOWN;
      } else {
        forced[c] = UNKNOWN;
      }
    }
    return true;
  }
}

type PropStatus = 'solved' | 'stuck' | 'contradiction' | 'budget';

class Solver {
  private ls: LineSolver;
  private work = 0;
  private budget = 0;
  private lineBuf: Int8Array;
  private forcedBuf: Int8Array;
  private rowQ: number[] = [];
  private colQ: number[] = [];
  private rowIn: Uint8Array;
  private colIn: Uint8Array;
  /** Cells propagate() forced, in order, for the current call (probe trials read it). */
  private forcedCells: number[] = [];
  /** Stamp array for consensus intersection (avoids a Set per probed cell). */
  private consensusStamp: Int32Array;
  private consensusGen = 0;
  nodes = 0;
  maxDepthSeen = 0;
  lastContradiction: string | null = null;
  stat = { contradiction: 0, budget: 0, solved: 0, depthLimit: 0 };

  constructor(maxN: number, maxK: number) {
    this.ls = new LineSolver(maxN, maxK);
    this.lineBuf = new Int8Array(maxN);
    this.forcedBuf = new Int8Array(maxN);
    this.rowIn = new Uint8Array(maxN);
    this.colIn = new Uint8Array(maxN);
    this.consensusStamp = new Int32Array(maxN * maxN);
  }

  get usedWork(): number {
    return this.work;
  }

  private lineCells(grid: Int8Array, p: Puzzle, isRow: boolean, idx: number): Int8Array {
    const n = isRow ? p.w : p.h;
    const buf = this.lineBuf;
    if (isRow) {
      for (let x = 0; x < n; x++) buf[x] = grid[idx * p.w + x]!;
    } else {
      for (let y = 0; y < n; y++) buf[y] = grid[y * p.w + idx]!;
    }
    return buf.subarray(0, n);
  }

  private applyForced(grid: Int8Array, p: Puzzle, isRow: boolean, idx: number, forced: Int8Array, n: number): number {
    let newly = 0;
    if (isRow) {
      for (let x = 0; x < n; x++) {
        const v = forced[x]!;
        if (v !== UNKNOWN && grid[idx * p.w + x] === UNKNOWN) {
          grid[idx * p.w + x] = v;
          this.forcedCells.push(idx * p.w + x);
          newly++;
        }
      }
    } else {
      for (let y = 0; y < n; y++) {
        const v = forced[y]!;
        if (v !== UNKNOWN && grid[y * p.w + idx] === UNKNOWN) {
          grid[y * p.w + idx] = v;
          this.forcedCells.push(y * p.w + idx);
          newly++;
        }
      }
    }
    return newly;
  }

  /** Direct clue check of one line (no DP): recompute its blocks and compare. */
  private lineConsistent(grid: Int8Array, p: Puzzle, isRow: boolean, idx: number): boolean {
    const clue = isRow ? p.rows[idx]! : p.cols[idx]!;
    let bi = 0;
    let run = 0;
    const n = isRow ? p.w : p.h;
    for (let i = 0; i < n; i++) {
      const v = isRow ? grid[idx * p.w + i]! : grid[i * p.w + idx]!;
      if (v === FILLED) run++;
      else {
        if (run > 0) {
          if (bi >= clue.length || clue[bi] !== run) return false;
          bi++;
          run = 0;
        }
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    return bi === clue.length;
  }

  /** Full verification: every row and column clue matches the grid. */
  private verify(grid: Int8Array, p: Puzzle): boolean {
    for (let y = 0; y < p.h; y++) if (!this.lineConsistent(grid, p, true, y)) return false;
    for (let x = 0; x < p.w; x++) if (!this.lineConsistent(grid, p, false, x)) return false;
    return true;
  }

  /**
   * Propagate to a fixpoint. `grid` is mutated. When `seed` is given, only the
   * named row/column start dirty (a trial changed one cell: seed its row and
   * column); otherwise every line starts dirty. A trial that changes nothing
   * costs just the seeded lines, which is what makes probing affordable.
   */
  propagate(
    grid: Int8Array,
    p: Puzzle,
    unknown: { n: number },
    seed: { row: number; col: number } | null = null,
  ): PropStatus {
    const rowQ = this.rowQ;
    const colQ = this.colQ;
    const rowIn = this.rowIn;
    const colIn = this.colIn;
    rowQ.length = 0;
    colQ.length = 0;
    rowIn.fill(0);
    colIn.fill(0);
    this.forcedCells.length = 0;
    if (seed === null) {
      for (let y = 0; y < p.h; y++) { rowQ.push(y); rowIn[y] = 1; }
      for (let x = 0; x < p.w; x++) { colQ.push(x); colIn[x] = 1; }
    } else {
      rowQ.push(seed.row);
      rowIn[seed.row] = 1;
      colQ.push(seed.col);
      colIn[seed.col] = 1;
    }
    while (rowQ.length > 0 || colQ.length > 0) {
      if (this.work >= this.budget) return 'budget';
      let isRow: boolean;
      let idx: number;
      if (rowQ.length > 0) { isRow = true; idx = rowQ.pop()!; rowIn[idx] = 0; }
      else { isRow = false; idx = colQ.pop()!; colIn[idx] = 0; }
      const clue = isRow ? p.rows[idx]! : p.cols[idx]!;
      const line = this.lineCells(grid, p, isRow, idx);
      const n = line.length;
      // A line with no unknown cell was verified consistent when its last
      // cell was set only if it was actually solved then; a crossing solve
      // can set a cell that breaks this line's clue, so a fully-known line
      // is checked directly (O(n), no DP) instead of being skipped.
      let hasUnknown = false;
      for (let i = 0; i < n; i++) {
        if (line[i] === UNKNOWN) { hasUnknown = true; break; }
      }
      if (!hasUnknown) {
        if (!this.lineConsistent(grid, p, isRow, idx)) {
          this.lastContradiction = (isRow ? 'row ' : 'col ') + idx;
          return 'contradiction';
        }
        continue;
      }
      const forced = this.forcedBuf.subarray(0, n);
      forced.fill(UNKNOWN);
      this.work++;
      if (!this.ls.solve(line, clue, forced)) {
        this.lastContradiction = (isRow ? 'row ' : 'col ') + idx;
        return 'contradiction';
      }
      const newly = this.applyForced(grid, p, isRow, idx, forced, n);
      if (newly > 0) {
        unknown.n -= newly;
        // The grid is fully determined: verify every clue before calling it
        // solved (queued lines may not have been re-checked yet).
        if (unknown.n === 0) return this.verify(grid, p) ? 'solved' : 'contradiction';
        if (isRow) {
          for (let x = 0; x < p.w; x++) {
            if (forced[x] !== UNKNOWN && !colIn[x]) { colQ.push(x); colIn[x] = 1; }
          }
        } else {
          for (let y = 0; y < p.h; y++) {
            if (forced[y] !== UNKNOWN && !rowIn[y]) { rowQ.push(y); rowIn[y] = 1; }
          }
        }
      }
    }
    if (unknown.n === 0) return this.verify(grid, p) ? 'solved' : 'contradiction';
    return 'stuck';
  }

  /**
   * Cell probing: try every unknown cell both ways with propagation only.
   * A value that contradicts rules the cell to the other value (adopting the
   * surviving trial's whole propagated grid); cells both trials force to the
   * same value are forced regardless (consensus). Repeats while a pass forces
   * a cell. Bounded by `probeCap` work units per call; hitting the cap stops
   * probing with progress kept (returns 'stuck').
   */
  probe(grid: Int8Array, p: Puzzle, unknown: { n: number }, probeCap: number): PropStatus {
    const cap = Math.min(this.budget, this.work + probeCap);
    for (;;) {
      let forcedAny = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work >= cap) return 'stuck';
        const y = Math.floor(cell / p.w);
        const x = cell - y * p.w;
        // Try FILLED.
        const trialA = grid.slice();
        trialA[cell] = FILLED;
        const u1 = { n: unknown.n - 1 };
        const ra = this.propagate(trialA, p, u1, { row: y, col: x });
        if (ra === 'budget') return 'budget';
        const forcedA = this.forcedCells.slice();
        if (ra === 'solved') {
          grid.set(trialA);
          unknown.n = 0;
          return 'solved';
        }
        // Try EMPTY.
        const trialB = grid.slice();
        trialB[cell] = EMPTY;
        const u2 = { n: unknown.n - 1 };
        const rb = this.propagate(trialB, p, u2, { row: y, col: x });
        if (rb === 'budget') return 'budget';
        const forcedB = this.forcedCells.slice();
        if (rb === 'solved' && ra === 'contradiction') {
          grid.set(trialB);
          unknown.n = 0;
          return 'solved';
        }
        if (rb === 'solved') {
          grid.set(trialB);
          unknown.n = 0;
          return 'solved';
        }
        if (ra === 'contradiction' && rb === 'contradiction') return 'contradiction';
        if (ra === 'contradiction') {
          grid.set(trialB);
          unknown.n = u2.n;
          forcedAny = true;
          continue;
        }
        if (rb === 'contradiction') {
          grid.set(trialA);
          unknown.n = u1.n;
          forcedAny = true;
          continue;
        }
        // Consensus: cells both trials forced to the same value.
        this.consensusGen++;
        for (const c of forcedB) this.consensusStamp[c] = this.consensusGen;
        let consensus = 0;
        for (const c of forcedA) {
          if (grid[c] === UNKNOWN && this.consensusStamp[c] === this.consensusGen && trialA[c] === trialB[c]) {
            grid[c] = trialA[c]!;
            consensus++;
          }
        }
        if (consensus > 0) {
          unknown.n -= consensus;
          const rr = this.propagate(grid, p, unknown);
          if (rr === 'budget') return 'budget';
          if (rr === 'contradiction') return 'contradiction';
          if (rr === 'solved') return 'solved';
          forcedAny = true;
        }
      }
      if (!forcedAny) return 'stuck';
      if (unknown.n === 0) return this.verify(grid, p) ? 'solved' : 'contradiction';
    }
  }

  private countUnknown(grid: Int8Array): number {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  /** The unknown cell to branch on: the first unknown cell of the line with the fewest unknown cells. */
  private branchCell(grid: Int8Array, p: Puzzle): number {
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < p.h; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < p.w; x++) {
        if (grid[y * p.w + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * p.w + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    for (let x = 0; x < p.w; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < p.h; y++) {
        if (grid[y * p.w + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * p.w + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    return best;
  }

  /**
   * Depth-first search with propagation and cell probing at every node.
   * Mutates `grid` to a solution on success.
   */
  search(grid: Int8Array, p: Puzzle, depth: number): PropStatus {
    this.nodes++;
    if (depth > this.maxDepthSeen) this.maxDepthSeen = depth;
    const unknown = { n: this.countUnknown(grid) };
    if (unknown.n === 0) return this.verify(grid, p) ? 'solved' : 'contradiction';
    let r = this.propagate(grid, p, unknown);
    if (r !== 'stuck') {
      if (r === 'solved') this.stat.solved++;
      else if (r === 'contradiction') this.stat.contradiction++;
      else if (r === 'budget') this.stat.budget++;
      return r;
    }
    // Cell probing: the workhorse. A probe round that forces nothing leaves
    // the grid unchanged, so branching below is the only way forward.
    // Shallow nodes get a deep probe (their deductions steer the whole tree);
    // deep nodes get a cheap one (their subtree is already narrow).
    const probeCap = depth <= 2 ? PROBE_CAP_SHALLOW : PROBE_CAP_DEEP;
    r = this.probe(grid, p, unknown, probeCap);
    if (r !== 'stuck') {
      if (r === 'solved') this.stat.solved++;
      else if (r === 'contradiction') this.stat.contradiction++;
      else if (r === 'budget') this.stat.budget++;
      return r;
    }
    if (depth >= MAX_DEPTH) { this.stat.depthLimit++; return 'stuck'; }
    const cell = this.branchCell(grid, p);
    if (cell < 0) return 'stuck';
    let anyStuck = false;
    for (const v of [FILLED, EMPTY]) {
      const trial = grid.slice();
      trial[cell] = v;
      const tr = this.search(trial, p, depth + 1);
      if (tr === 'solved') {
        grid.set(trial);
        return 'solved';
      }
      if (tr === 'budget') return 'budget';
      if (tr === 'stuck') anyStuck = true;
    }
    return anyStuck ? 'stuck' : 'contradiction';
  }

  solvePuzzle(p: Puzzle, workCap: number): { grid: Int8Array; solved: boolean; work: number } {
    const grid = new Int8Array(p.w * p.h);
    const startWork = this.work;
    this.budget = startWork + workCap;
    const r = this.search(grid, p, 0);
    return { grid, solved: r === 'solved', work: this.work - startWork };
  }
}

function gridText(grid: Int8Array, p: Puzzle): string {
  const out: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function main(): void {
  const inputDir = process.argv[2] ?? process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.argv[3] ?? process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const puzzles: { id: string; p: Puzzle }[] = [];
  let maxN = 0;
  let maxK = 0;
  for (const id of ids) {
    const p = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
    puzzles.push({ id, p });
    maxN = Math.max(maxN, p.w, p.h);
    for (const c of [...p.rows, ...p.cols]) maxK = Math.max(maxK, c.length);
  }
  // Smaller instances first so the big ones get the remaining budget.
  puzzles.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
  const solver = new Solver(maxN, maxK);
  let remaining = TOTAL_WORK;
  for (let i = 0; i < puzzles.length; i++) {
    const { id, p } = puzzles[i]!;
    const left = puzzles.length - i;
    const cap = Math.min(
      MAX_WORK_PER_INSTANCE,
      Math.max(RESERVE_PER_LATER_INSTANCE, remaining - RESERVE_PER_LATER_INSTANCE * (left - 1)),
    );
    const { grid, solved, work: wu } = solver.solvePuzzle(p, cap);
    if (process.env.NONO_DEBUG) {
      console.error(`${id} ${p.w}x${p.h}: ${solved ? 'SOLVED' : 'unsolved'} work=${wu} nodes=${solver.nodes} maxDepth=${solver.maxDepthSeen} stat=${JSON.stringify(solver.stat)}`);
      solver.nodes = 0;
      solver.maxDepthSeen = 0;
    }
    remaining = TOTAL_WORK - solver.usedWork;
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), gridText(grid, p));
  }
}

main();
