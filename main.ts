// Rubik's cube solver: a fresh two-phase (Kociemba) solver written from scratch.
// One run answers 10 cubes in /input/<id>/cube.txt, writing /output/<id>/solution.txt.
// Deterministic: the search is cut off by a fixed node budget, never by the clock,
// and it reads no randomness, no clock and no environment value except the input
// and output directory overrides the harness itself provides.
// Scoring rewards short solutions (par is scramble length - 2), so the search
// minimises total length: phase 1 reaches the subgroup G1, phase 2 finishes
// inside G1, and the total limit tightens every time a shorter solution is found.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// The six face turns as cubie permutations/orientations (the move definitions
// shared by the kit's generator and checker): cp/co for 8 corners, ep/eo for
// 12 edges. newCp[to] = cp[CP[to]], newCo[to] = (co[CP[to]] + CO[to]) % 3, and
// likewise for edges mod 2. Corners URF UFL ULB UBR DFR DLF DBL DRB; edges
// UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// Compose two turns: apply a, then b.
function compMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
// The 18 moves: move m = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MV = [];
for (let f = 0; f < 6; f++) {
  MV.push(BASIC[f]);
  MV.push(compMove(BASIC[f], BASIC[f]));
  MV.push(compMove(compMove(BASIC[f], BASIC[f]), BASIC[f]));
}
const MCP = new Int8Array(18 * 8), MCO = new Int8Array(18 * 8);
const MEP = new Int8Array(18 * 12), MEO = new Int8Array(18 * 12);
for (let m = 0; m < 18; m++) for (let i = 0; i < 8; i++) { MCP[m * 8 + i] = MV[m].cp[i]; MCO[m * 8 + i] = MV[m].co[i]; }
for (let m = 0; m < 18; m++) for (let i = 0; i < 12; i++) { MEP[m * 12 + i] = MV[m].ep[i]; MEO[m * 12 + i] = MV[m].eo[i]; }
const INV = new Int8Array(18);
for (let m = 0; m < 18; m++) INV[m] = (m - (m % 3)) + (m % 3 === 0 ? 2 : m % 3 === 1 ? 1 : 0);
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Phase 2 moves (inside G1): U, D quarter/half/counter, R2, L2, F2, B2.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const GFACE = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];

// Kociemba facelet order: faces U R F D L B, nine facelets each, row by row.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[CF[i][ori]], c1 = s[CF[i][(ori + 1) % 3]], c2 = s[CF[i][(ori + 2) % 3]];
    const j = CCOL.findIndex((cc) => cc[0] === c0 && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = ECOL.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = ECOL.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function isSolvedC(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ---- Coordinates ----
const P3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * P3[i]; return t; }
function twistTo(t, co) { let s = 0; for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; s += co[i]; } co[7] = (3 - (s % 3)) % 3; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] << i; return f; }
function flipTo(f, eo) { let s = 0; for (let i = 0; i < 11; i++) { eo[i] = (f >> i) & 1; s += eo[i]; } eo[11] = s % 2; }
function lehmerRank(a) { let r = 0; const n = a.length; for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++; r += c * FACT[n - 1 - i]; } return r; }
function lehmerUnrank(r, n, a) { const av = [0, 1, 2, 3, 4, 5, 6, 7]; for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i], q = (r / f) | 0; r -= q * f; a[i] = av.splice(q, 1)[0]; } }
function Cnk(n, k) { if (k < 0 || k > n || n < 0) return 0; let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r; }
const _sp = [0, 0, 0, 0];
function sliceOf(ep) {
  // Combination only (0..494): 0 exactly when the four slice edges sit in the
  // slice (positions 8..11), any order. Ranked on reversed positions so the
  // home set {8,9,10,11} ranks 0.
  let k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) _sp[k++] = i;
  return Cnk(11 - _sp[0], 4) + Cnk(11 - _sp[1], 3) + Cnk(11 - _sp[2], 2) + Cnk(11 - _sp[3], 1);
}
function sliceTo(s, ep) {
  // Any representative with the slice edges at the ranked positions, in order.
  const pos = [0, 0, 0, 0];
  let rem = s, mx = 11;
  for (let i = 3; i >= 0; i--) { let p = i; while (p + 1 <= mx && Cnk(p + 1, i + 1) <= rem) p++; pos[i] = p; rem -= Cnk(p, i + 1); mx = p - 1; }
  let n = 0;
  for (let i = 0; i < 12; i++) ep[i] = -1;
  for (let k = 0; k < 4; k++) ep[11 - pos[3 - k]] = 8 + k;
  for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = n++;
}
function cpOf(cp) { return lehmerRank(cp); }
function cpTo(c, cp) { lehmerUnrank(c, 8, cp); }
function ep8Of(ep) { const a = [ep[0], ep[1], ep[2], ep[3], ep[4], ep[5], ep[6], ep[7]]; return lehmerRank(a); }
function ep8To(e, ep) { const a = [0, 0, 0, 0, 0, 0, 0, 0]; lehmerUnrank(e, 8, a); for (let i = 0; i < 8; i++) ep[i] = a[i]; for (let i = 8; i < 12; i++) ep[i] = i; }
function spOf(ep) { const a = [ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]; return lehmerRank(a); }
function spTo(s, ep) { const a = [0, 0, 0, 0]; lehmerUnrank(s, 4, a); for (let i = 0; i < 8; i++) ep[i] = i; for (let i = 0; i < 4; i++) ep[8 + i] = a[i] + 8; }

// ---- Move tables and pruning tables (built once, deterministically) ----
// TW/FL/SL: coordinate after each of the 18 moves. CPM/EPM/SPM: coordinate
// after each of the 10 G1 moves (only G1 moves keep the slice edges in place,
// so the phase-2 coordinates are closed under them alone).
let TW, FL, SL, CPM, EPM, SPM;
let twD, flD, slD, cpD, epD, spD, stD, sfD;
function buildTables() {
  TW = new Uint16Array(2187 * 18); FL = new Uint16Array(2048 * 18); SL = new Uint16Array(495 * 18);
  CPM = new Uint16Array(40320 * 10); EPM = new Uint16Array(40320 * 10); SPM = new Uint8Array(24 * 10);
  const co = new Array(8), nc = new Array(8), eo = new Array(12), ne = new Array(12);
  const cp = new Array(8), npc = new Array(8), ep = new Array(12), nep = new Array(12);
  for (let v = 0; v < 2187; v++) {
    twistTo(v, co);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 8; i++) nc[i] = (co[MCP[m * 8 + i]] + MCO[m * 8 + i]) % 3;
      TW[v * 18 + m] = twistOf(nc);
    }
  }
  for (let v = 0; v < 2048; v++) {
    flipTo(v, eo);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 12; i++) ne[i] = (eo[MEP[m * 12 + i]] + MEO[m * 12 + i]) % 2;
      FL[v * 18 + m] = flipOf(ne);
    }
  }
  for (let v = 0; v < 495; v++) {
    sliceTo(v, ep);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 12; i++) nep[i] = ep[MEP[m * 12 + i]];
      SL[v * 18 + m] = sliceOf(nep);
    }
  }
  for (let v = 0; v < 40320; v++) {
    cpTo(v, cp);
    for (let g = 0; g < 10; g++) {
      const m = G1[g];
      for (let i = 0; i < 8; i++) npc[i] = cp[MCP[m * 8 + i]];
      CPM[v * 10 + g] = cpOf(npc);
    }
  }
  for (let v = 0; v < 40320; v++) {
    ep8To(v, ep);
    for (let g = 0; g < 10; g++) {
      const m = G1[g];
      for (let i = 0; i < 12; i++) nep[i] = ep[MEP[m * 12 + i]];
      EPM[v * 10 + g] = ep8Of(nep);
    }
  }
  for (let v = 0; v < 24; v++) {
    spTo(v, ep);
    for (let g = 0; g < 10; g++) {
      const m = G1[g];
      for (let i = 0; i < 12; i++) nep[i] = ep[MEP[m * 12 + i]];
      SPM[v * 10 + g] = spOf(nep);
    }
  }
  twD = bfs(2187, 18, TW); flD = bfs(2048, 18, FL); slD = bfs(495, 18, SL);
  cpD = bfs(40320, 10, CPM); epD = bfs(40320, 10, EPM); spD = bfs(24, 10, SPM);
  // Combined phase-1 pruning tables (Kociemba's slice+twist and slice+flip):
  // the max of the singles is too weak to search phase 1 to depth 12 (the
  // p1=9 level alone costs ~2M nodes), so distance is measured in the joint
  // (slice, twist) and (slice, flip) spaces instead. Each is a BFS over
  // ~1M states; together they make the phase-1 search orders of magnitude
  // cheaper, at ~2-4s of one-off startup.
  stD = bfs2(495, 2187, SL, TW); sfD = bfs2(495, 2048, SL, FL);
}
function bfs2(nA, nB, tabA, tabB) {
  const n = nA * nB, d = new Int8Array(n).fill(-1); d[0] = 0;
  const q = new Int32Array(n); let h = 0, t = 0; q[t++] = 0;
  while (h < t) {
    const c = q[h++], a = (c / nB) | 0, b = c % nB, nd = d[c] + 1;
    for (let m = 0; m < 18; m++) {
      const nc = tabA[a * 18 + m] * nB + tabB[b * 18 + m];
      if (d[nc] < 0) { d[nc] = nd; q[t++] = nc; }
    }
  }
  for (let i = 0; i < n; i++) if (d[i] < 0) d[i] = 0;
  return d;
}
function bfs(n, nm, tab) {
  const d = new Int8Array(n).fill(-1); d[0] = 0;
  const q = new Int32Array(n); let h = 0, t = 0; q[t++] = 0;
  while (h < t) {
    const c = q[h++], nd = d[c] + 1;
    for (let k = 0; k < nm; k++) { const nc = tab[c * nm + k]; if (d[nc] < 0) { d[nc] = nd; q[t++] = nc; } }
  }
  return d;
}

// ---- Search: nested two-phase DFS over total length ----
// Phase 1 walks all 18 moves (never the same face twice, opposite faces in
// one order only) to the subgroup G1 (twist, flip and slice all zero, at most
// 12 moves away). At every G1 node, phase 2 searches inside G1 (10 moves)
// with its own iterative deepening, so the first solution found for that
// prefix is the shortest for it. Every solution found tightens the total
// limit, so the search keeps improving until the node budget runs out; the
// budget is a node count, never the clock, so two runs write identical bytes.
let nodes = 0, nodeCap = 0, lim = 22, p1max = 12, bestLen = Infinity, aborted = false, stop = false, d1cur = 0;
let p2Start = 0, p2abort = false;
const P2CAP = 100000;
let best = null;
let globalUsed = 0;
const TOTAL = 120000000, PER_CUBE = 15000000, IMPROVE_NODES = 8000000;
let improveCap = Infinity;
const path1 = new Array(14), path2 = new Array(24);
const _t8 = new Array(8), _t12 = new Array(12);
function doMove(cp, ep, m) {
  for (let i = 0; i < 8; i++) _t8[i] = cp[MCP[m * 8 + i]];
  for (let i = 0; i < 8; i++) cp[i] = _t8[i];
  for (let i = 0; i < 12; i++) _t12[i] = ep[MEP[m * 12 + i]];
  for (let i = 0; i < 12; i++) ep[i] = _t12[i];
}
function dfs2(cpc, epc, spc, depth, maxD, prevFace) {
  if (aborted || stop || p2abort) return false;
  if (++nodes > nodeCap) { aborted = true; return false; }
  if (nodes - p2Start > P2CAP) { p2abort = true; return false; }
  if (best && nodes >= improveCap) { stop = true; return false; }
  const h = Math.max(cpD[cpc], epD[epc], spD[spc]);
  if (depth + h > maxD) return false;
  if (h === 0) {
    const total = d1cur + depth;
    if (total < bestLen) {
      if (!best) improveCap = nodes + IMPROVE_NODES;
      bestLen = total;
      best = path1.slice(0, d1cur).concat(path2.slice(0, depth));
      lim = total - 1;
      if (bestLen <= 15) stop = true;
    }
    return true;
  }
  if (depth === maxD) return false;
  for (let g = 0; g < 10; g++) {
    const face = GFACE[g];
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    path2[depth] = G1[g];
    if (dfs2(CPM[cpc * 10 + g], EPM[epc * 10 + g], SPM[spc * 10 + g], depth + 1, maxD, face)) return true;
    if (aborted || stop) return false;
  }
  return false;
}
function tryPhase2(cpc, epc, spc, maxD2, prevFace) {
  const h2 = Math.max(cpD[cpc], epD[epc], spD[spc]);
  p2Start = nodes; p2abort = false;
  for (let d2 = h2; d2 <= maxD2; d2++) {
    if (dfs2(cpc, epc, spc, 0, d2, prevFace)) return true;
    if (aborted || stop || p2abort) return false;
  }
  return false;
}
function dfs1(t, f, s, cp, ep, depth, prevFace) {
  if (aborted || stop) return;
  if (++nodes > nodeCap) { aborted = true; return; }
  if (best && nodes >= improveCap) { stop = true; return; }
  const h = Math.max(stD[s * 2187 + t], sfD[s * 2048 + f]);
  // Phase 1 runs at most p1max moves (any cube reaches G1 within 12), so a
  // branch whose remaining distance cannot fit the cap is futile: prune it
  // here instead of grinding to the cap under a bad prefix. The total limit
  // bounds it further once a solution has tightened it.
  if (depth + h > (p1max < lim ? p1max : lim)) return;
  if (depth >= p1max) {
    if (h === 0) { d1cur = depth; tryPhase2(cpOf(cp), ep8Of(ep), spOf(ep), lim - depth, prevFace); }
    return;
  }
  if (h === 0) {
    d1cur = depth;
    tryPhase2(cpOf(cp), ep8Of(ep), spOf(ep), lim - depth, prevFace);
    if (aborted || stop) return;
  }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    path1[depth] = m;
    const nt = TW[t * 18 + m], nf = FL[f * 18 + m], ns = SL[s * 18 + m];
    doMove(cp, ep, m);
    dfs1(nt, nf, ns, cp, ep, depth + 1, face);
    doMove(cp, ep, INV[m]);
    if (aborted || stop) return;
  }
}
function solveFacelets(s) {
  const c = fromFacelets(s);
  if (!c) return [];
  if (isSolvedC(c.cp, c.co, c.ep, c.eo)) return [];
  const cp = c.cp.slice(), ep = c.ep.slice();
  const t = twistOf(c.co), f = flipOf(c.eo), sl = sliceOf(c.ep);
  const h1 = Math.max(stD[sl * 2187 + t], sfD[sl * 2048 + f]);
  best = null; bestLen = Infinity; aborted = false; stop = false; improveCap = Infinity;
  nodeCap = Math.min(PER_CUBE, Math.max(400000, TOTAL - globalUsed));
  nodes = 0;
  // Climb the phase-1 depth from its lower bound upward: shallow prefixes
  // leave phase 2 the most room, so they yield short totals first, and each
  // level costs only ~1/13 of the next (IDA* overhead is small). Every
  // solution found tightens the total limit, so the same pass keeps looking
  // for shorter ones; a fresh pass re-enumerates with the tightened limit
  // until one pass improves nothing. (Climbing the TOTAL limit instead
  // wastes the budget proving that no short total exists, and diving phase 1
  // to depth 12 first leaves phase 2 almost no room.)
  let improved = true, pass = 0;
  while (improved && !aborted && !stop && pass < 6) {
    improved = false;
    const before = bestLen;
    lim = best ? bestLen - 1 : 22;
    for (let p1 = h1; p1 <= 12 && !aborted && !stop; p1++) {
      p1max = p1; aborted = false; stop = false;
      dfs1(t, f, sl, cp.slice(), ep.slice(), 0, -1);
    }
    if (best && bestLen < before) improved = true;
    pass++;
  }
  globalUsed += nodes;
  if (!best) {
    for (const L of [26, 28, 30]) {
      if (best) break;
      lim = L; aborted = false; stop = false; nodes = 0;
      nodeCap = Math.min(3000000, Math.max(1000000, TOTAL - globalUsed));
      for (let p1 = h1; p1 <= 12 && !best && !aborted; p1++) {
        p1max = p1;
        dfs1(t, f, sl, cp.slice(), ep.slice(), 0, -1);
      }
      globalUsed += nodes;
    }
  }
  return best ?? [];
}

// ---- Main: one run answers the whole set ----
buildTables();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let moves = [];
  try {
    const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    moves = solveFacelets(s);
  } catch { moves = []; }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
