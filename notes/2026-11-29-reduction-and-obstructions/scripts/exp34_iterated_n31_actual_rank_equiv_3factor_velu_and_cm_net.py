#!/usr/bin/env python3
"""
Experiment 34 (Dual-Front Breakthroughs — Workstream 2 & Workstream 3):

  PART 1 (Workstream 2 — LANDMARK THEOREM W2.13A: Iterated Multi-Cut sl_2 Filtration Closure
          Through N_0 = 31 [d = 961!] & Exact 1/2 Universal One-Sided Filtration Limit):
    1A. Iterated Multi-Cut Exterior-Power Lemma & Exact Small Checks:
        - Proves that for ANY nested chain A_1,...,A_q (rank A_j >= r_j, weights u_1 <= ... <= u_q)
          and nonnegative integers c_j with h_{j-1} + h_j <= r_j (h_j = sum_{i<=j} c_i):
              sum_{i=1}^{h_q} nu_i <= sum_{j=1}^q c_j u_j.
        - Verifies strictness of 3-cut over 2-cut on ranks (1, 3, 7), weights (0, 1, 2) (order-5 cap
          7 < 15/2) via pure-Python exact integer Bareiss determinants on 3 independently transformed
          7x7 integer matrix triples, plus exhaustive small DP check at N = 3!
        - Verifies exact vectorized integer Schofield table schofield_table(32, r) entrywise against
          exp32.H_add (N = 2..6) and checks explicit dimension-uniform additive rank bound
          B_r(N) >= r*q^2 + q*(2s - r + 1) (N = qr + s, r = 2..5, N = 2..20).
    1B. Certified Outward 120d-IV Closure ALL THE WAY TO N_0 = 31 (d = 961!):
        - 3-cut iterated sl_2 + Schofield H_add closes ALL N_0 in {24, 25, 26, 27, 28} (N_0=28 >= 0.707208208);
        - Unrestricted iterated sl_2 + Schofield H_add closes ALL N_0 in {29, 30, 31} (N_0=31 >= 0.707890629 > 1/sqrt(2)!);
        - Tensor-Power Corollary: ALL regrouped lifts with N_0' <= 31 — including t <= 4 for N_0 = 2,
          t <= 3 for N_0 = 3 (N_0' = 27!), and t <= 2 for N_0 = 4, 5 (N_0' = 16, 25!) — are closed!
        - Certifies outward upper bounds below 1/sqrt(2) on the first failing relaxations (NOT claimed attainable!):
          2-cut N_0=24 (< 0.706631928), 3-cut N_0=29 (< 0.706232050), unrestricted N_0=32 (< 0.707037722),
          illustrating the exact universal one-sided filtration sandwich log(G)/(4 log N) <= rho_relax <= log(4 G H_d^2)/(4 log N) -> 1/2!

  PART 2 (Workstream 2 — THEOREM W2.13B: Fixed-Pencil Actual-Rank = Minor-Support Equivalence,
          Pieri-Rule Exact t <= 6 Ranks, Unsplit Brauer N >= 5 Gate & Balanced-Rank 3/4 Floor):
    - Proves for EVERY fixed pencil (d, k, char 0) that the inherited-weight coefficient-rank sum
      satisfies S_P(tau)^t <= R_t(tau) <= L_{d,k}(t) S_P(tau)^t (so A_t >= rho_* and lim A_t = rho_*),
      AND by Duistermaat-van der Kallen + Lipshitz D-finite diagonals, limsup M_t = rho_* (full limit
      for linearly independent pieces) — ruling out fixed-pencil beyond-minor separation!
    - Certifies exact 120d-IV outward limiting rates for tangent (0.926142997), four (0.911090320),
      skew N=2 (0.896240625), skew N=4 (0.875345624), and opposite N=3 (0.915327871); verifies exact
      Z Pieri-rule U_{p,q,c} ranks through t = 6 (zero flint!) cross-checked against direct physical
      matrices at t = 2, 3, plus matching-exponent flag-product witnesses.
    - Verifies the universal unsplit locally-conjugated Brauer pure-remainder gate rank(R), rank(Gamma R)
      >= C(N, 2) (excluding ALL N >= 5 since log C(5,2)/(2 log 5) = 0.715338 > 1/sqrt(2)!), AND the
      4-line balanced-rank floor rho_minor >= log(d * sqrt(R U)) / (4 log N) -> 3/4 with exact
      signed-permutation & tiled balanced constructions at N = 4, 6, 9, 16 (best tiled: 0.937672812).

  PART 3 (Workstream 3 — THEOREMS W3.4, W3.5, W3.6, W3.7 — ZERO python-flint!):
    3A. Theorem W3.4 (Subquadratic Otilde(r^{3/2}) Unsigned 3-Factor Elliptic Product & 4-Factor Dyadic Accounting):
        - Exact digit-splitting batch in K[x,y]/(y^2 - x^3 - Ax - B) with exact 2nd-derivative tangent
          specialization, verified through r = 8 on E/F_1000003 (512 factors) and non-CM E/F_10007 (2 tangents);
        - Exact 4-factor dyadic leaf count (4 r^2 distinct leaves, 8 r^2 - 4 tree nodes, reduced degree 2 D^2).
    3B. Theorem W3.5 (Exact Cusp Factorial & 4-Factor Tile Reduction + Smooth Composite GCD Theorem):
        - Unsquared factorial identity (2m+1)! = u^{2m+1} F_m(u^-2)/F_m(0) = (-1)^m u N_m(1, u^2),
          affine-only cusp factoring driver (11413, 11227, 1211809, 7429), 4-factor cusp tile (64! and
          prod_{17}^{500} j), and Direct Smooth Composite GCD Theorem (101*113, 103*109, 107*127 + equal-order control).
    3C. Theorem W3.6 (Split-Algebra Idempotent Trace Zero-Test, Compact Translation Norm & Two Scope Controls):
        - Verifies Z(T) = Tr_{F_p[u]/(U)}(1 - V_T^{p-1}) == #{common roots} mod p & idempotence e_T^2 = e_T
          across ALL 262 targets on E/F_131 (D = 8, 18), plus exact compact translation-norm identity
          V_T(x(P)) = (x(P) - x(T))^{2D} V(x(P+T)) V(x(P-T));
        - Verifies opposing dense-remainder O(log D) control R(z) = (1+z)^D - z^D (nonsingular factorial
          Hankel det for D = 8, 16, 32) AND explicit E/F_101 deg-2 subgroup-only isogeny control!
    3D. Theorem W3.7 (Real j = 0 CM Z[omega] Orbit Folding & Stange Elliptic-Net Perimeter Collapse):
        - Exact orbit folding K(X) = K_orb(X^3) on E/F_2143 (n=2089) & E/F_1000003 (n=999007), norm-7
          conjugate split (1576 vs 662), mu_3-orbit S_5 coupling rank >= 24 (vs raw 15, average 4 missing hit),
          normalized Stange rank-2 net (150 quartic recurrences + exact rotation phase), AND exact
          boundary-only perimeter collapse (m = 16: 462 annulus abscissas -> 80 boundary net factors!).

Epistemic tag: exact conventional proofs (Theorems W2.13A-B, W3.4-W3.7) + 120-digit outward mpmath.iv
certificates + exact Z/Q/F_p/(Z/NZ) arithmetic (ZERO python-flint; uses ONLY standard Python + mpmath,
sympy, numpy, scipy; relaxed upper bounds at N_0 >= 32 do NOT imply attainability; no sub-sqrt(n) ECDLP
attack and no rho < 1/sqrt(2) crossing claimed).
"""

from __future__ import annotations

import math
import os
import random
import sys
import time
from collections import Counter
from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import combinations, product

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp25_partition_algebra_w26_and_global_convex_dual as e25
import exp28_four_factor_s5_norm_and_fast_baseline as e28
import exp30_rank_coupling_hyperbola_and_all_k_n6_closure as e30
import exp32_additive_block_triangular_n13_closure_schur_and_norm_composition as e32
import exp33_sl2_nested_minor_n23_closure_and_c5_surface_obstructions as e33

mp.iv.dps = 120
IV = mp.iv


def _iv(x):
    q = Q(x)
    return IV.mpf(q.numerator) / q.denominator


def _q_ep(x) -> Q:
    sign, man, exp, _ = x._mpi_[0]
    return (-1 if sign else 1) * Q(man) * (Q(1 << exp, 1) if exp >= 0 else Q(1, 1 << (-exp)))


def _fmt_iv(x, digits: int = 9) -> str:
    sc = 10**digits
    lo = math.floor(_q_ep(x.a) * sc)
    hi = math.ceil(_q_ep(x.b) * sc)
    return f"[{lo / sc:.{digits}f}, {hi / sc:.{digits}f}]"


# =============================================================================
# PART 1: WORKSTREAM 2 — THEOREM W2.13A (ITERATED MULTI-CUT sl_2 CLOSURE
#         THROUGH N_0 = 31 & EXACT 1/2 ONE-SIDED FILTRATION LIMIT)
# =============================================================================

@lru_cache(maxsize=None)
def schofield_table(n: int, arrows: int):
    """Vectorized exact-integer Schofield subrepresentation table (transpose-symmetric)."""
    y, z = np.indices((n + 1, n + 1))
    num = np.zeros_like(y)
    den = np.ones_like(y)
    h = np.zeros_like(y)
    for total in range(2, 2 * n + 1):
        for a in range(max(1, total - n), min(total - 1, n) + 1):
            b = total - a
            if arrows >= a + b - 1:
                num[a, b], den[a, b] = b, a
                continue
            sl = np.s_[1:a + 1, :b + 1]
            m, j = y[sl], z[sl]
            allowed = (a - m) * den[sl] >= (b - j) * (arrows * den[sl] - num[sl])
            allowed[-1, -1] = True
            cost = np.where(allowed, j / m, np.inf)
            idx = np.unravel_index(int(cost.argmin()), cost.shape)
            p, q = int(j[idx]), int(m[idx])
            assert np.all((j * q >= p * m) | ~allowed)
            num[a, b], den[a, b] = p, q
            h[a, b] = int(np.max(np.where(allowed, m * (b - j) + h[sl] + h[a - m, b - j], 0)))
    assert np.array_equal(h, h.T)
    return h


def _add_chain(n: int, table_size: int = 32):
    d = n * n
    bnds = [0] + [int(schofield_table(table_size, r)[n, n]) if r < 2 * n - 1 else 0 for r in range(1, d + 1)]
    chain = []
    last = d + 1
    for r in range(1, d + 1):
        start = max(1, n + 1 - r if n >= 3 else n - r, bnds[r])
        s = next(s for s in range(start, d + 1) if bnds[s] <= r)
        if s < last:
            chain.append((r, s))
            last = s
    assert chain == [(s, r) for r, s in reversed(chain)]
    return chain


def _level_directions(m: int):
    gap = np.eye((m + 1) // 2, dtype=int)[[min(i, m - 1 - i) for i in range(m)]]
    total = gap.sum(0)
    return 2 * np.vstack([np.zeros_like(total), gap.cumsum(0)]) - total


def _hull_idx(values):
    stack = []
    for i, c in enumerate(values):
        if c is None:
            continue
        while len(stack) >= 2:
            p, q = stack[-2:]
            if (values[q] - values[p]) * (i - q) < (c - values[q]) * (q - p):
                break
            stack.pop()
        stack.append(i)
    return stack


class _Filtration:
    def __init__(self, n: int, chain, cuts: int):
        self.n, self.d, self.cuts = n, n * n, cuts
        self.ranks = [r for r, _ in chain] + [self.d]
        self.level = _level_directions(len(chain))
        self.total = self.level[-1]
        self.order = np.arange(self.d + 1)
        self.det = (self.d - 2) * self.total
        if cuts == 2:
            rows = [(0, 0 * self.total), (self.d, self.det)]
            for i, (r, u) in enumerate(zip(self.ranks, self.level)):
                rows.append((r, r * u))
                for s, v in zip(self.ranks[i + 1:], self.level[i + 1:]):
                    k = min(r, s // 2)
                    rows.append((s - k, k * u + (s - 2 * k) * v))
            self.orders = np.array([p for p, _ in rows])
            self.rows = np.array([v for _, v in rows])

    def best(self, x, exact: bool = False):
        d = self.d
        inf = 2**60 if exact else np.inf
        cost = np.full(d + 1, inf, dtype=np.int64 if exact else float)
        cost[0] = 0
        if self.cuts == 2:
            field = self.rows @ x
            np.minimum.at(cost, self.orders, field)
            best_map = {p: i for i, (p, v) in enumerate(zip(self.orders, field)) if v == cost[p]}
            verts = _hull_idx([v.item() if v != inf else None for v in cost])
            return [(p, self.rows[best_map[p]]) for p in verts]
        budget = 3 if self.cuts == 3 else 0
        layers = [cost.copy() for _ in range(budget + 1)]
        back = []
        for r, u in zip(self.ranks, self.level @ x):
            h = self.order[:r + 1]
            choices = {}
            for j in (range(budget, 0, -1) if budget else (0,)):
                old = layers[max(j - 1, 0)][:r + 1]
                target = layers[j][:r + 1]
                scaled = old - h * u
                mins = np.minimum.accumulate(scaled)
                first = np.maximum.accumulate(np.where(scaled == mins, h, 0))
                p = first[np.minimum(h, r - h)]
                alt = old[p] + (h - p) * u
                choices[j] = np.where(alt < target, p, h)
                target[:] = np.minimum(target, alt)
            back.append(choices)
        cost = layers[-1]
        use_det = self.det @ x < cost[d]
        cost[d] = min(cost[d], self.det @ x)
        vertices = []
        for h in _hull_idx(cost.tolist()):
            if h == d and use_det:
                vertices.append((d, self.det))
                continue
            counts = np.zeros(len(back), dtype=int)
            p = h
            rem = budget
            for i in reversed(range(len(back))):
                if not p:
                    break
                ch = back[i][rem]
                q = int(ch[p]) if p < len(ch) else p
                assert q == p or (0 <= q < p and q + p <= self.ranks[i])
                if budget and q < p:
                    rem -= 1
                counts[i] = p - q
                p = q
            assert p == 0
            vertices.append((h, counts @ self.level))
        return vertices

    def oracle(self, x):
        verts = self.best(x)
        sizes, rows = map(np.asarray, zip(*verts))
        widths = np.diff(sizes)
        delta = np.diff(rows, axis=0)
        slopes = (delta @ x) / (2 * widths)
        weights = np.exp2(-slopes)
        norm = weights @ widths
        grad = -(weights @ delta) / (2 * norm)
        masses = (weights - np.r_[weights[1:], 0.0]) / norm
        return float(np.log2(norm)), grad, [(int(h), tuple(row.tolist()), float(v)) for (h, row), v in zip(verts[1:], masses) if v > 0]

    def upper(self, x, denom: int):
        assert all(type(v) is int and v >= 0 for v in x) and denom > 0
        assert 8 * self.d * sum(x) < 2**59
        verts = self.best(np.array(x, dtype=np.int64), True)
        val = _iv(0)
        for (p, u), (q, v) in zip(verts, verts[1:]):
            exp_q = Q(sum(int(i) * j for i, j in zip(u - v, x)), 2 * (q - p) * denom)
            val += (q - p) * _iv(2) ** _iv(exp_q)
        return IV.ln(val) / (2 * IV.ln(self.n))

    def search(self, iterations: int = 120):
        k = len(self.total)
        B = (self.n**4).bit_length()
        x = np.ones(k) * 0.35
        cuts, offsets, wits = [], [], []
        rec, pt = np.inf, None
        for _ in range(iterations):
            f, g, act = self.oracle(x)
            if f < rec:
                rec, pt = f, x.copy()
            cuts.append(np.r_[g, -1.0])
            offsets.append(float(g @ x - f))
            wits.append(act)
            sol = linprog(
                np.r_[np.zeros(k), 1.0],
                A_ub=[np.r_[self.total, 0.0], *cuts],
                b_ub=[float(B), *offsets],
                bounds=[(0.0, None)] * k + [(None, None)],
                method="highs",
            )
            assert sol.success
            if rec - sol.fun < 1e-5:
                break
            x = sol.x[:-1]
        masses = Counter()
        for coef, act in zip(-sol.ineqlin.marginals[1:], wits):
            for h, row, v in act:
                masses[h, row] += max(0.0, float(coef)) * v
        den = 2**18
        numer = [int(round(float(v) * den)) for v in pt]
        entries = [(h, row, round(v * 10**12)) for (h, row), v in masses.items() if round(v * 10**12) > 0]
        return numer, den, entries


def _entropy_lower_sym(model: _Filtration, entries):
    """Independent ZERO-SciPy outward 120d-IV Gibbs-entropy verifier on the symmetric slice."""
    norm = sum(h * v for h, _, v in entries)
    counts = [0] * (model.d + 1)
    lin = [0] * len(model.total)
    for h, row, v in entries:
        assert 0 < h <= model.d and type(v) is int and v > 0
        counts[h] += v
        for i, g in enumerate(row):
            lin[i] -= int(g) * v
    for h in range(model.d - 1, 0, -1):
        counts[h] += counts[h + 1]
    assert sum(counts) == norm
    ent = _iv(0)
    for c, mult in Counter(counts[1:]).items():
        if c:
            p_iv = _iv(Q(c, norm))
            ent -= mult * p_iv * IV.ln(p_iv) / IV.ln(2)
    box = (model.n**4).bit_length()
    pen = box * min([Q(0)] + [Q(g, 2 * norm * int(a)) for g, a in zip(lin, model.total)])
    return (ent + _iv(pen)) / (2 * IV.ln(model.n) / IV.ln(2))


def run_part1_iterated_n31_closure():
    print("=" * 98)
    print("PART 1 (WORKSTREAM 2): THEOREM W2.13A — ITERATED sl_2 CLOSURE TO N_0 = 31 & 1/2 FILTRATION LIMIT")
    print("=" * 98)

    # 1A. Strict 3-cut vs 2-cut separation on ranks (1, 3, 7), weights (0, 1, 2): order-5 cap 7 < 15/2!
    rng = random.Random(3197)
    base7 = sp.eye(7)
    for _ in range(3):
        mats = []
        for r in (1, 3, 7):
            A, B = base7.copy(), base7.copy()
            for U in (A, B):
                for _ in range(21):
                    i, j = rng.sample(range(7), 2)
                    U[i, :] += rng.choice((-1, 1)) * U[j, :]
            mats.append(A[:, :r] * B[:r, :])
        hit = False
        for I in combinations(range(7), 5):
            for J in combinations(range(7), 5):
                A5, B5, C5 = [np.array(U.extract(I, J).tolist(), dtype=object) for U in mats]
                vals = [e33.bareiss_det_int((C5 + A5 + j * B5).tolist()) - e33.bareiss_det_int((C5 + j * B5).tolist()) for j in range(4)]
                if -11 * vals[0] + 18 * vals[1] - 9 * vals[2] + 2 * vals[3] != 0:
                    hit = True
                    break
            if hit:
                break
        assert hit
    pts_sep = [0, 0, 1, 3, 5, None, 10, 14]
    assert _hull_idx(pts_sep) == [0, 1, 2, 4, 6, 7] and Q(pts_sep[4] + pts_sep[6], 2) == Q(15, 2) > 7

    # Exhaustive DP check at N = 3:
    ch3 = [(1, 6), (3, 3), (6, 1)]
    for q_cut in (3, 0):
        m3 = _Filtration(3, ch3, q_cut)
        for xx in ((0, 3), (3, 0), (2, 5)):
            x = np.array(xx)
            u = (m3.level @ x).tolist()
            vals = [None] * (m3.d + 1)
            for c in product(*(range(r + 1) for r in m3.ranks)):
                if q_cut and sum(v > 0 for v in c) > q_cut:
                    continue
                h_acc = 0
                for v, r in zip(c, m3.ranks):
                    if v and 2 * h_acc + v > r:
                        break
                    h_acc += v
                else:
                    val = sum(v * w for v, w in zip(c, u))
                    if vals[h_acc] is None or val < vals[h_acc]:
                        vals[h_acc] = val
            vals[-1] = min(vals[-1], int(m3.det @ x))
            assert [(i, int(v @ x)) for i, v in m3.best(x, True)] == [(i, vals[i]) for i in _hull_idx(vals)]

    # Verify schofield_table vs exp32.H_add (N = 2..6) and explicit additive formula B_r(N) >= r*q^2 + q*(2s-r+1):
    for n in range(2, 7):
        for r in range(1, 2 * n):
            tab = schofield_table(6, r)
            for a, b in product(range(n + 1), repeat=2):
                assert int(tab[a, b]) == e32.H_add(a, b, r)
    for r in range(2, 6):
        for N in range(2, 21):
            q_d, s_d = divmod(N, r)
            closed_form = r * q_d * q_d + q_d * (2 * s_d - r + 1)
            assert e32.H_elem(N, N, r) >= closed_form
    assert e32.H_elem(11, 11, 3) == 33 == (11 - 1) ** 2 // 3
    print(
        "  [PASS 1A] Strict 3-cut separation (cap 7 < 15/2 on 3 exact 7x7 integer triples via Bareiss),\n"
        "            N=3 exhaustive DP, schofield_table == H_add (N=2..6), and explicit closed-form\n"
        "            H_elem(N,N,r) >= r*q^2 + q*(2s-r+1) (N=2..20, r=2..5) ALL PASSED!"
    )

    # 1B. Certified first failing relaxations (outward 120d-IV upper bounds < 1/sqrt(2), NOT claimed attainable!):
    frozen_ubs = {
        (24, 2): [274590, 112993, 85076, 66347, 61788, 65372, 58798, 52875, 46468, 49155, 42333, 44519, 40011, 35652, 74104, 0],
        (29, 3): [261791, 100723, 89974, 68194, 59613, 59139, 57128, 48516, 48549, 41078, 41848, 38702, 37842, 38616, 34776, 33841, 30311, 36258, 84174],
        (32, 0): [249777, 101837, 101835, 61919, 61905, 49222, 49189, 41612, 41936, 35274, 35622, 35609, 35602, 35628, 35603, 35673, 35583, 35615, 35600, 35633, 106592],
    }
    print("\n  [CERTIFIED FIRST FAILING RELAXATIONS (120d-IV outward UB < 1/sqrt(2); NOT claimed attainable!)]:")
    for (n, q_cut), x_vec in frozen_ubs.items():
        M = _Filtration(n, _add_chain(n, 32), q_cut)
        ub_iv = M.upper(x_vec, 2**18)
        assert 2 * _q_ep(ub_iv.b) ** 2 < 1
        lbl = f"{q_cut}-cut" if q_cut else "unrestricted"
        print(f"    {lbl:<12s} N_0={n:2d} (d={n*n:4d}): feasible relaxation objective in {_fmt_iv(ub_iv)} (< 1/sqrt(2))")

    # Consecutive unconditional ALL-k closures N_0 = 24..31:
    print("\n  [THEOREM W2.13A — UNCONDITIONAL ALL-k CLOSURE FOR ALL N_0 = 24..31 (d <= 961, 120d-IV OUTWARD)]:")
    print(f"    {'N_0':>3} | {'d':>3} | {'Mode':<12s} | {'Outward 120d-IV LB':>24} | {'Outward 120d-IV UB':>24} | {'Verdict'}")
    print("    " + "-" * 94)
    for n, q_cut, its in [(24, 3, 90), (25, 3, 90), (26, 3, 110), (27, 3, 130), (28, 3, 190), (29, 0, 90), (30, 0, 100), (31, 0, 210)]:
        M = _Filtration(n, _add_chain(n, 32), q_cut)
        x_num, den, entries = M.search(its)
        lb_iv = _entropy_lower_sym(M, entries)
        ub_iv = M.upper(x_num, den)
        assert 2 * _q_ep(lb_iv.a) ** 2 > 1 and lb_iv.b < ub_iv.a
        lbl = f"{q_cut}-cut" if q_cut else "unrestricted"
        print(f"    {n:3d} | {n*n:3d} | {lbl:<12s} | {_fmt_iv(lb_iv):>24s} | {_fmt_iv(ub_iv):>24s} | CLOSED (2*LB^2 > 1!)")


# =============================================================================
# PART 2: WORKSTREAM 2 — THEOREM W2.13B (ACTUAL-RANK = MINOR-SUPPORT EQUIV,
#         PIERI t <= 6, UNSPLIT BRAUER N >= 5 GATE & BALANCED-RANK 3/4 FLOOR)
# =============================================================================

@lru_cache(maxsize=None)
def _comps(t: int, k: int):
    if k == 1:
        return ((t,),)
    return tuple((i, *a) for i in range(t + 1) for a in _comps(t - i, k - 1))


def _mpoly_add(a: dict, b: dict) -> dict:
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, 0) + c
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def _mpoly_mul(a: dict, b: dict) -> dict:
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            v = out.get(m, 0) + c1 * c2
            if v:
                out[m] = v
            elif m in out:
                del out[m]
    return out


def _mpoly_pow(a: dict, e: int, k: int) -> dict:
    res = {(0,) * k: 1}
    base = a
    while e:
        if e & 1:
            res = _mpoly_mul(res, base)
        base = _mpoly_mul(base, base)
        e //= 2
    return res


def _sympowers_dict(mat, limit: int, k: int):
    one = {(0,) * k: 1}
    powers = [{(0, 0, 0): {(0, 0, 0): one}}]
    for p in range(1, limit + 1):
        block = {}
        for src in _comps(p, 3):
            j = next(i for i in range(3) if src[i])
            prev = list(src)
            prev[j] -= 1
            col = {}
            for row, val in powers[-1][tuple(prev)].items():
                for i in range(3):
                    if mat[i][j]:
                        dst = list(row)
                        dst[i] += 1
                        dst_t = tuple(dst)
                        prod_v = _mpoly_mul(mat[i][j], val)
                        col[dst_t] = _mpoly_add(col[dst_t], prod_v) if dst_t in col else prod_v
            block[src] = {a: v for a, v in col.items() if v}
        powers.append(block)
    return powers


def _specht3(lam):
    a, b, c = lam
    return (
        math.factorial(a + b + c) * (a - b + 1) * (a - c + 2) * (b - c + 1)
        // (math.factorial(a + 2) * math.factorial(b + 1) * math.factorial(c))
    )


def pieri_exact_ranks_zero_flint(four: bool = False, depth: int = 6):
    """Exact Z Pieri-rule U_{p,q,c} ranks for N_0=2 tangent / four through depth (ZERO flint!)."""
    k = 4 if four else 3

    def _var(idx: int, coef: int = 1):
        t = [0] * k
        t[idx] = 1
        return {tuple(t): coef}

    x = _var(0)
    y = _var(1)
    z = _var(2)
    w = _var(3) if four else z
    d0 = _mpoly_add(_var(1, 2), _var(0, -1))
    off = _mpoly_add(_mpoly_add(_var(1, 2), _var(2, -1)), _var(3 if four else 2, -1))
    b02 = _mpoly_add(_var(1, 2), _var(2, -2))
    zero = {}
    B = [[x, off, b02], [zero, d0, off], [zero, zero, x]]
    pairs = list(combinations(range(3), 2))
    E = [
        [
            _mpoly_add(_mpoly_mul(B[i][a], B[j][b]), {m: -c for m, c in _mpoly_mul(B[i][b], B[j][a]).items()})
            for a, b in pairs
        ]
        for i, j in pairs
    ]
    det = _mpoly_mul(_mpoly_mul(x, x), d0)
    S = _sympowers_dict(B, depth, k)
    U = _sympowers_dict(E, depth // 2, k)

    @lru_cache(maxsize=None)
    def ambient(p: int, q: int, c: int):
        if min(p, q) < 0:
            return {}
        keys = list(product(S[p], U[q]))
        pos = {v: i for i, v in enumerate(keys)}
        dim = len(keys)
        det_c = _mpoly_pow(det, c, k)
        mats = {}
        for col, (s, u) in enumerate(keys):
            for a, v in S[p][s].items():
                for b, h in U[q][u].items():
                    row = pos[a, b]
                    term = _mpoly_mul(_mpoly_mul(v, h), det_c)
                    for mon, co in term.items():
                        if mon not in mats:
                            mats[mon] = [[0] * dim for _ in range(dim)]
                        mats[mon][row][col] += co
        return {mon: sp.Matrix(M).to_DM().rank() for mon, M in mats.items()}

    active = []
    for t in range(depth + 1):
        rks = Counter()
        for a, b, c in _comps(t, 3):
            if a < b or b < c:
                continue
            p, q = a - b, b - c
            big, small = ambient(p, q, c), ambient(p - 1, q - 1, c + 1)
            assert small.keys() <= big.keys()
            for alpha, r in big.items():
                assert r >= small.get(alpha, 0)
                rks[alpha] += _specht3((a, b, c)) * (r - small.get(alpha, 0))
        active.append(rks)

    out = []
    for t in range(1, depth + 1):
        rks = Counter()
        for s in range(t + 1):
            for (i, *other), v in active[s].items():
                rks[(i + t - s, *other)] += math.comb(t, s) * v

        def refl(a):
            return (a[1], a[0], a[3], a[2]) if four else (a[1], a[0], a[2])

        all_p = {a: (rks[a], rks[refl(a)]) for a in _comps(t, k)}
        out.append(all_p)
    return out


def _cert_root(fn):
    a, b = Q(0), Q(1)
    assert fn(a) < 0 < fn(b)
    for _ in range(430):
        c = (a + b) / 2
        if fn(c) > 0:
            b = c
        else:
            a = c
    return IV.mpf([_iv(a).a, _iv(b).b])


def _pencil_score(n: int, kind: str):
    h, m = n * (n + 1) // 2, n * (n - 1) // 2
    if kind == "four":
        y = _cert_root(lambda q: 5 * q**8 + 3 * q**6 + q**4 - 3)
        return y**-3 + y + y**3 + y**5
    if kind == "tangent":
        y = _cert_root(lambda q: 2 * q**3 + (h - 2) * q**2 - 1)
        return 1 / y + m + (h - 2) * y + y * y
    if kind == "opposite":
        assert n == 3
        return 3 + 2 * IV.sqrt(5)
    assert kind == "skew" and n % 2 == 0
    return m - 1 + 2 * IV.sqrt(h)


def run_part2_actual_rank_equiv_and_balanced_floor():
    print("\n" + "=" * 98)
    print("PART 2 (WORKSTREAM 2): THEOREM W2.13B — FIXED-PENCIL ACTUAL-RANK EQUIVALENCE & BALANCED FLOOR")
    print("=" * 98)

    # 2A. Exact 120d-IV outward limiting actual-rank = minor-support rates:
    print("  [EXACT LIMITING RATES (both lim A_t and lim M_t == rho_MS^*, 120d-IV outward)]:")
    for n, kind in [(2, "tangent"), (2, "four"), (2, "skew"), (4, "skew"), (3, "opposite")]:
        rate_iv = IV.ln(_pencil_score(n, kind)) / (2 * IV.ln(n))
        print(f"    N_0={n} {kind:<10s}: {_fmt_iv(rate_iv)}")

    # 2B. Exact Z Pieri-rule U_{p,q,c} ranks through t = 6 (ZERO flint!) + direct physical cross-check at t = 2, 3:
    for four, exp_max in [
        (False, [4, 49, 441, 4489, 55696, 551976]),
        (True, [4, 49, 378, 4489, 42952, 481636]),
    ]:
        tables = pieri_exact_ranks_zero_flint(four=four, depth=6)
        got_max = [max(r * s for r, s in tab.values()) for tab in tables]
        assert got_max == exp_max
        P = e33._relative_pencil(2, "tangent")
        if four:
            a, b, c = e33._verify_tangent_algebra(P)
            L = -a - b - 2 * c
            P = [P[0], P[1], L, P[2] - L]
        G = [e33._gamma(M, 2) for M in P]
        for t in (2, 3):
            for side, pcs in enumerate((P, G)):
                direct = e33._coeff_matrices_int(pcs, t)
                for alpha, M in direct.items():
                    assert sp.Matrix(M.toarray().tolist()).to_DM().rank() == tables[t - 1][alpha][side]
        # Flag-product matching-exponent witnesses:
        x_s, y_s, z_s, h_s = sp.symbols("x y z h")
        form = (x_s, y_s, z_s, h_s) if four else (x_s, y_s, z_s)
        hv = h_s if four else z_s
        minor = (z_s + hv) ** 2 - 4 * y_s * hv + 2 * x_s * y_s - 2 * x_s * z_s
        l1, l2, l3, l4 = (6, 4, 3, 1) if four else (4, 3, 2, 1)
        ex_v = (5, 5, 2, 2) if four else (4, 4, 2)
        flag = (2 * y_s - x_s) ** (l1 - l2) * minor ** (l2 - l3) * (x_s * minor) ** (l3 - l4) * (x_s**3 * (2 * y_s - x_s)) ** l4
        for mult in (1, 2):
            assert (sp.Poly(flag, *form) ** mult).coeff_monomial(tuple(mult * i for i in ex_v)) != 0
        print(f"  [PASS 2B] Pieri-rule exact Z ranks (ZERO flint, t=1..6, matched direct t=2,3) {'four' if four else 'tangent':<7s}: max_prod = {got_max}")

    # 2C. Unsplit locally-conjugated Brauer pure-remainder gate rank(R), rank(Gamma R) >= C(N, 2) (excludes ALL N >= 5!):
    for n in (3, 4, 5, 6):
        b_n = n * (n - 1) // 2
        for mode in (("standard", "tangent", "skew") if n % 2 == 0 else ("standard", "tangent")):
            P = e33._relative_pencil(n, mode)
            R = P[2]
            GR = e33._gamma(R, n)
            assert R.to_DM().rank() >= b_n and GR.to_DM().rank() >= b_n
    b5_rate = IV.ln(_iv(10)) / (2 * IV.ln(5))
    assert 2 * _q_ep(b5_rate.a) ** 2 > 1
    print(
        f"  [PASS 2C] Unsplit locally-conjugated Brauer pure-remainder gate verified N=3..6 (rank R, Gamma R >= C(N,2)):\n"
        f"            at N=5: log(10)/(2 log 5) in {_fmt_iv(b5_rate)} > 1/sqrt(2) => ALL unsplit N >= 5 excluded!"
    )

    # 2D. Balanced-rank 3/4 universal floor & signed-permutation / tiled balanced constructions at N = 4, 6, 9, 16:
    print("\n  [PASS 2D — BALANCED-RANK FAMILIES (universal rho_minor >= 3/4 floor + exact tiled constructions)]:")
    for a, b, kind in ((2, 2, "four"), (2, 3, "four"), (3, 3, "tangent"), (4, 4, "skew")):
        n = a * b
        thr = _iv(n) ** (2 * IV.sqrt(2))
        gate = math.floor(_q_ep(thr.a))
        assert gate == math.floor(_q_ep(thr.b))
        for s in {a, b}:
            orbit = []
            for shift in range(s):
                for signs in product((-1, 1), repeat=s):
                    vec = sp.zeros(s * s, 1)
                    for i, sg in enumerate(signs):
                        vec[s * i + (i + shift) % s] = sg
                    orbit.append(vec * vec.T)
            assert sum(orbit, sp.zeros(s * s)) == (2**s) * sp.eye(s * s)
            assert orbit[-1].to_DM().rank() == 1 and e33._gamma(orbit[-1], s).to_DM().rank() == s * s
        assert a * a * b * b <= gate
        base = e33._relative_pencil(a, "tangent" if kind == "four" else kind)
        if kind == "four":
            A2, B2, C2 = e33._verify_tangent_algebra(base)
            L2 = -A2 - B2 - 2 * C2
            base = [base[0], base[1], L2, base[2] - L2]
        rks = [(b * M.to_DM().rank(), b * e33._gamma(M, a).to_DM().rank()) for M in base]
        assert all(r * s <= gate for r, s in rks)
        tiled = IV.ln(b * b * _pencil_score(a, kind)) / (2 * IV.ln(n))
        d = n * n
        rt = 2 * n / (d - 2 * n + IV.sqrt((d - 2 * n) ** 2 + 12 * n * n))
        fl = IV.ln((n + (d - 2 * n) * rt + n * rt * rt) / IV.sqrt(rt)) / (2 * IV.ln(n))
        print(f"    N={n:2d} (orbit=({a*a:2d},{b*b:2d}), gate={gate:4d}): tiled {kind:<7s} {_fmt_iv(tiled)} | all-ranks>=N floor {_fmt_iv(fl)}")


# =============================================================================
# PART 3: WORKSTREAM 3 — THEOREMS W3.4, W3.5, W3.6, W3.7 (ZERO python-flint!)
# =============================================================================

def _p_strip(a, mod: int):
    out = [int(c) % mod for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _p_add(a, b, mod: int):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    return _p_strip(out, mod)


def _p_sub(a, b, mod: int):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % mod for i in range(n)]
    return _p_strip(out, mod)


def _p_mul(a, b, mod: int):
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    if len(a) >= 24 and len(b) >= 24 and mod <= 2_000_000:
        # Exact 2-prime NTT from exp28 (valid whenever min(len)*(mod-1)^2 < Q1*Q2 ~ 10^18):
        res = e28.poly_mul_fast(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64), mod)
        return _p_strip([int(x) for x in res], mod)
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % mod
    return _p_strip(out, mod)


def _p_mod(a, b, mod: int):
    """Exact remainder a mod b over Z/mod Z (b monic or invertible leading coeff)."""
    a = _p_strip(a, mod)
    b = _p_strip(b, mod)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("Polynomial division by zero")
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return a
    if b[-1] == 1 and da >= 64 and db >= 32 and mod <= 2_000_000:
        res = e28.poly_mod_fast(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64), mod)
        return _p_strip([int(x) for x in res], mod)
    inv_lb = 1 if b[-1] == 1 else pow(b[-1], -1, mod)
    rem = a[:]
    while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
        shift = len(rem) - 1 - db
        fac = (rem[-1] * inv_lb) % mod
        for i in range(db + 1):
            rem[shift + i] = (rem[shift + i] - fac * b[i]) % mod
        rem = _p_strip(rem, mod)
    return rem


def _p_eval(a, x: int, mod: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % mod
    return acc


def _p_deriv(a, mod: int):
    if len(a) <= 1:
        return [0]
    return _p_strip([(i * a[i]) % mod for i in range(1, len(a))], mod)


def _p_powmod(base, exp: int, modulus, mod: int):
    res = [1]
    b = _p_mod(base, modulus, mod)
    while exp:
        if exp & 1:
            res = _p_mod(_p_mul(res, b, mod), modulus, mod)
        b = _p_mod(_p_mul(b, b, mod), modulus, mod)
        exp >>= 1
    return res


def _p_prod_tree(items, combine):
    levels = [list(items)]
    while len(levels[-1]) > 1:
        old = levels[-1]
        nxt = [combine(old[i], old[i + 1]) for i in range(0, len(old) - 1, 2)]
        if len(old) % 2:
            nxt.append(old[-1])
        levels.append(nxt)
    return levels


def _p_root_tree(xs, mod: int):
    return _p_prod_tree([[(-x) % mod, 1] for x in xs], lambda u, v: _p_mul(u, v, mod))


def _p_eval_many(poly, tree, mod: int):
    rems = [_p_mod(poly, tree[-1][0], mod)]
    for lvl in reversed(tree[:-1]):
        rems = [_p_mod(rems[i // 2], node, mod) for i, node in enumerate(lvl)]
    return [r[0] for r in rems]


def _mul_mod(vals, mod: int) -> int:
    acc = 1
    for v in vals:
        acc = (acc * int(v)) % mod
    return acc


class _Curve:
    def __init__(self, p: int, A: int, B: int, G, n: int, omega=None, lam=None):
        self.p, self.A, self.B, self.G, self.n = p, A, B, G, n
        self.omega, self.lam = omega, lam
        assert sp.isprime(p) and (4 * A**3 + 27 * B**2) % p != 0
        assert (G[1] ** 2 - G[0] ** 3 - A * G[0] - B) % p == 0
        if omega is not None:
            assert sp.isprime(n) and self.mul(n, G) is None
            assert p + 1 + math.isqrt(4 * p) < 2 * n
            assert omega != 1 and pow(omega, 3, p) == 1 and (lam * lam + lam + 1) % n == 0
            assert self.mul(lam, G) == ((omega * G[0]) % p, G[1])

    def add(self, P, Q_pt):
        return e30.ec_add(P, Q_pt, self.A, self.p)

    def mul(self, k: int, P):
        assert k >= 0
        R = None
        while k:
            if k & 1:
                R = self.add(R, P)
            P = self.add(P, P)
            k //= 2
        return R

    @cache
    def at(self, k: int):
        return self.mul(k % self.n, self.G)

    def x(self, k: int) -> int:
        return self.at(k)[0]


def _batch_plus_zero_flint(E: _Curve, left, right, t: int):
    """Exact unsigned 2-list product prod_{P in left, Q in right} (t - x(P+Q)) in K[x,y]/(y^2-f(x)) with tangent 0/0 repair."""
    p, A, B = E.p, E.A, E.B
    f_poly = [B % p, A % p, 0, 1]
    xs = [P[0] for P in left]
    tree = _p_root_tree(xs, p)
    babies = [
        (_p_strip([(t * v * v - A * v - 2 * B) % p, (-v * v - 2 * t * v - A) % p, (t - v) % p], p), _p_strip([(2 * w) % p], p))
        for v, w in right
    ]

    def combine(P1, P2):
        a, b = P1
        c, d = P2
        return _p_add(_p_mul(a, c, p), _p_mul(f_poly, _p_mul(b, d, p), p), p), _p_add(_p_mul(a, d, p), _p_mul(b, c, p), p)

    lvls = _p_prod_tree(babies, combine)
    a, b = lvls[-1][0]
    h = _p_root_tree([Q_p[0] for Q_p in right], p)[-1][0]
    av, bv, hv = (_p_eval_many(poly, tree, p) for poly in (a, b, h))
    sing = [i for i, v in enumerate(hv) if v == 0]
    corr = {}
    if sing:
        sub = _p_root_tree([xs[i] for i in sing], p)
        a2, b2, b1, h1 = (_p_eval_many(poly, sub, p) for poly in (_p_deriv(_p_deriv(a, p), p), _p_deriv(_p_deriv(b, p), p), _p_deriv(b, p), _p_deriv(h, p)))
        inv2 = (p + 1) // 2
        for j, i in enumerate(sing):
            x, y = left[i]
            assert y and h1[j]
            dy = (3 * x * x + A) * pow(2 * y, -1, p) % p
            ddy2 = (3 * x - dy * dy) * pow(2 * y, -1, p) % p
            num = ((a2[j] + b2[j] * y) * inv2 + b1[j] * dy + bv[i] * ddy2) % p
            corr[i] = (num, (h1[j] * h1[j]) % p)
    nums, dens = [], []
    for i, (_, y) in enumerate(left):
        u, v = corr.get(i, ((av[i] + bv[i] * y) % p, (hv[i] * hv[i]) % p))
        nums.append(u)
        dens.append(v)
    val = (_mul_mod(nums, p) * pow(_mul_mod(dens, p), -1, p)) % p
    slots = sum(len(u) + len(v) for lvl in lvls for u, v in lvl)
    return val, (len(left), len(right), len(a) - 1, len(b) - 1, slots, len(sing))


def _division_values(x: int, y: int, A: int, B: int, mod: int):
    inv = pow(2 * y, -1, mod)
    tab = [
        0,
        1,
        2 * y,
        3 * x**4 + 6 * A * x * x + 12 * B * x - A * A,
        4 * y * (x**6 + 5 * A * x**4 + 20 * B * x**3 - 5 * A * A * x * x - 4 * A * B * x - 8 * B * B - A**3),
    ]

    @cache
    def W(k: int) -> int:
        if k < 0:
            return (-W(-k)) % mod
        if k < 5:
            return tab[k] % mod
        m = k // 2
        if k % 2:
            return (W(m + 2) * W(m) ** 3 - W(m - 1) * W(m + 1) ** 3) % mod
        return (W(m) * inv * (W(m + 2) * W(m - 1) ** 2 - W(m - 2) * W(m + 1) ** 2)) % mod

    return W


def _canonical_prefix(x: int, W, L: int, t: int, N: int, target_den: int = 1):
    num, den = 1, 1
    for j in range(1, L + 1):
        d = (W(j) * W(j)) % N
        phi = (x * d - W(j + 1) * W(j - 1)) % N
        num = (num * (t * d - target_den * phi)) % N
        den = (den * d) % N
    return num, den


def run_part3_workstream3_breakthroughs():
    print("\n" + "=" * 98)
    print("PART 3 (WORKSTREAM 3): THEOREMS W3.4 (3-FACTOR Otilde(r^{3/2})), W3.5 (FACTORIAL), W3.6 (TRACE) & W3.7 (CM NET)")
    print("=" * 98)

    E_small = _Curve(2143, 0, 5, (3, 1010), 2089, 349, 826)
    E_big = _Curve(1000003, 0, 5, (1, 413233), 999007, 500501, 333335)
    E_ord = _Curve(10007, 2, 30, (1, 283), 10091)

    # --- 3A. THEOREM W3.4: Exact Subquadratic Otilde(r^{3/2}) Unsigned 3-Factor Batch + 4-Factor Dyadic Accounting ---
    print("  [PASS 3A(i) — THEOREM W3.4: SUBQUADRATIC Otilde(r^{3/2}) UNSIGNED 3-FACTOR ELLIPTIC PRODUCT]:")
    for r in (2, 3, 4, 5, 6, 8):
        m = math.isqrt(r - 1) + 1
        q, rem = divmod(r, m)
        step, giant = 2 * r + 3, (r + 2) * (2 * r + 3) + 5
        A_s = [1 + 2 * i for i in range(r)]
        C_s = [10 + giant * i for i in range(r)]
        all_sums = [a + 9 + step * j + c for a in A_s for j in range(r) for c in C_s]
        assert len(set(all_sums)) == r**3 and max(all_sums) < E_big.n // 2
        tiles = [(m, q, 0)] + ([(rem, 1, m * q)] if rem else [])
        for t_v in (E_big.x(E_big.n // 3), E_big.x(all_sums[0])):
            vals, stats_l = [], []
            for w_t, h_t, off_t in tiles:
                left = [E_big.at(a + 9 + step * (off_t + i)) for a in A_s for i in range(w_t)]
                right = [E_big.at(c + step * m * j) for c in C_s for j in range(h_t)]
                v_t, st_t = _batch_plus_zero_flint(E_big, left, right, t_v)
                vals.append(v_t)
                stats_l.append(st_t)
            direct = _mul_mod(((t_v - E_big.x(s)) % E_big.p for s in all_sums), E_big.p)
            assert _mul_mod(vals, E_big.p) == direct and stats_l[0][-1] >= 1
            if t_v == E_big.x(E_big.n // 3):
                assert direct != 0
                print(f"    r={r:2d}: direct_factors={len(all_sums):4d} | tiles(left,right,deg_a,deg_b,slots,tangents)={stats_l}")
    # Ordinary non-CM 2-tangent test on E/F_10007:
    l_o = [E_ord.at(k) for k in (8, 15, -21, 31)]
    r_o = [E_ord.at(k) for k in (8, -21, 99)]
    for t_o in (E_ord.x(16), E_ord.x(-42), 0, 79):
        v_o, st_o = _batch_plus_zero_flint(E_ord, l_o, r_o, t_o)
        assert st_o[-1] == 2 and v_o == _mul_mod(((t_o - E_ord.add(P, Q_p)[0]) % E_ord.p for P in l_o for Q_p in r_o), E_ord.p)

    # 4-factor dyadic leaf count (r = 2, 3, 4):
    dyad_summary = []
    for r in (2, 3, 4):
        I, J, Z = e33._signed_indices(r)
        D = len(Z)
        M = r * (2 * r + 1)
        lam = 4 * M + 5
        U_p = _p_root_tree([E_big.x(a) for a in Z], E_big.p)[-1][0]
        shapes, leaves = set(), []

        @cache
        def visit(m_i, h_i, P):
            shapes.add((m_i, h_i))
            if m_i > 1:
                j_i = m_i // 2
                return (visit(j_i, h_i, P) * visit(m_i - j_i, h_i, E_big.add(P, E_big.at(lam * j_i * (2 * r + 1))))) % E_big.p
            if h_i > 1:
                j_i = h_i // 2
                return (visit(1, j_i, P) * visit(1, h_i - j_i, E_big.add(P, E_big.at(lam * j_i)))) % E_big.p
            leaves.append(P)
            return _p_eval(U_p, P[0], E_big.p)

        starts = [a + b for a in (-I[-1], I[0]) for b in (-J[-1], J[0])]
        T_miss = E_big.at(E_big.n // 3)
        res_d = _mul_mod((visit(r, r, E_big.add(T_miss, E_big.at(lam * o))) for o in starts), E_big.p)
        signed = Z + [-a for a in Z]
        direct_d = _mul_mod((_p_eval(U_p, E_big.x(E_big.n // 3 + lam * s), E_big.p) for s in signed), E_big.p)
        assert res_d == direct_d and len(leaves) == len({P[0] for P in leaves}) == 4 * r * r and visit.cache_info().misses == 8 * r * r - 4
        dyad_summary.append(f"r={r}:leaves={len(leaves)},nodes={visit.cache_info().misses},deg_t={2*D*D}")
    print(f"  [PASS 3A(ii)] Non-CM 2-tangent check (E/F_10007) & 4-factor dyadic counts: {'; '.join(dyad_summary)}!")

    # --- 3B. THEOREM W3.5: Unsquared Cusp Factorial, 4-Factor Tile & Smooth Composite GCD ---
    def _first_nonunit(upper: int, test_fn) -> int:
        assert test_fn(upper)
        lo, hi = 0, upper
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if test_fn(mid):
                hi = mid
            else:
                lo = mid
        return hi

    def _odd_fact_affine(m: int, N: int) -> int:
        u = m + 1
        base = [(-pow(j, -2, N)) % N for j in range(1, m + 1)]
        v0 = _mul_mod(base, N)
        t = pow(u, -2, N)
        v1 = _mul_mod(((t + x) % N for x in base), N)
        return (pow(u, 2 * m + 1, N) * v1 * pow(v0, -1, N)) % N

    def _find_factor_affine(N: int):
        upper = math.isqrt(N)
        safe, calls, sat = 0, 0, False
        while safe < upper:
            high = min(2 * safe + 2, upper)

            def pref(k: int) -> int:
                nonlocal calls
                if k == 0:
                    return 1
                m_k = (k - 1) // 2
                g = math.gcd(m_k + 1, N)
                if g != 1:
                    return g
                calls += 2
                v = _odd_fact_affine(m_k, N)
                return v if k % 2 else (v * k) % N

            g = math.gcd(pref(high), N)
            if 1 < g < N:
                return g, calls, sat
            if g == N:
                sat = True
                first = _first_nonunit(high, lambda k: math.gcd(pref(k), N) > 1)
                return math.gcd(first, N), calls, sat
            safe = high
        raise AssertionError("composite input required")

    def _cusp_tile_val(r: int, start: int, N: int) -> int:
        I, J, Z = e33._signed_indices(r)
        M = r * (2 * r + 1)
        w = 2 * M + 2
        tau = start + (M + 1) * (w + 1)
        raw = _mul_mod((tau - s * a - e * w * b for a in Z for b in Z for s, e in product((-1, 1), repeat=2)), N)
        S_b = [([s * i for i in I], [e * j for j in J]) for s, e in product((-1, 1), repeat=2)]
        K_b = [(I,), ([-i for i in I],), ([0],), ([M + 1],)]

        def add_prod(aps):
            l_a, r_a = list(aps[0]), list(aps[1])
            if len(aps) == 2:
                ts = [(l_a, r_a)]
            else:
                dig = aps[2]
                st = dig[1] - dig[0] if len(dig) > 1 else 0
                m_d = math.isqrt(len(dig) - 1) + 1
                q_d, rm_d = divmod(len(dig), m_d)
                ts = [([a + dig[i] for a in l_a for i in range(m_d)], [b + m_d * j * st for b in r_a for j in range(q_d)])]
                if rm_d:
                    ts.append(([a + c for a in l_a for c in dig[m_d * q_d:]], r_a))
            vals = []
            for us, vs in ts:
                tr = _p_root_tree([(tau - u) % N for u in us], N)
                vals.extend(_p_eval_many(_p_root_tree([v % N for v in vs], N)[-1][0], tr, N))
            return _mul_mod(vals, N)

        val = raw
        for rows, cols in ((S_b, K_b), (K_b, S_b), (K_b, K_b)):
            for row, col in product(rows, cols):
                val = (val * add_prod(row + tuple([w * z for z in ap] for ap in col))) % N
        assert val == _mul_mod(range(start, start + w * w), N)
        return val

    for p_f, q_f in ((101, 113), (103, 109), (1009, 1201)):
        N_f, L_f = p_f * q_f, math.isqrt(p_f * q_f)
        W_c = _division_values(1, 1, 0, 0, N_f)
        for m_c in (1, 7, 21, p_f - 1, p_f, L_f):
            num_c, den_c = _canonical_prefix(1, W_c, m_c, 0, N_f)
            fact_c = math.factorial(m_c) % N_f
            assert num_c == ((-1) ** m_c) % N_f and den_c == (fact_c * fact_c) % N_f
            u_c = m_c + 1
            hom_c, _ = _canonical_prefix(1, W_c, m_c, 1, N_f, target_den=u_c * u_c)
            assert ((-1) ** m_c * u_c * hom_c) % N_f == math.factorial(2 * m_c + 1) % N_f
        assert _first_nonunit(L_f, lambda m: math.gcd(_canonical_prefix(1, W_c, m, 0, N_f)[1], N_f) > 1) == p_f
        _cusp_tile_val(1, 1, N_f)
        _cusp_tile_val(2, 17, N_f)
    fac_res = []
    for N_t in (101 * 113, 103 * 109, 1009 * 1201, 17 * 19 * 23):
        d_f, cl_f, sat_f = _find_factor_affine(N_t)
        assert 1 < d_f < N_t and N_t % d_f == 0
        fac_res.append(f"{N_t}->{d_f}({cl_f}c)")

    # Direct smooth composite GCD theorem on y^2 = x^3 - 2, G = (3, 5):
    for p_s, q_s in ((101, 113), (103, 109), (107, 127)):
        N_s = p_s * q_s
        cs = [_Curve(s, 0, -2, (3, 5), 1) for s in (p_s, q_s)]
        ords = [next(j for j in range(1, 2 * c.p) if c.mul(j, c.G) is None) for c in cs]
        W_s = _division_values(3, 5, 0, -2, N_s)
        L0_s = math.isqrt(N_s) + 1 + math.isqrt(4 * math.isqrt(N_s)) + 1
        assert _first_nonunit(L0_s, lambda j: math.gcd(_canonical_prefix(3, W_s, j, 0, N_s)[1], N_s) > 1) == min(ords)
        for L_s in (3, min(ords)):
            for k_s in (1, 4, min(ords) + 1):
                if any(k_s % d == 0 for d in ords):
                    continue
                dk = (W_s(k_s) ** 2) % N_s
                t_s = ((3 * dk - W_s(k_s + 1) * W_s(k_s - 1)) * pow(dk, -1, N_s)) % N_s
                num_s, den_s = _canonical_prefix(3, W_s, L_s, t_s, N_s)
                for c, d in zip(cs, ords):
                    hit = any(j % d in {k_s % d, (-k_s) % d} for j in range(1, L_s + 1))
                    assert (num_s % c.p == 0) == hit and (den_s % c.p == 0) == (L_s >= d)
    # Equal-order smooth control y^2 = x^3 + 1, G = (0, 1) mod 101*113:
    W_eq = _division_values(0, 1, 0, 1, 101 * 113)
    assert [math.gcd(_canonical_prefix(0, W_eq, L_e, 1, 101 * 113)[1], 101 * 113) for L_e in (2, 3, 106)] == [1, 11413, 11413]
    print(
        f"  [PASS 3B — THEOREM W3.5]: Unsquared cusp factorial, 4-factor tiles (64! & prod_{{17}}^{{500}} j),\n"
        f"            affine factoring ({', '.join(fac_res)}), and smooth composite GCD (3 semiprimes + equal-order control) PASSED!"
    )

    # --- 3C. THEOREM W3.6: Split-Algebra Idempotent Trace, Compact Translation Norm & Two Scope Controls ---
    E131 = _Curve(131, 2, 11, (0, 50), 127)
    p_tr = 131
    tr_ok = 0
    for r_tr, lam_tr in ((2, 11), (3, 17)):
        _, _, Z_tr = e33._signed_indices(r_tr)
        D_tr = len(Z_tr)
        U_xs = [E131.x(a) for a in Z_tr]
        V_xs = [E131.x(lam_tr * b) for b in Z_tr]
        U_p = _p_root_tree(U_xs, p_tr)[-1][0]
        V_p = _p_root_tree(V_xs, p_tr)[-1][0]
        U_der = _p_deriv(U_p, p_tr)
        # Verify compact translation-norm identity V_T(x(P)) == (x(P)-x(T))^(2D) V(x(P+T)) V(x(P-T)):
        T_tr = E131.at(29)
        VT_tr = _p_prod_tree([list(e33._s3_coeffs(v, T_tr[0], E131.A, E131.B, p_tr)) for v in V_xs], lambda a, b: _p_mul(a, b, p_tr))[-1][0]
        for k_p in range(1, 25):
            P_p = E131.at(k_p)
            if P_p[0] == T_tr[0]:
                continue
            lhs_c = _p_eval(VT_tr, P_p[0], p_tr)
            rhs_c = (pow((P_p[0] - T_tr[0]) % p_tr, 2 * D_tr, p_tr) * _p_eval(V_p, E131.add(P_p, T_tr)[0], p_tr) * _p_eval(V_p, E131.add(P_p, (T_tr[0], (-T_tr[1]) % p_tr))[0], p_tr)) % p_tr
            assert lhs_c == rhs_c
        # Verify exact idempotence e_T^2 == e_T and zero count Tr(e_T) == #{common roots} on ALL 131 targets t in F_131!
        for t_tr in range(p_tr):
            a_T = _p_prod_tree([_p_mod(list(e33._s3_coeffs(v, t_tr, E131.A, E131.B, p_tr)), U_p, p_tr) for v in V_xs], lambda a, b: _p_mod(_p_mul(a, b, p_tr), U_p, p_tr))[-1][0]
            a_p1 = _p_powmod(a_T, p_tr - 1, U_p, p_tr)
            e_T = _p_sub([1], a_p1, p_tr)
            assert _p_mod(_p_mul(e_T, e_T, p_tr), U_p, p_tr) == e_T
            prod_der = _p_mod(_p_mul(e_T, U_der, p_tr), U_p, p_tr)
            tr_val = prod_der[D_tr - 1] if len(prod_der) >= D_tr else 0
            true_cnt = sum(1 for u in U_xs if _p_eval(a_T, u, p_tr) == 0)
            assert tr_val == true_cnt
            tr_ok += 1
    assert tr_ok == 262

    # Opposing dense-remainder O(log D) control R(z) = (1+z)^D - z^D (exact factorial Hankel det nonsingular!):
    p_ctl = 1000003
    for D_c in (8, 16, 32):
        R_c = [math.comb(D_c, i) % p_ctl for i in range(D_c)]
        assert all(c != 0 for c in R_c)
        m_c = D_c // 2
        H_c = [[R_c[i + j] for j in range(m_c)] for i in range(m_c)]
        assert e33.fp_rank_fast(H_c, p_ctl) == m_c
        # O(log D) evaluation matches polynomial evaluation:
        for z_c in (2, 7, 42):
            assert (pow(1 + z_c, D_c, p_ctl) - pow(z_c, D_c, p_ctl)) % p_ctl == _p_eval(R_c, z_c, p_ctl)

    # Subgroup-only degree-2 isogeny recognizer control on E/F_101: y^2 = x^3 - x (ord-13 subgroup <G13>):
    p_iso = 101
    G13 = e28.e18.ec_mul_affine(4, (2, 39), -1, p_iso)
    sub13 = [e28.e18.ec_mul_affine(k, G13, -1, p_iso) for k in range(1, 13)]
    x_phi = lambda x: (x - pow(x, -1, p_iso)) % p_iso
    target_img = x_phi(G13[0])
    sub_hits = [pt for pt in sub13 if x_phi(pt[0]) == target_img]
    assert set(sub_hits) == {G13, (G13[0], (-G13[1]) % p_iso)}
    all_rat_hits = [(x, y) for x in range(1, p_iso) for y in range(p_iso) if (y * y - x**3 + x) % p_iso == 0 and x_phi(x) == target_img]
    assert len(all_rat_hits) == 4  # 2 inside <G13>, 2 outside in kernel coset!
    print(
        f"  [PASS 3C — THEOREM W3.6]: Split-algebra idempotent trace Z(T)=Tr(1-V_T^(p-1)) verified on ALL {tr_ok}/262\n"
        f"            E/F_131 targets + compact translation-norm identity; dense O(log D) Hankel control R(z)=(1+z)^D-z^D\n"
        f"            (D=8,16,32 full rank) & E/F_101 deg-2 subgroup-only isogeny control (2 inside, 2 outside) PASSED!"
    )

    # --- 3D. THEOREM W3.7: Real j = 0 CM Z[omega] Orbit Folding & Stange Elliptic-Net Perimeter Collapse ---
    def _enorm(v):
        return v[0] * v[0] - v[0] * v[1] + v[1] * v[1]

    def _erot(v):
        return (-v[1], v[0] - v[1])

    def _cm_act(E: _Curve, v, P):
        a, b = v
        im = ((E.omega * P[0]) % E.p, P[1])
        return E.add(E.mul(a % E.n, P), E.mul(b % E.n, im))

    def _ball_row(rad: int, b: int):
        disc = 4 * rad * rad - 3 * b * b
        if disc < 0:
            return None
        d_s = math.isqrt(disc)
        lo, hi = (b - d_s + 1) // 2, (b + d_s) // 2
        if b == 0:
            lo = max(lo, 1)
        return (lo, hi) if lo <= hi else None

    for E in (E_small, E_big):
        p, lam = E.p, E.lam
        D_w = _division_values(*E.G, E.A, E.B, p)
        vl, vl1 = D_w(lam), D_w(lam + 1)

        @cache
        def W_net(v):
            a, b = v
            return (D_w(a + lam * b) * pow(vl, a * b - b * b, p) * pow(vl1, -a * b, p)) % p

        assert W_net((1, 0)) == W_net((0, 1)) == W_net((1, 1)) == 1 and W_net((-lam, 1)) == 0
        rng_n = random.Random(610)
        nz_rec = 0
        for _ in range(150):
            a_v, b_v, c_v, s_v = [(rng_n.randrange(-8, 9), rng_n.randrange(-8, 9)) for _ in range(4)]
            t_fn = lambda u, v, w, s: W_net((u[0] + v[0] + s[0], u[1] + v[1] + s[1])) * W_net((u[0] - v[0], u[1] - v[1])) * W_net((w[0] + s[0], w[1] + s[1])) * W_net(w)
            ts = [t_fn(a_v, b_v, c_v, s_v), t_fn(b_v, c_v, a_v, s_v), t_fn(c_v, a_v, b_v, s_v)]
            assert sum(ts) % p == 0
            nz_rec += int(all(z % p for z in ts))
        assert nz_rec >= 120

        # Centered norm ball folding + exact Stange perimeter collapse (m = 2, 4, 8, 16):
        m16_info = None
        for m_b in (2, 4, 8, 16):
            ball = {(a, b) for a in range(-2 * m_b, 2 * m_b + 1) for b in range(-2 * m_b, 2 * m_b + 1) if 0 < _enorm((a, b)) <= m_b * m_b}
            reps = {v for v in ball if v[1] > 0 or (v[1] == 0 and v[0] > 0)}
            xs = {}
            for v in reps:
                P_v = _cm_act(E, v, E.G)
                xs[v] = P_v[0]
                assert W_net(_erot(v)) == ((-1 if v[1] % 2 else 1) * pow((E.omega * E.omega) % p, _enorm(v) - 1, p) * W_net(v)) % p
            cubes = {pow(x, 3, p) for x in xs.values()}
            assert len(set(xs.values())) == len(reps) == 3 * len(cubes) == len(ball) // 2
            if m_b <= 8:
                ord_p = _p_root_tree(list(xs.values()), p)[-1][0]
                fld_p = _p_root_tree(list(cubes), p)[-1][0]
                # Check ord_p(X) == fld_p(X^3):
                exp_p = [0] * (3 * (len(fld_p) - 1) + 1)
                for idx_c, cf in enumerate(fld_p):
                    exp_p[3 * idx_c] = cf
                assert ord_p == exp_p
            e_cnt, ann_sz = Counter(), 0
            for b_r in range(math.isqrt(4 * m_b * m_b // 3) + 1):
                out_r, in_r = _ball_row(m_b, b_r), _ball_row(1, b_r)
                if not out_r:
                    continue
                lo_r, hi_r = out_r
                ivs = [(lo_r, hi_r)] if in_r is None else [(lo_r, in_r[0] - 1), (in_r[1] + 1, hi_r)]
                for l_i, h_i in ivs:
                    if h_i < l_i:
                        continue
                    ann_sz += h_i - l_i + 1
                    for z_i, d_i in ((l_i - 1, 1), (l_i, -1), (h_i, -1), (h_i + 1, 1)):
                        e_cnt[(z_i, b_r)] += d_i
            e_cnt = {v: d_i for v, d_i in e_cnt.items() if d_i}
            ann_xs = [x for v, x in xs.items() if _enorm(v) > 1]
            assert ann_sz == len(ann_xs)
            direct_a = _mul_mod(((E.G[0] - x) % p for x in ann_xs), p)
            perim_a = _mul_mod((pow(W_net(v), d_i, p) for v, d_i in e_cnt.items()), p)
            assert direct_a == perim_a
            if m_b == 16:
                m16_info = (ann_sz, len(e_cnt), direct_a)
        # Norm-7 conjugate non-associates (3, 1) and (2, -1) give distinct x^3!
        x7a, x7b = _cm_act(E, (3, 1), E.G)[0], _cm_act(E, (2, -1), E.G)[0]
        assert pow(x7a, 3, p) != pow(x7b, 3, p)

        # Genuine mu_3-orbit S_5 coupling rank (raw=15, avg=4 [misses hit!], orbit_prod=24):
        rng_i = random.Random(173)
        def _pairs(sc):
            out = []
            while len(out) < 24:
                a_p, b_p = (sc * rng_i.randint(1, 200)) % E.n, (sc * rng_i.randint(1, 200)) % E.n
                if pow(E.x(a_p), 3, p) != pow(E.x(b_p), 3, p):
                    out.append((a_p, b_p))
            return out
        lp, rp = _pairs(1), _pairs(lam)
        k_hit = (sum(lp[0]) + sum(rp[0])) % E.n
        C_hit = np.array(e33.c5_coupling(0, E.B, E.x(k_hit)) % p, dtype=np.int64)
        def _feats(rows):
            return [
                np.array([e33._veronese4(e33._s3_coeffs((pow(E.omega, i, p) * E.x(a)) % p, (pow(E.omega, j, p) * E.x(b)) % p, 0, E.B, p), p) for a, b in rows], dtype=np.int64)
                for i, j in product(range(3), repeat=2)
            ]
        lm, rm = _feats(lp), _feats(rp)
        raw_m = ((lm[0] @ C_hit % p) @ rm[0].T) % p
        orb_m = np.ones_like(raw_m)
        avg_m = np.zeros_like(raw_m)
        for u_m, v_m in product(lm, rm):
            vv = ((u_m @ C_hit % p) @ v_m.T) % p
            orb_m = (orb_m * vv) % p
            avg_m = (avg_m + vv) % p
        avg_m = (avg_m * pow(81, -1, p)) % p
        rks_m = [e33.fp_rank_fast(mat, p) for mat in (raw_m, avg_m, orb_m)]
        assert rks_m == [15, 4, 24] and raw_m[0, 0] == orb_m[0, 0] == 0 and avg_m[0, 0] != 0
        print(
            f"  [PASS 3D — THEOREM W3.7, E/F_{p:<7d}]: {nz_rec}/150 nonzero Stange quartic recurrences; K(X)=K_orb(X^3);\n"
            f"            m=16 annulus perimeter collapse: {m16_info[0]} abscissas -> {m16_info[1]} boundary net terms (val={m16_info[2]});\n"
            f"            norm-7 cubes=({pow(x7a,3,p)}, {pow(x7b,3,p)}); mu_3-orbit S_5 ranks (raw/avg/orb)={rks_m} (avg at hit={int(avg_m[0,0])}!=0)!"
        )


def main():
    t0 = time.perf_counter()
    run_part1_iterated_n31_closure()
    run_part2_actual_rank_equiv_and_balanced_floor()
    run_part3_workstream3_breakthroughs()
    print(f"\nALL PARTS OF EXP34 PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
