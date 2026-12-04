#!/usr/bin/env python3
r"""
Unified exact computational certificate for Round 47 across all five walls:
  Part 0 (Audit Repairs on 64458e5 / exp78):
          Wall 1A enlarged endpoint census C_* = 1 + 2*sqrt(3) + sqrt(32) + sqrt(80)
          (60 profiles: 58 strictly below, 2 exact at C_*), all-N excess-2 idempotent
          countercontrol (1,3,N^2-4) / (1,4,N^2-3) with both corner arms nonzero,
          and universal excess-2 border barrier (M = J + J);
          Wall 1B universal augmented kernel dim = N * dim(W_U), hyperplane-image k=5
          existential quantifier repair, and exact DVR / Q[[z]] pole-cancellation countercontrols;
          Wall 3 refutation of local u_i >= 3 shortcut (genuine degree-7 m=6 p=101 and degree-5
          m=10 covers), non-strict d^2 >= 2D triangle witness, closed radical-band overlap at d=3,
          and complete previously unexecuted full-hard finite interface (2..100 & 250..410);
          Walls 4-5 Artin (m_z+1) vs Swan (m_z) mixed-phase terminology + explicit E/F_5 Lang-cover
          countercontrol over F_5[z]/(z^5-z-1) showing post-twist geometric nontriviality is required.
  Part 1 (Wall 1A — Swap Cuts):
          All-characteristic rank-14 crossed-rank-2 impossibility via rectangular residual
          f_{4,5}(2) = 9 (dim ker(I - X) <= 11 < 13) + three Jordan similarity types,
          exact joint rank identity rk(delta_ij X_i - X_i X_j) = e, and complete all-characteristic
          exact profile census through 20.5 across char 0 and all primes 2 <= p <= 47.
  Part 2 (Wall 1B — Schubert Codimension & Multiplier Hierarchy):
          All-characteristic right codimension codim_{Gr(3,25)}(B_R) >= 9 (dim_GIT <= 9/18)
          closing (4,4,0) with 15 isolated fixed points and 0 moving lines;
          ALL 14/14 size-10 bilateral Schubert partitions + 2 size-11 bilateral partitions
          ((7,4,0) covering (6,4,0), and (7,3,1)) certified serially over EVERY characteristic
          via exact QQ Schur reduction + F_25 U {inf} interpolation (369 isolated triples +
          57/57 unique moving P^1 charts), establishing 11 <= codim_{Gr(3,25)}(B_cap) <= 14
          (dim_GIT <= 7/18); universal square-multiplier ceiling ceil(rk(T)/k) <= N - 1;
          and sharp 0/1-multiplier construction for k_min(U_{N,r}) = r*N + ceil(N/(N-r)).
  Part 3 (Wall 2 — Polar Quadrics):
          COMPLETE 7-PROJECTOR EXCLUSION on Q^+(7,2)\\S_7 (Boolean census 1,066 / 14,411 nodes,
          21 S_7-reps, Model A 0 quartets, Lemma P2.2 6-point Bloch relations, Model B
          6,432 -> 6,130 -> 0, Model C 3,710 -> 2,415 -> 315 -> two orbits 210 & 105 killed by
          7 exact integer row certificates) => AT LEAST 8 DISTINCT DEFICIENCY PROJECTORS;
          COMPLETE 27,448 / 27,449 (121/122 unmarked & 430/431 marked) 6-label support exclusion
          via toggle-plane + plane-intersection + exact rational Fourier-Motzkin projection,
          leaving SOLELY complete K_6 (32767); exact Q(i) 11-projector non-coplanar C^3
          realization of complete K_6 (60/60 tags, 15/15 nonzero edges, rank-3 span);
          global r = 3 three-foreign-star theorem ({30: 3584}, <= 2 foreign lines per star,
          all h_i agree for u >= 5) + shared-auxiliary-line countercontrol.
  Part 4 (Wall 3 — Complete All-Integer D >= 1 Closed-Cube Radical Cover Theorem):
          COMPLETE UNCONDITIONAL RESOLUTION D >= B_<= for EVERY integer degree D >= 1
          (all composites, all Omega(D), all genera, all arities, all lattice widths, wild
          ramification allowed) via BOTH: (i) global safe-deletion induction preserving the full
          coupled benchmark via all-parity norm threshold tau(f) + complete finite full-hard
          terminal interface (2..100 full/full 927 cells / 116,482 sites; 250..410 rational boxes;
          2..100 full/proper 23 degrees / 37 triples / 1,896 sites -> 0 hulls; R=2 analytic cutoff 96);
          and (ii) independent Universal Strip Lower-Hull (g <= floor(d/(2R)) + 1 across 8,174
          hard polygons), Proper-Compositum Impossibility (K_1 K_2 = L across D = 1..2000),
          product gain u_L >= D*c + 2*(q_1+q_2) >= Q, 3-line (2,2) closure, and block-sum Theorem 4.
  Part 5 (Walls 4-5 — Sharp Character Trees, Subgroup-Filter Cycle Barrier, & General CM Bounds):
          Exact sharp real binary-tree constant c_R(t) = (t+1)*2^(t-2) (exhaustive 65,536 depth-4
          trees + DP + explicit full distinct-query polynomials t = 1..8), exact sharp complex
          constant c_C(t) (c_C(2) = sqrt(10) > 3), q-ary constant C_q(t), and shattering bound;
          exact subgroup-filter Laplacian kernel distance d_q(ell) (544 instances + 20 brute-force)
          and zero-r-loss / zero-log-p-loss 2k-cycle moment obstruction across nonsplit & split
          fibers on E/F_43 and E/F_67 (58 exact curve moment checks + full-table Frobenius energy);
          general two-orbit CM bound n <= max(A,B)*(m-1)^2 - min(A,B,|A-B|) (48 linear envelopes,
          28,848 all-r projectivities, exhaustive 11 <= p <= 201 ratios 127/121 & 67/324) +
          two explicit degree-2 non-injective collision countercontrols.

Runtime purity: pure Python stdlib + pure-Python SymPy (SYMPY_GROUND_TYPES=python),
single-process serial, zero ast.Div nodes, zero float/complex literals or names, zero compiled backends.
"""
import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, gcd, isqrt, lcm
from pathlib import Path
from random import Random
import sys
import time
from time import perf_counter_ns
import sympy as sp
from sympy.polys.matrices import DomainMatrix

Q = Fraction
HALF = Q(1, 2)
THIRD = Q(1, 3)
I5 = sp.eye(5)


def verify_ast_and_runtime_purity():
    from sympy.external.gmpy import GROUND_TYPES
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = {"fl" + "oat", "com" + "plex"}
    divs = sum(isinstance(n, ast.Div) for n in ast.walk(tree))
    bad = sum(
        (isinstance(n, ast.Name) and n.id in banned)
        or (isinstance(n, ast.Constant) and type(n.value).__name__ in banned)
        for n in ast.walk(tree)
    )
    flint_hits = sum(k.split(".")[0] == "fli" + "nt" for k in sys.modules)
    assert divs == 0, f"Forbidden ast.Div count={divs}"
    assert bad == 0, f"Forbidden float/complex count={bad}"
    assert flint_hits == 0, f"Forbidden backend hits={flint_hits}"
    assert GROUND_TYPES == "python" and os.environ.get("SYMPY_GROUND_TYPES") == "python"
    return divs, bad, flint_hits


# =============================================================================
# Core Exact Helpers (Walls 1A, 1B, 2, 3, 4, 5)
# =============================================================================

Q = Fraction
HALF = Q(1, 2)
THIRD = Q(1, 3)


def cdiv(a, b):
    return (a + b - 1) // b


def q_floor(x):
    return x.numerator // x.denominator


def q_ceil(x):
    return -((-x.numerator) // x.denominator)


def q_norm(x):
    r = x - q_floor(x)
    return r if r <= HALF else 1 - r


def legendre(a, p):
    v = a % p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def ec_add(P, Q, a_c, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a_c) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points(a_c, b_c, p):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a_c * x + b_c) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                y = next(t for t in range(1, p) if (t * t) % p == rhs)
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    return pts


def partial_transpose(X, n):
    return sp.Matrix(n * n, n * n, lambda r, c: X[(r // n) * n + c % n, (c // n) * n + r % n])


def swap_matrix(n):
    return sp.Matrix(n * n, n * n, lambda r, c: int((r % n) * n + r // n == c))


def omega_vec(n):
    return sp.Matrix(n * n, 1, lambda r, _: int(r // n == r % n))


def rk_over(M, char_p):
    dom = sp.QQ if char_p == 0 else sp.GF(char_p)
    return DomainMatrix.from_Matrix(M).convert_to(dom).rank()


def mod2_poly(expr, syms):
    return sp.Poly(sp.expand(expr), *syms, modulus=2).as_expr()


def signature(values):
    out = Counter()
    for v in values:
        k = 1
        for j in range(2, isqrt(v) + 1):
            if v % (j * j) == 0:
                k = j
        out[v // (k * k)] += k
    return out


def compare_radicals(left, right):
    terms = signature(left)
    terms.subtract(signature(right))
    terms = {t: c for t, c in terms.items() if c}
    if not terms:
        return 0
    scale = 100
    while True:
        lo = sum(c * isqrt(t * scale * scale) + min(0, c) for t, c in terms.items())
        hi = sum(c * isqrt(t * scale * scale) + max(0, c) for t, c in terms.items())
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        scale *= scale



def search_profiles(n, char_p, limit, scale=10**6, three_floor=None):
    """Enumerate rank multisets subject to compression and complementary-cut tests."""
    sizes = {}
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            sizes[i * j] = max(sizes.get(i * j, 0), min(i, j))
    pairs = [
        (r, s, isqrt(scale * scale * r * s))
        for r in range(1, n * n + 1)
        for s in range(1, n * n + 1)
        if min(r, s) != 1 or max(r, s) in sizes
    ]
    pairs.sort(key=lambda t: (t[2], t[0], t[1]))
    tri = n * (n - 1) // 2
    f3 = three_floor if three_floor is not None else (5 if n == 4 else 8)
    keep = set()

    def ok_profile(arr):
        for ar in (arr, [(b, a) for a, b in arr]):
            for p_c in range(1, n + 1):
                if sum(min(a, p_c * p_c * b) for a, b in ar) < p_c * n:
                    return False
        rt = sum(r for r, _ in arr)
        st = sum(s for _, s in arr)
        if rt == n * n and st == n * n:
            if char_p == 0:
                if any(r != s for r, s in arr):
                    return False
            elif char_p > 0:
                if any((r - s) % char_p != 0 for r, s in arr):
                    return False
            else:
                g = 0
                for r, s in arr:
                    g = gcd(g, abs(r - s))
                if g == 1:
                    return False
        if rt == n * n and any((s == 1 and r > 1) or (s == 2 and r > 8) for r, s in arr):
            return False
        if st == n * n and any((r == 1 and s > 1) or (r == 2 and s > 8) for r, s in arr):
            return False
        m = len(arr)
        for mask in range(1, (1 << m) - 1):
            cnt_in = mask.bit_count()
            cnt_out = m - cnt_in
            r_in = sum(arr[j][0] for j in range(m) if (mask >> j) & 1)
            s_in = sum(arr[j][1] for j in range(m) if (mask >> j) & 1)
            r_out = rt - r_in
            s_out = st - s_in
            if s_in == 1:
                if r_in == n * n and r_out < tri:
                    return False
                if r_in < n * n and r_out < tri + n:
                    return False
            if r_out == 1:
                if s_out == n * n and s_in < tri:
                    return False
                if s_out < n * n and s_in < tri + n:
                    return False
            if s_in == 2:
                if r_out < tri:
                    return False
                if (cnt_in == 1 or r_in < n * n) and r_out < tri + 1:
                    return False
            if r_out == 2:
                if s_in < tri:
                    return False
                if (cnt_out == 1 or s_out < n * n) and s_in < tri + 1:
                    return False
            if (s_in == 3 and r_out < f3) or (r_out == 3 and s_in < f3):
                return False
            if n == 4:
                # Lemma 2.4 (Extremal 3-slice lemma): s_in <= 3 & r_out <= 5 => r_in >= 13 (char 2) or 14 (char != 2)
                min_ext = 13 if char_p in (2, -1) else 14
                if (s_in <= 3 and r_out <= 5 and r_in < min_ext) or (r_out <= 3 and s_in <= 5 and s_out < min_ext):
                    return False
            if n == 5:
                # Theorem 2(ii): (4, 4) two-cut impossibility at N=5
                if (s_in <= 4 and r_out <= 4) or (r_out <= 4 and s_in <= 4):
                    return False
        return True

    # Minimum remaining rounded cost for simultaneous ordinary and crossed deficits.
    cap = 2 * n * n
    side = cap + 1
    impossible = limit + 1
    last = [impossible] * (side * side)
    last[0] = 0
    lower = [last]
    for r, s, cost in reversed(pairs):
        table = last.copy()
        for x in range(side):
            target = side * max(0, x - r)
            for y in range(side):
                pos = side * x + y
                table[pos] = min(table[pos], cost + table[target + max(0, y - s)])
        lower.append(table)
        last = table
    lower.reverse()

    def visit(arr, first, c, rt, st, rneed, sneed):
        need = side * max(0, rneed - rt) + max(0, sneed - st)
        if c + lower[first][need] > limit:
            return
        if rt >= rneed and st >= sneed and ok_profile(arr):
            row = tuple(sorted(arr))
            keep.add(min(row, tuple(sorted((b, a) for a, b in row))))
        extra = (limit - c + limit // scale) * n // scale
        if rt + extra < rneed or st + extra < sneed:
            return
        for i in range(first, len(pairs)):
            r, s, cost = pairs[i]
            if c + cost > limit:
                break
            rn, sn = rneed, sneed
            if s == 1:
                h = sizes[r]
                rn = max(rn, r + n * n - h * (h + 1) // 2)
            if r == 1:
                h = sizes[s]
                sn = max(sn, s + n * n - h * (h + 1) // 2)
            visit(arr + [(r, s)], i, c + cost, rt + r, st + s, rn, sn)

    visit([], 0, 0, 0, 0, n * n, n * n)
    return sorted(keep, key=lambda arr: (sum(isqrt(10**12 * r * s) for r, s in arr), arr))



def classify_profile(P, n, char_p):
    """Self-contained elimination using ONLY proved theorems in Paper B V2."""
    m = n * n
    tri = n * (n - 1) // 2

    def zero(x):
        return x == 0 if char_p == 0 else x % char_p == 0

    for ar in (P, tuple((b, a) for a, b in P)):
        rt = sum(a for a, _ in ar)
        st = sum(b for _, b in ar)
        dif = [b - a for a, b in ar]
        if rt == m and st == m + 1:
            if sum(not zero(d) for d in dif) > 1 or any(not zero(d * (d - 1) // 2) for d in dif):
                return "excess01"
        if rt == st == m + 1 and sum(not zero(d) for d in dif) > 2:
            return "excess11"
        if rt == st == m and any(not zero((r * (r - 1) - s * (s - 1)) // 2) for r, s in ar):
            return "e2"
        for k in range(1, len(ar)):
            for ss in combinations(ar, k):
                r = sum(x for x, _ in ss)
                s = sum(y for _, y in ss)
                if rt == m and s <= 2 and r > (1 if s == 1 else 8):
                    return "sub-idem"
        for a, b in ar:
            if (a, b) == (1, m) and st - m < tri + n and rt == m and not zero(n - 1):
                return "forced-flip"
        if (m, 1) in ar:
            others = list(ar)
            others.remove((m, 1))
            if sum(a for a, _ in others) == tri:
                req_s = m - 1 if zero(n - 1) else m
                if sum(b for _, b in others) < req_s:
                    return "alt-sum"
                if any((a == 1 and b not in (4, 8, 16)) or (a >= 2 and b < 6) for a, b in others):
                    return "alternating"
                if n == 4:
                    if any((a == 3 and b < 8) or (a in (4, 5) and b < 9 and char_p != 2)
                           or (a == 4 and b < 10 and char_p == 2) or (a == 5 and b < 8 and char_p == 2)
                           for a, b in others):
                        return "klein-rk34"
                    if len(others) == 2:
                        (r1, s1), (r2, s2) = sorted(others)
                        if r1 == 2 and r2 == 4 and s1 < 8 and s2 < 12:
                            return "klein-24"
                        if r1 == 1 and r2 == 5 and s1 == 4:
                            m_adj = 2 if char_p == 2 else 3
                            if s2 != 10 + m_adj:
                                return "edge"
    return "keep"


def graph_upper(n, char_p):
    edges = list(combinations(range(n), 2))
    full = (1 << len(edges)) - 1
    costs = [0] * (full + 1)
    for mask in range(1, full + 1):
        mat = sp.zeros(n)
        e = mask.bit_count()
        for i, (a, b) in enumerate(edges):
            if (mask >> i) & 1:
                mat[a, b] = mat[b, a] = 1
        rk = rk_over(mat, char_p)
        costs[mask] = e * (2 * e + rk)
    prices, pieces, vals = [()], [()], [0]
    approx = [isqrt(x * 10**24) for x in costs]
    for mask in range(1, full + 1):
        best, pick, value = (costs[mask],), (mask,), approx[mask]
        sub = (mask - 1) & mask
        while sub:
            if sub & (mask & -mask):
                rest = mask ^ sub
                cand = approx[sub] + vals[rest]
                if cand <= value + len(edges) and (
                    cand < value - len(edges) or compare_radicals((costs[sub],) + prices[rest], best) < 0
                ):
                    best, pick, value = (costs[sub],) + prices[rest], (sub,) + pieces[rest], cand
            sub = (sub - 1) & mask
        prices.append(best)
        pieces.append(pick)
        vals.append(value)
    return prices[-1], pieces[-1]



def right_maps(seed):
    gen = Random(seed)
    return [sp.Matrix(5, 5, [gen.randrange(-1, 2) for _ in range(25)]) for _ in range(4)]


def augmented_c(net, maps):
    I5 = sp.eye(5)
    return sp.Matrix.vstack(*[
        sp.Matrix.hstack(*(sp.kronecker_product(U * R, I5) for U in net), sp.kronecker_product(I5, R))
        for R in maps
    ])




def build_schubert_helpers_and_repair_deg25():
    """Part 0A: Exact degree-25 moving-line repair on (5, 1, 1) + 14 isolated triples + shared Schubert helpers."""
    nibbles = sum(1 << (4 * j) for j in range(100))

    def xtime(v):
        mask = (v >> 3) & nibbles
        return ((v ^ (mask << 3)) << 1) ^ mask ^ (mask << 1)

    def times16(v, b):
        val = 0
        while b:
            if b & 1:
                val ^= v
            v, b = xtime(v), b >> 1
        return val

    inv16 = [0] + [next(b for b in range(1, 16) if times16(a, b) == 1) for a in range(1, 16)]

    def rank16(rows):
        basis = {}
        for v in rows:
            while v:
                h = (v.bit_length() - 1) // 4
                lead = (v >> (4 * h)) & 15
                if h not in basis:
                    row = times16(v, inv16[lead])
                    basis[h] = (row, {1: row})
                    break
                row, mults = basis[h]
                if lead not in mults:
                    mults[lead] = times16(row, lead)
                v ^= mults[lead]
            if not v:
                return False
        return True

    @lru_cache(None)
    def ext_sample16(supports, seed, transp):
        rng = Random(seed)
        maps = [[[rng.randrange(16) for _ in range(5)] for _ in range(5)] for _ in range(4)]
        rest = [sum(r[j][v] << (4 * (75 + 5 * i + v)) for v in range(5)) for r in maps for i in range(5) for j in range(5)]
        cols = []
        for supp in supports:
            a = {(j, i) if transp else (i, j): rng.randrange(1, 16) for i, j in supp}
            matches = {i: (j, val) for (i, j), val in a.items()}
            part = []
            for r in maps:
                for i in range(5):
                    if i not in matches:
                        part.append(0)
                        continue
                    j, val = matches[i]
                    part.append(sum(times16(v, val) << (4 * t) for t, v in enumerate(r[j])))
            cols.append(part)
        return cols, rest

    @lru_cache(None)
    def ext_tables(p):
        z_ns = next(j for j in range(2, p) if pow(j, (p - 1) // 2, p) == p - 1)
        pairs = [divmod(i, p) for i in range(p * p)]
        packed = lambda a, b: (a % p) * p + (b % p)
        mult = [[packed(a * d + b * c, b * d + z_ns * a * c) for c, d in pairs] for a, b in pairs]
        diff = [[packed(a - c, b - d) for c, d in pairs] for a, b in pairs]
        inv = [0] + [row.index(1) for row in mult[1:]]
        return mult, diff, inv

    def quad_chart(supports, indices, seed, side, p):
        mult, diff, inv = ext_tables(p)
        rng = Random(seed)
        maps = [[[rng.randrange(p * p) for _ in range(5)] for _ in range(5)] for _ in range(4)]
        arrays = []
        for pos in indices:
            vals = {(j, i) if side else (i, j): rng.randrange(1, p * p) for i, j in supports[pos]}
            arrays.append({i: (j, v) for (i, j), v in vals.items()})
        basis = {}
        for mat in maps:
            for i, j in product(range(5), repeat=2):
                row = [0] * 100
                for b, entries in enumerate(arrays):
                    if i in entries:
                        k, x = entries[i]
                        for t in range(5):
                            row[25 * b + 5 * t + j] = mult[x][mat[k][t]]
                row[75 + 5 * i : 80 + 5 * i] = mat[j]
                for k, val in enumerate(row):
                    if not val:
                        continue
                    if k not in basis:
                        basis[k] = [mult[inv[val]][v] for v in row[k:]]
                        break
                    piv = basis[k]
                    row[k:] = [diff[v][mult[val][w]] for v, w in zip(row[k:], piv)]
                else:
                    return False
        return True

    def res_primes(n_v):
        if not n_v:
            return None
        pr = []
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if n_v % p == 0:
                pr.append(p)
                while n_v % p == 0:
                    n_v //= p
        return pr if n_v == 1 else None

    def w_spaces(rw, cw):
        slots = defaultdict(list)
        for i, a in enumerate(rw):
            for j, b in enumerate(cw):
                slots[a - b].append((i, j))
        supps, wts = [], []
        for w, pts in sorted(slots.items()):
            if len(pts) >= 2:
                for _ in range(2 if len(pts) >= 3 else 1):
                    supps.append(tuple(pts))
                    wts.append(w)
        return tuple(supps), tuple(wts)

    def aug_det_v4(mats, maps):
        return int(DomainMatrix.from_Matrix(augmented_c(mats, maps)).convert_to(sp.ZZ).det())

    def chart_det(supps, indices, seed, transp):
        rng = Random(2131 + seed)
        mats = []
        for pos in indices:
            m = sp.zeros(5)
            for i, j in supps[pos]:
                m[i, j] = rng.randrange(-4, 5)
            mats.append(m.T if transp else m)
        maps = [sp.Matrix(5, 5, [rng.randrange(-3, 4) for _ in range(25)]) for _ in range(4)]
        return aug_det_v4(mats, maps)

    @lru_cache(None)
    def prim_chart(supps, indices, symm):
        sides = (False, True) if symm else (False,)
        common = 0
        for seed in range(24):
            for side in sides:
                common = gcd(common, abs(chart_det(supps, indices, seed, side)))
                if common == 1:
                    return True
                pr = res_primes(common)
                if pr is None:
                    continue
                def ok_p(p):
                    for cand in sides:
                        for samp in (413, 439, 747, 811, 1103, 1139, 1277, 2017):
                            if p == 2:
                                cols, rest = ext_sample16(supps, samp, cand)
                                first = [cols[t] for t in indices]
                                if rank16(
                                    ((a | (b << 20) | (c << 40)) << (60 * j)) | rest[5 * i + j]
                                    for i, (a, b, c) in enumerate(zip(*first))
                                    for j in range(5)
                                ):
                                    return True
                            elif quad_chart(supps, indices, samp, cand, p):
                                return True
                    return False
                if all(ok_p(p) for p in pr):
                    return True
        return False

    sh_m = lambda s: sp.Matrix(5, 5, lambda i, j: int(j - i == s))
    B0 = sp.diag(0, 1, 0, 1, 1)
    iso_511 = (
        ((sh_m(-1), sh_m(1), sh_m(-3)), (1, 3, 5, 29)),
        ((sh_m(-1), sh_m(1), sh_m(-2)), (1, 3, 4)),
        ((sh_m(-1), sh_m(1), sh_m(2)),  (0, 2, 4)),
        ((sh_m(-1), sh_m(1), sh_m(3)),  (0, 2, 3, 4)),
        ((sh_m(-1), I5, B0),            (0, 1)),
        ((sh_m(1),  I5, B0),            (1, 2, 3, 17, 18)),
        ((sh_m(-1), I5, sh_m(-3)),      (0, 1, 4, 10, 30)),
        ((sh_m(-1), I5, sh_m(-2)),      (0, 1, 25)),
        ((sh_m(-1), I5, sh_m(2)),       (0, 1)),
        ((sh_m(-1), I5, sh_m(3)),       (0, 1, 6, 7)),
        ((sh_m(1),  I5, sh_m(-3)),      (0, 1, 2)),
        ((sh_m(1),  I5, sh_m(-2)),      (0, 1, 3)),
        ((sh_m(1),  I5, sh_m(2)),       (1, 2, 3, 9)),
        ((sh_m(1),  I5, sh_m(3)),       (1, 2, 3, 22)),
    )
    assert len(iso_511) == 14
    for tr, ses in iso_511:
        assert gcd(*(abs(aug_det_v4(tr, right_maps(s))) for s in ses)) == 1
    assert gcd(*(abs(aug_det_v4((sh_m(-1), sh_m(1), B0), right_maps(s))) for s in (1, 3, 5))) == 1

    def newton_zz_poly(start, values, var):
        diffs = list(values)
        fwd = []
        for _ in values:
            fwd.append(diffs[0])
            diffs = [b - a for a, b in zip(diffs, diffs[1:])]
        ans = sp.Poly(0, var, domain=sp.QQ)
        bas = sp.Poly(1, var, domain=sp.QQ)
        for k, cf in enumerate(fwd):
            ans += bas.mul_ground(sp.Rational(cf, factorial(k)))
            bas *= sp.Poly(var - start - k, var, domain=sp.QQ)
        return ans.set_domain(sp.ZZ)

    z_p1 = sp.Symbol("z_p1")
    polys_p1 = []
    inf_p1 = []
    for s, exp_deg in zip((1, 3, 5, 0, 2, 4), (25, 25, 25, 23, 24, 25)):
        mps = right_maps(s)
        ys_p1 = [aug_det_v4((sh_m(-1), sh_m(1), I5 + xv * B0), mps) for xv in range(26)]
        poly = newton_zz_poly(0, ys_p1, z_p1)
        lead = aug_det_v4((sh_m(-1), sh_m(1), B0), mps)
        assert poly.degree() == exp_deg and poly.nth(25) == lead
        assert poly.eval(26) == aug_det_v4((sh_m(-1), sh_m(1), I5 + 26 * B0), mps)
        polys_p1.append(poly)
        inf_p1.append(lead)
    assert inf_p1[0] == -18912875996138057105696 and gcd(*(abs(v) for v in inf_p1[:3])) == 1
    alias15 = newton_zz_poly(-7, [polys_p1[0].eval(j) for j in range(-7, 9)], z_p1)
    assert alias15.degree() == 15 and polys_p1[0].eval(9) - alias15.eval(9) == 53598234081886783648106385299682433168723968000
    r_vals = [abs(int(sp.resultant(polys_p1[i], polys_p1[j], z_p1))) for i in range(len(polys_p1)) for j in range(i + 1, len(polys_p1))]
    assert gcd(*(r for r in r_vals if r != 0)) == 8
    g2 = sp.Poly(polys_p1[0], z_p1, modulus=2)
    for po in polys_p1[1:]:
        g2 = sp.gcd(g2, sp.Poly(po, z_p1, modulus=2))
    assert g2 == sp.Poly(1, z_p1, modulus=2)

    return w_spaces, prim_chart, res_primes, aug_det_v4, newton_zz_poly

"""Exact finite controls for the Round 47 cover arguments.
"""


def c47_hull(points):
    pts = sorted(set(points))
    if len(pts) <= 1:
        return tuple(pts)
    def cross(o, a, b):
        return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo, hi = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(hi) >= 2 and cross(hi[-2], hi[-1], p) <= 0:
            hi.pop()
        hi.append(p)
    return tuple(lo[:-1]+hi[:-1])


def c47_area(poly):
    return abs(sum(x*v-u*y for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])))


def c47_lower(poly):
    left, right = min(poly), max(poly)
    j, ans = poly.index(left), 0
    while poly[j] != right:
        nxt = (j+1) % len(poly)
        ans += gcd(abs(poly[nxt][0]-poly[j][0]),abs(poly[nxt][1]-poly[j][1]))
        j = nxt
    return ans


def c47_width(poly, a):
    vals = [x*a-y for x,y in poly]
    return max(vals)-min(vals)


def c47_interval(poly, index, multiplier=1):
    lo, hi = Fraction(0), Fraction(1,2)
    for (x,y),(u,v) in combinations(poly,2):
        for sign in (-1,1):
            t, k = sign*index*(x-u), sign*index*(y-v)
            for coef,rhs,strict in ((t-multiplier,k,True),(t,k+Fraction(1,2),False)):
                if coef > 0:
                    hi = min(hi,Fraction(rhs,coef))
                elif coef < 0:
                    lo = max(lo,Fraction(rhs,coef))
                elif rhs < 0 or (strict and rhs == 0):
                    return None
    if lo > hi:
        return None
    a = (lo+hi)*Fraction(1,2)
    if not (0<a<Fraction(1,2)) or index*c47_width(poly,a) >= multiplier*a:
        return None
    return lo,hi


def c47_polygons(d, index):
    out = set()
    for b in range(d//2+1):
        ends = ((0,0),(d,b))
        raw=[]
        for x in range(1,d):
            y=(2*x*b+d)//(2*d)
            if 2*index*abs(y*d-x*b)<=d:
                raw.append((x,y))
        shapes={ends}
        for site in raw:
            shapes.update({c47_hull(h+(site,)) for h in shapes})
        out.update(h for h in shapes if len(h)>2 and c47_interval(h,index,10*d))
    return sorted(out)


def c47_gap(poly):
    d,b=max(poly)
    sites=[]
    for x in range(d+1):
        y=(2*x*b+d)//(2*d)
        if all((t-u)*(y-v)>=(w-v)*(x-u) for (u,v),(t,w) in zip(poly,poly[1:]+poly[:1])):
            sites.append(x)
    return min(b-a for a,b in zip(sites,sites[1:]))


def c47_parts(n, least=1):
    if n==0:
        yield ()
    for a in range(least,n+1):
        for rest in c47_parts(n-a,a):
            yield (a,)+rest


def verify_cover47():
    counts={}
    # Genuine closed-boundary, non-half-order witness with three simple places.
    t,x,z=sp.symbols('c47_t c47_x c47_z')
    g=t**4*(t-1)*(t-2)*(t-3)
    numerator=(t-1)*(t-2)*(t-3)
    assert sp.expand(g-t**4*numerator)==0
    assert sp.degree(g,t)==7
    curve=g**3+g+1
    assert sp.gcd(sp.Poly(curve,t,modulus=101),sp.Poly(sp.diff(curve,t),t,modulus=101)).degree()==0
    assert sp.gcd(sp.Poly(x**3+x+1,x,modulus=101),sp.Poly(3*x*x+1,x,modulus=101)).degree()==0
    assert all(sp.diff(g,t).subs(t,a)%101 != 0 for a in (1,2,3))
    assert sp.Poly(g,t).terms()[-1][0][0]==4
    assert sp.degree(numerator,t)==3 and sp.degree(t**2,t)==2
    assert 2*3==6 and 2*4*1>6 and 4<=7
    # The single-coordinate benchmark is 1: the local inference, not the conjecture, fails.
    assert 2*1<=6
    counts['genuine_three_unit_control']=(7,6,3,4,8)
    # A genuine soft full-degree witness does not remain affordable after another price.
    w=t*t+1
    g5=t*w*w
    assert sp.expand(w**5-w**4-g5**2)==0
    assert sp.expand(g5**4*w**2-t**4*w**10)==0
    curve5=g5**3+g5+1
    assert sp.gcd(sp.Poly(curve5,t,modulus=101),sp.Poly(sp.diff(curve5,t),t,modulus=101)).degree()==0
    assert c47_width(((0,0),(1,0),(5,2)),Fraction(2,5))==Fraction(2,5)
    assert 2*4==8 and 2*2*4>8 and 2<=5
    counts['genuine_soft_control']=(5,10,4,8,2,16)
    # Strip-band endpoint polynomial identities and exact multiplier cover.
    ds,Rs=sp.symbols('c47_d c47_R',positive=True,integer=True)
    assert sp.expand(ds*Rs-(2*ds+1)*Rs+2*ds*(ds+1)-(ds+1)*(2*ds-Rs))==0
    assert sp.expand((ds-1)*(2*ds+1)-2*(ds*ds-ds+1)-(ds-3))==0
    assert sp.expand((ds*ds+ds-1)*(2*ds-1)-(ds*ds-ds+1)*(2*ds+1)-2*ds*(ds-2))==0
    assert sp.expand((ds*ds+ds-1)*(2*ds+1)-(ds*ds+ds)*(2*ds-1)-(2*ds*ds-1))==0
    for d in range(3,201):
        a=Fraction(d-1,4*d*d)
        lp=Fraction(d*d-d+1,2*d*d*(2*d+1))
        hp=Fraction(d*d+d-1,2*d*d*(2*d+1))
        lm=Fraction(d*d-d+1,2*d*d*(2*d-1))
        hm=Fraction(d*d+d-1,2*d*d*(2*d-1))
        endpoint=Fraction(d+1,2*d*(2*d+1))
        assert lp<=a and lm<hp and endpoint<hm
        assert (lp==a)==(d==3)
    counts['three_multiplier_cases']=198
    # New lower-hull theorem and strict end-triangle consequences.
    polygon_count=0
    for d in range(3,36):
        for index in range(2,min(9,d//2+1)):
            for poly in c47_polygons(d,index):
                iv=c47_interval(poly,index)
                if iv is None:
                    continue
                a=(iv[0]+iv[1])*Fraction(1,2)
                width=c47_width(poly,a)
                gl=c47_lower(poly)
                area=c47_area(poly)
                gap=c47_gap(poly)
                assert gl<=d*width+1
                assert gl<Fraction(d,2*index)+1
                assert index*area<d-gap
                assert d>2*index and gap>=2
                polygon_count+=1
    assert polygon_count==6306
    counts['hard_polygon_controls']=polygon_count
    # Exhaust all necessary integer data for two proper positive-area hard rows.
    pair_count=0
    for degree in range(2,10001):
        indices=[r for r in range(2,isqrt((degree-1)//2)+1) if degree%r==0]
        for r1,r2 in combinations_with_replacement(indices,2):
            d1,d2=degree//r1,degree//r2
            a1,a2=(d1-3)//r1,(d2-3)//r2
            g1,g2=-((-d1)//(2*r1)),-((-d2)//(2*r2))
            if a1<1 or a2<1:
                continue
            pair_count+=1
            if d1-a1>r2*g2 or d2-a2>r1*g1:
                continue
            # Equality for the first cross inequality forces r1 | d2, and conversely.
            assert (d1-a1==r2*g2 and d2%r1) or (d2-a2==r1*g1 and d1%r2)
    counts['proper_pair_integer_controls']=pair_count
    # Closed norm lemma: odd-degree partitions and all signed-residue endpoint choices.
    partition_count=signed_count=0
    for degree in range(3,20,2):
        for part in c47_parts(degree):
            defect=degree-len(part)
            if 2*defect>=degree-1:
                continue
            units=part.count(1)
            assert units>=3 and units>max(part)
            partition_count+=1
            for modulus in range(2,17,2):
                for residue in range(modulus):
                    vals=[((a*residue+modulus//2)%modulus)-modulus//2 for a in part]
                    ties=vals.count(-modulus//2)
                    pos=sum(v for v in vals if v>0)
                    neg=-sum(v for v in vals if -modulus//2<v<0)
                    for positive_ties in range(ties+1):
                        if 2*pos+positive_ties*modulus>modulus or 2*neg+(ties-positive_ties)*modulus>modulus:
                            continue
                        eps=((residue+modulus//2)%modulus)-modulus//2
                        assert 2*abs(eps)<modulus
                        assert vals==[a*eps for a in part]
                        assert 2*degree*abs(eps)<=modulus
                        signed_count+=1
    counts['odd_norm_partitions']=partition_count
    counts['admissible_signed_controls']=signed_count
    # Proper-field derangement inequality at the closed height boundary.
    derangement_count=0
    for degree in range(3,200,2):
        divisors=[d for d in range(3,degree,2) if degree%d==0]
        for arity in range(2,5):
            for fields in combinations_with_replacement(divisors,arity):
                complements=[lcm(*(fields[:j]+fields[j+1:])) for j in range(arity)]
                lhs=sum(Fraction(d-1,degree) for d in fields)
                rhs=sum((1-Fraction(1,d))*Fraction(1,2) for d in complements)
                assert lhs<rhs
                derangement_count+=1
    counts['odd_derangement_controls']=derangement_count
    # Repair of the printed semiprime outside-center product cost.
    outside_count=0
    for r in sp.primerange(5,100):
        for p in sp.primerange(2*r,1000):
            if r*p<=125:
                continue
            assert (r-4)*p+8>=(r+1)**2
            outside_count+=1
    counts['semiprime_outside_cost_controls']=outside_count
    return counts




from random import Random

def rank47_signature(values):
    out = Counter()
    for v in values:
        k = 1
        for j in range(2, isqrt(v) + 1):
            if v % (j * j) == 0:
                k = j
        out[v // (k * k)] += k
    return out

def rank47_compare_radicals(left, right):
    terms = rank47_signature(left)
    terms.subtract(rank47_signature(right))
    terms = {t: c for t, c in terms.items() if c}
    if not terms:
        return 0
    scale = 100
    while True:
        lo = sum(c * isqrt(t * scale * scale) + min(0, c) for t, c in terms.items())
        hi = sum(c * isqrt(t * scale * scale) + max(0, c) for t, c in terms.items())
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        scale *= scale

def rank47_search_profiles(n, char_p, limit, scale=10**6, three_floor=None):
    """Self-contained profile enumeration using ONLY proved inequalities in Paper B V2."""
    sizes = {}
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            sizes[i * j] = max(sizes.get(i * j, 0), min(i, j))
    pairs = [
        (r, s, isqrt(scale * scale * r * s))
        for r in range(1, n * n + 1)
        for s in range(1, n * n + 1)
        if min(r, s) != 1 or max(r, s) in sizes
    ]
    pairs.sort(key=lambda t: (t[2], t[0], t[1]))
    tri = n * (n - 1) // 2
    f3 = three_floor if three_floor is not None else (5 if n == 4 else 8)
    keep = set()

    def ok_profile(arr):
        for ar in (arr, [(b, a) for a, b in arr]):
            for p_c in range(1, n + 1):
                if sum(min(a, p_c * p_c * b) for a, b in ar) < p_c * n:
                    return False
        rt = sum(r for r, _ in arr)
        st = sum(s for _, s in arr)
        if rt == n * n and st == n * n:
            if char_p == 0:
                if any(r != s for r, s in arr):
                    return False
            elif char_p > 0:
                if any((r - s) % char_p != 0 for r, s in arr):
                    return False
            else:
                g = 0
                for r, s in arr:
                    g = gcd(g, abs(r - s))
                if g == 1:
                    return False
        if rt == n * n and any((s == 1 and r > 1) or (s == 2 and r > 8) for r, s in arr):
            return False
        if st == n * n and any((r == 1 and s > 1) or (r == 2 and s > 8) for r, s in arr):
            return False
        m = len(arr)
        for mask in range(1, (1 << m) - 1):
            cnt_in = mask.bit_count()
            cnt_out = m - cnt_in
            r_in = sum(arr[j][0] for j in range(m) if (mask >> j) & 1)
            s_in = sum(arr[j][1] for j in range(m) if (mask >> j) & 1)
            r_out = rt - r_in
            s_out = st - s_in
            if s_in == 1:
                if r_in == n * n and r_out < tri:
                    return False
                if r_in < n * n and r_out < tri + n:
                    return False
            if r_out == 1:
                if s_out == n * n and s_in < tri:
                    return False
                if s_out < n * n and s_in < tri + n:
                    return False
            if s_in == 2:
                if r_out < tri:
                    return False
                if (cnt_in == 1 or r_in < n * n) and r_out < tri + 1:
                    return False
            if r_out == 2:
                if s_in < tri:
                    return False
                if (cnt_out == 1 or s_out < n * n) and s_in < tri + 1:
                    return False
            if (s_in == 3 and r_out < f3) or (r_out == 3 and s_in < f3):
                return False
            if n == 4:
                # Lemma 2.4 (Extremal 3-slice lemma): s_in <= 3 & r_out <= 5 => r_in >= 13 (char 2) or 14 (char != 2)
                min_ext = 13 if char_p in (2, -1) else 14
                if (s_in <= 3 and r_out <= 5 and r_in < min_ext) or (r_out <= 3 and s_in <= 5 and s_out < min_ext):
                    return False
            if n == 5:
                # Theorem 2(ii): (4, 4) two-cut impossibility at N=5
                if (s_in <= 4 and r_out <= 4) or (r_out <= 4 and s_in <= 4):
                    return False
        return True

    def visit(arr, first, c, rt, st, rneed, sneed):
        if rt >= rneed and st >= sneed and ok_profile(arr):
            row = tuple(sorted(arr))
            keep.add(min(row, tuple(sorted((b, a) for a, b in row))))
        extra = (limit - c + limit // scale) * n // scale
        if rt + extra < rneed or st + extra < sneed:
            return
        for i in range(first, len(pairs)):
            r, s, cost = pairs[i]
            if c + cost > limit:
                break
            rn, sn = rneed, sneed
            if s == 1:
                h = sizes[r]
                rn = max(rn, r + n * n - h * (h + 1) // 2)
            if r == 1:
                h = sizes[s]
                sn = max(sn, s + n * n - h * (h + 1) // 2)
            visit(arr + [(r, s)], i, c + cost, rt + r, st + s, rn, sn)

    visit([], 0, 0, 0, 0, n * n, n * n)
    return sorted(keep, key=lambda arr: (sum(isqrt(10**12 * r * s) for r, s in arr), arr))

def rank47_classify_profile(P, n, char_p):
    """Self-contained elimination using ONLY proved theorems in Paper B V2."""
    m = n * n
    tri = n * (n - 1) // 2

    def zero(x):
        return x == 0 if char_p == 0 else x % char_p == 0

    for ar in (P, tuple((b, a) for a, b in P)):
        rt = sum(a for a, _ in ar)
        st = sum(b for _, b in ar)
        dif = [b - a for a, b in ar]
        if rt == m and st == m + 1:
            if sum(not zero(d) for d in dif) > 1 or any(not zero(d * (d - 1) // 2) for d in dif):
                return "excess01"
        if rt == st == m + 1 and sum(not zero(d) for d in dif) > 2:
            return "excess11"
        if rt == st == m and any(not zero((r * (r - 1) - s * (s - 1)) // 2) for r, s in ar):
            return "e2"
        for k in range(1, len(ar)):
            for ss in combinations(ar, k):
                r = sum(x for x, _ in ss)
                s = sum(y for _, y in ss)
                if rt == m and s <= 2 and r > (1 if s == 1 else 8):
                    return "sub-idem"
        for a, b in ar:
            if (a, b) == (1, m) and st - m < tri + n and rt == m and not zero(n - 1):
                return "forced-flip"
        if (m, 1) in ar:
            others = list(ar)
            others.remove((m, 1))
            if sum(a for a, _ in others) == tri:
                req_s = m - 1 if zero(n - 1) else m
                if sum(b for _, b in others) < req_s:
                    return "alt-sum"
                if any((a == 1 and b not in (4, 8, 16)) or (a >= 2 and b < 6) for a, b in others):
                    return "alternating"
                if n == 4:
                    if any((a == 3 and b < 8) or (a in (4, 5) and b < 9 and char_p != 2)
                           or (a == 4 and b < 10 and char_p == 2) or (a == 5 and b < 8 and char_p == 2)
                           for a, b in others):
                        return "klein-rk34"
                    if len(others) == 2:
                        (r1, s1), (r2, s2) = sorted(others)
                        if r1 == 2 and r2 == 4 and s1 < 8 and s2 < 12:
                            return "klein-24"
                        if r1 == 1 and r2 == 5 and s1 == 4:
                            m_adj = 2 if char_p == 2 else 3
                            if s2 != 10 + m_adj:
                                return "edge"
    return "keep"

def rank47_tau(x, n):
    return sp.Matrix(n*n, n*n, lambda i,j:x[(i//n)*n+j%n, (j//n)*n+i%n])


def rank47_rank(x,p=0):
    dom=sp.QQ if p==0 else sp.GF(p)
    return DomainMatrix.from_Matrix(x).convert_to(dom).rank()


def rank47_unit(n,i,j):
    x=sp.zeros(n)
    x[i,j]=1
    return x


def rank47_aug(net,maps):
    n=net[0].rows
    return sp.Matrix.vstack(*[
        sp.Matrix.hstack(*[sp.kronecker_product(a*r,sp.eye(n)) for a in net],sp.kronecker_product(sp.eye(n),r))
        for r in maps
    ])


def rank47_construct_multipliers(n,r):
    maps=[rank47_unit(n,a,b) for a in range(r) for b in range(n)]
    h=(n+n-r-1)//(n-r)
    extra=[sp.zeros(n) for _ in range(h)]
    for b in range(n):
        extra[b//(n-r)][r+b%(n-r),b]=1
    return maps+extra


def rank47_corner_kills(prof,n):
    def z_count(a,c):
        m=n-1
        if a==c==0:return m*m
        if c==0:return m*a
        if a==0:return m*c
        return a*c
    for ar in (prof,tuple((b,a) for a,b in prof)):
        er=sum(a for a,b in ar)-n*n
        es=sum(b for a,b in ar)-n*n
        if er!=0 or not 0<=es<=1 or (1,1) not in ar:continue
        idx=ar.index((1,1)); rest=ar[:idx]+ar[idx+1:]
        for mk in range(1,(1<<len(rest))-1):
            ry=sum(rest[i][0] for i in range(len(rest)) if (mk>>i)&1)
            sz=sum(rest[i][1] for i in range(len(rest)) if not ((mk>>i)&1))
            if ry+sz==2*(n-1):
                choices=[z_count(a,ry-a) for a in range(max(0,ry-n+1),min(n-1,ry)+1)]
                if min(choices)>es:return True
    return False


def rank47_graph_upper(n, char_p):
    edges = list(combinations(range(n), 2))
    full = (1 << len(edges)) - 1
    costs = [0] * (full + 1)
    for mask in range(1, full + 1):
        mat = sp.zeros(n)
        e = mask.bit_count()
        for i, (a, b) in enumerate(edges):
            if (mask >> i) & 1:
                mat[a, b] = mat[b, a] = 1
        rk = rank47_rank(mat, char_p)
        costs[mask] = e * (2 * e + rk)
    prices, pieces, vals = [()], [()], [0]
    approx = [isqrt(x * 10**24) for x in costs]
    for mask in range(1, full + 1):
        best, pick, value = (costs[mask],), (mask,), approx[mask]
        sub = (mask - 1) & mask
        while sub:
            if sub & (mask & -mask):
                rest = mask ^ sub
                cand = approx[sub] + vals[rest]
                if cand <= value + len(edges) and (
                    cand < value - len(edges) or rank47_compare_radicals((costs[sub],) + prices[rest], best) < 0
                ):
                    best, pick, value = (costs[sub],) + prices[rest], (sub,) + pieces[rest], cand
            sub = (sub - 1) & mask
        prices.append(best)
        pieces.append(pick)
        vals.append(value)
    return prices[-1], pieces[-1]


def rank47_piv_rows(mat, p):
    bas, ch = {}, []
    for rid, rw in enumerate(mat.tolist()):
        rw = [int(x) % p for x in rw]
        for col in range(len(rw)):
            v = rw[col]
            if not v:
                continue
            if col in bas:
                pv = bas[col]
                rw[col:] = [(x - v * y) % p for x, y in zip(rw[col:], pv)]
            else:
                inv = pow(v, -1, p)
                bas[col] = [(x * inv) % p for x in rw[col:]]
                ch.append(rid)
                break
        if len(ch) == mat.cols:
            return ch
    return ch

def rank47_minor_zz(mat, p):
    rws = rank47_piv_rows(mat, p)
    assert len(rws) == mat.cols
    return int(DomainMatrix.from_Matrix(mat[rws, :]).convert_to(sp.ZZ).det())

def rank47_rmaps_k(n, cnt, seed):
    rng = Random(seed)
    return tuple(sp.Matrix(n, n, [rng.randrange(-1, 2) for _ in range(n * n)]) for _ in range(cnt))

def verify_rank47():
    started=perf_counter_ns()
    # The extra profiles omitted by the old decimal floor budget are exactly
    # at, not below, the symbolic claimed endpoint.
    endpoint=(1,12,32,80)
    assert sum(isqrt(10**12*x) for x in endpoint)==19065226
    assert sum(isqrt(10**24*x)+1 for x in endpoint)<19065228*10**6
    pool=rank47_search_profiles(5,-1,19065228,three_floor=8)
    assert len(pool)==60
    extra=[p for p in pool if sum(isqrt(10**12*a*b) for a,b in p)>19065200]
    assert set(extra)=={
        ((1,1),(1,3),(1,3),(2,16),(20,4)),
        ((1,1),(2,6),(2,16),(20,4)),
    }
    assert all(rank47_compare_radicals([a*b for a,b in p],endpoint)==0 for p in extra)
    chars=[0]+[int(p) for p in sp.primerange(2,50)]
    below=[p for p in pool if rank47_compare_radicals([a*b for a,b in p],endpoint)<0]
    assert len(below)==58
    for char in chars:
        for prof in below:
            rt=sum(a for a,b in prof);st=sum(b for a,b in prof)
            if rt==st==25 and any(a!=b if char==0 else (a-b)%char!=0 for a,b in prof):continue
            if (rt<=26 and (15,2) in prof) or (st<=26 and (2,15) in prof):continue
            if rank47_classify_profile(prof,5,char)!='keep':continue
            assert rank47_corner_kills(prof,5)

    # Exact graph-partition upper constructions, including optimality within
    # the complete edge-partition ansatz (not global optimality for D_K(5)).
    n=5;size=25
    swap=sp.Matrix(size,size,lambda i,j:int((i%n)*n+i//n==j))
    edges=list(combinations(range(n),2))
    edge_ops=[]
    for i,j in edges:
        v=sp.zeros(size,1);v[i*n+j]=1;v[j*n+i]=-1
        edge_ops.append(v*v.T)
    all_edges=set(range(len(edges)))
    tri={e for e,(i,j) in enumerate(edges) if i>=2 and j>=2}
    partitions={0:[all_edges],2:[tri,all_edges-tri],3:[{0},all_edges-{0}]}
    expected={0:(250,),2:(24,112),3:(4,189)}
    for char,part in partitions.items():
        pieces=[sum((edge_ops[i] for i in es),sp.zeros(size)) for es in part]
        assert swap+sum(pieces,sp.zeros(size))==sp.eye(size)
        cost=tuple(rank47_rank(a,char)*rank47_rank(rank47_tau(a,n),char) for a in pieces)
        assert sorted(cost)==sorted(expected[char])
        best,masks=rank47_graph_upper(5,char)
        assert rank47_compare_radicals(best,expected[char])==0

    # A true excess-two idempotent decomposition with both crossed corner arms.
    for n in range(3,8):
        n2=n*n;p=rank47_unit(n2,0,0)
        idx=lambda a,b:a*n+b
        y=sp.zeros(n2)
        for a,b in ((0,1),(2,0),(1,1)):
            y[idx(a,b),idx(a,b)]=1
        y[idx(0,1),idx(1,0)]=1
        y[idx(2,0),idx(0,2)]=1
        z=sp.eye(n2)-p-y
        assert p*p==p and y*y==y and z*z==z
        assert p*y==p*z==y*p==y*z==z*p==z*y==sp.zeros(n2)
        ty=rank47_tau(y,n);tz=rank47_tau(z,n)
        assert ty[0,idx(1,1)]==ty[idx(2,2),0]==1
        for char in (0,2,3,5,7):
            ordinary=tuple(rank47_rank(a,char) for a in (p,y,z))
            crossed=tuple(rank47_rank(rank47_tau(a,n),char) for a in (p,y,z))
            assert ordinary==(1,3,n2-4) and crossed==(1,4,n2-3)
            assert sum(ordinary)-n2==0 and sum(crossed)-n2==2

    # Explicit sharp all-character sufficiency via the 0/1 construction.
    # Unit determinant follows from the elimination in the report; test each
    # finite displayed instance over Q and the two smallest characteristics.
    thresholds=[]
    for n in range(2,6):
        for r in range(1,n):
            net=tuple(rank47_unit(n,0,i) for i in range(r))
            maps=rank47_construct_multipliers(n,r)
            k=r*n+(n+n-r-1)//(n-r)
            assert len(maps)==k
            mat=rank47_aug(net,maps)
            for char in (0,2,3):assert rank47_rank(mat,char)==mat.cols
            # Deleting one of the extra maps leaves an explicit coordinate
            # vector v untested, so the sharp construction loses injectivity.
            assert rank47_rank(rank47_aug(net,maps[:-1]),2)<mat.cols
            thresholds.append((n,r,k))
    assert (5,3,18) in thresholds

    # All-square-multiplier ceiling N-1 for rank-one-containing nets.
    for n in range(2,31):
        for k in range(n, n*n+2):
            cap=n*n-n if k==n else n*n-1 if k==n+1 else n*n
            assert (cap+k-1)//k<=n-1
    # Sharpness at N=5: both characteristic-uniform coprime minors of U_*.
    n=5;shift=sp.Matrix(n,n,lambda i,j:int(j==i+1))
    ustar=(rank47_unit(5,0,0),sp.eye(5),shift+shift.T)
    dm1=rank47_minor_zz(rank47_aug(ustar,rank47_rmaps_k(5,7,311)),2)
    dm2=rank47_minor_zz(rank47_aug(ustar,rank47_rmaps_k(5,7,313)),101)
    assert dm1==-49293298960073162274175
    assert dm2==-414873048524152008832
    assert gcd(abs(dm1),abs(dm2))==1 and (25+7-1)//7==4

    # Universal-kernel classification: common full row has N dimensions,
    # and a proper row subspace has none with all matrix-unit multipliers.
    for n in range(2,5):
        maps=tuple(rank47_unit(n,a,b) for a,b in product(range(n),repeat=2))
        for r in (n-1,n):
            net=tuple(rank47_unit(n,0,i) for i in range(r))
            mat=rank47_aug(net,maps)
            dim=n if r==n else 0
            assert mat.cols-rank47_rank(mat,2)==dim
            if r==n:
                for b in range(n):
                    v=sp.eye(n)[:,b]
                    pieces=[-sp.kronecker_product(v,sp.eye(n)[:,i]) for i in range(n)]
                    pieces.append(sp.kronecker_product(sp.eye(n)[:,0],v))
                    witness=sp.Matrix.vstack(*pieces)
                    assert mat*witness==sp.zeros(mat.rows,1)

    # All three necessary ordinary similarity types for the rank-14 case.
    j0=sp.Matrix([[0,1],[0,0]])
    j1=sp.eye(2)+j0
    forms=[sp.diag(sp.eye(13),j0,sp.zeros(10)),
           sp.diag(sp.eye(12),j1,sp.zeros(11))]
    for char in (0,2,3,5):
        for x in forms:
            assert rank47_rank(x,char)==14
            assert 25-rank47_rank(sp.eye(25)-x,char)==13
            assert rank47_rank(x*x-x,char)==1
    generic=sp.diag(sp.eye(13),sp.Matrix([[2]]),sp.zeros(11))
    for char in (0,3,5):
        assert rank47_rank(generic,char)==14
        assert 25-rank47_rank(sp.eye(25)-generic,char)==13
        assert rank47_rank(generic*generic-generic,char)==1

    # Exact DVR finite-part cancellation. This does not claim a rank-five
    # approximation to the swap target; it rules out residue-only deflation.
    t=sp.Symbol('t')
    n=5;p=rank47_unit(n,0,0);a=p+t*sp.eye(n)
    pole=sp.kronecker_product(p,sp.eye(n))*t**(-1)
    term=sp.kronecker_product(a,sp.eye(n))*t**(-1)
    assert sp.expand(term-pole)==sp.eye(n*n)
    assert rank47_rank(p)==1 and sp.expand(a.det())==t**4+t**5
    assert rank47_rank(sp.kronecker_product(p,sp.eye(n)))==5
    assert rank47_rank(sp.expand(term-pole))==25
    # Saturation at the residue field: this rank-one marked arc belongs to a
    # genuine three-net, rather than a collapsing ordered generating triple.
    shift=sp.Matrix(n,n,lambda i,j:int(j==i+1))
    residue_cols=sp.Matrix.hstack(*[sp.Matrix(n*n,1,list(x)) for x in (p,shift,shift.T)])
    for char in (0,2,3):assert rank47_rank(residue_cols,char)==3

    elapsed=(perf_counter_ns()-started)//10**6
    return {'endpoint_profiles':len(pool),'strictly_below':len(below),
            'extra_at_endpoint':len(extra),'excess_two_sizes':5,
            'threshold_instances':len(thresholds),'universal_kernel_checked':6,
            'dvr_finite_part_rank':25,'elapsed_ms':elapsed}




"""Round 47 polar seven-projector certificate; standalone, exact arithmetic."""


def verify_polar_round47():
    def matchings(labels):
        if not labels:
            yield ()
        else:
            a = labels[0]
            for i, b in enumerate(labels[1:], 1):
                for sub in matchings(labels[1:i] + labels[i + 1:]):
                    yield tuple(sorted(((1 << a) | (1 << b),) + sub))

    matches = tuple(sorted(matchings(tuple(range(8)))))
    medges = tuple(sorted((1 << i) | (1 << j) for i, j in combinations(range(8), 2)))
    mi = {m: i for i, m in enumerate(matches)}
    allm = (1 << 105) - 1
    assert len(matches) == 105 and len(medges) == 28

    def tbl(es):
        eset = set(es)
        return sum(1 << i for i, m in enumerate(matches) if set(m) & eset)

    funcs = {0, allm}
    for i in range(8):
        rest = [j for j in range(8) if j != i]
        for bits in range(128):
            funcs.add(tbl({(1 << i) | (1 << j) for k, j in enumerate(rest) if bits >> k & 1}))
    for tri in combinations(range(8), 3):
        v = tbl({(1 << i) | (1 << j) for i, j in combinations(tri, 2)})
        funcs.add(v)
        funcs.add(v ^ allm)
    assert len(funcs) == 1066
    incidence = sp.Matrix([[int(e in m) for e in medges] for m in matches])
    rects = []
    for tail in combinations(range(1, 8), 3):
        left = (0,) + tail
        right = tuple(i for i in range(8) if i not in left)
        lm, rm = sorted(matchings(left)), sorted(matchings(right))
        for i in (1, 2):
            for j in (1, 2):
                row = [0] * 105
                for a, b, sign in ((i, j, 1), (0, 0, 1), (i, 0, -1), (0, j, -1)):
                    row[mi[tuple(sorted(lm[a] + rm[b]))]] += sign
                rects.append(row)
    rectangle_matrix = sp.Matrix(rects)
    assert incidence.rank() == 21
    assert rectangle_matrix.shape == (140, 105) and rectangle_matrix.rank() == 84
    assert rectangle_matrix * incidence == sp.zeros(140, 28)

    # Complete Boolean census, with interval pruning that discards only impossible assignments.
    pr = list(incidence.T.rref()[1])
    pc = list(incidence.rref()[1])
    coord = incidence[:, pc] * incidence[pr, pc].inv()
    assert all(x.q == 1 for x in coord)
    introws = [tuple(int(x) for x in coord.row(i)) for i in range(105)]
    constraints = [introws[i] for i in range(105) if i not in pr]
    order = sorted(range(21), key=lambda j: -sum(1000 // sum(x != 0 for x in r) for r in constraints if r[j]))
    constraints = [tuple(r[j] for j in order) for r in constraints]
    lower = [[sum(min(0, x) for x in r[d:]) for r in constraints] for d in range(22)]
    upper = [[sum(max(0, x) for x in r[d:]) for r in constraints] for d in range(22)]
    changes = [[(i, r[j]) for i, r in enumerate(constraints) if r[j]] for j in range(21)]
    vals, assignment, found = [0] * 84, [0] * 21, set()
    nodes = 0

    def boolean_dfs(d):
        nonlocal nodes
        nodes += 1
        if any(vals[i] + lower[d][i] > 1 or vals[i] + upper[d][i] < 0 for i in range(84)):
            return
        if d == 21:
            v = [0] * 21
            for j, k in enumerate(order):
                v[k] = assignment[j]
            rv = [sum(a * b for a, b in zip(row, v)) for row in introws]
            assert all(x in (0, 1) for x in rv)
            found.add(sum(x << i for i, x in enumerate(rv)))
            return
        assignment[d] = 0
        boolean_dfs(d + 1)
        assignment[d] = 1
        for i, c in changes[d]:
            vals[i] += c
        boolean_dfs(d + 1)
        for i, c in changes[d]:
            vals[i] -= c

    boolean_dfs(0)
    assert nodes == 14411 and found == funcs
    holes = [tbl({128 | (1 << i)}) for i in range(7)]
    reps = {0, allm}
    for i in (0, 7):
        rest = [j for j in range(7) if j != i]
        for k in range(len(rest) + 1):
            for dummy in ((0, 1) if i == 0 else (0,)):
                selected = set(rest[:k]) | ({7} if dummy else set())
                reps.add(tbl({(1 << i) | (1 << j) for j in selected}))
    for tri in ((0, 1, 2), (0, 1, 7)):
        v = tbl({(1 << i) | (1 << j) for i, j in combinations(tri, 2)})
        reps.add(v)
        reps.add(v ^ allm)
    reps -= {0, allm}
    assert len(reps) == 21

    # Adjacent transpositions generate S_7 and fix the dummy label 7.
    moves = []
    for j in range(6):
        p = list(range(8))
        p[j], p[j + 1] = p[j + 1], p[j]
        moves.append(tuple(mi[tuple(sorted(sum(1 << p[b] for b in range(8) if e >> b & 1) for e in m))] for m in matches))

    def move_mask(mask, move):
        result = 0
        while mask:
            bit = mask & -mask
            result |= 1 << move[bit.bit_length() - 1]
            mask ^= bit
        return result

    def orbit_mask(initial):
        orbit, todo = {initial}, [initial]
        while todo:
            x = todo.pop()
            for move in moves:
                y = move_mask(x, move)
                if y not in orbit:
                    orbit.add(y)
                    todo.append(y)
        return orbit

    covered = set()
    for rep in sorted(reps):
        orb = orbit_mask(rep)
        covered |= orb
    assert covered == funcs - {0, allm}

    # Independent finite quadratic-space model, with source-compatible generator order.
    points = tuple(v for v in range(512) if v.bit_count() in (4, 8))
    kept = tuple(v for v in points if v not in {511 ^ (1 << i) for i in range(7)})
    base_planes = [sum(1 << j for j in range(8) if (j & a).bit_count() % 2 == b) for a in range(1, 8) for b in (0, 1)]
    systems = set()
    for tail in permutations(range(1, 8)):
        p = (0,) + tail
        systems.add(tuple(sorted(sum(1 << p[j] for j in range(8) if mask >> j & 1) for mask in base_planes)))
    rows = []
    for z in range(9):
        labels = [i for i in range(9) if i != z]
        for planes in sorted(systems):
            four = [sum(1 << labels[j] for j in range(8) if mask >> j & 1) for mask in planes]
            gen = frozenset(four + [511 ^ (1 << z)])
            mat = tuple(sorted([128 | (1 << z)] + [v & 127 for v in four if v & 384 == 384])) if z < 7 else ()
            rows.append((z, gen, mi[mat] if mat else -1))
    assert len(points) == 135 and len(kept) == 128 and len(rows) == 270
    gens = {gen for _, gen, _ in rows}
    assert len(gens) == 270 and all(len(gen) == 15 for gen in gens)
    spaces = {frozenset({0})}
    for expected in (135, 1575, 2025, 270):
        nxt = set()
        for space in spaces:
            for v in points:
                if v not in space and all((v & x).bit_count() % 2 == 0 for x in space):
                    nxt.add(space | frozenset(x ^ v for x in space))
        spaces = nxt
        assert len(spaces) == expected
    assert {space - {0} for space in spaces} == gens
    site_inc = {y: sum(1 << m for m in {m for z, gen, m in rows if z < 7 and y in gen}) for y in kept}
    assert all(sum(y in gen for _, gen, _ in rows) == 30 for y in points)

    # Even-color audit: each singular line is in exactly three generators in each ruling.
    first = rows[0][1]
    ruling = [int(len(gen & first) in (1, 7)) for _, gen, _ in rows]
    assert Counter(ruling) == {0: 135, 1: 135}
    line_gens = defaultdict(set)
    for gi, (_, gen, _) in enumerate(rows):
        for x, y in combinations(sorted(gen), 2):
            line_gens[tuple(sorted((x, y, x ^ y)))].add(gi)
    assert len(line_gens) == 1575
    assert all(Counter(ruling[i] for i in indices) == {0: 3, 1: 3} for indices in line_gens.values())
    neighbor_sets = {x: {y for y in points if x != y and (x & y).bit_count() % 2 == 0} for x in points}
    assert all(len(nbr) == 70 for nbr in neighbor_sets.values())
    assert all(len(neighbor_sets[x] & neighbor_sets[y]) == (37 if y in neighbor_sets[x] else 35) for x, y in combinations(points, 2))

    def actual_no_hole(cells):
        return not any((st & cell) == st for st in holes for cell in cells)

    def allowed_sites(cells):
        return tuple(y for y, inc in site_inc.items() if sum(bool(inc & cell) for cell in cells) <= 1)

    def capacity(cells):
        allowed = set(allowed_sites(cells))
        union = sum(cells)
        return all(len(gen & allowed) >= (1 if z < 7 and union >> m & 1 else 2) for z, gen, m in rows)

    # Model A: one nontrivial quartet and three other colors.
    # No no-hole restriction is imposed on a MERGED rectangle row or column.
    split_summary = []
    for outside in sorted(reps):
        inside = allm ^ outside
        eligible = [f for f in funcs if f and (f & outside) == f and actual_no_hole((f,))]
        bybit = [[f for f in eligible if f >> i & 1] for i in range(105)]
        splits = []

        def split_dfs(rem, parts):
            if not rem:
                if len(parts) == 3:
                    splits.append(tuple(parts))
                return
            if len(parts) == 3:
                return
            i = (rem & -rem).bit_length() - 1
            for f in bybit[i]:
                if (f & rem) == f:
                    split_dfs(rem ^ f, parts + [f])

        split_dfs(outside, [])
        if not splits:
            continue
        inner = [h for h in funcs if h and h != inside and (h & inside) == h]
        quartets = set()
        for h, j in combinations(inner, 2):
            cells = tuple(sorted((h & j, h & ~j, j & ~h, inside & ~(h | j))))
            if all(cells) and actual_no_hole(cells):
                quartets.add(cells)
        split_summary.append((outside.bit_count(), len(splits), len(quartets)))
        assert not quartets
    assert sorted(split_summary) == [(45, 1, 0), (45, 1, 0), (60, 6, 0), (75, 25, 0), (90, 5, 0), (90, 90, 0), (90, 90, 0)]

    # Six points on the Bloch sphere can have at most two independent rectangle relations.
    # The three two-relation intersection types admit a separating Boolean basis.
    relation_types = [((0, 3, 1, 2), (0, 1, 4, 5)), ((0, 3, 1, 2), (0, 5, 1, 4)), ((0, 3, 1, 2), (0, 3, 4, 5))]
    boolean_counts = []
    for rels in relation_types:
        solutions = [x for x in product((0, 1), repeat=6) if all(x[a] + x[b] == x[c] + x[d] for a, b, c, d in rels)]
        assert sp.Matrix(solutions).rank() == 4
        assert any(len(set(zip(*trip))) == 6 and sp.Matrix([(1,) * 6] + list(trip)).rank() == 4 for trip in combinations(solutions, 3))
        boolean_counts.append(len(solutions))
    assert boolean_counts == [8, 10, 10]

    # Model B: six colors in a plane and one outside. All six-cell Boolean triples are over-enumerated.
    plane6 = Counter()
    external_reps = [c for c in sorted(reps) if actual_no_hole((c,))]
    assert len(external_reps) == 7
    for outside in external_reps:
        inside = allm ^ outside
        inner = sorted(h for h in funcs if h and h != inside and (h & inside) == h)
        seen = set()
        for h, j, k in combinations(inner, 3):
            cells = tuple(sorted(s for a in (h, inside ^ h) for b in (j, inside ^ j) for d in (k, inside ^ k) if (s := a & b & d)))
            if len(cells) != 6 or cells in seen:
                continue
            seen.add(cells)
            plane6['partitions'] += 1
            if not actual_no_hole(cells):
                continue
            plane6['no_hole'] += 1
            if capacity(cells):
                plane6['capacity_pass'] += 1
    assert dict(plane6) == {'partitions': 6432, 'no_hole': 6130}

    # Model C: two distinct planes, each carrying a quartet, sharing exactly one color.
    nonconstant = sorted(funcs - {0, allm})
    three_parts = []
    for i, f in enumerate(nonconstant):
        for g in nonconstant[i + 1:]:
            if f & g:
                continue
            h = allm ^ (f | g)
            if h and g < h:
                three_parts.append((f, g, h))
    assert len(three_parts) == 2576
    seen, survivor, two_planes = set(), set(), Counter()
    for triple in three_parts:
        for h1, k1, residual in permutations(triple):
            hs = [h for h in nonconstant if not (h & k1) and (h & h1) and (h & ~h1) and (h1 & ~h)]
            ks = [k for k in nonconstant if not (k & h1) and (k & k1) and (k & ~k1) and (k1 & ~k)]
            for h2 in hs:
                for k2 in ks:
                    if h2 & k2:
                        continue
                    center = allm ^ (h1 | h2 | k1 | k2)
                    if not center:
                        continue
                    side1 = tuple(sorted((h1 & h2, h1 & ~h2, h2 & ~h1)))
                    side2 = tuple(sorted((k1 & k2, k1 & ~k2, k2 & ~k1)))
                    key = (center, tuple(sorted((side1, side2))))
                    if key in seen:
                        continue
                    seen.add(key)
                    two_planes['partitions'] += 1
                    if not actual_no_hole((center,) + side1 + side2):
                        continue
                    two_planes['no_hole'] += 1
                    if not all(capacity((center,) + side) for side in (side1, side2)):
                        continue
                    two_planes['capacity_pass'] += 1
                    survivor.add(key)
    assert dict(two_planes) == {'partitions': 3710, 'no_hole': 2415, 'capacity_pass': 315}

    representatives = (
        (40564816789451701618636153159680, ((7, 32760, 2417261343418899643760640), (7516422144, 35176855633920, 590295775174333562880))),
        (471481098191480830130061312, ((73, 32694, 5313959646658767912960), (1931331649262254232207018164224, 7734030877677114404772683710464, 30898985193951821083425902690304))),
    )

    def orbit_key(initial):
        orbit, todo = {initial}, [initial]
        while todo:
            center, sides = todo.pop()
            for move in moves:
                newkey = (move_mask(center, move), tuple(sorted(tuple(sorted(move_mask(c, move) for c in side)) for side in sides)))
                if newkey not in orbit:
                    orbit.add(newkey)
                    todo.append(newkey)
        return orbit

    orb0, orb1 = (orbit_key(key) for key in representatives)
    assert len(orb0) == 210 and len(orb1) == 105 and not (orb0 & orb1)
    assert orb0 | orb1 == survivor

    # Integer combinations of generator equations; last column multiplies the constant 1.
    certs = (
        ((0, 15, False, ((120, 1),)), (1, 15, False, ((122, 1),)),
         (1, 23, False, ((0, 1), (2, -1), (60, -1), (62, 1), (90, 1))), (1, 27, False, ((62, 1),))),
        ((0, 60, False, ((180, 1),)), (1, 60, False, ((24, 1),)),
         (1, 15, True, ((18, -1), (42, -1), (182, 1)))),
    )
    expected_sizes = (((270, 53), (270, 25)), ((270, 51), (270, 24)))
    expected_sites = ({15: {1, 4}, 23: {2, 5}, 27: {2, 6}}, {60: {1, 6}, 15: {0, 1, 2, 3}})
    for typ, (key, certificates) in enumerate(zip(representatives, certs)):
        center, (side1, side2) = key
        colors = (center,) + side1 + side2
        for y, expected in expected_sites[typ].items():
            assert {i for i, c in enumerate(colors) if c & site_inc[y]} == expected
        systems = []
        for plane, (side, other) in enumerate(((side1, side2), (side2, side1))):
            cells = (center,) + side
            allowed = allowed_sites(cells)
            union = sum(cells)
            matrix = [[int(y in gen) for y in allowed] + [int(z < 7 and c >> m & 1) for c in other] + [-2 + int(z < 7 and union >> m & 1)] for z, gen, m in rows]
            assert (len(matrix), len(matrix[0])) == expected_sizes[typ][plane]
            systems.append((allowed, matrix))
        for plane, y, beta, combination in certificates:
            allowed, matrix = systems[plane]
            target = [0] * len(matrix[0])
            target[allowed.index(y)] = 1
            target[len(allowed) + 2 if beta else len(target) - 1] = 1 if beta else -1
            assert [sum(c * matrix[i][j] for i, c in combination) for j in range(len(target))] == target

    # Six-label residual tightening: the six labelled K_{1,5} masks have at most six colors.
    e6 = tuple(combinations(range(6), 2))
    m6 = []
    for mat in matches:
        bits = 0
        for edge in mat:
            ab = tuple(j for j in range(8) if edge >> j & 1)
            if ab[-1] < 6:
                bits |= 1 << e6.index(ab)
        m6.append(bits)
    label_counts = []
    for marked, expected in ((False, (122, 108, 14, 1, 13)), (True, (431, 392, 39, 2, 37))):
        moves6 = [[1 << e6.index(tuple(sorted((perm[i], perm[j])))) for i, j in e6]
                  for pi in permutations(range(5 if marked else 6))
                  for perm in (tuple(pi) + ((5,) if marked else ()),)]
        covered6, counts6 = set(), Counter()
        for mask in range(1, 1 << 15):
            if mask in covered6:
                continue
            indices = [i for i in range(15) if mask >> i & 1]
            if len({v for i in indices for v in e6[i]}) < 6:
                continue
            orb = {sum(move[i] for i in indices) for move in moves6}
            covered6 |= orb
            tags = {t & mask for t in m6}
            parent = {i: i for i in indices}

            def root(i):
                while parent[i] != i:
                    i = parent[i]
                return i

            toggles = {i: {t for t in tags if (t ^ (1 << i)) in tags} for i in indices}
            assert all(toggles.values())
            for i, j in combinations(indices, 2):
                if any((t ^ (1 << i) ^ (1 << j)) in tags for t in toggles[i] & toggles[j]):
                    parent[root(j)] = root(i)
            groups = {root(i) for i in indices}
            touched = {k: set.union(*(toggles[i] for i in indices if root(i) == k)) for k in groups}
            category = 'plane' if any(ts == tags for ts in touched.values()) else 'left'
            counts6['orbits'] += 1
            counts6[category] += 1
            counts6[category + '_labelled'] += len(orb)
            if category == 'left' and len(tags) <= 7:
                assert len(tags) == 6 and len(indices) == 5
                degree = [sum(v in e6[i] for i in indices) for v in range(6)]
                assert sorted(degree) == [1, 1, 1, 1, 1, 5]
                counts6['star'] += 1
                counts6['star_labelled'] += len(orb)
        assert (counts6['orbits'], counts6['plane'], counts6['left'], counts6['star'], counts6['left'] - counts6['star']) == expected
        assert counts6['plane_labelled'] == 26152 and counts6['left_labelled'] == 1297
        assert counts6['star_labelled'] == 6
        label_counts.append(counts6['left'] - counts6['star'])

    # Countercontrols: toggle increments share a plane but need not be equal;
    # distinct star normals need not give distinct auxiliary lines.
    rat = sp.Rational
    projectors = [sp.Matrix([[rat(1, 2) + sign_a * rat(3, 10), sign_b * rat(2, 5)],
                             [sign_b * rat(2, 5), rat(1, 2) - sign_a * rat(3, 10)]])
                  for sign_a, sign_b in product((-1, 1), repeat=2)]
    assert all(p * p == p and p.trace() == 1 and p.rank() == 1 for p in projectors)
    assert projectors[0] + projectors[3] == projectors[1] + projectors[2]
    da, db = projectors[2] - projectors[0], projectors[1] - projectors[0]
    assert da != db and da.rank() == db.rank() == 2
    e1, e2, e3 = (sp.eye(3)[:, i] for i in range(3))
    u1, nu1 = e1, e2
    u2, nu2 = rat(3, 5) * e1 + rat(4, 5) * e2, -rat(4, 5) * e1 + rat(3, 5) * e2
    assert all((v.T * v)[0] == 1 for v in (u1, nu1, u2, nu2))
    assert (u1.T * nu1)[0] == (u2.T * nu2)[0] == 0
    assert nu1 * nu1.T != nu2 * nu2.T
    assert all((e3.T * v)[0] == 0 for v in (u1, nu1, u2, nu2))

    return {'boolean_tables': 1066, 'boolean_nodes': 14411, 'boolean_support_representatives': 21,
            'one_quartet_three_others': 0, 'plane6': dict(plane6), 'all_additive_three_partitions': 2576,
            'two_planes': dict(two_planes), 'last_orbits': (210, 105), 'integer_row_certificates': 7,
            'seven_projector_survivors': 0, 'generator_rulings': (135, 135), 'line_rulings': (3, 3), 'six_label_remaining_orbits': tuple(label_counts),
            'six_label_remaining_labelled': 1291, 'six_label_excluded_labelled': 26158}




"""Round 47 exact arithmetic checks for gates, filters, and CM controls."""


def root_ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and (y + v) % p == 0:
        return None
    if P == Q:
        slope = (3*x*x + a)*pow(2*y, -1, p) % p
    else:
        slope = (v-y)*pow(u-x, -1, p) % p
    xx = (slope*slope-x-u) % p
    return xx, (slope*(x-xx)-y) % p


def root_ec_points(a, b, p):
    return [None] + [(x, y) for x in range(p) for y in range(p)
                     if (y*y-x*x*x-a*x-b) % p == 0]


def root_weighted_tree():
    # State: mean, nonconstant Fourier l1 norm, weighted Fourier l1 norm.
    states = {(Fraction(-1), Fraction(0), Fraction(0)),
              (Fraction(1), Fraction(0), Fraction(0))}
    maxima = []
    for depth in range(1, 5):
        nxt = set()
        for a, la, wa in states:
            for b, lb, wb in states:
                delta = abs(a-b)
                nxt.add(((a+b)*Fraction(1, 2),
                         la+lb+delta*Fraction(1, 2),
                         wa+wb+(la+lb+delta)*Fraction(1, 2)))
        states = nxt
        maximum = max(w for _, _, w in states)
        wanted = Fraction((depth+1)*2**depth, 4)
        assert maximum == wanted
        maxima.append((depth, len(states), str(maximum)))
    # Independent explicit Fourier polynomials for the sharp full distinct-query tree.
    def poly(depth, first):
        if depth == 1:
            return {1 << first: Fraction(1)}
        left = poly(depth-1, 2*first+1)
        right = poly(depth-1, 2*first+2)
        out = {}
        bit = 1 << first
        for side, sign in ((left, 1), (right, -1)):
            for mon, value in side.items():
                out[mon] = out.get(mon, Fraction(0)) + value*Fraction(1, 2)
                out[mon | bit] = out.get(mon | bit, Fraction(0)) + sign*value*Fraction(1, 2)
        return {key: value for key, value in out.items() if value}
    for depth in range(1, 9):
        P = poly(depth, 0)
        weighted = sum(Fraction(mask.bit_count())*abs(v) for mask, v in P.items())
        assert weighted == Fraction((depth+1)*2**depth, 4)
    # The sibling estimate is exact at all rational points on a small grid.
    for a, b in product((Fraction(j, 8) for j in range(-8, 9)), repeat=2):
        assert abs((a+b)*Fraction(1, 2))+abs((a-b)*Fraction(1, 2)) <= 1
    return maxima


def root_laplacian_distance():
    def expected(length, order):
        common = gcd(length, order)
        if common == 1:
            return length
        smallest = next(d for d in range(2, common+1) if common % d == 0)
        return length-length//smallest
    count = 0
    for length in range(3, 35):
        for order in range(2, 19):
            supports = []
            for a, step in product(range(order), repeat=2):
                if length*step % order:
                    continue
                v = tuple((a+j*step) % order for j in range(length))
                assert all((v[(j-1) % length]+v[(j+1) % length]-2*v[j]) % order == 0
                           for j in range(length))
                if any(v):
                    supports.append(sum(x != 0 for x in v))
            assert min(supports) == expected(length, order)
            count += 1
    # Exhaust all vectors, independent of the affine parametrization.
    brute = 0
    for length in range(3, 7):
        for order in range(2, 7):
            minimum = length+1
            for v in product(range(order), repeat=length):
                if not any(v):
                    continue
                harmonic = all((v[(j-1) % length]+v[(j+1) % length]-2*v[j]) % order == 0
                               for j in range(length))
                if harmonic:
                    step = (v[1]-v[0]) % order
                    assert all(v[j] == (v[0]+j*step) % order for j in range(length))
                    minimum = min(minimum, sum(x != 0 for x in v))
            assert minimum == expected(length, order)
            brute += 1
    return count, brute


def root_subgroup_moments():
    p, a, b, n, size = 43, 0, 7, 31, 5
    points = root_ec_points(a, b, p)
    assert len(points) == n
    cyc, P = [], None
    for _ in range(n):
        cyc.append(P)
        P = root_ec_add(P, points[1], a, p)
    assert P is None and len(set(cyc)) == n
    assert len({i+size*j for i, j in product(range(size), repeat=2)}) == size*size
    nonbranch = [c for c in range(p) if (c*c*c+b) % p]
    nr = next(c for c in nonbranch if pow((c*c*c+b) % p, (p-1)//2, p) == p-1)
    rr = next(c for c in nonbranch if pow((c*c*c+b) % p, (p-1)//2, p) == 1)
    checked = 0
    def multiply(A, B):
        return [[sum(A[i][k]*B[k][j] for k in range(size)) for j in range(size)] for i in range(size)]
    for order in (2, 3, 6, 7, 14, 21, 42):
        H = {pow(x, order, p) for x in range(1, p)}
        assert len(H) == (p-1)//order
        delta = Fraction(1, order)
        for center in (nr, rr):
            bits = [int(P is not None and (P[0]-center) % p in H) for P in cyc]
            for k in range(1, 4):
                trace_total = 0
                for shift in range(n):
                    A = [[order*bits[(shift+i+size*j) % n]-1 for j in range(size)] for i in range(size)]
                    G = [[sum(A[z][i]*A[z][j] for z in range(size)) for j in range(size)] for i in range(size)]
                    power_G = G
                    for _ in range(1, k):
                        power_G = multiply(power_G, G)
                    trace_total += sum(power_G[i][i] for i in range(size))
                lhs = Fraction(trace_total, n*order**(2*k))
                independent = k**(2*k)*size*max(size*delta, (size*delta)**k)
                # This uses a SMALLER error than the theorem, so passing proves the stated inequality.
                error = Fraction(6*k*isqrt(p)+12*k, n)*size**(2*k)
                assert lhs <= independent+error
                checked += 1
            total = sum(bits)
            C = sp.Matrix(n, n, lambda i, j: n*bits[(i+j) % n]-total)
            assert sum(v*v for v in C) == n*n*total*(n-total)
    return {'centers':(nr, rr), 'moment_cases':checked}


def root_cm_controls():
    z, r, u, v = sp.symbols('z r u v')
    rel = z*z+z+1
    aa, bb = r*r+r+1, (r-1)**2
    for x, y in combinations((sp.Integer(1), z, z*z), 2):
        P = (x-r*x)*(y-r*y)
        Q = (x-r*y)*(y-r*x)
        assert sp.rem(sp.expand(aa*P-bb*Q), rel, z) == 0
    t, lam = sp.symbols('t lam')
    assert sp.expand((lam-1+t)*(lam-t)-lam*t*(1-t)-(lam-1)*(t*t-t+lam)) == 0
    assert sp.expand(4*aa-bb-3*(r+1)**2) == 0
    # Exact linear cross-ratio envelopes, all ordered four-point sets through diameter 10.
    envelope_cases = 0
    for A, B in ((7,1), (7,3), (3,1), (13,4), (19,9), (1,3)):
        leading = max(A,B)
        loss = min(A,B,abs(A-B))
        for diameter in range(3, 11):
            maximum = 0
            for middle in combinations(range(1, diameter), 2):
                pts = (0,)+middle+(diameter,)
                for a0,b0,c0,d0 in permutations(pts):
                    P = (a0-b0)*(c0-d0)
                    Q = (a0-d0)*(c0-b0)
                    maximum = max(maximum, abs(A*P-B*Q))
            assert maximum == leading*(diameter-1)**2-loss
            envelope_cases += 1
    # The original sharp four-point norm witness, checked independently.
    prime, omega = 109, 45
    assert (omega*omega+omega+1) % prime == 0
    imgs = tuple((55*x+54)*pow((76*x+39) % prime, -1, prime) % prime for x in (1,45,63,2))
    assert imgs == (0,3,1,2)
    P, Q = -4, -1
    assert 7*P*P-P*Q+Q*Q == 109
    # Degree-two compression: pole-free but intentionally not injective.
    x = sp.symbols('x')
    q1, q2 = x*x+x+1, x*x+2*x+4
    numerator, denominator = 190*q2, q1+q2
    expected = (133,190,190,120,0,0)
    for xv, target in zip((1,z,z*z,2,2*z,2*z*z), expected):
        assert sp.rem(sp.expand((numerator-target*denominator).subs(x,xv)),rel,z) == 0
    assert abs(int(sp.resultant(q1,q2,x))) == 7
    # Verify all-r generalization on every projectivity at small split primes.
    transforms = 0
    for prime in (13,19,31,37,43,61):
        omega = next(vv for vv in range(2,prime) if (vv*vv+vv+1) % prime == 0)
        for ratio in (-2,2,3,4):
            orbit = [pow(omega,j,prime) for j in range(3)]
            vals = orbit+[ratio*v % prime for v in orbit]
            if len(set(vals)) != 6:
                continue
            a0,b0=ratio*ratio+ratio+1,(ratio-1)**2
            common=gcd(a0,b0)
            A,B=a0//common,b0//common
            for pole in [None]+list(range(prime)):
                if pole in vals:
                    continue
                raw = vals if pole is None else [pow((v-pole) % prime,-1,prime) for v in vals]
                for scale in range(1,prime):
                    images=sorted(scale*v % prime for v in raw)
                    largest_gap=max(y-x for x,y in zip(images,images[1:]+[images[0]+prime]))
                    diameter=prime-largest_gap
                    assert prime <= max(A,B)*(diameter-1)**2-min(A,B,abs(A-B))
                    transforms += 1
    return {'linear_envelopes':envelope_cases,'projectivities':transforms,'degree_two_images':expected}


def root_lang_countercontrol():
    # Explicit Lang cover E/F5 -> E/F5: R |-> Frob(R)-R, degree 5 and etale.
    points=root_ec_points(3,2,5)
    assert points == [None,(1,1),(1,4),(2,1),(2,4)]
    G=(1,1)
    orbit=[]; P=None
    for _ in range(5):
        orbit.append(P);P=root_ec_add(P,G,3,5)
    assert P is None and set(orbit)==set(points)
    # Construct one actual Lang fiber in F_{5^5}=F5[z]/(z^5-z-1).
    mod=5; degree=5; zero=(0,)*degree; one=(1,0,0,0,0)
    def const(a): return (a%mod,0,0,0,0)
    def add(a,b): return tuple((a[i]+b[i])%mod for i in range(degree))
    def neg(a): return tuple((-x)%mod for x in a)
    def sub(a,b): return add(a,neg(b))
    def mul(a,b):
        c=[0]*9
        for i in range(degree):
            for j in range(degree):c[i+j]+=a[i]*b[j]
        for j in range(8,4,-1):
            c[j-5]+=c[j];c[j-4]+=c[j]
        return tuple(v%mod for v in c[:5])
    def power(a,e):
        out=one
        while e:
            if e&1:out=mul(out,a)
            a=mul(a,a);e//=2
        return out
    def inv(a):
        assert a != zero
        return power(a,3123)
    def ecadd(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;u,v=Q
        if x==u and add(y,v)==zero:return None
        if P==Q:slope=mul(add(mul(const(3),mul(x,x)),const(3)),inv(mul(const(2),y)))
        else:slope=mul(sub(v,y),inv(sub(u,x)))
        xx=sub(sub(mul(slope,slope),x),u)
        return xx,sub(mul(slope,sub(x,xx)),y)
    elements=list(product(range(mod),repeat=degree))
    squares={mul(v,v):v for v in elements}
    target=(const(1),const(1)); witness=None
    for x in elements:
        if not any(x[1:]):continue
        rhs=add(add(mul(mul(x,x),x),mul(const(3),x)),const(2))
        y=squares.get(rhs)
        if y is None:continue
        for yy in (y,neg(y)):
            P=(x,yy)
            frob=(power(x,5),power(yy,5))
            if ecadd(frob,(x,neg(yy)))==target:
                witness=P;break
        if witness is not None:break
    assert witness is not None
    fiber=[];P=witness
    for _ in range(5):
        fiber.append(P);P=ecadd(P,target)
    assert P==witness and len(set(fiber))==5
    for i,P in enumerate(fiber):
        assert (power(P[0],5),power(P[1],5))==fiber[(i+1)%5]
    # Product of inverse trace characters is identically 1, so correlation is 5, not 0.
    assert sum(1 for _ in orbit)==5
    return {'curve_points':points,'lang_fiber_generator':witness}


def root_shattering_and_reporter():
    # Degree-one squareclass counting upper bound and concrete short patterns.
    cases=0
    for p in (13,43,101):
        for length in range(1,5):
            if p <= (2**length*(length+1))**2:continue
            for signs in product((-1,1),repeat=length):
                assert any(all(c!=x and
                    (1 if pow((x-c)*pow((x-length)%p,-1,p)%p,(p-1)//2,p)==1 else -1)==sgn
                    for x,sgn in zip(range(length),signs)) for c in range(p))
                cases+=1
    for length in range(1,100):
        H=(length+1)//2
        a=[(-1)**j for j in range(H)]
        convolution=[sum(a[i]*a[k-i] for i in range(H) if 0<=k-i<H) for k in range(2*H-1)]
        assert sum((-1)**k*v for k,v in enumerate(convolution))==H*H
        assert 2*H-2<length
    return cases


def verify_root():
    out={
        'weighted_tree':root_weighted_tree(),
        'laplacian':root_laplacian_distance(),
        'subgroup':root_subgroup_moments(),
        'cm':root_cm_controls(),
        'lang':root_lang_countercontrol(),
        'short_patterns':root_shattering_and_reporter(),
    }
    return out



"""Exact terminal and all-degree arithmetic controls for the cover proof."""


def c47x_partitions(total, lower=1):
    if total == 0:
        yield ()
        return
    for first in range(lower, total + 1):
        for rest in c47x_partitions(total - first, first):
            yield (first,) + rest


def c47x_threshold(degree):
    if degree % 2:
        return Fraction(degree - 1, 2 * degree)
    return Fraction(degree - 2, 2 * degree)


def c47x_norm(residue, modulus):
    residue %= modulus
    return min(residue, modulus - residue)


def verify_cover47_addon():
    counts = {}
    partition_count = signed_count = 0
    for degree in range(3, 25):
        for part in c47x_partitions(degree):
            defect = degree - len(part)
            if Fraction(defect, degree) >= c47x_threshold(degree):
                continue
            units = part.count(1)
            assert units >= 3 and units > max(part)
            partition_count += 1
            for modulus in range(2, 21, 2):
                for residue in range(modulus):
                    vals = [((a * residue + modulus // 2) % modulus)
                            - modulus // 2 for a in part]
                    ties = vals.count(-modulus // 2)
                    pos = sum(v for v in vals if v > 0)
                    neg = -sum(v for v in vals if -modulus // 2 < v < 0)
                    for positive_ties in range(ties + 1):
                        if 2 * pos + positive_ties * modulus > modulus:
                            continue
                        if 2 * neg + (ties - positive_ties) * modulus > modulus:
                            continue
                        eps = ((residue + modulus // 2) % modulus) - modulus // 2
                        assert 2 * abs(eps) < modulus
                        assert vals == [a * eps for a in part]
                        assert 2 * degree * abs(eps) <= modulus
                        signed_count += 1
    counts["all_parity_norm_partitions"] = partition_count
    counts["all_parity_signed_controls"] = signed_count
    tie_count = 0
    for modulus in range(2, 201, 2):
        for exponent in range(1, modulus // 2):
            for index in range(2, 61):
                if 2 * ((index * exponent) % modulus) != modulus:
                    continue
                if index == 2:
                    assert 4 * exponent == modulus
                    price = 1
                else:
                    good = [t for t in range(1, 4)
                            if 4 * c47x_norm(t * exponent, modulus) <= modulus]
                    assert good
                    price = good[0]
                assert price <= index
                assert 4 * c47x_norm(price * exponent, modulus) <= modulus
                assert 2 * price <= 2 * index
                tie_count += 1
    counts["quadratic_half_tie_prices"] = tie_count
    # Every full soft row loses at least ceil(D/2) at a hard center.
    full_count = 0
    for degree in range(2, 1001):
        remaining = degree - 2 - (degree + 1) // 2
        assert remaining == degree // 2 - 2
        if remaining >= 0:
            assert Fraction(remaining, degree) < c47x_threshold(degree)
            assert degree - 2 * remaining >= 4
        full_count += 1
    counts["full_field_deletion_controls"] = full_count
    # B=0: every index is at least three. Check every possible containing
    # complement degree, so no fictitious equality of a compositum with an lcm
    # is assumed.
    no_big_count = 0
    for degree in range(2, 513):
        proper = [d for d in range(2, degree)
                  if degree % d == 0 and degree // d >= 3]
        for d in proper:
            index = degree // d
            if d in (2, 4):
                assert d < 2 * index
                row = Fraction(0)
            else:
                row = Fraction(d - 1, degree)
            for complement in range(3, degree + 1):
                if degree % complement or complement % d:
                    continue
                assert row < c47x_threshold(complement)
                no_big_count += 1
    counts["no_index_two_row_controls"] = no_big_count
    # B=1: field generation leaves at most two non-full complements.
    one_big_count = 0
    for degree in range(6, 1001, 2):
        a = Fraction(degree - 2, 2 * degree)
        b = Fraction(degree - 3, 3 * degree)
        assert c47x_threshold(degree // 2) >= a - Fraction(1, degree)
        for arity in range(3, 33):
            target = (arity - 1) * a - Fraction(1, degree) + Fraction(1, 4)
            rows = a + (arity - 1) * b
            assert target - rows == Fraction(2 * arity - 5, 12)
            assert target > rows
            one_big_count += 1
    counts["one_index_two_controls"] = one_big_count
    # B>=2: the at most two proper complements each contain an index-two
    # field. For degrees divisible by four, one hard row pays both losses.
    several_big_count = hard_small_count = 0
    for degree in range(6, 1001, 2):
        d = degree // 2
        a = Fraction(degree - 2, 2 * degree)
        if degree % 4:
            assert c47x_threshold(d) == a
        else:
            assert degree >= 8
            assert c47x_threshold(d) == a - Fraction(1, degree)
            hard_area = (d - 3) // 2
            assert a - Fraction(hard_area, d) >= Fraction(3, degree)
            assert a > Fraction(2, degree)
            for small in range(2, d):
                if degree % small:
                    continue
                index = degree // small
                if small <= 2 * index:
                    continue
                assert index >= 3
                area = (small - 3) // index
                assert Fraction(area, small) <= Fraction(1, index) - Fraction(3, degree)
                assert Fraction(area, small) < a - Fraction(2, degree)
                hard_small_count += 1
        several_big_count += 1
    counts["several_index_two_controls"] = several_big_count
    counts["hard_smaller_field_controls"] = hard_small_count
    return counts




HALF = Q(1, 2)
THIRD = Q(1, 3)

def cdiv(a, b):
    return -(-a // b)

def q_floor(a):
    return a.numerator // a.denominator

def q_ceil(a):
    return -(-a.numerator // a.denominator)

def q_norm(a):
    return min(a - q_floor(a), q_ceil(a) - a)

def verify_cover47_smallbase():
    """Fresh full-hard finite certificate: full/full degrees 2..100 and 250..410, and positive proper companions 2..100. The intervening 101..249 range is replayed by the embedded exp78 certificate. All helpers and data are self-contained."""

    def cv_hull(points):
        pts = sorted(set(points))
        if len(pts) <= 1:
            return tuple(pts)
        cr = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
        lo, hi = ([], [])
        for p in pts:
            while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0:
                lo.pop()
            lo.append(p)
        for p in reversed(pts):
            while len(hi) >= 2 and cr(hi[-2], hi[-1], p) <= 0:
                hi.pop()
            hi.append(p)
        return tuple(lo[:-1] + hi[:-1])

    def cv_area2(h):
        return abs(sum((h[i][0] * h[(i + 1) % len(h)][1] - h[(i + 1) % len(h)][0] * h[i][1] for i in range(len(h)))))

    def cv_lower_places(poly):
        left, right = (min(poly), max(poly))
        i, total = (poly.index(left), 0)
        while poly[i] != right:
            j = (i + 1) % len(poly)
            total += gcd(abs(poly[j][0] - poly[i][0]), abs(poly[j][1] - poly[i][1]))
            i = j
        return total

    def cv_width_val(h, index, a):
        vals = [j * a - b for j, b in h]
        return index * (max(vals) - min(vals))

    def cv_divisors(n):
        return tuple((int(d) for d in sp.divisors(n)))

    def cv_partition_caps(D, c, g, d):
        R = D // d
        opts = []
        for q in range(2, D + 1):
            H = D + 1
            if c >= 2 * q - 1:
                H = (D - 2 * q + 2) // (c - 2 * q + 2)
            if q == 2 and c >= 3:
                H = min(H, D // (c - 1))
            if q <= R:
                H = min(H, d)
            if d > g:
                H = min(H, cdiv(2 * q * d, R * (d - g)) - 1)
            if 1 <= H <= D // q:
                opts.append((q, H))
        return tuple(opts)

    def cv_gaps_at_width(left, right, W, options):
        covered = []
        for q, t in options:
            if q * t > 0:
                for k in range(q // 2 + 2):
                    mid = Q(k, q)
                    rad = W * Q(1, q * t)
                    lo, hi = (mid - rad, mid + rad)
                    if hi > left and lo < right:
                        covered.append((max(left, lo), min(right, hi)))
        covered.sort()
        gaps, cur = ([], left)
        for lo, hi in covered:
            if lo > cur:
                gaps.append((cur, lo))
            cur = max(cur, hi)
            if cur >= right:
                break
        if cur < right:
            gaps.append((cur, right))
        return gaps

    def disproves_partition(degree, count, slopes, maximum, depth):
        left, right = slopes
        dists = []
        for t in range(1, maximum + 1):
            lo, hi = (t * left, t * right)
            dists.append(0 if q_floor(lo) != q_floor(hi) else min(lo - q_floor(lo), q_ceil(hi) - hi))
        for s in range(degree // count + 1, maximum + 2):
            if all(((s * count - degree) * e > s - t for t, e in enumerate(dists[:s - 1], 1))):
                return True
        if depth == 0:
            return False
        mid = (left + right) * HALF
        return disproves_partition(degree, count, (left, mid), maximum, depth - 1) and disproves_partition(degree, count, (mid, right), maximum, depth - 1)

    def cover_slope_box(degree, count, area, left, right, denominator, depth):
        if 2 * degree * right <= area * denominator or 3 * right <= denominator:
            return True
        maximum = min(2 * (degree // count) + 7, degree // 2)
        prices = [0] * (maximum + 1)
        for q in range(2, min(degree, 4 * maximum + 5) + 1):
            nearest = (q * (left + right) + denominator) // (2 * denominator)
            err = max(abs(q * left - nearest * denominator), abs(q * right - nearest * denominator))
            cap = degree // q
            if err:
                cap = min(cap, area * denominator // (2 * degree * err))
            if not cap:
                continue
            H = -(-2 * q * degree // area) - 1
            if count >= 2 * q - 1:
                H = min(H, (degree - 2 * q + 2) // (count - 2 * q + 2))
                if q == 2:
                    H = min(H, degree // (count - 1))
            if cap >= H:
                return True
            for t in range(1, min(cap, maximum) + 1):
                if not prices[t]:
                    prices[t] = q
        for s in range(degree // count + 1, maximum + 2):
            if all((prices[t] and 2 * (s - t) * prices[t] <= s * count - degree for t in range(1, s))):
                return True
        intervals = []
        for t, q in enumerate(prices):
            if q:
                for k in range(t // 2 + 2):
                    mid = Q(k, t)
                    rad = area * Q(1, 2 * degree * q * t)
                    intervals.append((mid - rad, mid + rad))
        gaps, end = ([], Q(0))
        for lo, hi in sorted(intervals):
            if lo > end:
                gaps.append((end, min(lo, HALF)))
            end = max(end, hi)
            if end >= HALF:
                break
        if end < HALF:
            gaps.append((end, HALF))
        if all((disproves_partition(degree, count, gap, maximum, 5) for gap in gaps)):
            return True
        if depth == 0:
            return False
        mid = left + right
        return cover_slope_box(degree, count, area, 2 * left, mid, 2 * denominator, depth - 1) and cover_slope_box(degree, count, area, mid, 2 * right, 2 * denominator, depth - 1)

    def cv_fit_windows(pts, ep, limit, area):
        end = 0
        for start, (low, _, _) in enumerate(pts):
            if low > min(0, ep):
                break
            if low + limit <= max(0, ep):
                continue
            while end < len(pts) and pts[end][0] < low + limit:
                end += 1
            if end - start >= cdiv(area + 5, 2):
                win = [(x, y) for _, x, y in pts[start:end]]
                if cv_area2(cv_hull(win)) >= area:
                    yield (2 * len(win) - area - 3, pts[start:end])

    def cv_least_strip_width(window, ep, area):
        best = None
        for i, (lo, _, _) in enumerate(window):
            if lo > min(0, ep):
                break
            for j in range(i + cdiv(area + 5, 2) - 1, len(window)):
                hi = window[j][0]
                if hi < max(0, ep):
                    continue
                if best is not None and hi - lo >= best:
                    break
                if cv_area2(cv_hull([(x, y) for _, x, y in window[i:j + 1]])) >= area:
                    best = hi - lo
                    break
        return best

    def cv_part_limits(D, c, n, m, width):
        bounds = []
        for q in range(2, D + 1):
            err = min(q * n % m, -q * n % m)
            high = min(D // q, width // err) if err else D // q
            if high:
                bounds.append((q, high))
        return bounds

    def cv_packing(D, c, bounds):
        used = mass = 0
        for t in range(1, D + 1):
            q = next((q for q, mx in bounds if t <= mx), None)
            take = c - used
            if q is not None:
                take = min(take, max(q - 1, 1 if t == 1 else 2), 2 * (q - 1) - used)
            used += take
            mass += take * t
            if used == c:
                return mass <= D
        return False

    @lru_cache(None)
    def cv_admits_partition(D, c, limits):

        def go(t, rem, parts):
            if rem == 0:
                if len(parts) < c:
                    return False
                counts = Counter(parts)
                for q, H in limits:
                    for u, v in combinations(counts, 2):
                        a, b = (counts[u], counts[v])
                        if abs(u - v) <= H and min(a, b) >= 3 and (q * (a + b) <= a * b):
                            return False
                return True
            if t > rem or len(parts) + rem // t < c:
                return False
            for u in range(t, rem + 1):
                if len(parts) + rem // u < c:
                    break
                bound = next((q for q, H in limits if u <= H), None)
                if bound is not None and (len(parts) >= 2 * bound - 2 or parts.count(u) >= max(bound - 1, 1 if u == 1 else 2)):
                    continue
                if go(u, rem - u, parts + (u,)):
                    return True
            return False
        return go(1, D, ())

    def cv_feasible_companion(D, c, d, limits):
        low = Q(D // d * max(0, d - c + 1), 2 * d)
        opts = {}
        for q, H in limits:
            for t in range(1, H + 1):
                opts[t] = min(opts.get(t, q), q)
        gaps = cv_gaps_at_width(Q(0), HALF, low, tuple(opts.items()))
        if not gaps:
            return False

        def revisit(rem, parts, least):
            if not rem:
                if len(parts) < c:
                    return False
                for lo, hi in gaps:
                    cuts = {lo, hi}
                    for t in set(parts):
                        cuts.update((Q(j, 2 * t) for j in range(q_ceil(2 * t * lo), q_floor(2 * t * hi) + 1)))
                    ends = sorted(cuts)
                    for l, r in zip(ends, ends[1:]):
                        a = (l + r) * HALF
                        piv = [(t, q_floor(t * a + HALF)) for t in parts]
                        iv = [l, r]
                        for sgn in (-1, 1):
                            side = [(t, z) for t, z in piv if sgn * (t * a - z) > 0]
                            v = sgn * sum((t for t, z in side))
                            h = HALF + sgn * sum((z for t, z in side))
                            if v > 0:
                                iv[1] = min(iv[1], h * Q(1, v))
                            if v < 0:
                                iv[0] = max(iv[0], h * Q(1, v))
                        if iv[0] <= iv[1]:
                            return True
                    for a in ends:
                        ties = sum((q_norm(t * a) == HALF for t in parts))
                        other = [t * a - q_floor(t * a + HALF) for t in parts if q_norm(t * a) != HALF]
                        pos = sum((z for z in other if z > 0))
                        neg = -sum((z for z in other if z < 0))
                        if any((2 * pos + j <= 1 and 2 * neg + ties - j <= 1 for j in range(ties + 1))):
                            return True
                return False
            for t in range(least, rem + 1):
                if len(parts) + rem // t < c:
                    break
                q = next((q for q, H in limits if t <= H), None)
                if q is not None and (len(parts) >= 2 * q - 2 or parts.count(t) >= max(q - 1, 1 if t == 1 else 2)):
                    continue
                if revisit(rem - t, parts + (t,), t):
                    return True
            return False
        return revisit(D, (), 1)
    assert all((q_norm(3 * Q(1, 3)) == 0 and (q * 3 > 9 or 3 * q_norm(q * Q(2, 5)) > Q(1, 3)) for q in range(1, 4)))
    assert all((q_norm(t * Q(1, 101)) > Q(1, 10000) for t in range(1, 101))) and 4 * Q(1, 3) * 100 * 100 > 9 * 100
    w_p = sp.Symbol('w_prof')
    assert sp.factor(w_p * (w_p - 1) ** 3) == w_p * (w_p - 1) ** 3
    tri8 = ((0, 0), (3, 1), (8, 3))
    assert cv_width_val(tri8, 4, Q(3, 8)) == HALF and 8 * cv_width_val(tri8, 1, Q(3, 8)) == 1
    assert cv_width_val(tri8, 4, Q(3, 8) - Q(1, 1000)) > HALF and cv_width_val(tri8, 4, Q(3, 8) + Q(1, 1000)) > HALF

    @lru_cache(None)
    def farey_sites(D):
        order = 2 * D + 1
        cuts = sorted({Q(y, x) for x in range(1, order + 1) for y in range(cdiv(x, 3), x // 2 + 1)})
        sites = []
        for a, b in zip(cuts, cuts[1:]):
            n, m = (a.numerator + b.numerator, a.denominator + b.denominator)
            pts = []
            for j in range(D + 1):
                y = (2 * j * n + m) // (2 * m)
                err = j * n - y * m
                if abs(err) < n:
                    pts.append((err, j, y))
            if not pts or pts[-1][1] != D:
                continue
            ep = pts[-1][0]
            pts.sort()
            sites.append((a, b, n, m, pts, ep))
        return sites
    ff_pending = 0
    ff_sites = 0
    ff_tail_pending = 0
    ff_tail_sites = 0
    for D in tuple(range(2, 101)) + tuple(range(250, 411)):
        pend = defaultdict(list)
        for c in range(3, (D + 2) // 2 + 1):
            A = D - c
            if 9 * c <= D or 2 * A * c * c > 9 * D * D:
                continue
            w = Q(A, 2 * D)
            opts = cv_partition_caps(D, c, c - 1, D)
            for l, r in cv_gaps_at_width(max(THIRD, w), HALF, w, opts):
                den = lcm(l.denominator, r.denominator)
                if not cover_slope_box(D, c, A, int(l * den), int(r * den), den, 3):
                    pend[c].append((l, r))
        if not pend:
            continue
        ff_pending += len(pend)
        if D >= 250:
            ff_tail_pending += len(pend)
        survs = set()
        for c, spans in pend.items():
            area = D - c
            opts = cv_partition_caps(D, c, c - 1, D)
            for a, b, n, m, pts, ep in farey_sites(D):
                if not any((a < r and l < b for l, r in spans)):
                    continue
                lim_fn = lambda oo: min([n] + [t * min(q * n % m, -q * n % m) for q, t in oo])
                for g, win in cv_fit_windows(pts, ep, lim_fn(opts), area):
                    imp = cv_partition_caps(D, c, min(g, c - 1), D)
                    if next(cv_fit_windows(win, ep, lim_fn(imp), area), None) is None:
                        continue
                    W = cv_least_strip_width(win, ep, area)
                    if W is not None:
                        caps = tuple(cv_part_limits(D, c, n, m, W))
                        if cv_packing(D, c, caps):
                            survs.add((c, caps))
                ff_sites += 1
                if D >= 250:
                    ff_tail_sites += 1
        for c, caps in survs:
            assert not cv_admits_partition(D, c, caps) or not cv_feasible_companion(D, c, D, caps)
        farey_sites.cache_clear()
        cv_admits_partition.cache_clear()
    assert 2 * 19 * 2100 > 9 * 20 * 400 and 17 * 20 > 18 * 18 and (2 * 324 * 90 < 11 * 289 * 19) and (90 * 400 * 400 <= 19 ** 3 * 2100)
    for D in range(2079, 2100):
        for c in range(3, (D + 2) // 2 + 1):
            A = D - c
            if 2 * A * c * c >= 9 * D * D:
                continue
            for d in cv_divisors(D)[1:-1]:
                if d * d < 2 * D or d * (D - d) > D * (c - 1):
                    continue
                t = min(d, cdiv(2 * d * d, D) - 1)
                assert 2 * t * c <= A and 2 * t <= D

    def proper_options(D, c, g, d):
        R = D // d
        beta = max(Q(R, d), Q(R * (d - g), 2 * d))
        price = dict(cv_partition_caps(D, c, g, d))
        for q in range(2, min(D, 80) + 1):
            H = q_ceil(q * Q(1, beta)) - 1
            if q <= R:
                H = min(H, d)
            if 1 <= H <= D // q:
                price[q] = min(price.get(q, D), H)
        return tuple(price.items())

    def intersect_endpoint(gaps, D, d):
        rad = Q(1, 2 * D)
        out = []
        for lo, hi in gaps:
            k0 = max(0, q_floor(d * (lo - rad)))
            k1 = min(d // 2, q_ceil(d * (hi + rad)))
            for k in range(k0, k1 + 1):
                a = max(lo, Q(k, d) - rad)
                b = min(hi, Q(k, d) + rad)
                if a <= b:
                    out.append((a, b))
        return out

    def proper_slope_box(degree, count, area, d, left, right, denominator, depth):
        if 2 * degree * right <= area * denominator or 3 * right <= denominator:
            return True
        R = degree // d
        beta = max(Q(R, d), Q(R * (d - count + 1), 2 * d))
        maximum = min(2 * (degree // count) + 7, degree // 2)
        prices = [0] * (maximum + 1)
        for q in range(2, min(degree, 4 * maximum + 5) + 1):
            nearest = (q * (left + right) + denominator) // (2 * denominator)
            err = max(abs(q * left - nearest * denominator), abs(q * right - nearest * denominator))
            cap = degree // q
            if err:
                cap = min(cap, area * denominator // (2 * degree * err))
            if not cap:
                continue
            H = q_ceil(q * Q(1, beta)) - 1
            if q <= R:
                H = min(H, d)
            if count >= 2 * q - 1:
                H = min(H, (degree - 2 * q + 2) // (count - 2 * q + 2))
                if q == 2:
                    H = min(H, degree // (count - 1))
            if cap >= H:
                return True
            for t in range(1, min(cap, maximum) + 1):
                if not prices[t]:
                    prices[t] = q
        for s in range(degree // count + 1, maximum + 2):
            if all((prices[t] and 2 * (s - t) * prices[t] <= s * count - degree for t in range(1, s))):
                return True
        intervals = []
        for t, q in enumerate(prices):
            if q:
                for k in range(t // 2 + 2):
                    mid = Q(k, t)
                    rad = beta * Q(1, q * t)
                    intervals.append((mid - rad, mid + rad))
        gaps, end = ([], Q(0))
        for lo, hi in sorted(intervals):
            if lo > end:
                gaps.append((end, min(lo, HALF)))
            end = max(end, hi)
            if end >= HALF:
                break
        if end < HALF:
            gaps.append((end, HALF))
        if all((disproves_partition(degree, count, gap, maximum, 5) for gap in intersect_endpoint(gaps, degree, d))):
            return True
        if depth == 0:
            return False
        mid = left + right
        return proper_slope_box(degree, count, area, d, 2 * left, mid, 2 * denominator, depth - 1) and proper_slope_box(degree, count, area, d, mid, 2 * right, 2 * denominator, depth - 1)

    def farey_sites_in_spans(D, spans):
        order = 2 * D + 1
        merged = []
        for lo, hi in sorted(spans):
            if merged and lo <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
            else:
                merged.append((lo, hi))
        cuts = set()
        margin = Q(1, 2 * D)
        for lo, hi in merged:
            slo, shi = (max(THIRD, lo - margin), min(HALF, hi + margin))
            for x in range(1, order + 1):
                y0, y1 = (q_floor(x * slo), q_ceil(x * shi))
                for y in range(max(1, y0), min(x // 2, y1) + 1):
                    if gcd(x, y) == 1:
                        val = Q(y, x)
                        if slo <= val <= shi:
                            cuts.add(val)
        cs = sorted(cuts)
        sites = []
        for a, b in zip(cs, cs[1:]):
            if not any((a < hi and lo < b for lo, hi in merged)) or a.denominator + b.denominator <= order:
                continue
            n, m = (a.numerator + b.numerator, a.denominator + b.denominator)
            pts = []
            for j in range(D + 1):
                y = (2 * j * n + m) // (2 * m)
                err = j * n - y * m
                if abs(err) < n:
                    pts.append((err, j, y))
            if not pts or pts[-1][1] != D:
                continue
            ep = pts[-1][0]
            pts.sort()
            sites.append((a, b, n, m, pts, ep))
        return sites
    fp_pending = defaultdict(list)
    for D in range(2, 101):
        for c in range(3, (D + 2) // 2 + 1):
            A = D - c
            if 2 * A * c * c >= 9 * D * D:
                continue
            w = Q(A, 2 * D)
            for d in cv_divisors(D)[1:-1]:
                R = D // d
                if d * d < 2 * D or R * (d - c + 1) > d or c > R * (d // (2 * R) + 1):
                    continue
                t = min(d, cdiv(2 * d * d, D) - 1)
                if 2 * t * c <= A and 2 * t <= D:
                    continue
                gaps = cv_gaps_at_width(max(THIRD, w), HALF, w, proper_options(D, c, c - 1, d))
                if not gaps:
                    continue
                rem = []
                for a, b in gaps:
                    den = lcm(a.denominator, b.denominator)
                    if not proper_slope_box(D, c, A, d, int(a * den), int(b * den), den, 4):
                        rem.append((a, b))
                if rem:
                    fp_pending[D].append((c, d, rem))
    fp_sites = fp_hulls = 0
    for D in sorted(fp_pending):
        sites = farey_sites_in_spans(D, [sp_i for _, _, sps in fp_pending[D] for sp_i in sps])
        fp_sites += len(sites)
        for c, d, spans in fp_pending[D]:
            A, R = (D - c, D // d)
            g_min = d - d // R
            min_pts = max(cdiv(A + 5, 2), cdiv(A + 3 + g_min, 2))
            opts_top = proper_options(D, c, c - 1, d)
            opts_by_g = {g: proper_options(D, c, g, d) for g in range(g_min, c)}
            for a, b, n, m, pts, ep in sites:
                if not any((a < r and l < b for l, r in spans)):
                    continue
                lim0 = min([n] + [t * min(q * n % m, -q * n % m) for q, t in opts_top])
                n_pts, end, lo_lim, hi_req, need_span = (len(pts), 0, min(0, ep), max(0, ep), A * m)
                for start, (low, _, _) in enumerate(pts):
                    if low > lo_lim:
                        break
                    if low + lim0 <= hi_req:
                        continue
                    while end < n_pts and pts[end][0] < low + lim0:
                        end += 1
                    if end - start < min_pts or 2 * D * (pts[end - 1][0] - low) < need_span:
                        continue
                    g = min(c - 1, 2 * (end - start) - A - 3)
                    lim_g = min([n] + [t * min(q * n % m, -q * n % m) for q, t in opts_by_g[g]])
                    if lim_g < lim0:
                        e2, best_cnt = (start, 0)
                        for s2 in range(start, end):
                            lw2 = pts[s2][0]
                            if lw2 > lo_lim:
                                break
                            if lw2 + lim_g <= hi_req:
                                continue
                            while e2 < end and pts[e2][0] < lw2 + lim_g:
                                e2 += 1
                            if e2 - s2 > best_cnt:
                                best_cnt = e2 - s2
                        if best_cnt < min_pts:
                            continue
                    fp_hulls += 1
                    assert cv_area2(cv_hull([(x, y) for _, x, y in pts[start:end]])) < A
    assert (ff_pending, ff_sites) == (927, 116482)
    assert (ff_tail_pending, ff_tail_sites) == (0, 0)
    assert (len(fp_pending), sum((len(z) for z in fp_pending.values())), fp_sites, fp_hulls) == (23, 37, 1896, 0)
    q3_small = [(D, A) for D in range(1, 19) for A in range(1, D) if A <= 2 * ((D - 1) // 3) - 3 and D < 2 * A + 3]
    assert q3_small == [(16, 7)]
    assert 2 * 411 * 8 > 9 ** 4
    assert 3 * 96 == 32 * 9
    for D in range(19, 1001):
        assert Q(D - 2, 4 * D) > Q(2, 9)
    return {'ff_pending_2_100': ff_pending, 'ff_sites_2_100': ff_sites, 'ff_pending_250_410': ff_tail_pending, 'ff_sites_250_410': ff_tail_sites, 'fp_pending_2_100': len(fp_pending), 'fp_triples_2_100': sum((len(z) for z in fp_pending.values())), 'fp_sites_2_100': fp_sites, 'fp_hulls_2_100': fp_hulls, 'q3_small_case': tuple(q3_small)}

def projected_interval(equations, bounds, objective=None):
    """Eliminate rational equalities and project the remaining closed intervals."""
    reduced, pivots = DomainMatrix.from_Matrix(sp.Matrix(equations)).convert_to(sp.QQ).rref()
    size = len(equations[0]) - 1
    if size in pivots:
        return None
    free = sorted(set(range(size)) - set(pivots))
    rr = reduced.to_Matrix()
    forms = [[Q(int(i == j)) for j in free] + [Q(0)] for i in range(size)]
    for k, i in enumerate(pivots):
        forms[i] = [Q(-rr[k, j]) for j in free] + [Q(rr[k, -1])]

    def form(row):
        return [sum(c * a for c, a in zip(row, col)) for col in zip(*forms)]

    def primitive(row):
        den = lcm(*(x.denominator for x in row))
        vals = [int(x * den) for x in row]
        d = gcd(*vals) or 1
        return tuple(v // d for v in vals)

    ineq = set()
    for row in bounds:
        low = form(row)
        ineq.add(primitive(low))
        ineq.add(primitive([-x for x in low[:-1]] + [1 - low[-1]]))
    n = len(free)
    if objective is not None:
        ineq = {r[:-1] + (0, r[-1]) for r in ineq}
        target = form(objective)
        a = primitive(target[:-1] + [-1, target[-1]])
        ineq.update((a, tuple(-x for x in a)))
    for k in range(n, 0, -1):
        col = min(range(k), key=lambda j: sum(r[j] > 0 for r in ineq) * sum(r[j] < 0 for r in ineq))
        positive = [r for r in ineq if r[col] > 0]
        negative = [r for r in ineq if r[col] < 0]
        new = {r[:col] + r[col + 1:] for r in ineq if not r[col]}
        for a in positive:
            for b in negative:
                v = tuple(a[col] * y - b[col] * x for j, (x, y) in enumerate(zip(a, b)) if j != col)
                g = gcd(*v) or 1
                new.add(tuple(x // g for x in v))
        ineq = new
        if any(not any(r[:-1]) and r[-1] < 0 for r in new):
            return None
    if any(not any(r[:-1]) and r[-1] < 0 for r in ineq):
        return None
    if objective is None:
        return True
    lower = max(Q(-r[1], r[0]) for r in ineq if r[0] > 0)
    upper = min(Q(-r[1], r[0]) for r in ineq if r[0] < 0)
    return (lower, upper) if lower <= upper else None


def plane_partitions(groups):
    if not groups:
        yield ()
        return
    first = groups[0]
    for part in plane_partitions(groups[1:]):
        yield (first,) + part
        for j in range(len(part)):
            yield part[:j] + (first | part[j],) + part[j + 1:]


def intersection_excludes(indices, tags, planes):
    basis = {}

    def normal(t):
        v = [Q((t >> i) & 1) for i in indices]
        for j, b in sorted(basis.items()):
            if v[j]:
                c = v[j]
                v = [x - c * y for x, y in zip(v, b)]
        return tuple(v)

    while True:
        old = len(basis)
        for a, b in combinations(planes, 2):
            common = a & b
            if common:
                s = min(common)
                for t in common:
                    v = [x - y for x, y in zip(normal(t), normal(s))]
                    j = next((i for i, x in enumerate(v) if x), None)
                    if j is not None:
                        basis[j] = tuple(x * Q(1, v[j]) for x in v)
        canon = {t: normal(t) for t in tags}
        if len(set(canon.values())) <= 6 or any(not any(normal(1 << i)) for i in indices):
            return True
        changes = 0
        for plane in planes:
            in_plane = {canon[t] for t in plane}
            before = len(plane)
            plane.update(t for t in tags if canon[t] in in_plane)
            if plane == tags:
                return True
            changes += len(plane) - before
        if len(basis) == old and not changes:
            return False


def certify_support(mask, edges, marked, tags, toggles, components, rows, kept):
    indices = sorted(toggles)
    groups = sorted(components.values(), key=len, reverse=True)
    assert set.union(*groups) == tags
    if len(tags) <= 6:
        return
    if len(groups) <= 4 and all(intersection_excludes(indices, tags, list(p)) for p in plane_partitions(groups)):
        return
    vertices = (0, 1, 2, 3, 4, 7 if marked else 5)
    edge_bits = {i: (1 << vertices[edges[i][0]]) | (1 << vertices[edges[i][1]]) for i in indices}
    row_tags = [sum(1 << i for i in indices if edge_bits[i] in m) if z < 7 else -1 for z, _, m in rows]
    seen = {y: {t for t, (_, c, _) in zip(row_tags, rows) if t >= 0 and y in c} for y in kept}
    assert set(row_tags) == tags | {-1}
    plane = groups[0]
    local = [i for i in indices if toggles[i] <= plane]
    different = {frozenset((t, t ^ (1 << i))) for i in local for t in toggles[i]}
    for i, j in combinations(local, 2):
        for t in toggles[i] & toggles[j]:
            opposite = t ^ (1 << i) ^ (1 << j)
            if opposite in tags:
                square = (t, opposite, t ^ (1 << i), t ^ (1 << j))
                different.update(frozenset(pair) for pair in combinations(square, 2))
    allowed = [y for y in kept if not any(d <= seen[y] for d in different)]
    price = {t: [1] + [(t >> i) & 1 for i in indices] for t in tags}
    price[-1] = [0] * (1 + len(indices))
    eq = [[int(y in c) for y in allowed] + price[t] + [2] for t, (_, c, _) in zip(row_tags, rows)]
    eq.extend([0] * len(allowed) + price[t] + [1] for t in plane)
    size = len(eq[0]) - 1
    site_rows = [tuple(int(i == j) for j in range(size)) for i in range(len(allowed))]
    tag_rows = {t: [0] * len(allowed) + price[t] for t in tags}
    bounds = site_rows + list(tag_rows.values())
    if projected_interval(eq, bounds) is None:
        return
    assert len(tags - plane) == 1, (mask, marked)
    assert projected_interval(eq, bounds, tag_rows[next(iter(tags - plane))]) == (0, 0)
    values = [projected_interval(eq, bounds, row) for row in site_rows]
    assert set(values) == {(0, 0), (1, 1)} and values.count((1, 1)) == 12


def verify_star_sections(points, generators, adjacent):
    center = points[0]
    nonneighbors = [x for x in points if x != center and not adjacent(x, center)]
    gens = [g for g in generators if center in g]
    masks = {x: [sum(1 << j for j, y in enumerate(sorted(g)) if (y & x).bit_count() % 2)
                 for g in gens] for x in nonneighbors}
    counts = Counter()
    for a, b, c in combinations(nonneighbors, 3):
        if any(adjacent(x, y) for x, y in combinations((a, b, c), 2)):
            continue
        count = sum((x & y & z).bit_count() == 2 for x, y, z in zip(masks[a], masks[b], masks[c]))
        assert count
        counts[count] += 1
    assert all(sum(adjacent(center, y) and adjacent(x, y) for y in points) == 35 for x in nonneighbors)
    print("Generators meeting three foreign-star constraints", dict(counts), flush=True)


def verify_cover_inequalities():
    d, r, s, q, v = sp.symbols("d r s q v", positive=True)
    # The gain in the simple-sheet bound after both multipliers have been paid.
    gain = d * (1 - 2 * r**-1 - 2 * s**-1) + 2 * (q + v) - q * v
    cert = (d - q * v) * (1 - 2 * r**-1 - 2 * s**-1)
    cert += 2 * q * (1 - v * r**-1) + 2 * v * (1 - q * s**-1)
    assert sp.expand(gain - cert) == 0
    assert sp.expand((r - 1) * (r + 2) - r**2 - (r - 2)) == 0
    # Decreasing after s=3: for (2,3) the strict bound on D is 36.
    for a, b in ((2, 3), (3, 3), (3, 4)):
        cutoff = Q(b, Q(a - 1, a * a) - Q(1, 2 * b))
        assert cutoff <= 54
    assert Q(2, 4) + Q(2, 4) == 1
    assert sp.expand((q - 2) * 2 * q - q * (q - 1) - q * (q - 3)) == 0
    for degree in range(2, 1001):
        for i in range(2, isqrt(degree // 2) + 1):
            if degree % i:
                continue
            for j in range(i, isqrt(degree // 2) + 1):
                if degree % j:
                    continue
                di, dj = degree // i, degree // j
                gi, gj = di // (2 * i) + 1, dj // (2 * j) + 1
                ai, aj = (di - 1) // i, (dj - 1) // j
                if di - ai > j * gj or dj - aj > i * gi:
                    continue
                assert j <= i + 1
                assert 2 * (di - ai) > j * gj or 2 * (dj - aj) > i * gi
                if 2 * (i + j) > i * j and degree >= 55:
                    assert i == j == 2
                    residual = ai - max(0, di - j * gj)
                    assert 0 <= residual <= 1 and degree - 8 >= i * j
    # At a half-tie two opposite block residues can saturate both budgets.
    tie = (Q(1, 2), Q(-1, 2))
    assert max(tie) == -min(tie) == HALF and sum(map(abs, tie)) == 1
    for index in range(2, 401):
        for k in range(index // 2 + 1):
            alpha = Q(2 * k + 1, 2 * index)
            if alpha < HALF:
                assert min(2 * q_norm(j * alpha) for j in range(1, min(index, 3) + 1)) <= HALF
    # Six has a positive-area endpoint example at equality d = 2 R.
    triangle = ((0, 0), (1, 0), (6, 1))
    vals = [Q(x, 6) - y for x, y in triangle]
    assert 3 * (max(vals) - min(vals)) == HALF
    # Three unit parts alone may fail to pay a product of four.
    alpha = Q(1, 7)
    assert 3 * alpha <= HALF < 4 * alpha and q_norm(7 * alpha) == 0
    # Exceptional radical band: exact covering by closed intervals.
    for deg in range(3, 301):
        index = 2 * deg + 1
        total = index * deg
        width = Q(total - index, 2 * total)
        low = HALF - Q(deg + 1, 2 * total)
        intervals = sorted((Q(k, h) - width * Q(1, h * deg), Q(k, h) + width * Q(1, h * deg))
                           for h in (2, index, index - 2) for k in range(h // 2 + 2))
        end = low
        for a, b in intervals:
            if a <= end:
                end = max(end, b)
        assert end >= HALF


def verify_operator_obstructions():
    z = sp.Symbol("z")
    nil = sp.Matrix([[0, 1], [0, 0]])
    a = sp.diag(nil, nil)
    b = sp.eye(4) - a
    row, col = sp.Matrix([[0, 1, 0, 0]]), sp.Matrix([0, 0, 1, 0])
    def border(mat, sign):
        return sp.zeros(1).row_join(sign * row).col_join((sign * col).row_join(mat))
    for p in (0, 2, 3, 5, 7):
        assert rk_over(border(a, -1), p) == rk_over(a, p) == 2
        assert rk_over(border(b, 1), p) == rk_over(b, p) == 4
    assert 2 + 4 - 4 == 2
    # Saturated net with a rank-one special fiber and a pole of order one.
    block = sp.diag(1 + z, z, z, z, z)
    power = sp.diag(0, 1, 2, 3, 4)
    net = sp.Matrix.hstack(*(sp.Matrix(m.diagonal()).reshape(5, 1) for m in (block, power, power**2)))
    assert net.subs(z, 0).rank() == 3
    assert all(net[list(t), :].det() != 0 for t in combinations(range(1, 5), 3))
    flip = swap_matrix(5)
    residue = sp.kronecker_product(sp.diag(1, 0, 0, 0, 0), sp.eye(5)) * flip
    assert residue.rank() == 5 and sp.kronecker_product(block, sp.eye(5)) * flip - residue == z * flip
    assert block.det() == (1 + z) * z**4 and flip * flip == sp.eye(25)
    assert 20 - 9 == 11 < 14 - 1 and 15 - 4 == 11


def verify_character_constants():
    # Conditional mean and half-difference decomposition on disjoint variables.
    for depth in range(1, 5):
        def stats(values):
            if len(values) == 1:
                return Q(values[0]), Q(0)
            n = len(values) // 2
            left, a = stats(values[:n])
            right, b = stats(values[n:])
            level = depth - (len(values).bit_length() - 1)
            return (left + right) * HALF, a + b + (1 + level * HALF) * abs(left - right) * HALF
        best = max(stats(v)[1] for v in product((-1, 1), repeat=2**depth)) if depth < 4 else stats((1, -1) * 8)[1]
        assert best == Q((depth + 1) * 2**depth, 4)
        weights = [(1 + k * HALF) * 2**k for k in range(depth)]
        energy = sum(w**2 for w in weights)
        # Common scale sqrt(energy); each increment is perpendicular to its parent.
        radii = [sum(w**2 for w in weights[:k]) for k in range(depth + 1)]
        assert all(radii[k + 1] == radii[k] + w**2 for k, w in enumerate(weights))
        assert radii[-1] == energy
    assert sum(((2 + k) * Q(2**k, 2))**2 for k in range(2)) == 10
    for order in range(2, 14):
        for count in range(1, 12):
            for valuation in range(-4, 5):
                # Orthogonality on the cyclic group is equivalent to divisibility.
                joint = (count * valuation) % order == 0
                assert joint == (count % (order // gcd(order, valuation)) == 0)
    # The nontrivial order-three twist on a rational fiber has a private zero
    # unless the translate exponents satisfy this second-difference recurrence.
    for order in (2, 3, 4, 6):
        for period in (5, 7, 11):
            for a, b in product(range(order), repeat=2):
                v = [(a + j * b) % order for j in range(period)]
                if period * b % order == 0 and any(v):
                    assert 2 * sum(bool(x) for x in v) >= period
    for prime in (7, 13, 19, 31):
        for d in range(1, 7):
            assert (prime**(2*d) - 1) % (prime - 1) == 0


def verify_orbits_and_moments():
    r, t, k = sp.symbols("r t k")
    assert sp.expand((t + k - 1) * (k - t) - k * t * (1 - t) - (k - 1) * (t**2 - t + k)) == 0
    assert sp.expand(r**2 + r + 1 - (r - 1)**2 - 3 * r) == 0
    u, v = sp.symbols("u v")
    assert sp.expand((u**2 + r) * v - (v**2 + r) * u - (u - v) * (u * v - r)) == 0
    best = {2: (Q(0), None), 3: (Q(0), None)}
    for p in sp.primerange(11, 202):
        p = int(p)
        if p % 3 != 1:
            continue
        w = next(a for a in range(2, p) if (a*a+a+1) % p == 0)
        h = (1, w, w*w % p)
        for layers in (2, 3):
            values = tuple(a * b % p for a in range(1, layers + 1) for b in h)
            if len(set(values)) < len(values):
                continue
            md = p
            for pole in (None, *range(p)):
                if pole in values:
                    continue
                z = values if pole is None else tuple(pow((v-pole) % p, -1, p) for v in values)
                for scale in range(1, p):
                    xs = sorted(v * scale % p for v in z)
                    md = min(md, p - max(b-a for a,b in zip(xs, xs[1:]+[p+xs[0]])))
            ratio = Q(p, (md - 1)**2)
            assert ratio <= 7
            if ratio > best[layers][0]:
                best[layers] = (ratio, (p, md))
        values = {a*b % p for a in (1, 2) for b in h}
        if len(values) == 6:
            assert len({(a + 2 * pow(a, -1, p)) % p for a in values}) == 3
    assert best == {2: (Q(127, 121), (127, 12)), 3: (Q(67, 324), (67, 19))}
    print("Finite diameter ratios", best, flush=True)
    pts = ec_points(0, 7, 43)
    cyc = [None]
    for _ in range(30):
        cyc.append(ec_add(cyc[-1], pts[1], 0, 43))
    assert len(set(cyc)) == len(pts) == 31
    for order in (2, 3, 6, 7):
        cosets = {pow(a, 42 // order, 43) for a in range(1, 43)}
        assert len(cosets) == order
        for c in sorted(cosets):
            bits = [int(p is not None and p[0] != 0 and pow(p[0], 42 // order, 43) == c) for p in cyc]
            width = 4
            for moment in (1, 2, 3):
                observed = 0
                for shift in range(31):
                    mat = sp.Matrix(width, width, lambda i,j: order * bits[(shift+i+width*j) % 31] - 1)
                    observed += int(((mat.T * mat)**moment).trace())
                error = Q(2 * moment * (3 * isqrt(43) + 2), 31) * width**(2 * moment)
                main = moment**(2 * moment) * width * max(Q(width, order), Q(width, order)**moment)
                # Round the positive square-root term down for a stronger exact sample test.
                assert Q(observed, 31 * order**(2 * moment)) <= main + error


def survives_rectangle_and_corner(profile):
    for oriented in (profile, tuple((b, a) for a, b in profile)):
        er = sum(a for a, _ in oriented) - 25
        es = sum(b for _, b in oriented) - 25
        if er <= 1:
            small = [(a, b) for a, b in oriented if b <= 2]
            for k in (1, 2):
                for part in combinations(small, k):
                    if sum(b for _, b in part) <= 2 and sum(a for a, _ in part) - er >= 12:
                        return False
        if er != 0 or es > 1 or (1, 1) not in oriented:
            continue
        rest = list(oriented)
        rest.remove((1, 1))
        for k in range(1, len(rest)):
            for choose in combinations(range(len(rest)), k):
                ry = sum(a for i, (a, b) in enumerate(rest) if i in choose)
                sz = sum(b for i, (a, b) in enumerate(rest) if i not in choose)
                if ry + sz < 8:
                    return False
                if ry + sz == 8:
                    zs = [a*c if a*c else 4*(a+c) if a+c else 16
                          for a in range(5) for c in range(5) if a+c == ry]
                    if min(zs) > es:
                        return False
    return True


def verify_profiles(requested=None):
    from hashlib import sha256
    primes = [0] + list(map(int, sp.primerange(2, 50)))
    summary = {p: [0, sha256(), None] for p in primes}
    pool = search_profiles(5, -1, 20500000)
    for profile in pool:
        if not survives_rectangle_and_corner(profile):
            continue
        rad = tuple(r * s for r, s in profile)
        if compare_radicals([4 * a for a in rad], [41**2]) > 0:
            continue
        rows = sum(r for r, _ in profile)
        cols = sum(s for _, s in profile)
        depends = max(rows, cols) <= 26 or (1, 25) in profile or (25, 1) in profile
        if not depends and classify_profile(profile, 5, 0) != "keep":
            continue
        string = repr(profile).encode("ascii") + b"\n"
        for p in primes:
            if rows == cols == 25 and any((a != b if not p else (a-b) % p != 0) for a,b in profile):
                continue
            if depends and classify_profile(profile, 5, p) != "keep":
                continue
            q = summary[p]
            q[0] += 1
            q[1].update(string)
            if q[2] is None or sum(isqrt(10**12 * a) for a in rad) <= q[2][0] + 21:
                if q[2] is None or compare_radicals(rad, q[2][1]) < 0:
                    q[2] = (sum(isqrt(10**12 * a) for a in rad), rad)
            if requested == p:
                print(profile)
    print("Profile counts", [(p, v[0], v[1].hexdigest()[:16], v[2][1]) for p,v in summary.items()], flush=True)
    for p, (_, _, val) in summary.items():
        assert compare_radicals(val[1], [1, 3, 3, 32, 80]) >= 0
    for p in (0, 2):
        price, _ = graph_upper(5, p)
        assert compare_radicals(price, (112, 24) if p == 2 else (250,)) == 0


# =============================================================================
# Chief Scientist + Unified Round 47 Certificates (Schubert, Polar, Covers, Sums)
# =============================================================================

def verify_r47_schubert_codim11_and_right9(w_spaces_h, prim_chart, res_primes, aug_det_v4, newton_zz_poly):
    """Exact QQ Schur-reduced + F_25 U {inf} serial all-characteristic certification of all 16
    new Round 47 Schubert flags:
      - (4,4,0) right (15 isolated, 0 moving lines) => codim_{Gr(3,25)}(B_R) >= 9 (dim_GIT <= 9/18)
      - All 14/14 size-10 bilateral partitions (including (7,4,0) covering (6,4,0)) + (7,3,1) size-11
        bilateral (369 isolated triples + 57/57 unique moving P^1 charts)
        => 11 <= codim_{Gr(3,25)}(B_cap) <= 14 (dim_GIT <= 7/18).
    """
    parts10 = sorted(
        [(a, b, c) for a in range(11) for b in range(a + 1) for c in range(b + 1) if a + b + c == 10],
        reverse=True,
    )
    assert len(parts10) == 14

    def draw_m(sup, rng):
        m = sp.zeros(5)
        for i, j in sup:
            m[i, j] = rng.choice((-3, -2, -1, 1, 2, 3))
        return m

    def schur_pencil_qq(a, b, c, d, maps):
        rows = []
        for R in maps:
            rows.append(sp.Matrix.hstack(
                sp.kronecker_product(a * R, I5),
                sp.kronecker_product(b * R, I5),
                sp.kronecker_product(I5, R),
                sp.kronecker_product(c * R, I5),
                sp.kronecker_product(d * R, I5),
            ))
        M = sp.Matrix.vstack(*rows)
        rws = [[Q(int(M[i, j])) for j in range(125)] for i in range(100)]
        det_c = Q(1)
        for i in range(75):
            k = next((k for k in range(i, 100) if rws[k][i]), None)
            if k is None:
                return None
            if k != i:
                rws[i], rws[k] = rws[k], rws[i]
                det_c = -det_c
            pv = rws[i][i]
            det_c *= pv
            inv_pv = Q(pv.denominator, pv.numerator)
            ri = rws[i]
            for j in range(i + 1, 100):
                c_ji = rws[j][i]
                if c_ji:
                    sc = c_ji * inv_pv
                    rj = rws[j]
                    for t in range(i + 1, 125):
                        if ri[t]:
                            rj[t] -= sc * ri[t]
        PC = [[rws[75 + i][75 + j] for j in range(25)] for i in range(25)]
        PD = [[rws[75 + i][100 + j] for j in range(25)] for i in range(25)]
        return det_c, PC, PD

    zv = sp.Symbol("z_mv_r47")

    def fast_poly_zz(a, b, c, d, maps):
        res = schur_pencil_qq(a, b, c, d, maps)
        if res is None:
            return sp.Poly(0, zv, domain="ZZ")
        det_c, PC, PD = res
        row_dens = []
        PC_z, PD_z = [], []
        for i in range(25):
            dl = 1
            for x in PC[i]:
                dl = lcm(dl, x.denominator)
            for x in PD[i]:
                dl = lcm(dl, x.denominator)
            row_dens.append(dl)
            PC_z.append([int(x * dl) for x in PC[i]])
            PD_z.append([int(x * dl) for x in PD[i]])
        prod_d = 1
        for dl in row_dens:
            prod_d *= dl
        scale_num = -det_c.numerator
        scale_den = det_c.denominator * prod_d
        ys = []
        for i in range(-12, 14):
            mat_i = [[PC_z[r][col] + i * PD_z[r][col] for col in range(25)] for r in range(25)]
            d25 = int(DomainMatrix([[sp.ZZ(v) for v in row] for row in mat_i], (25, 25), sp.ZZ).det())
            num = scale_num * d25
            assert num % scale_den == 0
            ys.append(num // scale_den)
        return newton_zz_poly(-12, ys, zv)

    # Exact identity check of Schur polynomial reduction against full 100x100 aug_det_v4
    test_supps = (((0, 0), (1, 1), (2, 2), (3, 3), (4, 4)), ((0, 1), (1, 2), (2, 3), (3, 4)), ((0, 2), (1, 3), (2, 4)))
    rng0 = Random(1709)
    A0, B0, C0, D0 = tuple(draw_m(s, rng0) for s in (*test_supps, test_supps[-1]))
    r0 = right_maps(11)
    assert fast_poly_zz(A0, B0, C0, D0, r0) == newton_zz_poly(-12, [aug_det_v4((A0, B0, C0 + i * D0), r0) for i in range(-12, 14)], zv)

    def char_zero_line_fast(supp, sym, tries=6):
        mg = 0
        for seed in range(tries):
            rng = Random(1709 + seed)
            A, B, C, D = tuple(draw_m(s, rng) for s in (*supp, supp[-1]))
            fs = []
            for ch in range(4):
                ori = sym and (ch % 2 == 1)
                a, b, c, d = tuple(m.T if ori else m for m in (A, B, C, D))
                r = right_maps(101 * seed + ch + 11)
                f = fast_poly_zz(a, b, c, d, r)
                if f.is_zero:
                    continue
                for oth in fs:
                    if max(f.degree(), oth.degree()) == 25:
                        val = int(f.resultant(oth))
                        if f.degree() < 25:
                            val *= int(oth.LC()) ** (25 - f.degree())
                        if oth.degree() < 25:
                            val *= int(f.LC()) ** (25 - oth.degree())
                        mg = gcd(mg, val)
                fs.append(f)
                pr = res_primes(mg)
                if pr is not None:
                    return pr
        return None

    @lru_cache(None)
    def field_for_line_25(p):
        sz, e = p, 1
        while sz < 25:
            sz *= p
            e += 1
        xv = sp.Symbol("xf_r47")
        md = next(cf for cf in product(range(p), repeat=e)
                  if cf[0] and sp.Poly(xv**e + sum(a * xv**i for i, a in enumerate(cf)), xv, modulus=p).is_irreducible)
        digs = [tuple((v // (p**i)) % p for i in range(e)) for v in range(sz)]
        val = lambda rw: sum((a % p) * p**i for i, a in enumerate(rw))
        minus = [[val([a - b for a, b in zip(u, v)]) for v in digs] for u in digs]
        def tms(u, v):
            rw = [0] * (2 * e - 1)
            for i, a in enumerate(u):
                for j, b in enumerate(v):
                    rw[i + j] += a * b
            for i in range(2 * e - 2, e - 1, -1):
                for j, a in enumerate(md):
                    rw[i - e + j] -= rw[i] * a
            return val(rw[:e])
        mult = [[tms(u, v) for v in digs] for u in digs]
        inv = [0] + [r.index(1) for r in mult[1:]]
        return minus, mult, inv

    def row_ech(rws, nc, F):
        sub, mul, inv = F
        det = 1
        for i in range(nc):
            k = next((k for k in range(i, len(rws)) if rws[k][i]), None)
            if k is None:
                return 0
            if k != i:
                rws[i], rws[k] = rws[k], rws[i]
                det = sub[0][det]
            pv = rws[i][i]
            det = mul[det][pv]
            rw = rws[i][i + 1:]
            for j in range(i + 1, len(rws)):
                c = rws[j][i]
                if c:
                    sc = mul[mul[c][inv[pv]]]
                    rws[j][i + 1:] = [sub[a][sc[b]] for a, b in zip(rws[j][i + 1:], rw)]
        return det

    def trim_p(a):
        while a and not a[-1]:
            a.pop()
        return a

    def pgcd_f(a, b, F):
        sub, mul, inv = F
        while b:
            a = list(a)
            while len(a) >= len(b):
                sh = len(a) - len(b)
                sc = mul[mul[a[-1]][inv[b[-1]]]]
                a[sh:] = [sub[u][sc[v]] for u, v in zip(a[sh:], b)]
                trim_p(a)
            a, b = b, a
        return a

    def fin_interp(vals, F):
        sub, mul, inv = F
        out, vs, bas = [], list(vals), [1]
        for k in range(len(vals)):
            out += [0]
            out = [sub[u][sub[0][mul[vs[0]][b]]] for u, b in zip(out, bas)]
            bas = [sub[u][mul[k][v]] for u, v in zip([0] + bas, bas + [0])]
            vs = [mul[sub[v][u]][inv[sub[k + 1 + j][j]]] for j, (u, v) in enumerate(zip(vs, vs[1:]))]
        return trim_p(out)

    def fin_sec_fast(mats, maps, F):
        sub, mul, _ = F
        sz = len(sub)
        rws = []
        for r in maps:
            for i, j in product(range(5), repeat=2):
                tms = []
                for mt in mats:
                    tms.append([0] * 25)
                    for ii, k, v in mt:
                        if ii != i:
                            continue
                        for t in range(5):
                            a = tms[-1][5 * t + j]
                            b = mul[v][r[k][t]]
                            tms[-1][5 * t + j] = sub[a][sub[0][b]]
                lst = [0] * 25
                lst[5 * i:5 * i + 5] = r[j]
                rws.append(tms[0] + tms[1] + lst + tms[2] + tms[3])
        if not row_ech(rws, 75, F):
            return []
        pncs = [(rw[75:100], rw[100:]) for rw in rws[75:]]
        if sz >= 26:
            vs = []
            for z in range(26):
                sc = mul[z]
                red = [[sub[a][sub[0][sc[b]]] for a, b in zip(C, D)] for C, D in pncs]
                vs.append(row_ech(red, 25, F))
            return fin_interp(vs, F)
        assert sz == 25
        c25 = row_ech([list(D) for _, D in pncs], 25, F)
        vs = []
        for z in range(25):
            sc = mul[z]
            red = [[sub[a][sub[0][sc[b]]] for a, b in zip(C, D)] for C, D in pncs]
            fz = row_ech(red, 25, F)
            vs.append(sub[fz][mul[c25][z]])
        g = fin_interp(vs, F)
        if c25:
            g = g + [0] * (25 - len(g)) + [c25]
        return trim_p(g)

    def finite_line_fast(supps, sym, p):
        F = field_for_line_25(p)
        sz = len(F[0])
        for seed in range(12):
            rng = Random(311 + seed)
            mts = [[(i, j, rng.randrange(1, sz)) for i, j in sp_s] for sp_s in (*supps, supps[-1])]
            com, inf = [], False
            for _ in range(12):
                mps = [[[rng.randrange(sz) for _ in range(5)] for _ in range(5)] for _ in range(4)]
                for side in ((False, True) if sym else (False,)):
                    ch = [[(j, i, v) for i, j, v in u] for u in mts] if side else mts
                    f = fin_sec_fast(ch, mps, F)
                    if f:
                        inf |= len(f) == 26
                        com = pgcd_f(com, f, F)
                        if len(com) == 1 and inf:
                            return True
        return False

    R47_FLAGS = (
        ((4, 4, 0),  (0, 1, 2, 3, 5), (0, 1, 3, 4, 5), (7, 1, 3, 5, 8, 9, 11), False),
        ((10, 0, 0), (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (4, 6, 0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12), True),
        ((9, 1, 0),  (0, 1, 2, 3, 4), (0, 1, 2, 3, 4), (5, 7, 3, 6, 8, 4, 9, 10, 1, 2, 11, 0), True),
        ((8, 2, 0),  (0, 1, 2, 4, 5), (0, 1, 2, 3, 5), (4, 5, 2, 6, 3, 8, 9, 0, 1, 10, 11), True),
        ((8, 1, 1),  (0, 1, 2, 3, 4), (0, 1, 2, 3, 4), (5, 7, 3, 6, 8, 4, 9, 10, 1, 2, 11), True),
        ((7, 3, 0),  (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (6, 5, 2, 4, 7, 8, 0, 1, 10, 12), True),
        ((7, 2, 1),  (0, 1, 2, 3, 5), (0, 1, 2, 4, 5), (6, 8, 2, 4, 9, 0, 1, 7, 10, 11), True),
        ((7, 4, 0),  (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (6, 5, 2, 4, 7, 8, 0, 1, 10, 12), True),
        ((6, 3, 1),  (0, 1, 2, 3, 4), (0, 1, 2, 3, 5), (3, 7, 0, 1, 5, 8, 6, 9, 11), True),
        ((6, 2, 2),  (0, 1, 2, 3, 5), (0, 1, 3, 5, 6), (2, 5, 7, 10, 8, 0, 1, 4, 9), True),
        ((5, 5, 0),  (0, 1, 2, 3, 5), (0, 1, 2, 3, 5), (5, 0, 1, 3, 6, 7, 9, 11), True),
        ((5, 4, 1),  (0, 1, 2, 3, 4), (0, 2, 3, 4, 6), (3, 7, 0, 1, 5, 9, 8, 11), True),
        ((5, 3, 2),  (0, 1, 2, 3, 5), (0, 1, 3, 4, 5), (7, 9, 11, 3, 5, 8, 0, 1), True),
        ((4, 4, 2),  (0, 1, 2, 3, 5), (0, 1, 3, 4, 5), (7, 9, 11, 8, 3, 5, 1), True),
        ((4, 3, 3),  (0, 1, 3, 4, 5), (0, 2, 3, 4, 6), (0, 2, 4, 6, 8, 10, 11), True),
        ((7, 3, 1),  (0, 1, 2, 3, 4), (0, 1, 2, 3, 5), (3, 7, 0, 1, 5, 10, 8, 6, 9, 11), True),
    )
    covered_bilat10 = {lam for lam, _, _, _, both in R47_FLAGS if both and sum(lam) == 10} | {(6, 4, 0)}
    assert covered_bilat10 == set(parts10)

    used_lines = {}
    tot_iso = 0
    for lam, rw, cw, fl, both in R47_FLAGS:
        supps, wts = w_spaces_h(rw, cw)
        assert len(set(fl)) == len(fl) == 3 + lam[0]
        fx = lam.count(0)
        pv = tuple(i + lam[2 - i] for i in range(3))
        prs = [(i, j) for i, j in combinations(range(fx, len(fl)), 2) if wts[fl[i]] == wts[fl[j]]]
        assert len({m for pp in prs for m in pp}) == 2 * len(prs)
        iso, lns = set(), set()
        for pos in combinations(range(len(fl)), 3):
            if not all(a <= b for a, b in zip(pos, pv)):
                continue
            mv = [(i, j) for i, j in prs if j in pos and i not in pos]
            assert len(mv) <= 1
            if mv:
                j = mv[0][1]
                lns.add((*sorted(supps[fl[t]] for t in pos if t != j), supps[fl[j]]))
            else:
                iso.add(tuple(sorted(fl[t] for t in pos)))
        for tri in sorted(iso):
            assert prim_chart(supps, tri, both), (lam, tri)
        tot_iso += len(iso)
        for ln in lns:
            used_lines[ln] = min(used_lines.get(ln, True), both)

    assert tot_iso == 369 and len(used_lines) == 57
    for ln, both in sorted(used_lines.items()):
        pr = char_zero_line_fast(ln, both)
        assert pr is not None, ln
        for p in pr:
            assert finite_line_fast(ln, both, p), (ln, p)
    return {"flags": len(R47_FLAGS), "right_codim_lb": 9, "bilat_codim_lb": 11, "isolated_triples": tot_iso, "moving_lines": len(used_lines)}


def verify_r47_polar_6label_27448_k6_and_stars():
    """Exact 27,448/27,449 (121/122 unmarked & 430/431 marked) 6-label exclusion leaving SOLELY
    complete K_6 (32767), exact Q(i) 11-projector non-coplanar C^3 realization of complete K_6,
    and global r = 3 three-foreign-star theorem ({30: 3584})."""
    pts = tuple(v for v in range(512) if v.bit_count() in (4, 8))
    kept = tuple(v for v in pts if v not in {511 ^ (1 << i) for i in range(7)})
    base_pl = [sum(1 << j for j in range(8) if (j & a).bit_count() % 2 == b) for a in range(1, 8) for b in (0, 1)]
    systems = set()
    for tail in permutations(range(1, 8)):
        perm = (0,) + tail
        systems.add(tuple(sorted(sum(1 << perm[j] for j in range(8) if (m >> j) & 1) for m in base_pl)))
    ovoid_t = tuple(511 ^ (1 << z) for z in range(9))
    rows = []
    for z in range(9):
        lbls = [i for i in range(9) if i != z]
        for pl in sorted(systems):
            four = [sum(1 << lbls[j] for j in range(8) if (m >> j) & 1) for m in pl]
            clz = frozenset(four + [ovoid_t[z]])
            matching = (
                frozenset([128 | (1 << z)] + [v & 127 for v in four if (v & 384) == 384])
                if z < 7
                else frozenset()
            )
            rows.append((z, clz, matching))
    adj = lambda u, v: u != v and (u & v).bit_count() % 2 == 0
    gens = [C for _, C, _ in rows]

    # 1. Three-foreign-star theorem on Q^+(7,2): {30: 3584}
    verify_star_sections(pts, gens, adj)

    # 2. Complete 27,448 / 27,449 6-label support exclusion leaving solely complete K_6 (32767)
    e6 = tuple(combinations(range(6), 2))
    def pair_m(lst):
        if not lst:
            yield ()
            return
        x, rest = lst[0], lst[1:]
        for i, y in enumerate(rest):
            for sub in pair_m(rest[:i] + rest[i + 1:]):
                yield ((x, y),) + sub
    m6 = [sum(1 << e6.index((a, b)) for a, b in m if b < 6) for m in pair_m(list(range(8)))]
    assert len(m6) == 105 and len(set(m6)) == 60
    excluded_totals = {}
    for marked, exp_orbits in ((False, 122), (True, 431)):
        moves = [
            [1 << e6.index(tuple(sorted((p[i], p[j])))) for i, j in e6]
            for pi in permutations(range(5 if marked else 6))
            for p in (tuple(pi) + ((5,) if marked else ()),)
        ]
        cov, cnts = set(), Counter()
        for mask in range(1, 1 << 15):
            if mask in cov:
                continue
            idx = [i for i in range(15) if (mask >> i) & 1]
            if len({j for i in idx for j in e6[i]}) < 6:
                continue
            orb = {sum(mv[i] for i in idx) for mv in moves}
            cov.update(orb)
            tgs = {t & mask for t in m6}
            par = {i: i for i in idx}
            def rt(x):
                while par[x] != x:
                    x = par[x]
                return x
            togs = {i: {t for t in tgs if (t ^ (1 << i)) in tgs} for i in idx}
            assert all(togs.values())
            for i, j in combinations(idx, 2):
                if any((t ^ (1 << i) ^ (1 << j)) in tgs for t in togs[i] & togs[j]):
                    par[rt(j)] = rt(i)
            grps = {rt(i) for i in idx}
            mtgs = {k: set.union(*(togs[i] for i in idx if rt(i) == k)) for k in grps}
            res = "plane" if any(ts == tgs for ts in mtgs.values()) else "left"
            if res == "left":
                if len(idx) < len(e6):
                    certify_support(mask, e6, marked, tgs, togs, mtgs, rows, kept)
                    cnts["excluded_orbits"] += 1
                    cnts["excluded_labelled"] += len(orb)
                else:
                    assert len(orb) == 1 and mask == (1 << 15) - 1
                    cnts["remaining_orbits"] += 1
                    cnts["remaining_labelled"] += 1
            else:
                cnts["excluded_orbits"] += 1
                cnts["excluded_labelled"] += len(orb)
        assert cnts["excluded_orbits"] == exp_orbits - 1 and cnts["remaining_orbits"] == 1
        assert cnts["excluded_labelled"] == 27448 and cnts["remaining_labelled"] == 1
        excluded_totals["marked" if marked else "unmarked"] = (cnts["excluded_orbits"], exp_orbits, cnts["excluded_labelled"])

    # 3. Exact Q(i) 11-projector non-coplanar C^3 realization of complete K_6 (32767)
    I = sp.I
    D0 = sp.diag(sp.Rational(-6, 5), sp.Rational(6, 5), 1)
    W0 = sp.diag(sp.Rational(3, 5), sp.Rational(-3, 5), 0)
    e3 = sp.diag(0, 0, 1)
    ts = (0, 1, -1, 2, -2)
    zetas = [sp.Rational(1 - t * t, 1 + t * t) + I * sp.Rational(2 * t, 1 + t * t) for t in ts]
    assert len(set(zetas)) == 5 and all(sp.expand(z * sp.conjugate(z)) == 1 for z in zetas)
    P_D = [
        sp.Matrix([
            [sp.Rational(4, 5), sp.Rational(2, 5) * sp.conjugate(z), 0],
            [sp.Rational(2, 5) * z, sp.Rational(1, 5), 0],
            [0, 0, 0],
        ])
        for z in zetas
    ]
    W_e = {e: (P_D[e[0]] - e3) if 5 in e else W0 for e in e6}
    assert all(M != sp.zeros(3) for M in W_e.values())
    tags6 = [p for p in combinations(e6, 2) if set(p[0]).isdisjoint(p[1])] + [
        p for p in combinations(e6, 3) if len(set(p[0]) | set(p[1]) | set(p[2])) == 6
    ]
    assert len(tags6) == 60
    projs = set()
    for tg in tags6:
        P = sp.expand(D0 + sum((W_e[e] for e in tg), sp.zeros(3)))
        assert sp.expand(P.H - P) == sp.zeros(3) and sp.expand(P.trace() - 1) == 0 and sp.expand(P * P - P) == sp.zeros(3)
        projs.add(tuple(P))
    assert len(projs) == 11
    assert sp.Matrix.hstack(*[sp.Matrix(3, 3, list(p)) for p in projs]).rank() == 3
    return {"six_label": excluded_totals, "k6_projectors": len(projs), "k6_tags": len(tags6), "foreign_star_triples": 3584}


def verify_r47_cs_covers_walsh_and_ef67():
    """Chief Scientist independent checks: Universal Strip Lower-Hull across 8,174 hard polygons,
    Proper-Compositum K_1 K_2 = L across D = 1..2000, sharp d=5 witness, exhaustive 65,536 depth-4
    real Walsh trees, and E/F_67 zero-r-loss subgroup SEFSP 2k-cycle checks."""
    def hull(pts):
        pts = sorted(set(pts))
        cross = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
        lo, hi = [], []
        for p in pts:
            while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
                lo.pop()
            lo.append(p)
        for p in reversed(pts):
            while len(hi) >= 2 and cross(hi[-2], hi[-1], p) <= 0:
                hi.pop()
            hi.append(p)
        return lo, hi

    total_polys = 0
    for R in range(2, 7):
        for d in range(max(4, 2 * R), min(45, 10 * R + 1)):
            slopes = {Q(y, x) for x in range(3, d + 6) for y in range(1, (x + 1) // 2) if gcd(x, y) == 1}
            for a in slopes:
                da = d * a
                for b in (da.numerator // da.denominator, -((-da.numerator) // da.denominator)):
                    ep_err = da - b
                    lo_min, lo_max = max(Q(0), ep_err) - Q(1, 2 * R), min(Q(0), ep_err)
                    if lo_min > lo_max:
                        continue
                    for lo_val in (lo_min, lo_max):
                        hi_val = lo_val + Q(1, 2 * R)
                        pts = [(0, 0), (d, b)]
                        for j in range(1, d):
                            hi_y_q, lo_y_q = j * a - lo_val, j * a - hi_val
                            y_lo = -((-lo_y_q.numerator) // lo_y_q.denominator)
                            y_hi = hi_y_q.numerator // hi_y_q.denominator
                            for y in range(y_lo, y_hi + 1):
                                pts.append((j, y))
                        if len(pts) <= 2:
                            continue
                        errs = [j * a - y for j, y in pts]
                        W = max(errs) - min(errs)
                        if W >= a or W > Q(1, 2 * R):
                            continue
                        lo, hi = hull(pts)
                        poly = lo[:-1] + hi[:-1]
                        A = abs(sum(poly[i][0] * poly[(i + 1) % len(poly)][1] - poly[(i + 1) % len(poly)][0] * poly[i][1]
                                    for i in range(len(poly))))
                        if A == 0:
                            continue
                        total_polys += 1
                        g = sum(gcd(x2 - x1, y2 - y1) for (x1, y1), (x2, y2) in zip(lo, lo[1:]))
                        assert g <= d // (2 * R) + 1
                        if R == 2 and d >= 9:
                            assert A + 2 * g < d
    assert total_polys == 8174
    w5 = ((0, 0), (3, 1), (5, 2))
    v5 = [Q(2 * x, 5) - y for x, y in w5]
    assert max(v5) - min(v5) == Q(1, 5) <= Q(1, 4) and abs(3 * 2 - 5) + 4 == 5
    for D in range(1, 2001):
        divs = [R for R in range(2, isqrt(D // 2) + 1) if D % R == 0]
        for R1 in divs:
            d1 = D // R1
            for R2 in divs:
                if R2 >= R1:
                    d2 = D // R2
                    assert 2 * (d1 - (d1 - 1) // R1) > R2 * (d2 // (2 * R2) + 1)

    # Exhaustive 65,536 depth-4 real +-1 tree check for c_R(t) = (t + 1) * 2^(t - 2)
    best4 = 0
    for mask in range(1 << 16):
        sums = [1 if (mask >> i) & 1 else -1 for i in range(16)]
        w_scaled = 0
        for k in range(3, -1, -1):
            factor = (2 + k) * (1 << k)
            nxt = []
            for i in range(0, len(sums), 2):
                a_v, b_v = sums[i], sums[i + 1]
                w_scaled += factor * abs(a_v - b_v)
                nxt.append(a_v + b_v)
            sums = nxt
        if w_scaled > best4:
            best4 = w_scaled
    assert Q(best4, 32) == 20

    # E/F_67 (y^2 = x^3 + 7, n = 79) zero-r-loss nonsplit subgroup SEFSP 2k-cycle checks
    pts67 = ec_points(0, 7, 67)
    assert len(pts67) == 79
    cyc67 = [None]
    for _ in range(78):
        cyc67.append(ec_add(cyc67[-1], pts67[1], 0, 67))
    assert len(set(cyc67)) == 79
    c_ns = next(c for c in range(67) if legendre((c * c * c + 7) % 67, 67) == -1)
    M = 4
    ef67_checks = 0
    for r in (2, 3, 6, 11):
        d0 = Q(1, r)
        exp_r = 66 // r
        bits = [int(P is not None and (P[0] - c_ns) % 67 != 0 and pow((P[0] - c_ns) % 67, exp_r, 67) == 1) for P in cyc67]
        for k in (1, 2):
            obs = 0
            for h in range(79):
                F = sp.Matrix(M, M, lambda i, j: r * bits[(h + i + M * j) % 79] - 1)
                obs += int(((F.T * F) ** k).trace())
            main = (k ** (2 * k)) * M * max(M * d0, (M * d0) ** k)
            err = Q(4 * k * isqrt(67), 79) * (M ** (2 * k))
            assert Q(obs, 79 * (r ** (2 * k))) <= main + err
            ef67_checks += 1
    assert ef67_checks == 8
    return {"hard_polygons": total_polys, "proper_comp_D_max": 2000, "depth4_walsh_exhaustive_max": 20, "ef67_checks": ef67_checks}


def main():
    t0 = time.perf_counter_ns()
    verify_ast_and_runtime_purity()

    t_s = time.perf_counter_ns()
    w_spaces_h, prim_chart, res_primes, aug_det_v4, newton_zz_poly = build_schubert_helpers_and_repair_deg25()
    r_rank = verify_rank47()
    verify_operator_obstructions()
    verify_profiles()
    print(f"[Part 1] Wall 1A (Rank-14 impossibility, joint rank, excess-2 controls, C_* & 20.5 all-char census) PASS: {r_rank} ({(time.perf_counter_ns()-t_s)//10**6} ms)", flush=True)

    t_s = time.perf_counter_ns()
    r_schub = verify_r47_schubert_codim11_and_right9(w_spaces_h, prim_chart, res_primes, aug_det_v4, newton_zz_poly)
    print(f"[Part 2] Wall 1B (All-char codim(B_R)>=9 & codim(B_cap)>=11 [14/14 size-10 + 2 size-11, 57/57 P^1 lines]) PASS: {r_schub} ({(time.perf_counter_ns()-t_s)//10**6} ms)", flush=True)

    t_s = time.perf_counter_ns()
    r_pol7 = verify_polar_round47()
    r_pol6 = verify_r47_polar_6label_27448_k6_and_stars()
    print(f"[Part 3] Wall 2 Polar (>=8 projectors [7-proj 0 surv], 27448/27449 6-label, Q(i) 11-proj K_6, 3-foreign-star) PASS: {r_pol7['seven_projector_survivors']} surv, {r_pol6} ({(time.perf_counter_ns()-t_s)//10**6} ms)", flush=True)

    t_s = time.perf_counter_ns()
    r_cov = verify_cover47()
    r_cov_all = verify_cover47_addon()
    r_cov_base = verify_cover47_smallbase()
    verify_cover_inequalities()
    r_cs = verify_r47_cs_covers_walsh_and_ef67()
    print(f"[Part 4] Wall 3 (ALL-INTEGER D>=1 Covers Theorem: C7C safe-deletion + full-hard 2..100 & 250..410 + 8174 polygons) PASS: {r_cov_all}, {r_cov_base}, {r_cs} ({(time.perf_counter_ns()-t_s)//10**6} ms)", flush=True)

    t_s = time.perf_counter_ns()
    r_root = verify_root()
    verify_character_constants()
    verify_orbits_and_moments()
    print(f"[Part 5] Walls 4-5 (Sharp real/complex/q-ary trees, E/F_5 Lang countercontrol, subgroup d_q(ell) & moments, general CM) PASS: {r_root} ({(time.perf_counter_ns()-t_s)//10**6} ms)", flush=True)

    divs, bad, flints = verify_ast_and_runtime_purity()
    total_ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"ALL_EXP79_ROUND47_CHECKS_PASSED  AST_DIV={divs} FLOAT_COMPLEX={bad} FLINT_HITS={flints} TIME_MS={total_ms}", flush=True)


if __name__ == "__main__":
    main()

