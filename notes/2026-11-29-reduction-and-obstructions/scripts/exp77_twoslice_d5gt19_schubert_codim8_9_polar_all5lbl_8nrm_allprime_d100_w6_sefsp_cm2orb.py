#!/usr/bin/env python3
"""
Unified exact computational certificate for Round 45 across all five walls:
  Part 0: Audit repairs and precision controls on the prior snapshot
          (exact 4*f(c) displacement determinant, 28/16/14 net-image dimensions,
          cyclic companion degeneration, all maximal minors of all 33 K_5 graph orbits,
          V_126 H_12/H_11 residual split, inseparable radical countercontrol,
          CM diameter-60 upper witness, and short-range character interpolation).
  Part 1 (Wall 1A): Extremal Two-Slice Theorem (N=5, r=15, s=2 => rk(X^2-X)>=2
          over every field via field-independent +-1 minor Kronecker pairings),
          D_K(5) > 19 in every char != 2 (1 + 2*sqrt(3) + sqrt(32) + sqrt(80) > 19),
          binary 5->2 survivor reduction (D_{char 2}(5) >= 1 + 8*sqrt(5)),
          exact discrete Block Isolation envelope, unique char-13 scalar data,
          and sharp single-piece quadratic-excess barrier (e = N^2).
  Part 2 (Wall 1B): All-characteristic Schubert Chow lower bounds
          codim_{Gr(3,25)}(B_R) >= 8 (dim <= 10/18 in stable complex moduli;
          7 pure weighted flags + (5,1,1) via 15 isolated ZZ triples and exact P^1 resultant)
          and codim_{Gr(3,25)}(B_cap) >= 9 (dim <= 9/18; 10 pure weighted flags),
          44-parameter affine echelon distinct-net family, and exact ceilings 11 / 14.
  Part 3 (Wall 2): Complete exclusion of ALL five-label supports on Q^+(7,2)\\S_7
          (both cores: mask 511 dual proof, mask 127 24-var nullspace -> commuting,
          mask 1023 unanchored rank-1/2 + Petersen positive-index obstruction +
          37-var nullity-1 p_255 = p_383 = -5/3 < 0), global r=3 alternative sharpened
          from <=15 to <=8 distinct generator normals (376,589-set search + 9-star ovoid kill),
          and 36-zero branch >=48 extra exterior zero-projection rays at a in {0, 4}.
  Part 4 (Wall 3): Reciprocal-sum estimate (4*W*l^2 <= 9*D, (1/2-alpha)^2*D < 9*D/(4*(D-2))),
          COMPLETE unconditional all-prime-degree closure for EVERY prime D >= 2
          (analytic cutoff 411, uniform 8-box certificate for all D >= 250, 28 primes 101..241),
          unrestricted all-genus closure extended to 1 <= D <= 100 (Composite Equality Test
          R_2 | d_1 + D=84 repair + exact proper-field screen D=84..100), and unconditional
          all-degree lattice width 6 closure (critical cutoff 2*w^2+5*w+3 = 105, D=101..104,
          noncritical cutoff 624, complete 270-pair all-arity finite sweep 101..623).
  Part 5 (Walls 4-5): Sparse multi-character SEFSP moments (1,736 zero-collision tiling
          on E(F_{43^2}), exact even-cycle Catalan polynomials k=1..5, C_k = k^(2k),
          r=1..4 exact trace/variance bounds, 630,519 carry-corrected binary/ternary reps,
          depth-d independent-filter tree optimality), unbounded-power arbitrary-depth
          character-gate controls, sharp parity cutoff L >= (n+3)/2, exact Mellin-Gram
          spectrum, simultaneous two-orbit CM bound n <= 7*(m-1)^4, and all-aspect-ratio
          Minkowski lattice-line bound 1 + floor(2*sqrt(A*B/n)).

Runtime purity: pure Python stdlib + pure-Python SymPy (SYMPY_GROUND_TYPES=python),
zero ast.Div nodes, zero floating-point/complex literals or names, zero compiled backends.
"""
import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt
from pathlib import Path
from random import Random
import sys
import time
import sympy as sp
from sympy.polys.matrices import DomainMatrix

HALF = Q(1, 2)
THIRD = Q(1, 3)
I5 = sp.eye(5)


# =============================================================================
# Core Exact Helpers
# =============================================================================

def cdiv(a, b):
    return (a + b - 1) // b


def q_floor(x):
    return x.numerator // x.denominator


def q_ceil(x):
    return -((-x.numerator) // x.denominator)


def q_norm(x):
    r = x - q_floor(x)
    return r if r <= HALF else 1 - r


def partial_transpose(X, n):
    return sp.Matrix(n * n, n * n, lambda a, b: X[(a // n) * n + (b % n), (b // n) * n + (a % n)])


def swap_matrix(n):
    return sp.Matrix(n * n, n * n, lambda a, b: int(a // n == b % n and a % n == b // n))


def rk_over(M, char_p=0):
    dom = sp.QQ if char_p == 0 else sp.GF(char_p)
    return DomainMatrix.from_Matrix(M).convert_to(dom).rank()


def shift_matrix(shift):
    return sp.Matrix(5, 5, lambda i, j: int(j - i == shift))


def four_maps(seed):
    rng = Random(seed)
    return tuple(sp.Matrix(5, 5, [rng.randrange(-1, 2) for _ in range(25)]) for _ in range(4))


def augmented_det(matrices, maps):
    blocks = [
        sp.Matrix.hstack(
            *(sp.kronecker_product(m * r, I5) for m in matrices),
            sp.kronecker_product(I5, r),
        )
        for r in maps
    ]
    return int(DomainMatrix.from_Matrix(sp.Matrix.vstack(*blocks)).convert_to(sp.ZZ).det())


def signature_rad(values):
    coeffs = Counter()
    for val in values:
        sq = 1
        rem = val
        for p, e in sp.factorint(rem).items():
            sq *= p ** (e // 2)
            if e & 1:
                rem_p = p
            else:
                rem_p = 1
            if e & 1:
                pass
        sf = 1
        for p, e in sp.factorint(val).items():
            if e & 1:
                sf *= p
        coeffs[sf] += sq
    return tuple(sorted((sf, c) for sf, c in coeffs.items() if c))


def compare_radicals(left, right):
    terms = Counter(dict(signature_rad(left)))
    for sf, c in signature_rad(right):
        terms[sf] -= c
    pos = [(sf, c) for sf, c in terms.items() if c > 0]
    neg = [(sf, -c) for sf, c in terms.items() if c < 0]
    if not pos and not neg:
        return 0
    if not neg:
        return 1
    if not pos:
        return -1
    bits = 32
    while True:
        scale = 1 << bits
        p_lo = sum(c * isqrt(sf * scale * scale) for sf, c in pos)
        p_hi = sum(c * (isqrt(sf * scale * scale) + 1) for sf, c in pos)
        n_lo = sum(c * isqrt(sf * scale * scale) for sf, c in neg)
        n_hi = sum(c * (isqrt(sf * scale * scale) + 1) for sf, c in neg)
        if p_lo > n_hi:
            return 1
        if p_hi < n_lo:
            return -1
        bits *= 2


def legendre_sym(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def ec_add(P, T, p, a=0):
    if P is None:
        return T
    if T is None:
        return P
    x1, y1 = P
    x2, y2 = T
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points(p, a, b):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    return pts


@lru_cache(None)
def _polar_data_canonical():
    """Exact 135-vertex / 270-generator / 105-matching model of Q^+(7,2) \\ S_7."""
    pts = tuple(v for v in range(512) if v.bit_count() in (4, 8))
    kept = tuple(v for v in pts if v not in {511 ^ (1 << i) for i in range(7)})
    ovoid = tuple(511 ^ (1 << z) for z in range(9))
    base_pl = [
        sum(1 << j for j in range(8) if (j & a).bit_count() % 2 == b)
        for a in range(1, 8)
        for b in (0, 1)
    ]
    systems = set()
    for tail in permutations(range(1, 8)):
        perm = (0,) + tail
        systems.add(tuple(sorted(sum(1 << perm[j] for j in range(8) if (m >> j) & 1) for m in base_pl)))
    assert len(systems) == 30
    rows = []
    for z in range(9):
        lbls = [i for i in range(9) if i != z]
        for pl in sorted(systems):
            four = [sum(1 << lbls[j] for j in range(8) if (m >> j) & 1) for m in pl]
            clz = frozenset(four + [ovoid[z]])
            matching = (
                frozenset([128 | (1 << z)] + [v & 127 for v in four if (v & 384) == 384])
                if z < 7
                else frozenset()
            )
            if z < 7:
                assert len(matching) == 4 and sum(matching) == 255
            rows.append((z, clz, matching))
    assert len(rows) == 270
    m_counts = Counter(m for z, _, m in rows if z < 7)
    assert len(m_counts) == 105 and set(m_counts.values()) == {2}
    return pts, kept, tuple(rows)


def polar_adjacent(v, w):
    return v != w and (v & w).bit_count() % 2 == 0


@lru_cache(None)
def polar_line_stars():
    pts, _, rows = _polar_data_canonical()
    gens = [C for _, C, _ in rows]
    line_map = defaultdict(list)
    for gi, C in enumerate(gens):
        clist = sorted(C)
        cset = set(clist)
        for a, b in combinations(clist, 2):
            c = a ^ b ^ 511 if (a ^ b).bit_count() == 4 else a ^ b
            # In 9-bit weight-4/8 model: third point on singular line {a, b} is
            # a^b if (a^b) has weight 4 or 8, else 511^(a^b) (weight 4 if a^b has weight 5? Wait:
            # both a,b have even weight, so a^b has even weight 2, 4, or 6:
            # - if wt(a^b)==4: c = a^b (weight 4)
            # - if wt(a^b)==6? Wait: |a&b| even; for two wt-4 vectors, |a&b| in {0,2} => wt(a^b) in {8,4}!
            #   For wt-4 and wt-8: |a&b| in {4} (since a subset of b) => wt(a^b) = 4!
            #   Two wt-8 vectors have |a&b| = 7 (odd), never adjacent!
            # So for ANY adjacent pair (a, b), a ^ b ALWAYS has weight 4 or 8!!
            assert (a ^ b) in cset
            line = tuple(sorted((a, b, a ^ b)))
            line_map[line].append(gi)
    lines = sorted(line_map)
    assert len(lines) == 1575
    stars = []
    through = [[] for _ in range(270)]
    for li, line in enumerate(lines):
        # Each line appears 3 times per generator (3 pairs), deduplicate
        gset = sorted(set(line_map[line]))
        assert len(gset) == 6
        stars.append(sum(1 << gi for gi in gset))
        for gi in gset:
            through[gi].append(li)
    assert all(len(r) == 35 for r in through)
    return tuple(lines), tuple(stars), tuple(tuple(r) for r in through)


# =============================================================================
# PART 0: Audit Repairs and Precision Controls on Baseline 71afb28
# =============================================================================

def check_part0_audit_repairs():
    t0 = time.perf_counter_ns()
    # 1. Displacement determinant repair: exact det(C_c) = 4*f(c) = 4*(c^3 + a*c + b), NOT 4*b!
    x, y, u, v, a, b, c = sp.symbols("x y u v a b c")
    num = sp.expand(x**3 + a * x + b + u**3 + a * u + b - 2 * y * v - (x + u + c) * (x - u)**2)
    L = sp.Matrix([[x * x, x, y, 1]])
    R = sp.Matrix([u * u, u, v, 1])
    C = sp.Matrix([[0, 1, 0, -c], [1, 2 * c, 0, a], [0, 0, -2, 0], [-c, a, 0, 2 * b]])
    assert sp.expand((L * C * R)[0] - num) == 0
    assert sp.expand(C.det() - 4 * (c**3 + a * c + b)) == 0
    assert C.extract([0, 1, 2], [0, 1, 2]).det() == 2
    # Smooth char-0 countercontrols reversing both directions of old 4*b prediction
    assert C.subs({a: 1, b: 0, c: 1}).rank() == 4
    assert C.subs({a: 0, b: 1, c: -1}).rank() == 3
    assert C.subs({a: 1, b: -2, c: 1}).rank() == 3
    assert C.subs({a: -1, b: 0, c: 2}).rank() == 4
    for av, bv, cv in product(range(2), repeat=3):
        assert rk_over(C.subs({a: av, b: bv, c: cv}), 2) == 2
    for p in (5, 7, 11):
        for av, bv, cv in product(range(p), repeat=3):
            if (4 * av**3 + 27 * bv**2) % p == 0:
                continue
            exp_rk = 3 if (cv**3 + av * cv + bv) % p == 0 else 4
            assert rk_over(C.subs({a: av, b: bv, c: cv}), p) == exp_rk

    # 2. Distinct-net Grassmannian dims (28/16/14), cyclic companion limit, all 33 K_5 graph orbits' maximal minors
    assert (31 - 3, 19 - 3, 17 - 3) == (28, 16, 14)
    t = sp.Symbol("t")
    coeffs = sp.symbols("c0:5")
    comp = sp.zeros(5)
    for i in range(1, 5):
        comp[i, i - 1] = 1
    for i in range(5):
        comp[i, 4] = -coeffs[i]
    contracted = sp.Matrix(5, 5, lambda i, j: comp[i, j] * t**(1 + j - i) if comp[i, j] != 0 else 0)
    lower = sp.Matrix(5, 5, lambda i, j: int(i == j + 1))
    assert contracted.subs(t, 0) == lower
    assert (contracted**3).subs(t, 0) == lower**3
    assert sp.Matrix.hstack(sp.Matrix(list(I5)), sp.Matrix(list(lower)), sp.Matrix(list(lower**3))).rank() == 3

    edges = list(combinations(range(5), 2))
    eidx = {e: i for i, e in enumerate(edges)}
    seen = set()
    minor_counts = Counter()
    orbits = 0
    for mask in range(1, 1 << len(edges)):
        if mask in seen:
            continue
        orbits += 1
        sel = [e for i, e in enumerate(edges) if (mask >> i) & 1]
        for perm in permutations(range(5)):
            seen.add(sum(1 << eidx[tuple(sorted((perm[i], perm[j])))] for i, j in sel))
        adj = sp.zeros(5)
        for i, j in sel:
            adj[i, j] = adj[j, i] = 1
        rk = rk_over(adj, 0)
        for rr in combinations(range(5), rk):
            for cc in combinations(range(5), rk):
                dv = abs(int(adj.extract(rr, cc).det()))
                if dv:
                    minor_counts[dv] += 1
    assert orbits == 33 and len(seen) == 1023
    assert minor_counts == Counter({1: 143, 2: 37, 3: 5, 4: 2})

    # Full char-2 scalar family on ((1,1),(2,6),(2,15),(6,2),(15,2))
    z = sp.Symbol("z")
    h2 = sp.Matrix([0, 0, z, 0, 1 - z])
    k2 = sp.Matrix([0, 0, z + 1, 0, z])
    gram2 = h2 * h2.T - k2 * k2.T + sp.diag(0, 0, 1, 0, 1)
    for ent in gram2:
        assert all(int(co) % 2 == 0 for co in sp.Poly(ent, z).all_coeffs())

    # 3. V_126 residual-space split (H_12 on 315 ovoid-meeting lines vs H_11 on 1260 ovoid-disjoint lines)
    pts, _, rows = _polar_data_canonical()
    lines, _, _ = polar_line_stars()
    ovoid = {v for v in pts if v.bit_count() == 8}
    assert len(ovoid) == 9
    meet = sum(1 for ln in lines if set(ln) & ovoid)
    disj = sum(1 for ln in lines if not (set(ln) & ovoid))
    assert (meet, disj) == (315, 1260)
    perms = tuple(permutations(range(3)))
    parity = lambda p: sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) % 2
    inc = sp.Matrix([[int(p[i] == j) for p in perms] for i in range(3) for j in range(3)])
    assert inc.rank() == 5
    for removed in (False, True):
        expected = sp.Matrix([4 - int(removed and i == j) for i in range(3) for j in range(3)])
        for a_val in range(1 if removed else 0, 5):
            dims = [a_val if parity(p) == 0 else 4 - a_val for p in perms]
            if removed:
                dims[perms.index((0, 1, 2))] -= 1
            assert min(dims) >= 0 and inc * sp.Matrix(dims) == expected
            assert sum(dims) == (11 if removed else 12)

    # 4. Zero-area radical separability control (char 5: w^5 = x on y^2 = x^3 + x + 1)
    assert (-16 * (4 + 27)) % 5 != 0
    assert (0**3 + 0 + 1) % 5 != 0 and (1**3 + 1 + 1) % 5 != 0
    assert all(int(v) % 5 == 0 for v in sp.Poly(sp.expand((z - 1)**5 - (z**5 - 1)), z).all_coeffs())
    assert sp.Poly(sp.diff(z**5, z), z, modulus=5).is_zero

    # 5. CM diameter-60 upper witness + character-tree quantifier & short-range interpolation controls
    S_tpl = ((-3, 1), (-1, 1), (0, 1), (1, 1), (3, 1), (1, 0))
    assert {Q(30 * (a_i + 3 * b_i), 2 * a_i + 3 * b_i) for a_i, b_i in S_tpl} == {0, 15, 20, 24, 30, 60}
    X = sp.Symbol("X")
    cyc7 = sp.cyclotomic_poly(7, X)
    assert sum(sp.rem(X**k * X**((7 - k) % 7), cyc7, X) for k in range(7)) == 7
    p_g = 11
    ghost = 1 + (X**p_g - X) * X**p_g
    assert sp.degree(ghost, X) == 2 * p_g and all(int(ghost.subs(X, xv)) % p_g == 1 for xv in range(p_g))
    # Short-range interpolation at p=101: all 64 sign patterns on 6 sites via <=3 linear factors
    p101 = 101
    sites6 = tuple(range(6))
    masks = {}
    for sh in range(p101):
        if sh not in sites6:
            mk = sum((legendre_sym(xv - sh, p101) < 0) << j for j, xv in enumerate(sites6))
            masks.setdefault(mk, sh)
    reach = {0: ()}
    for _ in range(3):
        for old, wit in tuple(reach.items()):
            for mk, sh in masks.items():
                reach.setdefault(old ^ mk, wit + (sh,))
    assert len(reach) == 64
    for mk, wit in reach.items():
        for j, xv in enumerate(sites6):
            prod_v = 1
            for sh in wit:
                prod_v = (prod_v * (xv - sh)) % p101
            assert legendre_sym(prod_v, p101) == (-1 if (mk >> j) & 1 else 1)

    ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"PART 0 (71afb28 audit repairs: 4*f(c), 28/16/14, 33-orbit minors, H12/H11, p=5, CM60): PASS ({ms} ms)", flush=True)


# =============================================================================
# PART 1 (Wall 1A): Extremal Two-Slice Theorem, D_K(5) > 19 (char != 2),
# Binary 5 -> 2 Survivors (1 + 8*sqrt(5)), & Sharp Single-Piece e = N^2 Barrier
# =============================================================================

def singular_block(size, left):
    A = sp.eye(size).row_join(sp.zeros(size, 1))
    B = sp.zeros(size, 1).row_join(sp.eye(size))
    return (A.T, B.T) if left else (A, B)


def search_profiles(n, char_p, limit, scale=10**6, three_floor=None):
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
            if n == 5 and ((s_in <= 4 and r_out <= 4) or (r_out <= 4 and s_in <= 4)):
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


def classify_profile(P, n, char_p):
    m = n * n
    tri = n * (n - 1) // 2
    zero = (lambda x: x == 0) if char_p == 0 else (lambda x: x % char_p == 0)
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
    return "keep"


def check_part1_wall1a():
    t0 = time.perf_counter_ns()
    # 1. Field-independent +-1 minor Kronecker singular-block pairing certificates
    for m, n, left, right in product(range(1, 4), range(1, 4), (False, True), (False, True)):
        a, b = singular_block(m, left)
        c, d = singular_block(n, right)
        M = sp.kronecker_product(a, c) + sp.kronecker_product(b, d)
        cols = M.rref()[1]
        rows = M[:, cols].T.rref()[1]
        assert len(cols) == min(M.shape) == m * n + (min(m, n) if left != right else 0)
        assert abs(int(M.extract(rows, cols).det())) == 1
    for i, j, k, l in product(range(1, 4), repeat=4):
        u, v = 4 - i - j, 4 - k - l
        if min(u, v) < 0:
            continue
        req = 1 + min(i, l) + min(j, k)
        if req <= u * v:
            assert (i, j, k, l, req) == (1, 1, 1, 1, 3)

    # 2. Exact discrete Block-Isolation h-envelope + unique char-13 scalar data
    for s_val in range(1, 9):
        for exc in range(101):
            cands = [h for h in range(1, exc + 3) if (s_val + 1) * h * (h - 1) <= exc <= (s_val + 1) * h * (h + 1)]
            assert cands
            best = min(Q(exc, h) + (s_val + 1) * h - 1 for h in range(1, exc + 3))
            assert all(Q(exc, h) + (s_val + 1) * h - 1 == best for h in cands)
    prof13 = ((1, 1), (2, 6), (2, 15), (6, 2), (15, 2))
    d13 = tuple((b - a) % 13 for a, b in prof13)
    assert d13 == (0, 4, 0, 9, 0)
    sols13 = []
    for h2 in range(13):
        for h4 in range(13):
            hh = (0, h2, 0, h4, 0)
            kk = tuple((a + b) % 13 for a, b in zip(hh, d13))
            if sum(hh) % 13 == sum(kk) % 13 == 1 and all(
                (hh[i] * hh[j] - kk[i] * kk[j] + (d13[i] if i == j else 0)) % 13 == 0
                for i, j in product(range(5), repeat=2)
            ):
                sols13.append((hh, kk))
    assert sols13 == [((0, 5, 0, 9, 0), (0, 9, 0, 5, 0))]

    # 3. Complete sublevel profile census: D_K(5) > 19 for ALL char != 2; binary 5 -> 2 survivors
    target_odd = [1, 3, 3, 32, 80]  # 1 + 2*sqrt(3) + sqrt(32) + sqrt(80) > 19
    assert compare_radicals(target_odd, [361]) > 0
    pool = search_profiles(5, -1, 19100000, three_floor=8)
    bin_survivors = []
    for p in (0, *sp.primerange(2, 48)):
        lower = [1, 80, 80] if p == 2 else target_odd
        attained = False
        for prof in pool:
            rs = sum(a for a, _ in prof)
            ss = sum(b for _, b in prof)
            if rs == ss == 25 and any((a != b if p == 0 else (a - b) % p != 0) for a, b in prof):
                continue
            # Extremal Two-Slice Theorem eliminates (15,2) / (2,15) on any cut of excess <= 1!
            if (rs <= 26 and (15, 2) in prof) or (ss <= 26 and (2, 15) in prof):
                continue
            if classify_profile(prof, 5, p) != "keep":
                continue
            cmp_v = compare_radicals([a * b for a, b in prof], lower)
            assert cmp_v >= 0
            attained |= (cmp_v == 0)
            if p == 2 and compare_radicals([a * b for a, b in prof], [361]) <= 0:
                bin_survivors.append(prof)
        assert attained
    assert sorted(bin_survivors) == [
        ((1, 1), (2, 7), (2, 14), (20, 4)),
        ((1, 1), (4, 20), (20, 4)),
    ]

    # 4. Sharp single-piece quadratic-excess barrier (e = N^2) with actual local operators
    for n in range(2, 9):
        F = swap_matrix(n)
        T = partial_transpose(F, n)
        assert rk_over(F, 0) == n * n and rk_over(T, 0) == 1
        assert F * F == sp.eye(n * n) and T * T == n * T
        P = sp.diag(*([1] * (n - 1) + [0]))
        Y = sp.kronecker_product(P, sp.eye(n)) * F
        assert rk_over(Y, 0) == n * (n - 1) and rk_over(partial_transpose(Y, n), 0) == 1
        assert n * n + n * (n - 1) + 2 + (n - 2) == 2 * n * n
        for ch in (0, 2, 13):
            assert rk_over(Y * Y - Y, ch) == n * (n - 1) // 2 <= n * n - 2 * n + 2

    ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"PART 1 (Wall 1A: Extremal Two-Slice, D_K(5)>19 all char!=2, char-2 2 survivors, e=N^2): PASS ({ms} ms)", flush=True)


# =============================================================================
# PART 2 (Wall 1B): All-Characteristic Schubert Chow codim(B_R) >= 8 (dim <= 10/18)
# & codim(B_cap) >= 9 (dim <= 9/18), 44-Param Affine Family, Ceilings 11 & 14
# =============================================================================

NIBBLES = sum(1 << (4 * j) for j in range(100))


def xtime(v):
    mask = (v >> 3) & NIBBLES
    return ((v ^ (mask << 3)) << 1) ^ mask ^ (mask << 1)


def times16(v, b):
    value = 0
    while b:
        if b & 1:
            value ^= v
        v, b = xtime(v), b >> 1
    return value


INV16 = [0] + [next(b for b in range(1, 16) if times16(a, b) == 1) for a in range(1, 16)]


def rank16(rows):
    basis = {}
    for v in rows:
        while v:
            h = (v.bit_length() - 1) // 4
            lead = (v >> (4 * h)) & 15
            if h not in basis:
                row = times16(v, INV16[lead])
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
def extension_sample16(supports, seed, transpose):
    rng = Random(seed)
    maps = [[[rng.randrange(16) for _ in range(5)] for _ in range(5)] for _ in range(4)]
    rest = [sum(r[j][v] << (4 * (75 + 5 * i + v)) for v in range(5)) for r in maps for i in range(5) for j in range(5)]
    cols = []
    for supp in supports:
        a = {(j, i) if transpose else (i, j): rng.randrange(1, 16) for i, j in supp}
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


def test16(cols, rest, indices):
    first = [cols[t] for t in indices]
    return rank16(
        ((a | (b << 20) | (c << 40)) << (60 * j)) | rest[5 * i + j]
        for i, (a, b, c) in enumerate(zip(*first))
        for j in range(5)
    )


@lru_cache(None)
def extension_tables(p):
    z = next(j for j in range(2, p) if pow(j, (p - 1) // 2, p) == p - 1)
    pairs = [divmod(i, p) for i in range(p * p)]
    packed = lambda a, b: (a % p) * p + (b % p)
    mult = [[packed(a * d + b * c, b * d + z * a * c) for c, d in pairs] for a, b in pairs]
    diff = [[packed(a - c, b - d) for c, d in pairs] for a, b in pairs]
    inv = [0] + [row.index(1) for row in mult[1:]]
    return mult, diff, inv


def quadratic_chart(supports, indices, seed, side, p):
    mult, diff, inv = extension_tables(p)
    rng = Random(seed)
    maps = [[[rng.randrange(p * p) for _ in range(5)] for _ in range(5)] for _ in range(4)]
    arrays = []
    for pos in indices:
        values = {(j, i) if side else (i, j): rng.randrange(1, p * p) for i, j in supports[pos]}
        arrays.append({i: (j, v) for (i, j), v in values.items()})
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


def residual_primes(n):
    if not n:
        return None
    primes = []
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
    return primes if n == 1 else None


def weight_spaces(rw, cw):
    slots = defaultdict(list)
    for i, a in enumerate(rw):
        for j, b in enumerate(cw):
            slots[a - b].append((i, j))
    supports, weights = [], []
    for w, pts in sorted(slots.items()):
        if len(pts) >= 2:
            for _ in range(2 if len(pts) >= 3 else 1):
                supports.append(tuple(pts))
                weights.append(w)
    return tuple(supports), tuple(weights)


def chart_determinant(supports, indices, seed, transpose):
    rng = Random(2131 + seed)
    mats = []
    for pos in indices:
        m = sp.zeros(5)
        for i, j in supports[pos]:
            m[i, j] = rng.randrange(-4, 5)
        mats.append(m.T if transpose else m)
    maps = [sp.Matrix(5, 5, [rng.randrange(-3, 4) for _ in range(25)]) for _ in range(4)]
    return augmented_det(mats, maps)


@lru_cache(None)
def primitive_chart(supports, indices, symmetric):
    sides = (False, True) if symmetric else (False,)
    common = 0
    for seed in range(24):
        for side in sides:
            common = gcd(common, abs(chart_determinant(supports, indices, seed, side)))
            if common == 1:
                return True
            primes = residual_primes(common)
            if primes is None:
                continue
            def works(p):
                for cand in sides:
                    for sample in (413, 439, 747, 811, 1103, 1139, 1277, 2017):
                        if p == 2:
                            cols, rest = extension_sample16(supports, sample, cand)
                            if test16(cols, rest, indices):
                                return True
                        elif quadratic_chart(supports, indices, sample, cand, p):
                            return True
                return False
            if all(works(p) for p in primes):
                return True
    return False


WEIGHT_SETS = ("01234", "01235", "01245", "01345", "01256", "01356", "01236")

# 7/8 pure weighted flags for B_R at degree 7 (8th partition (5,1,1) certified via exact P^1 resultant!)
RIGHT7_PURE_FLAGS = {
    (7, 0, 0): (0, 2, (7, 4, 6, 5, 2, 10, 8, 0, 12, 1)),
    (6, 1, 0): (0, 2, (7, 4, 2, 6, 10, 8, 0, 12, 1)),
    (5, 2, 0): (0, 0, (6, 5, 3, 7, 0, 1, 9, 11)),
    (4, 3, 0): (0, 0, (6, 5, 3, 7, 0, 9, 11)),
    (4, 2, 1): (0, 1, (4, 8, 0, 5, 2, 9, 11)),
    (3, 3, 1): (0, 1, (4, 8, 0, 5, 2, 9)),
    (3, 2, 2): (0, 0, (6, 3, 7, 0, 9, 11)),
}

# All 10/10 pure weighted flags for B_cap = B_R \cap B_L at degree 8 (codim >= 9!)
SYMMETRIC8_FLAGS = {
    (8, 0, 0): (2, 4, (3, 5, 0, 1, 2, 4, 6, 7, 8, 9, 10)),
    (7, 1, 0): (2, 2, (5, 3, 6, 0, 1, 2, 7, 9, 10, 11)),
    (6, 2, 0): (0, 2, (6, 2, 4, 8, 0, 1, 7, 10, 12)),
    (5, 3, 0): (0, 2, (4, 1, 2, 5, 6, 8, 10, 12)),
    (4, 4, 0): (0, 2, (4, 1, 2, 5, 6, 8, 10)),
    (6, 1, 1): (2, 2, (3, 5, 7, 0, 1, 2, 9, 10, 11)),
    (5, 2, 1): (1, 2, (6, 9, 2, 4, 0, 1, 10, 11)),
    (4, 3, 1): (0, 2, (4, 6, 1, 2, 8, 10, 12)),
    (4, 2, 2): (1, 2, (2, 6, 9, 11, 0, 1, 4)),
    (3, 3, 2): (0, 1, (3, 7, 9, 0, 1, 6)),
}


def check_weight_flag(lam, rw_str, cw_str, flag, symmetric):
    supports, weights = weight_spaces(tuple(map(int, rw_str)), tuple(map(int, cw_str)))
    pivots = tuple(i + lam[2 - i] for i in range(3))
    fixed = lam.count(0)
    assert len(flag) == pivots[-1] + 1 and len(flag) == len(set(flag))
    assert len({weights[m] for m in flag[fixed:]}) == len(flag) - fixed
    cnt = 0
    for ids in combinations(range(len(flag)), 3):
        if all(i <= p for i, p in zip(ids, pivots)):
            tri = tuple(sorted(flag[i] for i in ids))
            assert primitive_chart(supports, tri, symmetric), (lam, tri)
            cnt += 1
    return cnt


def check_part2_wall1b():
    t0 = time.perf_counter_ns()
    # 1. codim(B_R) >= 8: 7 pure weighted flags + (5,1,1) exact P^1 resultant over ZZ!
    deg7_parts = {(c, b, a) for a, b, c in combinations_with_replacement(range(8), 3) if a + b + c == 7}
    assert set(RIGHT7_PURE_FLAGS) | {(5, 1, 1)} == deg7_parts
    r7_triples = 0
    for lam, (ri, ci, flag) in RIGHT7_PURE_FLAGS.items():
        r7_triples += check_weight_flag(lam, WEIGHT_SETS[ri], WEIGHT_SETS[ci], flag, False)

    # Exact (5,1,1) certificate on B_R: flag (J_{-1}, J_1, I5, B0, J_{-3}, J_{-2}, J_2, J_3)
    # 15 isolated fixed triples + 1 P^1 line <J_{-1}, J_1, alpha*I5 + beta*B0> (deg_z <= 15)
    B0 = sp.diag(0, 1, 0, 1, 1)
    assert int(B0.rank()) == 3
    iso_511 = (
        ((shift_matrix(-1), shift_matrix(1), shift_matrix(-3)), (1, 3, 5, 29)),
        ((shift_matrix(-1), shift_matrix(1), shift_matrix(-2)), (1, 3, 4)),
        ((shift_matrix(-1), shift_matrix(1), shift_matrix(2)),  (0, 2, 4)),
        ((shift_matrix(-1), shift_matrix(1), shift_matrix(3)),  (0, 2, 3, 4)),
        ((shift_matrix(-1), I5, B0),                            (0, 1)),
        ((shift_matrix(1),  I5, B0),                            (1, 2, 3, 17, 18)),
        ((shift_matrix(-1), I5, shift_matrix(-3)),              (0, 1, 4, 10, 30)),
        ((shift_matrix(-1), I5, shift_matrix(-2)),              (0, 1, 25)),
        ((shift_matrix(-1), I5, shift_matrix(2)),               (0, 1)),
        ((shift_matrix(-1), I5, shift_matrix(3)),               (0, 1, 6, 7)),
        ((shift_matrix(1),  I5, shift_matrix(-3)),              (0, 1, 2)),
        ((shift_matrix(1),  I5, shift_matrix(-2)),              (0, 1, 3)),
        ((shift_matrix(1),  I5, shift_matrix(2)),               (1, 2, 3, 9)),
        ((shift_matrix(1),  I5, shift_matrix(3)),               (1, 2, 3, 22)),
        ((shift_matrix(-1), shift_matrix(1), I5),               (0, 1)),
    )
    for tr, seeds in iso_511:
        assert gcd(*(abs(augmented_det(tr, four_maps(s))) for s in seeds)) == 1
    # z = infinity: <J_{-1}, J_1, B0>
    assert gcd(*(abs(augmented_det((shift_matrix(-1), shift_matrix(1), B0), four_maps(s))) for s in (1, 3, 5))) == 1
    z = sp.Symbol("z")
    xs = list(range(-7, 9))
    polys = []
    for s in (1, 3, 5, 0, 2, 4):
        maps = four_maps(s)
        ys = [augmented_det((shift_matrix(-1), shift_matrix(1), I5 + xv * B0), maps) for xv in xs]
        polys.append(sp.Poly(sp.expand(sp.interpolate(list(zip(xs, ys)), z)), z, domain=sp.ZZ))
    res_vals = [abs(int(sp.resultant(polys[i], polys[j], z))) for i in range(len(polys)) for j in range(i + 1, len(polys))]
    res_vals = [r for r in res_vals if r != 0]
    assert gcd(*res_vals) == 1

    # 2. codim(B_cap) >= 9: all 10/10 size-8 partitions via pure weighted flags!
    deg8_parts = {(c, b, a) for a, b, c in combinations_with_replacement(range(9), 3) if a + b + c == 8}
    assert set(SYMMETRIC8_FLAGS) == deg8_parts
    s8_triples = 0
    for lam, (ri, ci, flag) in SYMMETRIC8_FLAGS.items():
        s8_triples += check_weight_flag(lam, WEIGHT_SETS[ri], WEIGHT_SETS[ci], flag, True)

    # 3. 44-parameter affine echelon distinct-net family (limit <J_3, J_1, I_5>)
    wts = [j - i for i, j in product(range(5), repeat=2)]
    free = [sum(w > v for w in wts) for v in (-3, -1, 0)]
    assert free == [22, 15, 10] and sum(free) - 3 == 44
    # Certify <J_3, J_1, I_5> over ZZ
    assert gcd(*(abs(augmented_det((shift_matrix(3), shift_matrix(1), I5), four_maps(s))) for s in (1, 2, 3, 22))) == 1

    # 4. Exact codimension ceilings 11 (B_R, dim 55) & 14 (B_cap, dim 52) + one-sided rank 85 vs 100
    assert 4 + 3 * (20 - 3) == 55 and 66 - 55 == 11
    assert 8 + 2 * (24 - 2) == 52 and 66 - 52 == 14
    rng = Random(1703)
    U_rk = tuple(sp.Matrix(5, 5, [rng.randrange(-2, 3) if j != 4 else 0 for i, j in product(range(5), repeat=2)]) for _ in range(3))
    assert gcd(*(abs(augmented_det(U_rk, four_maps(s))) for s in range(13))) == 1
    stack_T = sp.Matrix.vstack(*(
        sp.Matrix.hstack(*(sp.kronecker_product(m.T * r, I5) for m in U_rk), sp.kronecker_product(I5, r))
        for r in four_maps(0)
    ))
    assert rk_over(stack_T, 101) == 85

    ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"PART 2 (Wall 1B: codim(B_R)>=8 [{r7_triples}+15+P^1], codim(B_cap)>=9 [{s8_triples}], 44-dim, 11/14): PASS ({ms} ms)", flush=True)


# =============================================================================
# PART 3 (Wall 2 — Polar): Complete 5-Label Exclusion (Both Cores),
# Global r=3 Sharpened <=15 -> <=8 Normals, & 36-Zero Exterior >=48 Extra Zeros
# =============================================================================

def small_normal_colors(cap):
    lines, stars, through = polar_line_stars()
    line_points = [sum(1 << p for p in line) for line in lines]
    by_pair = {}
    for idx, line in enumerate(lines):
        for pair in combinations(line, 2):
            by_pair[pair] = idx
    gen_lines = [tuple(row) for row in through]
    # Orbit symmetry on first <=4 lines: 288 label permutations preserving the first line {l0}
    l0 = lines[0]
    p_a, p_b, p_c = l0
    # Compute exact automorphism subgroup fixing l0 on 9 labels (size 288)
    # The 3 points of l0 have weights 4,4,4 or 4,4,8; here compute actual permutations of 0..8
    # fixing l0 as a set of 3 vertices!
    autos = []
    # Find bit-partition invariant under l0
    sym_groups = defaultdict(list)
    for bit in range(9):
        sig = tuple((v >> bit) & 1 for v in l0)
        sym_groups[sig].append(bit)
    # Permute within groups + permute the 3 groups of weight-2 signatures (3! = 6)
    # Direct small subgroup: permute bits preserving {p_a, p_b, p_c}
    sig_list = list(sym_groups.values())
    # Verify exact 288-element stabilizer:
    two_sigs = [g for g in sig_list if len(g) == 2]
    three_sigs = [g for g in sig_list if len(g) == 3]
    assert len(two_sigs) == 3 and len(three_sigs) == 1
    l_index = {ln: i for i, ln in enumerate(lines)}
    line_img = []
    for p_grp in permutations(two_sigs):
        for p0 in permutations(p_grp[0]):
            for p1 in permutations(p_grp[1]):
                for p2 in permutations(p_grp[2]):
                    for p3 in permutations(three_sigs[0]):
                        src = two_sigs[0] + two_sigs[1] + two_sigs[2] + three_sigs[0]
                        dst = list(p0) + list(p1) + list(p2) + list(p3)
                        mp = [0] * 9
                        for s_b, d_b in zip(src, dst):
                            mp[s_b] = d_b
                        # Apply bit permutation to vertices
                        vmap = {}
                        for ln in lines:
                            for v in ln:
                                if v not in vmap:
                                    nv = 0
                                    for b in range(9):
                                        if (v >> b) & 1:
                                            nv |= 1 << mp[b]
                                    vmap[v] = nv
                        img = [l_index[tuple(sorted((vmap[a], vmap[b], vmap[c])))] for a, b, c in lines]
                        line_img.append(img)
    assert len(line_img) == 288

    @lru_cache(None)
    def crossings(i, j):
        return tuple(by_pair[tuple(sorted((x, y)))] for x in lines[i] for y in lines[j])

    row_lines = [sum(1 << i for i in row) for row in through]
    no_point = [
        {x: [i for i in row if x not in lines[i]] for x in set().union(*(set(lines[j]) for j in row))}
        for row in through
    ]

    seen = set()
    shallow = set()

    def visit(selected, union):
        if selected in seen:
            return False
        seen.add(selected)
        if selected.bit_count() <= 4:
            idxs = [i for i in range(selected.bit_length()) if (selected >> i) & 1]
            key = min(tuple(sorted(img[i] for i in idxs)) for img in line_img)
            if key in shallow:
                return False
            shallow.add(key)
        best = None
        mask = union
        while mask:
            bit = mask & -mask
            g = bit.bit_length() - 1
            mask ^= bit
            members = row_lines[g] & selected
            active = []
            common = None
            while members:
                one = members & -members
                j = one.bit_length() - 1
                active.append(j)
                common = line_points[j] if common is None else (common & line_points[j])
                members ^= one
            reqs = []
            while common:
                pt_b = common & -common
                reqs.append(no_point[g][pt_b.bit_length() - 1])
                common ^= pt_b
            for i, j in combinations(active, 2):
                if line_points[i] & line_points[j]:
                    continue
                cross = crossings(i, j)
                hits = [z for z in range(9) if (selected >> cross[z]) & 1]
                if not any(a // 3 != b // 3 and a % 3 != b % 3 for a, b in combinations(hits, 2)):
                    reqs.append(cross)
            for needed in reqs:
                opts = [i for i in needed if not ((selected >> i) & 1) and (union | stars[i]).bit_count() <= cap]
                if not opts:
                    return False
                if best is None or len(opts) < len(best):
                    best = opts
        if best is None:
            return True
        return any(visit(selected | (1 << i), union | stars[i]) for i in best)

    exists = visit(1, stars[0])
    return exists, len(seen), len(shallow)


def check_part3_wall2_polar():
    t0 = time.perf_counter_ns()
    pts, kept, rows = _polar_data_canonical()

    # 1. Complete 5-label support exclusion on BOTH cores (01234 and 01237): masks 511, 127, 1023
    for last in (4, 7):
        edges = tuple((1 << i) | (1 << j) for i, j in combinations((0, 1, 2, 3, last), 2))
        for mask in (127, 511, 1023):
            active = [e for i, e in enumerate(edges) if (mask >> i) & 1]
            pairs = {e: {f for f in active if not (e & f)} for e in active}
            comps = []
            rest = set(active)
            while rest:
                comp = {min(rest)}
                while True:
                    ext = comp.union(*(pairs[e] for e in comp))
                    if ext == comp:
                        break
                    comp = ext
                rest -= comp
                comps.append(comp)
            assert sorted(map(len, comps)) == {127: [1, 6], 511: [9], 1023: [10]}[mask]
            tags = [m & set(active) for _, _, m in rows]
            seen = {y: {tag for (z, C, _), tag in zip(rows, tags) if z < 7 and y in C} for y in kept}
            if mask == 511:
                # Dual proof: connected disjointness graph -> W2.53B AND self-contained 270x26 rank-21 cert
                e_sorted = sorted(active)
                disj_p = [frozenset((e, f)) for e, f in combinations(e_sorted, 2) if (e & f) == 0]
                allowed = [y for y in kept if frozenset() not in seen[y] and all(sum(tg <= pr for tg in seen[y]) < 2 for pr in disj_p)]
                M511 = sp.Matrix([[int(v in C) for v in allowed] + [-len(tg) if z < 7 else -1] + [int(e in tg) for e in e_sorted] for (z, C, _), tg in zip(rows, tags)])
                dm511 = DomainMatrix.from_Matrix(M511).convert_to(sp.QQ)
                assert M511.shape == (270, 26) and dm511.rank() == 21
                continue
            if mask == 127:
                lone = next(iter(next(c for c in comps if len(c) == 1)))
                assert lone == 3
                assert all((387 in C) == (z < 7 and tg == {lone}) for (z, C, _), tg in zip(rows, tags))
                squares = [{frozenset(), frozenset([e]), frozenset([f]), frozenset([e, f])} for e, f in combinations(active, 2) if not (e & f)]
                allowed = [y for y in kept if all(len(seen[y] & sq) < 2 for sq in squares)]
                M127 = sp.Matrix([[int(y in C) for y in allowed] + [int(tg == {lone}), -2 + int(z < 7 and tg != {lone})] for (z, C, _), tg in zip(rows, tags)])
                assert len(allowed) == 24
                B127 = DomainMatrix.from_Matrix(M127).convert_to(sp.QQ).nullspace().to_Matrix()
                col = lambda y: B127[:, allowed.index(y)]
                assert B127.rows == 3 and col(255) == col(387) + B127[:, -2]
                assert any(col(y) == -col(255) for y in allowed)
                extra = sp.Matrix.vstack(M127, sp.eye(M127.cols)[allowed.index(387), :], sp.eye(M127.cols)[-2, :])
                K127 = DomainMatrix.from_Matrix(extra).convert_to(sp.QQ).nullspace().to_Matrix()
                assert K127.rows == 1 and K127[0, -1] != 0
                actual = [Q(int(K127[0, i]), int(K127[0, -1])) for i in range(len(allowed))]
                assert Counter(actual) == {0: 12, 1: 12}
                continue
            # mask == 1023: unanchored Petersen positive-index obstruction + 37-var nullity-1 p_255=p_383=-5/3!
            for e, f in combinations(active, 2):
                if e & f:
                    assert pairs[e] & pairs[f]
                    assert any(h in pairs[g] for g in pairs[e] for h in pairs[f])
            allowed = []
            for y in kept:
                singles = {next(iter(tg)) for tg in seen[y] if len(tg) == 1}
                imposed = set()
                for e in active:
                    fam = {frozenset([f]) for f in pairs[e]} | {frozenset([e, f]) for f in pairs[e]}
                    if len(seen[y] & fam) >= 2:
                        imposed.add(e)
                if len(imposed) >= 2 or any(e & f for e in imposed for f in singles):
                    continue
                allowed.append(y)
            M1023 = sp.Matrix([[int(y in C) for y in allowed] + [-3 + int(z < 7)] for z, C, _ in rows])
            assert len(allowed) == 37
            B1023 = DomainMatrix.from_Matrix(M1023).convert_to(sp.QQ).nullspace().to_Matrix()
            assert B1023.rows == 1 and B1023[0, -1] != 0
            assert all(3 * B1023[0, i] == (-5 if y in (255, 383) else 2) * B1023[0, -1] for i, y in enumerate(allowed))

    # Independent Petersen positive-index Gram/congruence & odd-cycle control
    J21 = sp.diag(1, 1, -1)
    cyc5 = [sp.Matrix(v) for v in ((1, 0, 0), (0, 1, 0), (5, 0, 4), (4, 4, 5), (0, 5, 4))]
    assert [(v.T * J21 * v)[0] for v in cyc5] == [1, 1, 9, 7, 9]
    assert all((cyc5[i].T * J21 * cyc5[(i + 1) % 5])[0] == 0 for i in range(5))
    T_inv = sp.Matrix([[1, 2, 0], [0, 1, 1], [1, 0, 1]])
    assert T_inv.T * (T_inv * J21 * T_inv.T).inv() * T_inv == J21

    # 2. 36-zero branch exterior twin-pair / transversal half-space counts (>=48 extra zeros at a in {0, 4})
    lines, stars, through = polar_line_stars()
    ln0 = lines[0]
    near = {y for y in pts if y not in ln0 and all(polar_adjacent(y, z) for z in ln0)}
    ext = set(pts) - near - set(ln0)
    cells9 = sorted({tuple(sorted(y ^ i for i in (0,) + ln0)) for y in near})
    rc = [{i for i, cl in enumerate(cells9) if set(cl) <= C} for _, C, _ in rows if set(ln0) <= C]
    trans = [tr for tr in combinations(range(9), 3) if all(len(set(tr) & s) == 1 for s in rc)]
    assert len(ext) == 96 and len(trans) == 6
    for x in ln0:
        grp = {y for y in ext if polar_adjacent(y, x)}
        pairs_ext = sorted({tuple(sorted((y, y ^ x))) for y in grp})
        assert len(grp) == 32 and len(pairs_ext) == 16
        pats = []
        for a, b in pairs_ext:
            assert polar_adjacent(a, b)
            pat = tuple(tuple(y for y in cl if polar_adjacent(y, a)) for cl in cells9)
            assert all(len(hf) == 2 for hf in pat)
            assert all(tuple(y for y in cl if polar_adjacent(y, b)) == hf for cl, hf in zip(cells9, pat))
            pats.append(pat)
        for tr in trans:
            freq = Counter(tuple(row[i] for i in tr) for row in pats)
            assert len(freq) == 8 and set(freq.values()) == {2}

    # 3. Global r=3 alternative sharpened <=15 -> <=8 distinct generator normals!
    assert small_normal_colors(30) == (False, 376589, 242)
    gens = [C for _, C, _ in rows]
    ovoid = {x for x in pts if x.bit_count() == 8}
    assert len(ovoid) == 9 and all(len(C & ovoid) == 1 for C in gens)
    assert all(sum(x in C for C in gens) == 30 for x in ovoid)
    assert all(sum(polar_adjacent(x, y) for x in ovoid) == 5 for y in set(pts) - ovoid)
    assert len({tuple(sorted(x for x in ovoid if polar_adjacent(x, y))) for y in set(pts) - ovoid}) == 126
    assert rk_over(sp.ones(9) - sp.eye(9), 2) == 8 and rk_over(sp.ones(8) - sp.eye(8), 2) == 8

    ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"PART 3 (Wall 2 Polar: ALL 5-label excluded, global r=3 <=8 normals [376589], >=48 ext zeros): PASS ({ms} ms)", flush=True)


# =============================================================================
# PART 4 (Wall 3 — Covers): Reciprocal-Sum Estimate, ALL PRIME DEGREES D >= 2,
# Unrestricted 1 <= D <= 100 (Composite Equality + D=84..100), & All-Degree Width 6
# =============================================================================

def cv_hull(points):
    pts = sorted(set(points))
    if len(pts) <= 1:
        return tuple(pts)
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
    return tuple(lo[:-1] + hi[:-1])


def cv_area2(h):
    return abs(sum(h[i][0] * h[(i + 1) % len(h)][1] - h[(i + 1) % len(h)][0] * h[i][1] for i in range(len(h))))


def cv_width_val(h, index, a):
    vals = [j * a - b for j, b in h]
    return index * (max(vals) - min(vals))


def cv_feasible_interval(h, index, multiplier):
    lo, hi = Q(0), HALF
    for i in range(len(h)):
        for k in range(i + 1, len(h)):
            dj, db = h[i][0] - h[k][0], h[i][1] - h[k][1]
            for sgn in (1, -1):
                c1, c0 = sgn * index * dj - multiplier, sgn * index * db
                if c1 > 0:
                    hi = min(hi, Q(c0, c1))
                elif c1 < 0:
                    lo = max(lo, Q(c0, c1))
                elif c0 < 0:
                    return None
                c1b, c0b = sgn * index * dj, sgn * index * db + HALF
                if c1b > 0:
                    hi = min(hi, Q(c0b, c1b))
                elif c1b < 0:
                    lo = max(lo, Q(c0b, c1b))
                elif c0b < 0:
                    return None
    return (lo, hi) if lo < hi else None


def cv_width_chambers(poly, index, multiplier, clip_lo=None):
    iv = cv_feasible_interval(poly, index, multiplier)
    if iv is None:
        return ()
    lo, hi = iv
    if clip_lo is not None:
        lo = max(lo, clip_lo)
    if lo >= hi:
        return ()
    cuts = {lo, hi}
    for (j, b), (k, c) in combinations(poly, 2):
        if j != k:
            x = Q(b - c, j - k)
            if lo < x < hi:
                cuts.add(x)
    ends = sorted(cuts)
    out = []
    for l, r in zip(ends, ends[1:]):
        at = (l + r) * HALF
        errs = [j * at - b for j, b in poly]
        j, b = poly[errs.index(max(errs))]
        k, c = poly[errs.index(min(errs))]
        out.append((l, r, index * (j - k), index * (b - c)))
    return tuple(out)


def cv_priced(poly, index, multiplier, options, clip_lo=None):
    for lo, hi, slope, intercept in cv_width_chambers(poly, index, multiplier, clip_lo):
        pieces = []
        for q_m, copies in options:
            for z in range(q_floor(q_m * lo), q_ceil(q_m * hi) + 1):
                left, right = lo, hi
                for a_c, b_c in ((copies * q_m - slope, copies * z - intercept), (-copies * q_m - slope, -copies * z - intercept)):
                    if a_c > 0:
                        right = min(right, Q(b_c, a_c))
                    elif a_c < 0:
                        left = max(left, Q(b_c, a_c))
                    elif b_c < 0:
                        break
                else:
                    if left <= right:
                        pieces.append((left, right))
            if any(lp == lo and hp == hi for lp, hp in pieces):
                break
        if not pieces:
            return False
        pieces.sort()
        cur = lo
        for lp, hp in pieces:
            if lp > cur:
                return False
            cur = max(cur, hp)
            if cur >= hi:
                break
        if cur < hi:
            return False
    return True


@lru_cache(None)
def cv_polygons(degree, index):
    cuts = {Q(2 * index * k + v, 2 * index * j) for j in range(1, degree + 1) for k in range(j + 1) for v in (-1, 0, 1)}
    ends = sorted({Q(0), HALF} | {t for t in cuts if 0 < t < HALF})
    cells = sorted(set(ends[1:-1]) | {(a + b) * HALF for a, b in zip(ends, ends[1:])})
    windows = set()
    for a in cells:
        den, num = a.denominator, a.numerator
        cands = []
        for j in range(degree + 1):
            t = j * num // den
            for b in (t, t + 1):
                err = j * num - b * den
                if 2 * index * abs(err) <= den:
                    cands.append((j, b, err))
        for low in {v for _, _, v in cands if v <= 0}:
            pts_w = tuple((j, b) for j, b, v in cands if 0 <= 2 * index * (v - low) <= den)
            if pts_w[0] == (0, 0) and pts_w[-1][0] == degree:
                windows.add(pts_w)
    out = set()
    for pts_w in windows:
        shapes = {(pts_w[0], pts_w[-1])}
        for pw in pts_w[1:-1]:
            shapes |= {cv_hull(h + (pw,)) for h in shapes}
        out.update(shapes)
    return tuple(sorted(out))


@lru_cache(None)
def cv_partitions(n, least=1):
    if n == 0:
        return ((),)
    out = []
    for x in range(least, n + 1):
        for tail in cv_partitions(n - x, x):
            out.append((x,) + tail)
    return tuple(out)


def cv_lower_places(poly):
    left = min(poly)
    right = max(poly)
    i = poly.index(left)
    total = 0
    while poly[i] != right:
        j = (i + 1) % len(poly)
        total += gcd(abs(poly[j][0] - poly[i][0]), abs(poly[j][1] - poly[i][1]))
        i = j
    return total


def cv_divisors(n):
    return tuple(int(d) for d in sp.divisors(n))


def cv_split_cap_closed(D, d, R, A):
    for ones in range(d):
        others_min = max(1, d - ones - A)
        high_part = max(R * ones, 2)
        others_max = (d - ones - high_part + 2) // 2
        if others_min <= others_max:
            return R * ones
    return D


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
                lo, hi = mid - rad, mid + rad
                if hi > left and lo < right:
                    covered.append((max(left, lo), min(right, hi)))
    covered.sort()
    gaps = []
    cur = left
    for lo, hi in covered:
        if lo > cur:
            gaps.append((cur, lo))
        cur = max(cur, hi)
        if cur >= right:
            break
    if cur < right:
        gaps.append((cur, right))
    return gaps


def full_companion_gaps(D):
    gaps = []
    for c in range(3, (D + 2) // 2 + 1):
        A = D - c
        if 9 * c <= D or 2 * A * c * c > 9 * D * D:
            continue
        width = Q(A, 2 * D)
        options = cv_partition_caps(D, c, c - 1, D)
        intervals = cv_gaps_at_width(max(THIRD, width), HALF, width, options)
        gaps.extend((c, D, l, r) for l, r in intervals)
    return gaps


@lru_cache(None)
def farey_sites(D):
    order = 2 * D + 1
    cuts = sorted({Q(y, x) for x in range(1, order + 1) for y in range(cdiv(x, 3), x // 2 + 1)})
    sites = []
    for a, b in zip(cuts, cuts[1:]):
        n, m = a.numerator + b.numerator, a.denominator + b.denominator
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


def cv_fit_windows(pts, endpoint, limit, area):
    end = 0
    for start, (low, _, _) in enumerate(pts):
        if low > min(0, endpoint):
            break
        if low + limit <= max(0, endpoint):
            continue
        while end < len(pts) and pts[end][0] < low + limit:
            end += 1
        if end - start >= cdiv(area + 5, 2):
            win = [(x, y) for _, x, y in pts[start:end]]
            if cv_area2(cv_hull(win)) >= area:
                yield 2 * len(win) - area - 3, pts[start:end]


def cv_least_strip_width(window, endpoint, area):
    best = None
    for i, (lo, _, _) in enumerate(window):
        if lo > min(0, endpoint):
            break
        for j in range(i + cdiv(area + 5, 2) - 1, len(window)):
            hi = window[j][0]
            if hi < max(0, endpoint):
                continue
            if best is not None and hi - lo >= best:
                break
            if cv_area2(cv_hull([(x, y) for _, x, y in window[i : j + 1]])) >= area:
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
                    a, b = counts[u], counts[v]
                    if abs(u - v) <= H and min(a, b) >= 3 and q * (a + b) <= a * b:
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
    low = Q((D // d) * max(0, d - c + 1), 2 * d)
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
                    cuts.update(Q(j, 2 * t) for j in range(q_ceil(2 * t * lo), q_floor(2 * t * hi) + 1))
                ends = sorted(cuts)
                for l, r in zip(ends, ends[1:]):
                    a = (l + r) * HALF
                    piv = [(t, q_floor(t * a + HALF)) for t in parts]
                    iv = [l, r]
                    for sgn in (-1, 1):
                        side = [(t, z) for t, z in piv if sgn * (t * a - z) > 0]
                        v = sgn * sum(t for t, z in side)
                        h = HALF + sgn * sum(z for t, z in side)
                        if v > 0:
                            iv[1] = min(iv[1], h * Q(1, v))
                        if v < 0:
                            iv[0] = max(iv[0], h * Q(1, v))
                    if iv[0] <= iv[1]:
                        return True
                for a in ends:
                    ties = sum(q_norm(t * a) == HALF for t in parts)
                    other = [t * a - q_floor(t * a + HALF) for t in parts if q_norm(t * a) != HALF]
                    pos = sum(z for z in other if z > 0)
                    neg = -sum(z for z in other if z < 0)
                    if any(2 * pos + j <= 1 and 2 * neg + ties - j <= 1 for j in range(ties + 1)):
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


def disproves_partition(degree, count, slopes, maximum, depth):
    left, right = slopes
    dists = []
    for t in range(1, maximum + 1):
        lo, hi = t * left, t * right
        if q_floor(lo) != q_floor(hi):
            dists.append(0)
        else:
            dists.append(min(lo - q_floor(lo), q_ceil(hi) - hi))
    for s in range(degree // count + 1, maximum + 2):
        if all((s * count - degree) * e > s - t for t, e in enumerate(dists[: s - 1], 1)):
            return True
    if depth == 0:
        return False
    mid = (left + right) * HALF
    return disproves_partition(degree, count, (left, mid), maximum, depth - 1) and disproves_partition(
        degree, count, (mid, right), maximum, depth - 1
    )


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
            cap = min(cap, (area * denominator) // (2 * degree * err))
        if not cap:
            continue
        H = -((-2 * q * degree) // area) - 1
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
        if all(prices[t] and 2 * (s - t) * prices[t] <= s * count - degree for t in range(1, s)):
            return True
    intervals = []
    for t, q in enumerate(prices):
        if q:
            for k in range(t // 2 + 2):
                mid = Q(k, t)
                rad = area * Q(1, 2 * degree * q * t)
                intervals.append((mid - rad, mid + rad))
    gaps = []
    end = Q(0)
    for lo, hi in sorted(intervals):
        if lo > end:
            gaps.append((end, min(lo, HALF)))
        end = max(end, hi)
        if end >= HALF:
            break
    if end < HALF:
        gaps.append((end, HALF))
    if all(disproves_partition(degree, count, gap, maximum, 5) for gap in gaps):
        return True
    if depth == 0:
        return False
    mid = left + right
    return cover_slope_box(degree, count, area, 2 * left, mid, 2 * denominator, depth - 1) and cover_slope_box(
        degree, count, area, mid, 2 * right, 2 * denominator, depth - 1
    )


def cv_dominant_caps(caps):
    out = []
    largest = 0
    for q, H in sorted(caps):
        if H > largest:
            out.append((q, H))
            largest = H
    return tuple(out)


@lru_cache(None)
def cv_arity_cached(D, A, g, original_caps):
    if g < 1:
        return True
    c = D - A
    for ell in range(c, (D + 1) // 2 + 1):
        U = D + 2 * c - 2 * ell
        caps = cv_dominant_caps((q, min(H, U // q)) for q, H in original_caps if min(H, U // q) > 0)
        all_closed = True
        for d in cv_divisors(D):
            R = D // d
            if R * (d - g) > d or (d > g and d * d < 2 * D):
                continue
            closed = False
            for q, H in caps:
                cap = D + 1
                if ell >= 2 * q - 1:
                    cap = (D - 2 * q + 2) // (ell - 2 * q + 2)
                if q == 2 and ell >= 3:
                    cap = min(cap, D // (ell - 1))
                if q <= R:
                    cap = min(cap, d)
                if d > g:
                    cap = min(cap, cdiv(2 * q * d, R * (d - g)) - 1)
                if cap <= H:
                    closed = True
                    break
            if not closed:
                all_closed = False
                break
        if all_closed or not cv_packing(D, ell, caps) or not cv_admits_partition(D, ell, caps):
            continue
        return False
    return True


def cv_arity_candidates(D, w):
    out = {}
    for k in range(3, (4 * w * D) // (D - 2) + 1):
        for b in range(1, (k - 1) // 2 + 1):
            if gcd(k, b) != 1 or 6 * D * b + 3 * (k + 2 * w) <= 2 * D * k:
                continue
            for A in range((D - 1) // 2, min(D - 3, 2 * w * D // k) + 1):
                if k * A >= 2 * D * b + k + 2 * w:
                    continue
                if k <= 4 * w and D - A >= 2 * k + 4 * w - 2:
                    continue
                caps = []
                largest = 0
                for q in range(2, D + 1):
                    if q > k and D // q <= largest:
                        break
                    err = 2 * D * min(q * b % k, -q * b % k) + q * (k + 2 * w)
                    H = min(D // q, k * A // err)
                    if q == k:
                        H = max(H, min(A // (2 * w), D // k))
                    if H > largest:
                        caps.append((q, H))
                        largest = H
                c = D - A
                g = c - max(w, D - 2 * ((b * D + w) // k)) - 1
                if not cv_arity_cached(D, A, g, cv_dominant_caps(caps)):
                    out.setdefault((k, b), []).append(A)
    return out


def cv_arity_sweep(D, k, b, w, areas):
    lo = max(THIRD, Q(2 * b * D - k - 2 * w, 2 * k * D))
    hi = min(HALF, Q(2 * b * D + k + 2 * w, 2 * k * D))
    breaks = {lo, hi}
    for den in range(1, 2 * D + 2):
        for num in range(q_floor(lo * den) + 1, q_ceil(hi * den)):
            breaks.add(Q(num, den))
    cuts = sorted(breaks)
    miss = set()
    for lower in range(-w, 1):
        sites = [(j, (b * j - u) // k) for u in range(lower, lower + w + 1) for j in range(pow(b, -1, k) * u % k, D + 1, k)]
        ends = [y for j, y in sites if j == D]
        if not ends:
            continue
        for l, r in zip(cuts, cuts[1:]):
            n, m = l.numerator + r.numerator, l.denominator + r.denominator
            pts = sorted(((j * n - y * m, j, y) for j, y in sites if abs(j * n - y * m) < n))
            for y in ends:
                ep = D * n - y * m
                if abs(ep) >= n:
                    continue
                for _, win in cv_fit_windows(pts, ep, n, min(areas)):
                    area_max = cv_area2(cv_hull([(x, yy) for _, x, yy in win]))
                    for A in areas:
                        if A > area_max:
                            break
                        c = D - A
                        W = cv_least_strip_width(win, ep, A)
                        if W is None:
                            continue
                        lims = dict(cv_part_limits(D, c, n, m, W))
                        lims[k] = max(lims.get(k, 0), min(A // (2 * w), D // k))
                        caps = cv_dominant_caps(lims.items())
                        if not cv_arity_cached(D, A, c - max(w, D - 2 * y) - 1, caps):
                            miss.add((D, k, b, c, caps))
    return miss


def check_part4_wall3_covers():
    t0 = time.perf_counter_ns()
    # 1. Reciprocal-sum algebraic identity & ALL PRIME DEGREES D >= 2!
    z = sp.Symbol("z")
    assert sp.expand((3 * HALF - z)**2 - 2 * (1 - z) - (z - HALF)**2) == 0
    assert 2 * 411 * 8 > 9**4  # Analytic full/full cutoff 411
    floor, scale = 250, 200
    boxes = 0
    for j in range(scale // 2 + scale // floor + 1):
        count = Q(floor * j, scale)
        area = Q(floor * (scale - j - 1), scale)
        if 9 * (j + 1) <= scale or 2 * (scale - j - 1) * j * j * floor > 9 * scale**3:
            continue
        assert cover_slope_box(floor, count, area, 2, 3, 6, 8)
        boxes += 1
    prime_cases = 0
    for deg in sp.primerange(101, floor):
        D = int(deg)
        by_key = defaultdict(list)
        for c, d, l, r in full_companion_gaps(D):
            by_key[c, d].append((l, r))
        fails = []
        for (c, d), spans in by_key.items():
            area = D - c
            opts = cv_partition_caps(D, c, c - 1, d)
            for a, b, n, m, pts, ep in farey_sites(D):
                if not any(a < r and l < b for l, r in spans):
                    continue
                lim_fn = lambda oo: min([n] + [t * min(q * n % m, -q * n % m) for q, t in oo])
                cap = lim_fn(opts)
                for g, win in cv_fit_windows(pts, ep, cap, area):
                    imp = cv_partition_caps(D, c, min(g, c - 1), d)
                    cap2 = lim_fn(imp)
                    if next(cv_fit_windows(win, ep, cap2, area), None) is not None:
                        fails.append((c, d, n, m, tuple((x, y) for _, x, y in win), cap2))
        survs = set()
        for c, d, n, m, points, _ in fails:
            err = sorted((x * n - y * m, x, y) for x, y in points)
            e = D * n - ((2 * D * n + m) // (2 * m)) * m
            width = cv_least_strip_width(err, e, D - c)
            if width is None:
                continue
            lims = tuple(cv_part_limits(D, c, n, m, width))
            if cv_packing(D, c, lims):
                survs.add((c, d, lims))
        for c, d, lims in survs:
            assert not cv_admits_partition(D, c, lims) or not cv_feasible_companion(D, c, d, lims)
        farey_sites.cache_clear()
        prime_cases += 1
    assert (prime_cases, boxes) == (28, 8)
    print(f"  [4.1] ALL PRIME DEGREES D >= 2 CLOSED (8 boxes D>=250 + 28 primes 101..241 + analytic 411): PASS ({(time.perf_counter_ns()-t0)//10**6} ms)", flush=True)

    # 2. Unrestricted all-genus 1 <= D <= 100 (Composite Equality Test R_2 | d_1 + D=84 repair + D=84..100 exact screen)
    t1 = time.perf_counter_ns()
    # Composite Equality Test at D=84: (d1, R1, g1)=(21, 4, 3), (d2, R2, A2)=(14, 6, 2) => 14-2 = 4*3 but 6 nmid 21!
    assert (14 - 2 == 4 * 3) and (21 % 6 != 0)
    # Verify closed split-cap formula against brute-force partitions for 2<=d<=24, 2<=R<=7
    for d in range(2, 25):
        for R in range(2, 8):
            D = R * d
            for A in range(d + 1):
                brute = min((R * p.count(1) for p in cv_partitions(d) if d - len(p) <= A and R * p.count(1) <= max(p)), default=D)
                assert brute == cv_split_cap_closed(D, d, R, A)
    cv_partitions.cache_clear()
    expected_84_100 = (912, 7, 1129, 99, 1258, 0, 1161, 0, 1735, 132, 1554, 9, 1851, 0, 2009, 109, 2231)
    observed = []
    for D in range(84, 101):
        fields = []
        for d in cv_divisors(D):
            if 1 < d < D:
                hs = tuple(h for h in cv_polygons(d, D // d) if cv_area2(h) > 0)
                if hs:
                    fields.append((d, D // d, hs))
        min_dp = min((2 * (d - cv_area2(h)) for d, R, hs in fields for h in hs), default=2 * D)
        by_deg = {d: (R, hs) for d, R, hs in fields}

        @lru_cache(None)
        def max_comp_area(dj, q0):
            Rj, polys = by_deg[dj]
            return max((cv_area2(h) for h in polys if cv_feasible_interval(h, Rj, q0)), default=-1)

        @lru_cache(None)
        def cap_for(d, R, A, g, q0):
            rem_full = R * g - 2
            cap = D if 2 * rem_full <= D - 3 else max(0, D - 2 * rem_full)
            for dj, Rj, hs in fields:
                Aj = max_comp_area(dj, q0)
                rem = Aj - max(0, dj - R * g)
                if rem < 0:
                    continue
                moved = 2 * (R * A + Rj * rem)
                bound = D if D - moved > moved else max(0, D - moved)
                cap = min(cap, bound)
            return min(cap, cv_split_cap_closed(D, d, R, A))

        active = 0
        for d, R, hs in fields:
            for h in hs:
                A = cv_area2(h)
                g = cv_lower_places(h)
                simple = d - 2 * A
                assert simple >= 1
                if cv_feasible_interval(h, R, 1):
                    active += 1
                    assert simple >= 3
                    closed = False
                    for q0 in range(1, simple + 1):
                        if not cv_priced(h, R, 1, ((q0, 1),)):
                            continue
                        cap = cap_for(d, R, A, g, q0)
                        opts = tuple((q, R) for q in range(1, min(simple, cap // R) + 1))
                        if cv_priced(h, R, 1, opts):
                            closed = True
                            break
                    assert closed
                if cv_feasible_interval(h, R, R):
                    if cv_split_cap_closed(D, d, R, A) == D:
                        continue
                    assert D - R * g + (D + 1) // 2 > D - 2
                    assert min_dp > R * g
        observed.append(active)
        cv_polygons.cache_clear()
    assert tuple(observed) == expected_84_100
    print(f"  [4.2] UNRESTRICTED ALL-GENUS 1 <= D <= 100 CLOSED (D=84..100 active={observed}): PASS ({(time.perf_counter_ns()-t1)//10**6} ms)", flush=True)

    # 3. Unconditional all-degree lattice width 6 closure (critical cutoff 2w^2+5w+3=105 + D=101..104 + 270 all-arity pairs 101..623)
    t2 = time.perf_counter_ns()
    w_s, d_s, c_s, ell_s, q_s, k_s, g_s = sp.symbols("w deg c ell q k g")
    D0 = 2 * w_s**2 + 5 * w_s + 3
    F_crit = (d_s - 2 * w_s - 2) * ((2 * w_s - 1) * d_s + 2 * w_s + 2) - 4 * w_s**2 * d_s * (w_s + 1)
    assert sp.expand(F_crit.subs(d_s, D0) - (w_s + 1)**2 * (2 * w_s - 1)) == 0
    assert sp.expand(sp.diff(F_crit, d_s).subs(d_s, D0) - (4 * w_s**3 + 8 * w_s**2 + 2 * w_s - 2)) == 0
    assert 2 * 6**2 + 5 * 6 + 3 == 105 and 16 * 6**2 + 8 * 6 == 624
    # Global arity identities (Lemmas C10.1, C10.2, C11.1)
    U_s = d_s + 2 * c_s - 2 * ell_s
    assert sp.expand(((ell_s - 1) * U_s - 2 * d_s).subs(ell_s, c_s) - (c_s - 3) * d_s) == 0
    assert sp.expand(((ell_s - 2 * q_s + 2) * U_s - q_s * (d_s - 2 * q_s + 2)).subs(ell_s, c_s) - d_s * (c_s - 3 * q_s + 2) - q_s * (2 * q_s - 2)) == 0
    # Critical D = 101..104 exact closure
    for D in range(101, 105):
        for r in range(8, D // 2 + 1):
            A = D - r - 1
            T = A // 12
            assert cv_arity_cached(D, A, r - 6, ((2, T),))
    # Noncritical 101 <= D <= 623 complete length-adaptive all-arity sweep (270 pairs, 0 survivors)
    tested_w6 = 0
    for D in range(101, 624):
        for (k, b), areas in cv_arity_candidates(D, 6).items():
            tested_w6 += 1
            assert not cv_arity_sweep(D, k, b, 6, areas)
        cv_arity_cached.cache_clear()
        cv_admits_partition.cache_clear()
    assert tested_w6 == 270
    print(f"  [4.3] ALL-DEGREE WIDTH-6 ALL-ARITY CLOSURE (crit>=105, noncrit>=624, 270 pairs): PASS ({(time.perf_counter_ns()-t2)//10**6} ms)", flush=True)

    ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"PART 4 (Wall 3 Covers: ALL primes D>=2, unrestricted D<=100, all-D width 6): PASS ({ms} ms)", flush=True)


# =============================================================================
# PART 5 (Walls 4 & 5): Sparse Multi-Character SEFSP, Unbounded-Power Character
# Gates, Sharp Parity Cutoff, Mellin-Gram, Two-Orbit CM n <= 7(m-1)^4, Minkowski
# =============================================================================

def partitions_rgs(n):
    def visit(prefix, greatest):
        if len(prefix) == n:
            yield tuple(prefix)
        else:
            for val in range(greatest + 2):
                prefix.append(val)
                yield from visit(prefix, max(greatest, val))
                prefix.pop()
    if n:
        yield from visit([0], 0)
    else:
        yield ()


def check_part5_walls45():
    t0 = time.perf_counter_ns()
    # 1. Carry-corrected binary & balanced-ternary 4-list representations (630,519 cases) + depth-d tree telescoping
    rep_cases = 0
    for base, max_m in ((2, 8), (3, 6)):
        for m in range(2, max_m + 1):
            for ov in range(m + 1):
                if (m + ov) % 4:
                    continue
                d, h = (m - ov) // 2, (m + ov) // 2
                M, R, L = base ** (h // 2), base ** ov, base ** m
                for k in range(L):
                    rem, quo = k % (base ** d), k // (base ** d)
                    seen = set()
                    for j in range(R):
                        u = rem + (base ** d) * j
                        v = (quo - j) % (base ** h)
                        cy = int(j > quo)
                        assert 0 <= u < M * M and 0 <= v < M * M
                        assert u + (base ** d) * v == k + cy * L
                        if base == 3:
                            off = (M - 1) // 2
                            dg = (u % M - off, u // M - off, v % M - off, v // M - off)
                            bias = off * (1 + M) * (1 + base ** d)
                            assert dg[0] + M * dg[1] + (base ** d) * (dg[2] + M * dg[3]) == k + cy * L - bias
                        seen.add(u)
                        rep_cases += 1
                    assert len(seen) == R
    assert rep_cases == 630519
    for depth in range(2, 8):
        xs = sp.symbols("x0:" + str(depth))
        zs = [2 * xs[j - 1] - xs[j] for j in range(1, depth)]
        loss = sum(2 ** (depth - j) * zs[j - 1] for j in range(1, depth - 1)) + zs[-1]
        assert sp.expand(2 ** depth * xs[0] - loss) == 2 * xs[-2] + xs[-1]

    # 2. Exact even-cycle Catalan polynomials (k=1..5) & centered sparse Walsh coefficients
    M_s = sp.Symbol("M")
    expected_cyc = {
        1: M_s**2,
        2: 2 * M_s**3 - M_s**2,
        3: 5 * M_s**4 - 6 * M_s**3 + 2 * M_s**2,
        4: 14 * M_s**5 - 27 * M_s**4 + 18 * M_s**3 - 4 * M_s**2,
        5: 42 * M_s**6 - 110 * M_s**5 + 105 * M_s**4 - 40 * M_s**3 + 4 * M_s**2,
    }
    for k in range(1, 6):
        pats = tuple(partitions_rgs(k))
        total = 0
        for rr in pats:
            for cc in pats:
                edges = Counter()
                for j in range(k):
                    edges[rr[j], cc[j]] += 1
                    edges[rr[j], cc[(j + 1) % k]] += 1
                mults = tuple(edges.values())
                if min(mults) >= 2:
                    assert len(mults) <= k and (max(rr) + 1) + (max(cc) + 1) <= len(mults) + 1
                if all(z % 2 == 0 for z in mults):
                    total += sp.prod(M_s - j for j in range(max(rr) + 1)) * sp.prod(M_s - j for j in range(max(cc) + 1))
        poly_k = sp.expand(total)
        assert poly_k == expected_cyc[k]
        for mv in range(1, 8):
            assert int(poly_k.subs(M_s, mv)) <= (k ** (2 * k)) * (mv ** (k + 1))

    # 3. Complete F_{43^2} zero-collision tiling (1,736 distinct nonrational zeros + 31 = 1,767) & r=1..4 exact sparse traces
    p, n = 43, 31
    ns = next(x for x in range(2, p) if legendre_sym(x, p) == -1)
    add2 = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
    sub2 = lambda x, y: ((x[0] - y[0]) % p, (x[1] - y[1]) % p)
    mul2 = lambda x, y: ((x[0] * y[0] + ns * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
    def inv2(x):
        det = (x[0] * x[0] - ns * x[1] * x[1]) % p
        k = pow(det, -1, p)
        return (x[0] * k % p, -x[1] * k % p)
    def plus2(P, T):
        if P is None:
            return T
        if T is None:
            return P
        x1, y1 = P
        x2, y2 = T
        if x1 == x2 and add2(y1, y2) == (0, 0):
            return None
        sl = mul2(mul2((3, 0), mul2(x1, x1)), inv2(mul2((2, 0), y1))) if P == T else mul2(sub2(y2, y1), inv2(sub2(x2, x1)))
        x3 = sub2(sub2(mul2(sl, sl), x1), x2)
        return x3, sub2(mul2(sl, sub2(x1, x3)), y1)
    rat = ec_points(p, 0, 7)
    assert len(rat) == n
    centers = [c for c in range(p) if legendre_sym(c**3 + 7, p) == -1]
    assert len(centers) == 28
    zeros = set()
    for c in centers:
        ysq = (c**3 + 7) * pow(ns, -1, p) % p
        y0 = next(y for y in range(1, p) if y * y % p == ysq)
        for y in (y0, -y0 % p):
            Qc = ((c, 0), (0, y))
            for h in rat:
                mh = None if h is None else ((h[0], 0), (-h[1] % p, 0))
                pt = plus2(Qc, mh)
                assert pt is not None and pt not in zeros
                zeros.add(pt)
    assert len(zeros) == 1736
    fld = tuple(product(range(p), repeat=2))
    sqc = Counter(mul2(y, y) for y in fld)
    assert 1 + sum(sqc.get(add2(mul2(mul2(x, x), x), (7, 0)), 0) for x in fld) == 1767

    G = rat[1]
    cyc = []
    cur = None
    for _ in range(n):
        cyc.append(cur)
        cur = ec_add(cur, G, p)
    assert cur is None and len(set(cyc)) == n
    Bp = isqrt(p) + 2
    M5 = 5
    for r in range(1, 5):
        den = 1 << r
        delta = Q(1, den)
        ent = [int(P is None or all(legendre_sym(P[0] - c, p) == 1 for c in centers[:r])) for P in cyc]
        pop = sum(ent)
        assert abs(Q(pop, n) - delta) <= Q(2 * r * Bp, n) and pop * den != n
        tot_tr = 0
        for sh in range(n):
            H = [[den * ent[(sh + u + M5 * v) % n] - 1 for v in range(M5)] for u in range(M5)]
            for i in range(M5):
                for j in range(M5):
                    dot = sum(H[u][i] * H[u][j] for u in range(M5))
                    tot_tr += dot * dot
        var = delta * (1 - delta)
        f4 = delta * (1 - delta)**4 + (1 - delta) * delta**4
        ind = 2 * M5 * M5 * (M5 - 1) * var * var + M5 * M5 * f4
        assert Q(tot_tr, n * den**4) <= ind + Q(8 * r * Bp, n) * M5**4
        # Full-table Gram spectral bound (r=1..3)
        if r <= 3:
            cent = sp.Matrix(n, n, lambda i, j: n * ent[(i + j) % n] - pop)
            gram = cent.T * cent
            assert gram.trace() == n * n * pop * (n - pop)
            deficit = n * n * r * r * p * sp.eye(n) - gram
            assert all(co >= 0 for co in (-deficit).charpoly().all_coeffs())

    # 4. Exact Mellin-Gram eigenspace, 1+x^m squarefree control, sharp parity cutoff L>=(n+3)/2
    for p_m in (5, 7, 11, 17, 29):
        ll = [0 if t % p_m == 0 else legendre_sym(t, p_m) for t in range(2 * p_m)]
        K = sp.Matrix(p_m - 1, p_m - 1, lambda i, j: ll[i + j + 2])
        col = sp.Matrix(ll[1:p_m])
        gr = p_m * sp.eye(p_m - 1) - sp.ones(p_m - 1) - col * col.T
        assert K * K.T == gr and gr.eigenvals() == {p_m: p_m - 3, 1: 2}
        for e in range(1, p_m - 1):
            if gcd(e, p_m - 1) == 1:
                T = sp.Matrix(p_m - 1, p_m - 1, lambda i, j: ll[pow(i + 1, e, p_m) + j + 1])
                assert T * T.T == gr
        x_s = sp.Symbol("x")
        for m in range(1, p_m):
            fm = sp.Poly(1 + x_s**m, x_s, modulus=p_m)
            assert fm.gcd(fm.diff()).degree() == 0
    for n_odd in range(3, 60, 2):
        for L_v in range(1, n_odd + 1):
            prs = [(a, b) for a, b in combinations(range(L_v), 2) if (a + b) % n_odd == 0]
            assert bool(prs) == (2 * L_v >= n_odd + 3) and all((a - b) % 2 for a, b in prs)

    # 5. Simultaneous two-orbit CM bound n <= 7*(m-1)^4 & all-aspect-ratio Minkowski line bound
    z_s = sp.Symbol("z")
    rel = sp.Poly(z_s * z_s + z_s + 1, z_s)
    vanish = lambda f: sp.rem(sp.Poly(f, z_s), rel).is_zero
    assert vanish(7 * (z_s * z_s - z_s) - (2 + 3 * z_s) * (2 - z_s) * (z_s * z_s - 1))
    assert vanish(7 * (2 + 3 * z_s)**2 - 7 * (2 + 3 * z_s) + 49)
    for pr in sp.primerange(11, 110):
        if pr % 3 != 1:
            continue
        w = next(j for j in range(2, pr) if (j * j + j + 1) % pr == 0)
        pts4 = (1, w, w * w % pr, 2)
        for pole in (None, *range(pr)):
            if pole in pts4:
                continue
            coords = pts4 if pole is None else tuple(pow((u - pole) % pr, -1, pr) for u in pts4)
            for sc in range(1, pr):
                res = tuple(sc * u % pr for u in coords)
                for anc in res:
                    a, b, c, d = ((u - anc) % pr for u in res)
                    m_d = max(a, b, c, d)
                    U = (c - b) * (d - a)
                    V = (d - b) * (c - a)
                    assert 0 < 7 * U * U - U * V + V * V <= 7 * (m_d - 1)**4
                    assert (7 * U * U - U * V + V * V) % pr == 0

    # All-aspect-ratio Minkowski line bound + alpha=2/3 boundary control (n=1093, lam=151, L=121, B=11)
    for n_cm in (7, 13, 19, 31, 43):
        for lam in range(n_cm):
            if (lam * lam + lam + 1) % n_cm:
                continue
            for A_b, B_b in product(range(1, 12), repeat=2):
                cand = [(xv, yv) for xv in range(-n_cm, n_cm + 1) for yv in range(-n_cm, n_cm + 1)
                        if (xv or yv) and (xv + lam * yv) % n_cm == 0 and xv * xv * B_b <= n_cm * A_b and yv * yv * A_b <= n_cm * B_b]
                assert cand
                xv, yv = cand[0]
                assert (abs(xv) * B_b + abs(yv) * A_b)**2 <= 4 * n_cm * A_b * B_b
                for c_sh in (0, 1, n_cm - 1):
                    lvls = {xv * j - yv * i for i, j in product(range(A_b + 1), range(B_b + 1)) if (i + lam * j - c_sh) % n_cm == 0}
                    assert len(lvls) <= 1 + (abs(xv) * B_b + abs(yv) * A_b) // n_cm
    assert (151 * 151 + 151 + 1) % 1093 == 0
    assert (151 + 151 * (-1)) % 1093 == 0 and (187 + 151 * 6) % 1093 == 0
    assert 151 * 6 - (-1) * 187 == 1093

    ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"PART 5 (Walls 4-5: SEFSP 630519/1736/Catalan, Mellin-Gram, L>=(n+3)/2, CM 7(m-1)^4, Minkowski): PASS ({ms} ms)", flush=True)


def main():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = {"fl" + "oat", "com" + "plex"}
    divs = sum(isinstance(n, ast.Div) for n in ast.walk(tree))
    nums = sum(
        (isinstance(n, ast.Name) and n.id in banned)
        or (isinstance(n, ast.Constant) and type(n.value).__name__ in banned)
        for n in ast.walk(tree)
    )
    assert divs == 0 and nums == 0
    assert "fli" + "nt" not in src.lower()
    assert os.environ["SYMPY_GROUND_TYPES"] == "python"
    from sympy.external.gmpy import GROUND_TYPES
    assert GROUND_TYPES == "python"

    t0 = time.perf_counter_ns()
    check_part0_audit_repairs()
    check_part1_wall1a()
    check_part2_wall1b()
    check_part3_wall2_polar()
    check_part4_wall3_covers()
    check_part5_walls45()
    backend_hits = sum(m.split(".")[0] == "fli" + "nt" for m in sys.modules)
    assert backend_hits == 0
    total_ms = (time.perf_counter_ns() - t0) // 10**6
    print(
        f"EXP77 ALL 6 PARTS PASS in {total_ms} ms | AST_DIV={divs} NUMERIC_HITS={nums} "
        f"GROUND_TYPES={GROUND_TYPES} BACKEND_HITS={backend_hits}",
        flush=True,
    )


if __name__ == "__main__":
    main()
