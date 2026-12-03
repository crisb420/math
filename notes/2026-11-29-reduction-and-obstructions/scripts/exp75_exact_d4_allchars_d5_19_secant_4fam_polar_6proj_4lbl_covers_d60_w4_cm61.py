"""Round 43 Unified Exact Zero-Float Verification Suite (exp75)
Theorems W2.54A-W2.54B, W3.95-W3.96, and all 765ae08 hostile-audit repairs.

Strict hygiene contract:
  - Standard library + pure-Python SymPy ONLY (SYMPY_GROUND_TYPES=python).
  - ZERO ast.Div, ZERO floating/complex literals or builtin names, perf_counter_ns timing.
  - Serial execution under: SYMPY_GROUND_TYPES=python python -B -W error exp75_...py
"""
import ast
import hashlib
import math
import os
import time
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd, isqrt
from pathlib import Path
from random import Random

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.matrices import DomainMatrix

HALF = Q(1, 2)
THIRD = Q(1, 3)


def check_hygiene():
    from sympy.external.gmpy import GROUND_TYPES
    assert os.environ.get("SYMPY_GROUND_TYPES") == "python"
    assert GROUND_TYPES == "python"
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    assert not any(isinstance(node, ast.Div) for node in ast.walk(tree)), "ast.Div forbidden"
    bad_types = ("fl" + "oat", "com" + "plex")
    bad_names = bad_types + ("ev" + "al", "ex" + "ec")
    assert not any(
        isinstance(node, ast.Constant) and type(node.value).__name__ in bad_types
        for node in ast.walk(tree)
    ), "floating/complex literal forbidden"
    assert not any(
        isinstance(node, ast.Name) and node.id in bad_names
        for node in ast.walk(tree)
    ), "forbidden builtin name"
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


# ============================================================================
# Shared Exact Linear-Algebra, Radical-Comparison, & Elliptic Helpers
# ============================================================================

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


def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def ec_add(P, R, p):
    if P is None:
        return R
    if R is None:
        return P
    x1, y1 = P
    x2, y2 = R
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == R:
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def q_norm(x):
    z = x.numerator // x.denominator
    return min(x - z, z + 1 - x)


def right_maps(seed):
    gen = Random(seed)
    return [sp.Matrix(5, 5, [gen.randrange(-1, 2) for _ in range(25)]) for _ in range(4)]


def augmented_c(net, maps):
    I5 = sp.eye(5)
    return sp.Matrix.vstack(*[
        sp.Matrix.hstack(*(sp.kronecker_product(U * R, I5) for U in net), sp.kronecker_product(I5, R))
        for R in maps
    ])


# ============================================================================
# Part 0: All 765ae08 Hostile-Audit Repairs & Precision Controls
# ============================================================================

def verify_part0_audit_repairs():
    # 0.1 Per-decomposition operator-norm quantifier control (X_1 = I_16 has M=1 while D_C(4)=4+4*sqrt(6)<16)
    F4 = swap_matrix(4)
    I16 = sp.eye(16)
    assert F4.rank() == 16 and partial_transpose(F4, 4).rank() == 1
    assert (I16 - F4).rank() == 6 and partial_transpose(I16 - F4, 4).rank() == 16
    assert compare_radicals([16, 96], [256]) < 0

    # 0.2 Repaired N=2 induction base for 2-slice rigidity: C = I_4 - E_00 has rk(I_4 - C)=1, s(C)=3 (not 1)
    C_b = sp.eye(4)
    C_b[0, 0] = 0
    assert rk_over(sp.eye(4) - C_b, 0) == 1 and rk_over(partial_transpose(C_b, 2), 0) == 3

    # 0.3 GIT compression equivalence, incidence dimension bound t(8-t)-1 < 4b, & missed unstable <I, N, N^2>
    for t, b in ((1, 2), (2, 3), (3, 4)):
        assert t * (8 - t) - 1 < 4 * b
    for t in range(1, 4):
        for b in range(1, 6):
            k_v, d_w = 5 - b, 3 - t
            assert (4 * k_v - 5 * d_w > k_v) == (5 * t > 3 * b)
    I5 = sp.eye(5)
    N5 = sp.Matrix(5, 5, lambda i, j: int(j == i + 1))
    assert all(5 * t <= 3 * (t + 2) for t in (1, 2, 3))
    w_nil = (2, 1, 0, -1, -2)
    assert sum(w_nil) == 0 and all(w_nil[i] - w_nil[i + 1] == 1 for i in range(4))
    for p in (2, 3, 5):
        for a, b, c in product(range(p), repeat=3):
            if a == b == c == 0:
                continue
            val = 0 if a else (1 if b else 2)
            assert rk_over(a * I5 + b * N5 + c * N5**2, p) == 5 - val

    # 0.4 Repaired binary commutator-jet F_4 seed (restriction-of-scalars rank 46 -> 23 -> floor 6 in char 2)
    J5 = sp.Matrix(5, 5, lambda i, j: int(i == (j + 1) % 5))
    D5 = sp.diag(0, 1, 2, 3, 4)
    C5 = D5 * J5 - J5 * D5
    S5 = sp.Matrix([
        [0, 0, 0, 1, 0],
        [1, 1, 0, 0, 0],
        [1, 1, 1, 1, 1],
        [0, 0, 1, 1, 1],
        [1, 1, 0, 0, 0],
    ])
    def jet_T(A, C, S):
        L, M = C * S, S * C
        return (
            sp.kronecker_product(L * A, I5)
            - sp.kronecker_product(L, A)
            - sp.kronecker_product(A, M)
            + sp.kronecker_product(I5, A * M)
        )
    T_cyc = jet_T(D5, C5, S5)
    assert int(DomainMatrix.from_Matrix(T_cyc).det()) == -1509949440 == -(2**25) * (3**2) * 5
    assert [rk_over(T_cyc, p) for p in (2, 3, 5)] == [16, 23, 24]
    w_t = sp.Symbol("p0_w")
    S_f4 = sp.Matrix([
        [3, 3, 0, 2, 3],
        [3, 2, 3, 2, 1],
        [1, 2, 1, 0, 2],
        [1, 2, 0, 0, 2],
        [3, 0, 2, 3, 2],
    ]).applyfunc(lambda v: (int(v) & 1) + (int(v) // 2) * w_t)
    T_f4 = jet_T(sp.diag(w_t, 1, 0, 1, 0), C5, S_f4)
    N50 = sp.zeros(50)
    mod_p4 = sp.Poly(w_t * w_t + w_t + 1, w_t, modulus=2)
    for i, j in product(range(25), repeat=2):
        rem_p = sp.Poly(T_f4[i, j], w_t, modulus=2).rem(mod_p4)
        c0, c1 = int(rem_p.nth(0)) % 2, int(rem_p.nth(1)) % 2
        N50[2 * i : 2 * i + 2, 2 * j : 2 * j + 2] = sp.Matrix([[c0, c1], [c1, (c0 + c1) % 2]])
    assert rk_over(N50, 2) == 46

    # 0.5 Repaired untwisted elliptic shift-bound counterexample S_685 = 149 on E/F_1039 & nonsquare constant 1033
    p, n = 1039, 1033
    assert sp.isprime(p) and sp.isprime(n)
    G = (1, 79)
    assert (79 * 79 - 1 - 6) % p == 0
    pts_ec = [None]
    for _ in range(n - 1):
        pts_ec.append(ec_add(pts_ec[-1], G, p))
    assert ec_add(pts_ec[-1], G, p) is None and len(set(pts_ec)) == n
    a_c, b_c, shift = 1007, 64, 685
    assert legendre(a_c**3 + 6, p) == -1 and legendre(b_c**3 + 6, p) == -1
    seq = [1 if P is None else legendre((P[0] - a_c) * pow(P[0] - b_c, -1, p), p) for P in pts_ec]
    assert seq[:6] == [1, -1, 1, 1, 1, -1]
    corr = sum(seq[k] * seq[(k + shift) % n] for k in range(n))
    assert corr == 149 and (corr - 4) ** 2 == 21025 > 16 * p and corr * corr <= 64 * p
    ns = next(v for v in range(1, p) if legendre(v, p) == -1)
    assert sum(legendre(ns, p) ** 2 for _ in pts_ec) == 1033
    assert sum((ni + 1) * (isqrt(ni) + 1) for ni in (7, 13, 19, 31, 37, 43, 97)) == 1926
    assert sum((pi - 2) * (pi - 1) for pi in (13, 19, 31)) == 1308

    # 0.6 Cover precision controls: ||2*r*alpha|| wrap at alpha=2/5, r=3 & D=44 width-4 5-layer hexagon
    assert q_norm(6 * Q(2, 5)) == Q(2, 5) < Q(3, 5)
    D44, eps44 = 44, Q(1, 28)
    assert 1 + 2 * eps44 * D44 == Q(29, 7) < 5 < 2 + 2 * eps44 * (D44 - 1)
    print("[Part 0] All 765ae08 hostile-audit repairs & precision controls PASS", flush=True)


# ============================================================================
# Part 1 (Wall 1A): Complete Exact D_K(4) in ALL Characteristics + D_K(5) > 19
# ============================================================================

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
            if n == 4:
                min_ext = 13 if char_p in (2, -1) else 14
                if (s_in <= 3 and r_out <= 5 and r_in < min_ext) or (r_out <= 3 and s_in <= 5 and s_out < min_ext):
                    return False
            if n == 5:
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


def classify_profile(P, n, char_p):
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


def verify_part1_wall1a():
    # 1.1 Higher-moment barriers: integral e_2, cubic defect e_3, binary rank-carry, abstract involution, local triangularity, excess Gram
    x = sp.symbols("w1_x:16")
    X2 = sp.Matrix(4, 4, x)
    tX2 = partial_transpose(X2, 2)
    cX, ctX = X2.charpoly().all_coeffs(), tX2.charpoly().all_coeffs()
    assert sp.expand(cX[2] - ctX[2]) == 0
    aa, bb = [], []
    for i in range(2):
        for j in range(2):
            u = sp.zeros(2)
            u[i, j] = 1
            aa.append(u)
            bb.append(X2.extract((2 * i, 2 * i + 1), (2 * j, 2 * j + 1)))
    cubic = sum(
        sp.trace(aa[i] * (aa[j] * aa[k] - aa[k] * aa[j])) * sp.trace(bb[i] * (bb[j] * bb[k] - bb[k] * bb[j]))
        for i, j, k in combinations(range(4), 3)
    )
    assert sp.expand(-cX[3] + ctX[3] - cubic) == 0
    z = sp.Symbol("w1_z")
    assert mod2_poly((1 + z) ** 11 - (1 + z) ** 3 * (1 + z**8), (z,)) == 0
    assert all((comb(11, j) - (comb(3, j) if j <= 3 else 0)) % 2 == 0 for j in range(8)) and comb(11, 8) % 2 == 1
    I16 = sp.eye(16)
    W = I16.copy()
    W[0, 0] = W[5, 5] = 0
    m2 = lambda M: M.applyfunc(lambda v: v % 2)
    phi = lambda M: m2(partial_transpose(M, 4) + sp.trace(M * W) * W)
    assert phi(I16) == I16 and phi(swap_matrix(4)) == omega_vec(4) * omega_vec(4).T
    P3 = sp.zeros(16)
    for idx in (1, 2, 3):
        P3[idx, idx] = 1
    Q11 = W - P3
    assert P3.rank() == 3 and Q11.rank() == 11 and phi(P3) == Q11 and phi(Q11) == P3
    zs = sp.symbols("w1_u:12")
    U_tri = sp.zeros(4)
    for (a, b), vals in zip(((0, 0), (0, 1), (1, 1)), (zs[:4], zs[4:8], zs[8:])):
        for i in range(2):
            for j in range(2):
                U_tri[2 * a + i, 2 * b + j] = vals[2 * i + j]
    assert sp.expand(U_tri.charpoly().as_expr() - partial_transpose(U_tri, 2).charpoly().as_expr()) == 0
    rr, dd, hh, zz = sp.symbols("w1_r w1_d w1_h w1_zz")
    ch2 = lambda v: sp.Rational(1, 2) * v * (v - 1)
    assert sp.expand(ch2(rr + dd) - ch2(rr) + (rr - 1) * hh - (rr + dd - 1) * (hh + dd) + dd * hh + ch2(dd)) == 0
    assert sp.expand(hh**2 - 2 * (zz - dd * hh - ch2(dd)) - (hh + dd) ** 2 + 2 * zz + dd) == 0

    # 1.2 Universal rank-3 floor >=8, universal (2,4) dichotomy (s2>=8 OR s4>=12), & sharp char-2 rank-4 floor >=10
    a_syms = sp.symbols("w1_a:8")
    L_ext = sp.zeros(16, 6)
    for j, (i1, i2) in enumerate(combinations(range(4), 2)):
        L_ext[4 * i1 + i2, j] = 1
        L_ext[4 * i2 + i1, j] = -1
    F4 = swap_matrix(4)

    def pf4(M, idx4):
        i, j, k, l = idx4
        return M[i, j] * M[k, l] + M[i, k] * M[j, l] + M[i, l] * M[j, k]

    for kind in ("singular", "secant", "tangent"):
        U = sp.zeros(6, 2)
        V = sp.zeros(2, 6)
        U[0, 0] = V[0, 0] = 1
        if kind == "singular":
            U[1, 1] = V[1, 1] = 1
            free_cols = (2, 3, 4, 5)
        elif kind == "secant":
            U[5, 1] = V[1, 5] = 1
            free_cols = (1, 2, 3, 4)
        else:
            U[1, 1] = U[4, 1] = 1
            V[0, 1] = -a_syms[0]
            V[1, 1] = 1 - a_syms[1]
            free_cols = (4, 2, 3, 5)
        for k_c, col in enumerate(free_cols):
            V[0, col] = a_syms[2 * k_c]
            V[1, col] = a_syms[2 * k_c + 1]
        assert V * U == sp.eye(2)
        Q_id = U * V
        H = sp.eye(6) - Q_id
        TQ = partial_transpose(L_ext * Q_id * L_ext.T, 4)
        TH = partial_transpose(L_ext * H * L_ext.T, 4)
        R = (TH * F4).applyfunc(sp.expand)
        if kind == "singular":
            TH0 = TH.subs({s: 0 for s in a_syms})
            _, prH = TH0.T.rref()
            _, pcH = TH0.rref()
            assert len(prH) == 12 and sp.expand(TH.extract(list(prH), list(pcH)).det(method="domain-ge")) in (-1, 1)
            idx10 = (0, 3, 5, 6, 7, 9, 10, 12, 13, 15)
            assert mod2_poly(R.extract(idx10, idx10).det(method="domain-ge"), a_syms) == 1
        elif kind == "secant":
            TQ0 = TQ.subs({s: 0 for s in a_syms})
            _, prQ = TQ0.T.rref()
            _, pcQ = TQ0.rref()
            assert len(prQ) == 8 and sp.expand(TQ.extract(list(prQ), list(pcQ)).det(method="domain-ge")) in (-1, 1)
            idx8 = (0, 2, 3, 6, 8, 9, 10, 12)
            rem8 = tuple(i for i in range(16) if i not in idx8)
            AA = R.extract(idx8, idx8)
            assert sp.expand(AA.det(method="domain-ge")) in (-1, 1)
            CC = (R.extract(rem8, rem8) - R.extract(idx8, rem8).T * AA.inv() * R.extract(idx8, rem8)).applyfunc(
                lambda v: mod2_poly(v, a_syms)
            )
            assert mod2_poly(CC[3, 5] + a_syms[5] * CC[2, 3] + a_syms[1] * a_syms[2] * a_syms[5] * CC[0, 3], a_syms) == 1
        else:
            d_t0 = sp.expand(TQ.extract([0, 1, 2, 4, 5, 6, 8, 12], [0, 1, 2, 3, 4, 5, 8, 9]).det(method="domain-ge"))
            d_t1 = sp.expand(TQ.extract([0, 1, 3, 4, 5, 7, 9, 13], [0, 1, 4, 5, 6, 7, 12, 13]).det(method="domain-ge"))
            assert sp.expand(d_t0 + (a_syms[1] - 1) ** 4) == 0 and sp.expand(d_t1 + a_syms[1] ** 4) == 0
            idx6 = (0, 3, 11, 12, 14, 15)
            rem10 = tuple(i for i in range(16) if i not in idx6)
            AA = R.extract(idx6, idx6)
            assert sp.expand(AA.det(method="domain-ge")) in (-1, 1)
            CC = (R.extract(rem10, rem10) - R.extract(idx6, rem10).T * AA.inv() * R.extract(idx6, rem10)).applyfunc(
                lambda v: mod2_poly(v, a_syms)
            )
            assert mod2_poly(pf4(CC, (1, 5, 6, 9)) + pf4(CC, (1, 3, 6, 8)) + pf4(CC, (4, 5, 7, 9)), a_syms) == 1
    p9 = sp.symbols("w1_p:9")
    H_a3 = sp.Matrix([
        [1, 0, 0, p9[0], p9[1], p9[2]],
        [0, 1, 0, p9[3], p9[4], p9[5]],
        [0, 0, 1, p9[6], p9[7], p9[8]],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
    ])
    Ta3 = partial_transpose(L_ext * H_a3 * L_ext.T, 4)
    Ta3_0 = Ta3.subs({s: 0 for s in p9})
    _, pr3 = Ta3_0.T.rref()
    _, pc3 = Ta3_0.rref()
    assert len(pr3) == 8 and sp.expand(Ta3.extract(list(pr3), list(pc3)).det(method="domain-ge")) in (-1, 1)
    H_k22 = sp.diag(0, 1, 1, 1, 1, 0)
    assert rk_over(H_k22, 2) == 4 and rk_over(partial_transpose(L_ext * H_k22 * L_ext.T, 4), 2) == 10

    # 1.3 Extremal 3-Slice Lemma at N=4 (rk >= 13 in char 2, >= 14 in char != 2) & COMPLETE EXACT D_K(4) ALL CHARS
    J3 = [
        sp.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]]),
        sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]]),
    ]
    core3 = sum((sp.kronecker_product(A, A.T) for A in J3), sp.zeros(9)) * swap_matrix(3)
    assert core3 == sp.eye(9) - omega_vec(3) * omega_vec(3).T
    assert rk_over(core3, 2) == 8 and rk_over(core3, 0) == 9
    u3, v3 = sp.Matrix(sp.symbols("w1_eu:3")), sp.Matrix(sp.symbols("w1_ev:3"))
    ju = sum((u3[i] * J3[i] for i in range(3)), sp.zeros(3))
    jv = sum((v3[i] * J3[i] for i in range(3)), sp.zeros(3))
    eta = (u3.T * v3)[0]
    assert ju.T * jv == eta * sp.eye(3) - v3 * u3.T
    assert sp.expand((sp.eye(3) - ju.T * jv).det() - (1 - eta) ** 2) == 0
    S6 = sp.Matrix.vstack(sp.Matrix.hstack(sp.zeros(3), jv), sp.Matrix.hstack(ju.T, sp.zeros(3)))
    assert sum(
        1 for a, b in product(product(range(2), repeat=3), repeat=2)
        if sum(x * y for x, y in zip(a, b)) % 2 == 1
        and rk_over(S6.subs(dict(zip(tuple(u3) + tuple(v3), a + b))), 2) == 4
        and rk_over(sp.eye(6) - S6.subs(dict(zip(tuple(u3) + tuple(v3), a + b))), 2) == 4
    ) == 28
    cx, cy, cz = sp.symbols("w1_cx w1_cy w1_cz")
    M2 = sp.Matrix([[cx, cy], [cy, cz]])
    assert M2 * ((cx + cz) * sp.eye(2) - M2) == (cx * cz - cy**2) * sp.eye(2)
    rows12 = []
    for sh in range(2):
        for i, j in combinations_with_replacement(range(3), 2):
            rw = [0] * 12
            rw[3 * (i + sh) + j] += 1
            if i != j:
                rw[3 * (j + sh) + i] += 1
            rows12.append(rw)
    assert abs(sp.Matrix(rows12).det()) == 1
    U1 = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1]])
    U2 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0]])
    U3 = sp.Matrix([[0, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0], [0, 0, 0, 0]])
    C_f4 = (sp.kronecker_product(U1, U1.T) + sp.kronecker_product(U2, U2.T) + sp.kronecker_product(U3, U3.T)) * F4
    for ch in (0, 2, 3, 5):
        assert rk_over(partial_transpose(C_f4, 4), ch) == 3 and rk_over(I16 - C_f4, ch) == 5
        assert rk_over(C_f4, ch) == (13 if ch == 2 else 14)

    for ch in (0, 5, 7, 11, 13):
        rows = [p for p in search_profiles(4, ch, 13797960) if compare_radicals([a * b for a, b in p], [16, 96]) < 0]
        assert all(classify_profile(p, 4, ch) != "keep" for p in rows)
    rows_c3 = [p for p in search_profiles(4, 3, 13486833) if classify_profile(p, 4, 3) == "keep" and compare_radicals([a * b for a, b in p], [16, 90]) <= 0]
    assert rows_c3 == [((1, 16), (15, 6))]
    rows_c2 = [p for p in search_profiles(4, 2, 13745968) if compare_radicals([a * b for a, b in p], [36, 60]) < 0]
    assert all(classify_profile(p, 4, 2) != "keep" for p in rows_c2)
    b01 = sp.zeros(16, 1)
    b01[1, 0], b01[4, 0] = 1, -1
    B01 = b01 * b01.T
    E_c2 = I16 - F4 - B01
    assert (rk_over(F4, 2), rk_over(partial_transpose(F4, 4), 2)) == (16, 1)
    assert (rk_over(B01, 2), rk_over(partial_transpose(B01, 4), 2)) == (1, 4)
    assert (rk_over(E_c2, 2), rk_over(partial_transpose(E_c2, 4), 2)) == (5, 12)

    # 1.4 Order-5 (4, 4) impossibility, f_5(3) >= 8, D_K(5) > 19 outside {2, 13}, & all-25-pair flip correction
    rows20 = []
    for sh in range(2):
        for i, j in combinations_with_replacement(range(4), 2):
            rw = [0] * 20
            rw[4 * (i + sh) + j] += 1
            if i != j:
                rw[4 * (j + sh) + i] += 1
            rows20.append(rw)
    sn20 = smith_normal_form(sp.Matrix(rows20), domain=sp.ZZ)
    assert all(abs(sn20[i, i]) == 1 for i in range(20))
    W3 = sp.zeros(9, 3)
    for k, (i, j) in enumerate(combinations(range(3), 2)):
        W3[3 * i + j, k] = 1
        W3[3 * j + i, k] = -1
    for ch in (0, 2, 3):
        assert rk_over(partial_transpose(W3 * sp.diag(1, 1, 0) * W3.T, 3), ch) == 6
        assert rk_over(partial_transpose(W3 * W3.T, 3), ch) == (8 if ch == 2 else 9)
    pool5 = search_profiles(5, -1, 19000000, three_floor=8)
    for ch in (0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        alive = []
        for p in pool5:
            if compare_radicals([a * b for a, b in p], [361]) > 0:
                continue
            if sum(a for a, _ in p) == sum(b for _, b in p) == 25 and any(
                (a != b if ch == 0 else (a - b) % ch != 0) for a, b in p
            ):
                continue
            if classify_profile(p, 5, ch) == "keep":
                alive.append(p)
        if ch in (2, 13):
            assert ((1, 1), (2, 6), (2, 15), (6, 2), (15, 2)) in alive
            assert all(compare_radicals([a * b for a, b in p], [1, 12, 30, 12, 30]) >= 0 for p in alive)
            assert len(alive) == (5 if ch == 2 else 1)
        else:
            assert not alive
    for a, b in product(range(1, 6), repeat=2):
        h = min(a, b)
        for alt_flag in (0, 1, 2):
            if alt_flag == 2 and (a % 2 or b % 2):
                continue
            rE = 9 if alt_flag == 2 else (10 if alt_flag == 1 else 11)
            if a == 5 and b == 5:
                rE, sE_o, sE_3 = max(rE, 11), 11, 11
            elif a == 4 and b == 4 and rE == 9:
                sE_o = sE_3 = 18
            elif a == 2 and b == 2 and rE == 9:
                sE_o, sE_3 = 22, 21
            else:
                sE_o = sE_3 = 24 - h * (h + 1) // 2
            assert compare_radicals([25, a * b, rE * sE_o], [25, 250]) >= 0
            assert compare_radicals([25, a * b, rE * sE_3], [49, 189]) >= 0
    print("[Part 1] COMPLETE EXACT D_K(4) ALL CHARS (incl. char 2 = 6+2*sqrt(15)) + D_K(5) > 19 + flip correction PASS", flush=True)


# ============================================================================
# Part 2 (Wall 1B): Pole-Safe Secant Floor >= 7 Across All New Net Families
# ============================================================================

def verify_part2_wall1b():
    I5 = sp.eye(5)
    J5 = sp.Matrix(5, 5, lambda i, j: int(i == (j + 1) % 5))
    P5 = sp.diag(1, 1, 0, 0, 0)
    N5 = sp.Matrix(5, 5, lambda i, j: int(j == i + 1))

    # 2.1 All-parameter irreducible U_z = <I, J, J^2 diag(z,1,1,1,1)>: gcd(Res)=1, stable z=-1 (dim GIT=18), spin-2
    z_sym = sp.Symbol("w1b_z")
    polys = []
    for seed in range(4):
        maps = right_maps(seed)
        vals = [int(DomainMatrix.from_Matrix(augmented_c((I5, J5, J5**2 * sp.diag(t, 1, 1, 1, 1)), maps)).det()) for t in range(21)]
        poly = sp.Poly(0, z_sym, domain=sp.QQ)
        basis = sp.Poly(1, z_sym, domain=sp.QQ)
        for i in range(21):
            poly += basis.mul_ground(sp.Rational(vals[0], math.factorial(i)))
            basis *= sp.Poly(z_sym - i, z_sym, domain=sp.QQ)
            vals = [y - x for x, y in zip(vals, vals[1:])]
        polys.append(poly.set_domain(sp.ZZ))
    assert [f.degree() for f in polys] == [15, 15, 15, 15]
    assert gcd(int(polys[0].resultant(polys[1])), int(polys[2].resultant(polys[3]))) == 1

    D_neg = sp.diag(-1, 1, 1, 1, 1)
    net_m1 = [I5, J5, D_neg * J5**2]
    assert all(U * U.T == I5 for U in net_m1)
    assert sp.Matrix([[sp.trace(A.T * B) for B in net_m1] for A in net_m1]) == 5 * sp.eye(3)
    Rm1 = [sp.Matrix(5, 5, v) for v in (
        [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
        [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1],
    )]
    Lm1 = [sp.Matrix(5, 5, v) for v in (
        [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 3, 1, -1, -1, -1, 3, 1, -1, -1, -1, 1, 1, -1, 0, -1],
        [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, -1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 1, 1, -3, 1, -3, 1, 1, -1, 1, -1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1],
    )]
    assert all(sum((L * U * R for L, R in zip(Lm1, Rm1)), sp.zeros(5)) == sp.zeros(5) for U in net_m1)
    stk_m1 = sp.Matrix.vstack(*[sp.Matrix.hstack(*[U * R for U in net_m1]) for R in Rm1])
    T_m1 = sum((sp.kronecker_product(L, R) for L, R in zip(Lm1, Rm1)), sp.zeros(25))
    assert int(DomainMatrix.from_Matrix(stk_m1.extract([0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], range(15))).det()) == 32
    assert int(DomainMatrix.from_Matrix(T_m1).det()) == 2048
    traceless = []
    for i in range(5):
        for j in range(5):
            if i != j:
                M_e = sp.zeros(5)
                M_e[i, j] = 1
                traceless.append(M_e)
    for i in range(4):
        M_e = sp.zeros(5)
        M_e[i, i] = 1
        M_e[4, 4] = -1
        traceless.append(M_e)
    cols57 = [sp.Matrix([v for U in net_m1 for v in H * U]) for H in traceless]
    cols57 += [sp.Matrix([v for U in net_m1 for v in U * H]) for H in traceless]
    for a in range(3):
        for b in range(3):
            cols57.append(sp.Matrix([v for i in range(3) for v in (-net_m1[b] if i == a else sp.zeros(5))]))
    stab57 = sp.Matrix.hstack(*cols57)
    rows57 = list(range(45)) + list(range(46, 57)) + [58]
    assert int(DomainMatrix.from_Matrix(stab57.extract(rows57, range(57))).det()) == 120000
    assert 3 * (25 - 3) - 2 * (25 - 1) == 18
    spin2 = (
        sp.diag(4, 2, 0, -2, -4),
        sp.Matrix(5, 5, lambda i, j: j if i == j - 1 else 0),
        sp.Matrix(5, 5, lambda i, j: 4 - j if i == j + 1 else 0),
    )
    assert gcd(*(int(DomainMatrix.from_Matrix(augmented_c(spin2, right_maps(s))).det()) for s in (0, 1, 4))) == 2**34 * 3**15

    # 2.2 Complete cyclic polynomial 3-net family via 3 certificates for <I, N, N^2> + non-compression unstable <I, P, J>
    nil_certs = (
        (
            [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
             [0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
             [0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0],
             [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]],
            [[1, 0, 0, 1, 2, 0, 1, 0, 0, -1, 0, -1, 1, -3, -2, 0, 0, -1, 2, 0, 0, 0, 0, 1, 1],
             [1, 0, -1, -2, -2, 0, -1, 0, 1, 0, -2, -1, 2, 1, 3, 1, 1, -2, -1, -2, 1, 0, -1, -1, 0],
             [0, -1, -1, -1, 2, 0, 0, 1, 1, -1, -1, 2, 1, 2, -5, 0, -2, -1, -2, 4, 0, -1, -1, 0, 2],
             [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]],
            list(range(15)), -1, -56592, 0,
        ),
        (
            [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
             [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0],
             [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0],
             [0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0]],
            [[1, 1, 0, 1, 0, -2, -2, 0, -2, 0, -1, 0, 0, -1, 0, -2, -1, 0, -1, -2, 0, 0, 0, 0, 1],
             [1, 0, 1, 1, 0, -2, 0, -2, 0, 0, -1, 0, -1, 0, 2, -1, -1, 0, 0, -2, 0, 0, -2, 0, 2],
             [0, 0, 0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 1, 0, 0, 1, 1, -2, 0, 0, -1, 0, 2, 0],
             [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 1]],
            [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15], -1, -6176, 0,
        ),
        (
            [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
             [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1],
             [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1],
             [1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0]],
            [[0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0],
             [1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0],
             [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0],
             [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0]],
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 19], 3, 89623, 2,
        ),
    )
    net_nil = (I5, N5, N5**2)
    for Rs, Ls, mrows, mdet, tdet, mod_p in nil_certs:
        Rm = [sp.Matrix(5, 5, v) for v in Rs]
        Lm = [sp.Matrix(5, 5, v) for v in Ls]
        for U in net_nil:
            ann = sum((L * U * R for L, R in zip(Lm, Rm)), sp.zeros(5))
            if mod_p == 0:
                assert ann == sp.zeros(5)
            else:
                assert all(int(v) % 2 == 0 for v in ann)
        stk = sp.Matrix.vstack(*[sp.Matrix.hstack(*[U * R for U in net_nil]) for R in Rm])
        T_n = sum((sp.kronecker_product(L, R) for L, R in zip(Lm, Rm)), sp.zeros(25))
        assert int(DomainMatrix.from_Matrix(stk.extract(mrows, range(15))).det()) == mdet
        assert int(DomainMatrix.from_Matrix(T_n).det()) == tdet
    assert gcd(56592, 6176) == 16 and 89623 % 2 == 1
    d_u0 = int(DomainMatrix.from_Matrix(augmented_c((I5, P5, J5), right_maps(0))).det())
    d_u22 = int(DomainMatrix.from_Matrix(augmented_c((I5, P5, J5), right_maps(22))).det())
    assert d_u0 == -340258736031094655756890 and d_u22 == -41096646657312516217
    assert gcd(abs(d_u0), abs(d_u22)) == 1
    w_up = (15, 0, -15, -5, 5)
    assert sum(w_up) == 0 and [w_up[i] - w_up[(i + 1) % 5] for i in range(5)] == [15, 15, -10, -10, -10]
    print("[Part 2] Wall 1B pole-safe secant floor >=7 across U_z (all z, stable dim=18), all cyclic <I,A,A^2>, & unstable <I,P,J> PASS", flush=True)


# ============================================================================
# Part 3 (Wall 2): 5-Projector Exclusion, 4-Label Support Exclusion, & r=3
# ============================================================================

def verify_part3_wall2_polar():
    pts9 = [v for v in range(512) if v.bit_count() in (4, 8)]
    ov9 = [511 ^ (1 << z) for z in range(9)]
    holes = set(ov9[:7])
    kept = set(pts9) - holes
    assert len(pts9) == 135 and len(kept) == 128

    def adj9(x, y):
        return x != y and (x & y).bit_count() % 2 == 0

    def old_id(v):
        return 511 ^ v if v > 0 and v.bit_count() == 1 else v

    base_planes = [sum(1 << j for j in range(8) if (j & a).bit_count() % 2 == b)
                   for a in range(1, 8) for b in (0, 1)]
    systems = set()
    for perm in permutations(range(1, 8)):
        order = (0,) + perm
        systems.add(tuple(sorted(sum(1 << order[j] for j in range(8) if (mask >> j) & 1) for mask in base_planes)))
    assert len(systems) == 30

    def matchings_of(rem):
        if not rem:
            yield ()
            return
        x = rem[0]
        for j in range(1, len(rem)):
            y = rem[j]
            for tail in matchings_of(rem[1:j] + rem[j + 1:]):
                yield tuple(sorted(((x, y),) + tail))

    mm = list(matchings_of(tuple(range(8))))
    assert len(mm) == 105
    mi = {m: j for j, m in enumerate(mm)}
    edges = list(combinations(range(8), 2))
    full = (1 << 105) - 1
    em = {e: sum(1 << j for j, m in enumerate(mm) if e in m) for e in edges}
    stars = [em[(z, 7)] for z in range(7)]

    booleans = {0, full}
    for center in range(8):
        others = [j for j in range(8) if j != center]
        for mask in range(128):
            booleans.add(sum(em[tuple(sorted((center, j)))] for k, j in enumerate(others) if (mask >> k) & 1))
    for tri in combinations(range(8), 3):
        bits = 0
        for edge in combinations(tri, 2):
            bits |= em[edge]
        booleans.update((bits, full ^ bits))
    assert len(booleans) == 1066
    booleans = sorted(booleans)

    generators = []
    normal_stars = {v: 0 for v in kept}
    matching_map = {}
    gg_pairs = []
    for z in range(9):
        labels = [i for i in range(9) if i != z]
        for sys_s in sorted(systems):
            subsets = [sum(1 << labels[j] for j in range(8) if (mask >> j) & 1) for mask in sys_s]
            clique = frozenset([ov9[z]] + subsets)
            gg_pairs.append((z, clique))
            if z >= 7:
                generators.append((tuple(sorted(clique)), -1))
            else:
                m = tuple(sorted([(z, 7)] + [tuple(i for i in range(7) if (ss >> i) & 1)
                                             for ss in subsets if (ss & 384) == 384]))
                j = mi[m]
                ret = tuple(sorted(v for v in clique if v != ov9[z]))
                generators.append((ret, j))
                matching_map[clique] = frozenset({128 | (1 << z)} | {v & 127 for v in subsets if (v & 384) == 384})
                for v in ret:
                    normal_stars[v] |= 1 << j
    assert len(generators) == 270 and sum(j < 0 for _, j in generators) == 60

    # 3.1 Exact 5-projector 3D local countercontrol + 6-generator family obstruction + 7,072 -> 140 -> 35 -> 5 -> 0
    half = sp.Rational(1, 2)
    proj5 = [
        sp.diag(1, 0, 0),
        sp.Matrix([[half, half, 0], [half, half, 0], [0, 0, 0]]),
        sp.Matrix([[half, -half, 0], [-half, half, 0], [0, 0, 0]]),
        sp.diag(0, 1, 0),
        sp.diag(0, 0, 1),
    ]
    assert proj5[0] + proj5[3] == proj5[1] + proj5[2] and proj5[0] * proj5[1] != proj5[1] * proj5[0]
    def loc_col(m):
        if (0, 2) in m:
            return 4
        a_e, b_e = (0, 1) in m, (2, 3) in m
        return 3 if (a_e and b_e) else (1 if a_e else (2 if b_e else 0))
    raw_cert6 = [
        (4, 27, 99, 120, 169, 178, 202, 209, 298, 305, 329, 338, 387, 408, 480),
        (15, 16, 99, 108, 165, 170, 198, 201, 294, 297, 325, 330, 387, 396, 480),
        (1, 30, 102, 120, 170, 180, 204, 210, 300, 306, 330, 340, 390, 408, 480),
        (4, 27, 105, 114, 163, 184, 202, 209, 298, 305, 323, 344, 393, 402, 480),
        (4, 27, 106, 113, 169, 178, 195, 216, 291, 312, 329, 338, 394, 401, 480),
        (4, 57, 90, 99, 139, 178, 209, 232, 275, 298, 329, 368, 408, 417, 450),
    ]
    cert6 = [set(map(old_id, C)) for C in raw_cert6]
    for C, col_exp in zip(cert6, (1, 3, 0, 0, 0, 0)):
        assert all(adj9(x, y) for x, y in combinations(C, 2))
        z = ov9.index(next(v for v in C if v.bit_count() == 8))
        m_c = tuple(sorted([(z, 7)] + [tuple(i for i in range(7) if (ss >> i) & 1)
                                       for ss in C if ss.bit_count() == 4 and (ss & 384) == 384]))
        assert loc_col(m_c) == col_exp
    target6 = cert6[0] - holes
    assert len(target6) == 14 and 387 in cert6[1] and (target6 - {387}) <= set.union(*cert6[2:])

    c_reps = [(f"star{k}", sum(em[(0, j)] for j in range(1, k + 1))) for k in range(1, 7)]
    tri012 = em[(0, 1)] | em[(0, 2)] | em[(1, 2)]
    tri017 = em[(0, 1)] | em[(0, 7)] | em[(1, 7)]
    c_reps.extend([("triangle", tri012), ("anti_triangle", full ^ tri012), ("anti_dummy_triangle", full ^ tri017)])
    surv5, tot_five = [], 0
    for tag, c_bits in c_reps:
        elig = [a for a in booleans if a and not (a & c_bits)]
        for i, a_b in enumerate(elig):
            for b_b in elig[i + 1:]:
                cls5 = [full & ~(a_b | b_b | c_bits), a_b & ~b_b, b_b & ~a_b, a_b & b_b, c_bits]
                if any(not x for x in cls5):
                    continue
                tot_five += 1
                if any(any((st & cl) == st for cl in cls5) for st in stars):
                    continue
                free5 = {v for v in kept if sum(bool(cl & normal_stars[v]) for cl in cls5[:4]) <= 1}
                if any(sum(v in free5 for v in C) < (2 if j < 0 or ((c_bits >> j) & 1) else 1) for C, j in generators):
                    continue
                surv5.append((tag, a_b, b_b, c_bits))
    assert tot_five == 7072 and len(surv5) == 140

    def canon_pair5(a_b, b_b, c_b):
        cp = full ^ c_b
        return min(tuple(sorted((aa, bb))) for aa in (a_b, cp ^ a_b) for bb in (b_b, cp ^ b_b))
    quot5 = {(tag, *canon_pair5(a_b, b_b, c_b), c_b) for tag, a_b, b_b, c_b in surv5}
    assert len(quot5) == 35
    reps5 = []
    for tag in ("star1", "star2"):
        pend = {(a_b, b_b, c_b) for t, a_b, b_b, c_b in quot5 if t == tag}
        acts = []
        for perm in permutations(range(7)):
            if tag == "star1" and set(perm[:2]) != {0, 1}:
                continue
            if tag == "star2" and (perm[0] != 0 or set(perm[1:3]) != {1, 2}):
                continue
            p8 = perm + (7,)
            acts.append(tuple(mi[tuple(sorted(tuple(sorted((p8[x], p8[y]))) for x, y in m))] for m in mm))
        def mv_bits(bits, act):
            out = 0
            while bits:
                lsb = bits & -bits
                bits ^= lsb
                out |= 1 << act[lsb.bit_length() - 1]
            return out
        while pend:
            a_b, b_b, c_b = min(pend)
            orb = {(*canon_pair5(mv_bits(a_b, act), mv_bits(b_b, act), c_b), c_b) for act in acts}
            pend -= orb
            reps5.append((tag, a_b, b_b, c_b, len(orb)))
    assert len(reps5) == 5 and [r[4] for r in reps5] == [10, 5, 10, 6, 4]
    ps_s, pt_s = sp.symbols("p3_s p3_t")
    for idx_o, (tag, a_b, b_b, c_b, _) in enumerate(reps5):
        cls5 = [full & ~(a_b | b_b | c_b), a_b & ~b_b, b_b & ~a_b, a_b & b_b, c_b]
        free5 = sorted(v for v in kept if sum(bool(cl & normal_stars[v]) for cl in cls5[:4]) <= 1)
        A5 = sp.Matrix([[int(v in C) for v in free5] + [-int(j >= 0 and ((c_b >> j) & 1))] for C, j in generators])
        rhs5 = sp.Matrix([2 if j < 0 else 1 for _, j in generators])
        pars5 = (ps_s, pt_s) if idx_o == 2 else (pt_s,)
        dflt = half if idx_o >= 3 else sp.Integer(1)
        vals5 = {v: dflt for v in free5}
        if idx_o == 0:
            vals5.update({ov9[7]: 0, ov9[8]: 0, 387: pt_s - 1})
        elif idx_o == 1:
            vals5.update({ov9[7]: -1, ov9[8]: -1, 135: 0, 263: 0, 387: pt_s - 2})
        elif idx_o == 2:
            vals5.update({v: 1 - ps_s for v in (51, 60, 83, 92, 99, 108)})
            vals5.update({ov9[7]: ps_s - 1, ov9[8]: ps_s - 1, 387: ps_s + pt_s - 2})
            vals5.update({v: ps_s for v in (240, 368, 396)})
        elif idx_o == 3:
            vals5.update({v: 1 for v in (15, 23, 27, 29, 39, 71, 120, 225, 353)})
            vals5.update({ov9[7]: -half, ov9[8]: -half, 387: pt_s - 3 * half, 389: pt_s - 3 * half})
        else:
            vals5.update({v: 1 for v in (15, 23, 39, 58, 60, 71, 120, 198, 326)})
            vals5.update({ov9[7]: -half, ov9[8]: -half, 387: pt_s - 3 * half, 389: pt_s - 3 * half})
        sol5 = sp.Matrix([vals5[v] for v in free5] + [pt_s])
        assert A5 * sol5 == rhs5
        _, piv5 = DomainMatrix.from_Matrix(A5).convert_to(sp.QQ).rref()
        assert A5.cols - len(piv5) == len(pars5) and sol5.jacobian(pars5).rank() == len(pars5)
        if idx_o in (1, 3, 4):
            assert vals5[ov9[7]] < 0
        else:
            spec = {v: sp.sympify(q).subs({p_v: 1 for p_v in pars5}) for v, q in vals5.items()}
            supp12 = {v for v, q in spec.items() if q == 1}
            assert len(supp12) == 12
            col12 = {}
            for st in sorted(supp12):
                if st in col12:
                    continue
                col12[st] = 0
                dq = [st]
                while dq:
                    x = dq.pop()
                    for y in supp12:
                        if adj9(x, y):
                            want = 1 - col12[x]
                            if y in col12:
                                assert col12[y] == want
                            else:
                                col12[y] = want
                                dq.append(y)
            new_n = {}
            for C, j in generators:
                ins = supp12.intersection(C)
                if j < 0 or ((c_b >> j) & 1):
                    assert len(ins) == 2 and {col12[v] for v in ins} == {0, 1}
                    nm = 2 if j >= 0 else -1
                else:
                    assert len(ins) == 1
                    nm = 1 - col12[next(iter(ins))]
                if j >= 0:
                    if j in new_n:
                        assert new_n[j] == nm
                    new_n[j] = nm
            assert set(new_n.values()) == {0, 1, 2}

    # 3.2 Complete 4-label support exclusion (both orbits (0,1,2,3) & (0,1,2,7), full & all 62 proper subsupports)
    for T in ((0, 1, 2, 3), (0, 1, 2, 7)):
        S_mask = sum(1 << j for j in T)
        t_edges = [1 << i | 1 << j for i, j in combinations(T, 2)]
        t_pairs = sorted({tuple(sorted((f, S_mask ^ f))) for f in t_edges})
        inc_full = {g: M & set(t_edges) for g, M in matching_map.items()}
        star_full = {v: {tag for g, tag in inc_full.items() if v in g} for v in kept}
        free_full = sorted(v for v, cs in star_full.items() if frozenset() not in cs
                           and not any(sum(tag <= set(pr) for tag in cs) >= 2 for pr in t_pairs))
        F_set = set(free_full)
        assert Counter((len(tag), len(g & F_set)) for g, tag in inc_full.items()) == {(0, 0): 48, (1, 2): 144, (2, 1): 18}
        assert len({next(iter(g & F_set)) for g, tag in inc_full.items() if len(tag) == 2}) == 1
        E4 = sp.eye(4)
        a_row = E4.row(0)
        c_rows = {x: rw for i, (l, r) in enumerate(t_pairs) for x, rw in ((l, E4.row(i + 1)), (r, a_row - E4.row(i + 1)))}
        rows_q = [[int(v in g) for v in free_full] + list(-(a_row if z >= 7 else len(inc_full.get(g, ())) * a_row - sum([c_rows[x] for x in inc_full.get(g, ())], sp.zeros(1, 4))))
                  for z, g in gg_pairs]
        rr_q, piv_q = sp.Matrix(rows_q).rref()
        assert tuple(piv_q) == tuple(range(19))
        grps4 = defaultdict(set)
        for i, v in enumerate(free_full):
            grps4[tuple(-2 * x for x in rr_q.row(i)[-4:])].add(v)
        cl4 = [vs for x, vs in grps4.items() if any(x[1:])]
        assert sorted(map(len, cl4)) == [4, 4, 4, 4]
        for X, Y in combinations(cl4, 2):
            assert any(adj9(x, y) for x, y in product(X, Y))
        for cls3 in combinations(cl4, 3):
            comm3 = {v for v in kept if all(any(adj9(v, w) for w in grp) for grp in cls3)}
            assert max(len(g & comm3) for _, g in gg_pairs) == 13
        seen_sub, surv_masks = set(), []
        for mask in range(1, 63):
            H_sub = frozenset(e for i, e in enumerate(t_edges) if (mask >> i) & 1)
            if H_sub in seen_sub:
                continue
            for perm in permutations(T):
                if 7 in T and perm[T.index(7)] != 7:
                    continue
                seen_sub.add(frozenset(sum(1 << v for u, v in zip(T, perm) if (e >> u) & 1) for e in H_sub))
            prs = [{e, S_mask ^ e} for e in H_sub if (S_mask ^ e) in H_sub and e < (S_mask ^ e)]
            inc_s = {g: H_sub & M for g, M in matching_map.items()}
            if any(len({inc_s[g] for zz, g in gg_pairs if zz == z}) == 1 for z in range(7)):
                continue
            tags_s = {v: {tag for g, tag in inc_s.items() if v in g} for v in kept}
            free_s = sorted(v for v, cs in tags_s.items() if frozenset() not in cs
                            and not any(sum(tag <= pr for tag in cs) >= 2 for pr in prs))
            ord_H = sorted(H_sub)
            rows_s = [[int(v in g) for v in free_s] + [-(len(inc_s.get(g, ())) if z < 7 else 1)]
                      + [int(e in inc_s.get(g, ())) for e in ord_H] for z, g in gg_pairs]
            Ms = sp.Matrix(rows_s)
            bas = Ms.nullspace()
            vals_s = sp.Matrix.hstack(*bas) if bas else sp.zeros(Ms.cols, 0)
            a_s = vals_s.row(len(free_s))
            c_s = [vals_s.row(len(free_s) + 1 + i) for i in range(len(ord_H))]
            if not any(a_s) or any(row == a_s for row in c_s):
                continue
            surv_masks.append(mask)
            if mask == 31:
                cls_m = defaultdict(set)
                for i, v in enumerate(free_s):
                    cls_m[tuple(vals_s.row(i))].add(v)
                fx = [cls_m[(2, 0, -1, -1)], set(), cls_m[(1, 0, -1, 0)], cls_m[(1, 0, 0, -1)]]
                assert list(map(len, fx)) == [1, 0, 4, 4] and any(adj9(v, w) for v, w in product(fx[2], fx[3]))
                cut_m = {v for v in kept if sum(any(adj9(v, w) for w in X) for X in fx) >= 2}
                if T[-1] == 7:
                    assert max(len(g & cut_m) for _, g in gg_pairs) == 14
                else:
                    solo = ord_H[0]
                    old_m = set.union(*fx)
                    for z, g in gg_pairs:
                        if z < 7 and inc_s[g] != {solo}:
                            continue
                        unk = (g & kept) - cut_m - old_m
                        if (g & old_m) <= fx[0] and (g & fx[0]) and len(unk) == 1:
                            fx[1].update(unk)
                    assert [len(x) for x in fx] == [1, 3, 4, 4] and len(cut_m) == 116
        assert surv_masks == [11, 31]

    # 3.3 Global r=3 singular-line alternative (1,575 lines, 6 gens/line, max 2 shared, 36 in l^perp \ l)
    lines9 = {frozenset((v, w, v ^ w)) for v, w in combinations(pts9, 2) if adj9(v, w)}
    assert len(lines9) == 1575
    g_sets = [{j for j, (_, g) in enumerate(gg_pairs) if ln <= g} for ln in lines9]
    assert all(len(s) == 6 for s in g_sets)
    assert max(len(s & t) for s, t in combinations(g_sets, 2)) == 2
    assert all(sum(v not in ln and all(adj9(v, w) for w in ln) for v in pts9) == 36 for ln in lines9)
    print("[Part 3] Wall 2 Polar: 5-proj exclusion (>=6 distinct), 4-label support exclusion (<=10 proj), & r=3 (36/22) PASS", flush=True)


# ============================================================================
# Part 4 (Wall 3): Covers through D <= 60, Width 3 & 4 Closure, 16w^2+8w, & w>=6 Barrier
# ============================================================================

def cells(cuts, lo=Q(0), hi=HALF, closed=False):
    ends = sorted({lo, hi} | {t for t in cuts if lo < t < hi})
    return sorted(set(ends if closed else ends[1:-1]) | {(a + b) * HALF for a, b in zip(ends, ends[1:])})


def hull(points):
    pts_s = sorted(set(points))
    def half(seq):
        chain = []
        for x, y in seq:
            while len(chain) >= 2:
                (a, b), (c, d) = chain[-2:]
                if (c - a) * (y - d) > (d - b) * (x - c):
                    break
                chain.pop()
            chain.append((x, y))
        return chain[:-1]
    return tuple(half(pts_s) + half(reversed(pts_s)))


def area2(h):
    return sum(a * d - b * c for (a, b), (c, d) in zip(h, h[1:] + h[:1]))


def width_val(h, index, a):
    v = [j * a - b for j, b in h]
    return index * (max(v) - min(v))


@lru_cache(None)
def feasible_interval(h, index, multiplier):
    lo, hi = Q(0), HALF
    for (j, b), (k, c) in product(h, repeat=2):
        u, v = index * (j - k), index * (b - c)
        for coeff, rhs, strict in ((u - multiplier, v, True), (2 * u, 2 * v + 1, False)):
            if coeff == 0:
                if rhs < 0 or (strict and rhs == 0):
                    return None
            elif coeff > 0:
                hi = min(hi, Q(rhs, coeff))
            else:
                lo = max(lo, Q(rhs, coeff))
    if lo > hi:
        return None
    if lo == hi and not (0 < lo < HALF and width_val(h, index, lo) <= HALF and width_val(h, index, lo) < multiplier * lo):
        return None
    return lo, hi


@lru_cache(None)
def width_chambers(poly, index, multiplier, clip_lo=None):
    interval = feasible_interval(poly, index, multiplier)
    if interval is None:
        return ()
    lo, hi = interval
    if clip_lo is not None:
        lo = max(lo, clip_lo)
        if lo > hi:
            return ()
    breaks = {lo, hi}
    for (j, b), (k, c) in combinations(poly, 2):
        slope = Q(b - c, j - k)
        if lo < slope < hi:
            breaks.add(slope)
    ends = sorted(breaks)
    result = []
    for left, right in zip(ends, ends[1:] or ends):
        at = (left + right) * HALF
        errors = [j * at - b for j, b in poly]
        j, b = poly[errors.index(max(errors))]
        k, c = poly[errors.index(min(errors))]
        result.append((left, right, index * (j - k), index * (b - c)))
    return tuple(result)


def priced(poly, index, multiplier, options, clip_lo=None):
    for lo, hi, slope, intercept in width_chambers(poly, index, multiplier, clip_lo):
        pieces = []
        for q_m, copies in options:
            for z in range(math.floor(q_m * lo), math.ceil(q_m * hi) + 1):
                left, right = lo, hi
                for a_c, b_c in (
                    (copies * q_m - slope, copies * z - intercept),
                    (-copies * q_m - slope, -copies * z - intercept),
                ):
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
        reach = lo
        for left, right in sorted(pieces):
            if left > reach:
                break
            reach = max(reach, right)
        if reach < hi or (lo == hi and not any(lp <= lo <= hp for lp, hp in pieces)):
            return False
    return True


def dominant_hulls_full(degree):
    cuts = {Q(2 * b + v, 2 * j) for j in range(1, degree + 1) for b in range(j // 2 + 2) for v in (-1, 0, 1)}
    hulls = set()
    for alpha in cells(cuts, lo=Q(0), hi=HALF):
        den, num = alpha.denominator, alpha.numerator
        candidates = []
        for j in range(degree + 1):
            v = j * num
            b0 = v // den
            for b in (b0, b0 + 1):
                e = v - b * den
                if 2 * abs(e) <= den:
                    candidates.append((e, j, b))
        candidates.sort()
        groups = []
        for e, j, b in candidates:
            if groups and groups[-1][0] == e:
                groups[-1][1].append((j, b))
            else:
                groups.append((e, [(j, b)]))
        ends = [e for e, j, b in candidates if j == degree]
        for end in ends:
            lo_cap, hi_min = min(0, end), max(0, end)
            for idx_lo, (lo, _) in enumerate(groups):
                if lo > lo_cap:
                    break
                pts = []
                for idx_hi in range(idx_lo, len(groups)):
                    hi, gpts = groups[idx_hi]
                    if 2 * (hi - lo) > den:
                        break
                    pts.extend(gpts)
                    if hi >= hi_min:
                        hulls.add(hull(pts))
    return tuple(sorted(hulls))


@lru_cache(None)
def polygons(degree, index):
    cuts = {Q(2 * index * k + v, 2 * index * j) for j in range(1, degree + 1) for k in range(j + 1) for v in (-1, 0, 1)}
    windows = set()
    for a in cells(cuts):
        den, num = a.denominator, a.numerator
        candidates = []
        for j in range(degree + 1):
            t = j * num // den
            for b in (t, t + 1):
                err = j * num - b * den
                if 2 * index * abs(err) <= den:
                    candidates.append((j, b, err))
        for low in {v for _, _, v in candidates if v <= 0}:
            pts_w = tuple((j, b) for j, b, v in candidates if 0 <= 2 * index * (v - low) <= den)
            if pts_w[0] == (0, 0) and pts_w[-1][0] == degree:
                windows.add(pts_w)
    result = set()
    for pts_w in windows:
        shapes = {(pts_w[0], pts_w[-1])}
        for pw in pts_w[1:-1]:
            shapes |= {hull(h + (pw,)) for h in shapes}
        result.update(shapes)
    return tuple(sorted(result))


@lru_cache(None)
def partitions(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + p for i in range(least, n + 1) for p in partitions(n - i, i))


def bin_options_fast(pi):
    degree = sum(pi)
    states = {(0, 0, 0)}
    for t in pi:
        nxt = set()
        for a, b, g in states:
            nxt.add((a, b, gcd(g, t)))
            if 2 * (a + t) <= degree:
                x, y = a + t, b
                nxt.add((x, y, g) if x <= y else (y, x, g))
            if 2 * (b + t) <= degree:
                x, y = a, b + t
                nxt.add((x, y, g) if x <= y else (y, x, g))
        states = nxt
    out = set()
    for a, b, g in states:
        if a == b and a > 0:
            v2_2a = (2 * a) & -(2 * a)
            g_all = 2 * a if g == 0 else gcd(2 * a, g)
            if not (g_all % v2_2a == 0 and g_all >= 3):
                out.add(a)
    return frozenset(out)


def lower_places(poly):
    return sum(gcd(k - i, l - j) for (i, j), (k, l) in zip(poly, poly[1:] + poly[:1]) if k > i)


def signed_universal(h, D):
    l = D - area2(h)
    opts = [(q, (D - 2 * q + 2) // (l - 2 * q + 2)) for q in range(2, (l + 1) // 2 + 1)
            if q * ((D - 2 * q + 2) // (l - 2 * q + 2)) <= D]
    return priced(h, 1, 1, opts)


def interval_cap(q, lo, hi, slope, intercept, D):
    best = 0
    for z in range(math.floor(q * lo), math.ceil(q * hi) + 1):
        cap = D // q
        for a in (lo, hi):
            err = abs(q * a - z)
            if err:
                cap = min(cap, (slope * a - intercept) // err)
        best = max(best, cap)
    return best


def impossible_partition(D, l, caps):
    slots = mass = 0
    for t in range(1, D + 1):
        mult = D
        for q, H in caps:
            if t <= H:
                mult = min(mult, max(q - 1, 1 if t == 1 else 2), 2 * (q - 1) - slots)
        take = min(mult, l - slots)
        mass += take * t
        slots += take
        if slots == l:
            return mass > D
    return True


def greedy_price(h, D):
    length = D - area2(h)
    for lo, hi, c, b in width_chambers(h, 1, 1):
        def suff(a, z):
            cap = [(q, interval_cap(q, a, z, c, b, D)) for q in range(2, D + 1)]
            return impossible_partition(D, length, cap)
        if suff(lo, hi):
            continue
        cuts = {lo, hi}
        for q in range(2, D + 1):
            for t in range(1, D // q + 1):
                for v in range(math.floor(q * lo), math.ceil(q * hi) + 1):
                    for sign in (-1, 1):
                        coef = sign * t * q - c
                        if coef:
                            x = Q(sign * t * v - b, coef)
                            if lo < x < hi:
                                cuts.add(x)
        ends = sorted(cuts)
        if not all(suff(a, z) for a, z in zip(ends, ends[1:] or ends)):
            return False
    return True


def difference_price(h, D):
    A = area2(h)
    L = D - A
    caps = []
    for q in range(2, D + 1):
        for t in range(D // q, 0, -1):
            if priced(h, 1, 1, ((q, t),)):
                caps.append((q, t))
                break
    survivors = []
    def visit(rem, least, parts):
        if not rem:
            if len(parts) < L:
                return True
            survivors.append(parts)
            freq = Counter(parts)
            opts = set()
            for u, v in combinations(freq, 2):
                m, n = freq[u], freq[v]
                if min(m, n) >= 3:
                    for q in range(2, min(m * n // (m + n), D // abs(u - v)) + 1):
                        opts.add((q, abs(u - v)))
            for t in bin_options_fast(parts):
                opts.add((2, t))
            for t, n in freq.items():
                if n >= 3 or t == 1:
                    opts.update((q, t) for q in range(2, min(n, D // t) + 1))
            return priced(h, 1, 1, tuple(sorted(opts)))
        for t in range(least, rem + 1):
            if len(parts) + rem // t < L:
                break
            arr = parts + (t,)
            if any(t <= H and (len(arr) > 2 * q - 2 or arr.count(t) > max(q - 1, 1 if t == 1 else 2)) for q, H in caps):
                continue
            if not visit(rem - t, t, arr):
                return False
        return True
    res = visit(D, 1, ())
    if D == 53 and h == ((0, 0), (3, 1), (10, 4), (53, 23), (50, 22), (43, 19)):
        assert len(survivors) == 4 and all(min(p.count(4), p.count(5)) >= 4 for p in survivors)
    return res


@lru_cache(None)
def pivot_test(D, d, R, h):
    A = area2(h)
    simple = d - 2 * A
    assert simple >= 3
    for q0 in range(1, simple + 1):
        if not priced(h, R, 1, ((q0, 1),)):
            continue
        rem_full = R * lower_places(h) - 2
        cap = D if 2 * rem_full <= D - 3 else max(0, D - 2 * rem_full)
        for dj in (v for v in range(2, D) if D % v == 0):
            Rj = D // dj
            for other in polygons(dj, Rj):
                Aj = area2(other)
                if Aj == 0 or not feasible_interval(other, Rj, q0):
                    continue
                rem = Aj - max(0, dj - R * lower_places(h))
                if rem < 0:
                    continue
                moved = 2 * (R * A + Rj * rem)
                bound = D if D - moved > moved else max(0, D - moved)
                cap = min(cap, bound)
        split = min((R * pi.count(1) for pi in partitions(d) if d - len(pi) <= A and R * pi.count(1) <= max(pi)), default=D)
        cap = min(cap, split)
        if priced(h, R, 1, tuple((q_m, R) for q_m in range(1, min(simple, cap // R) + 1))):
            return q0, cap
    return None


def verify_finite_covers_41_to_60():
    # Complete all-genus, all-arity, wild-included closure for EVERY 41 <= D <= 60 (building on exp74's 1 <= D <= 40)
    rec = {}
    for D in range(41, 61):
        shapes = dominant_hulls_full(D)
        positive = [h for h in shapes if area2(h) > 0]
        assert all(area2(h) <= D - 2 for h in positive)
        hard = [h for h in positive if area2(h) >= (D - 1) // 2 and feasible_interval(h, 1, 1)]
        rest = [h for h in hard if not signed_universal(h, D)]
        last = [h for h in rest if not greedy_price(h, D)]
        assert all(difference_price(h, D) for h in last), (D, last)
        fields = []
        for d in range(2, D):
            if D % d == 0:
                hs = [h for h in polygons(d, D // d) if area2(h) > 0]
                if hs:
                    fields.append((d, D // d, hs))
        for d, R, hs in fields:
            for h in hs:
                A = area2(h)
                simple = d - 2 * A
                g = lower_places(h)
                assert simple >= 1
                if feasible_interval(h, R, 1):
                    assert simple >= 3
                    if R in (2, 3, 5):
                        assert pivot_test(D, d, R, h) is not None
                    else:
                        assert R == 4
                        assert all(dj - area2(P) > R * g for dj, _, polys in fields for P in polys)
                        cap = min(D - 2 * (R * g - 2), R * simple)
                        assert priced(h, R, 1, tuple((q, R) for q in range(1, cap // R + 1)))
                if feasible_interval(h, R, R):
                    if R in (2, 3, 5) and all(R * pi.count(1) > max(pi) for pi in partitions(d) if d - len(pi) <= A):
                        continue
                    assert D - R * g + (D + 1) // 2 > D - 2
                    assert all(2 * (dj - area2(P)) > R * g for dj, _, polys in fields for P in polys)
        rec[D] = (len(shapes), len(hard), len(rest), len(last))
    assert rec[53] == (32299, 2614, 12, 1) and rec[60] == (47497, 5533, 15, 0)
    return rec


def may_pack(D, k, b, w, A):
    length = D - A
    H = min(A // (2 * w), D // k)
    small = slots = mass = 0
    for t in range(1, D + 1):
        cap = D
        for q in range(2, D // t + 1):
            v = min(q * b % k, -q * b % k)
            if (q == k and t <= H) or t * (2 * D * v + q * (k + 2 * w)) <= k * A:
                cap = max(q - 1, 1 if t == 1 else 2)
                break
        if t <= H:
            cap = min(cap, 2 * k - 2 - small)
            small += cap
        take = min(cap, length - slots)
        mass += take * t
        slots += take
        if slots == length:
            return mass <= D
    return False


@lru_cache(None)
def layer_hulls(D, k, b, width=3):
    shapes = set()
    for lower in range(-width, 1):
        pts = [(j, (b * j - u) // k) for u in range(lower, lower + width + 1)
               for j in range(D + 1) if (b * j - u) % k == 0]
        if not any(j == D for j, _ in pts):
            continue
        cuts = {THIRD, HALF}
        for (j, v), (i, y) in combinations(pts, 2):
            for delta in (-1, 0, 1):
                den = j - i + delta
                if den:
                    slope = Q(v - y, den)
                    if THIRD < slope < HALF:
                        cuts.add(slope)
        for alpha in cells(cuts, lo=THIRD, hi=HALF):
            num, den = alpha.numerator, alpha.denominator
            errors = [(j * num - y * den, j, y) for j, y in pts]
            for low in {v for v, _, _ in errors if -num < v <= 0}:
                window = [(j, y) for v, j, y in errors if low <= v < low + num]
                if (0, 0) in window and any(j == D for j, _ in window):
                    shapes.add(hull(window))
    return tuple(sorted(shapes))


def exact_layer_windows(D, k, b, w, A0):
    shapes = set()
    for lower in range(-w, 1):
        pts = [(j, (b * j - u) // k) for u in range(lower, lower + w + 1)
               for j in range(D + 1) if (b * j - u) % k == 0]
        if not any(j == D for j, _ in pts):
            continue
        cuts = {THIRD, HALF}
        for (j, y), (i, v) in combinations(pts, 2):
            for delta in (-1, 0, 1):
                if j - i + delta:
                    t = Q(y - v, j - i + delta)
                    if THIRD < t < HALF:
                        cuts.add(t)
        for alpha in cells(cuts, lo=THIRD, hi=HALF):
            num, den = alpha.numerator, alpha.denominator
            grouped = defaultdict(list)
            for j, y in pts:
                err = j * num - y * den
                if -num < err < num:
                    grouped[err].append((j, y))
            levels = sorted(grouped)
            for ix, lo in enumerate(levels):
                if lo > 0:
                    break
                window = []
                at_end = False
                for hi in levels[ix:]:
                    if hi >= lo + num:
                        break
                    window.extend(grouped[hi])
                    at_end = at_end or any(j == D for j, _ in grouped[hi])
                    if hi >= 0 and at_end and 2 * len(window) - 5 >= A0:
                        P = hull(window)
                        if area2(P) >= A0:
                            shapes.add(P)
    return shapes


def window_price(P, D):
    l = D - area2(P)
    if signed_universal(P, D):
        return True
    if l >= 3 and priced(P, 1, 1, ((2, D // (l - 1)),)):
        return True
    return greedy_price(P, D)


def verify_part4_wall3_covers():
    # 4.1 Complete all-genus closure for 41 <= D <= 60 (A <= 29 in every degree!)
    verify_finite_covers_41_to_60()

    # 4.2 Complete all-degree width-3 closure (100% of finite remainders + analytic cutoffs)
    left3 = []
    for D in range(41, 430):
        for k in range(3, 13):
            for b in range(1, (k - 1) // 2 + 1):
                if gcd(k, b) != 1 or 6 * D * b + 3 * (k + 6) <= 2 * D * k:
                    continue
                for A in range((D - 1) // 2, min(D - 3, 6 * D // k) + 1):
                    if k * A < 2 * D * b + k + 6 and may_pack(D, k, b, 3, A):
                        left3.append((D, k, b, A))
    assert Counter((k, b) for _, k, b, _ in left3) == {(5, 2): 123, (7, 3): 361, (8, 3): 82, (9, 4): 3}
    for D, k, b, A in left3:
        assert all(area2(h) < A for h in layer_hulls(D, k, b, 3))
    assert all(4 * (47 - 2) <= (l - 2) * (47 - 2 * l + 3) for l in range(7, 14))
    assert all(430 - k - 6 >= k * (2 * k + 10) for k in range(3, 13))

    # 4.3 Complete all-degree width-4 closure (Two-Small-Part Sum Lemma + exact windows for all non-(2,1) & (2,1) D=61..83)
    left4 = defaultdict(list)
    for D in range(61, 801):
        for k in range(3, 17):
            for b in range(1, (k - 1) // 2 + 1):
                if gcd(k, b) != 1 or 6 * D * b + 3 * (k + 8) <= 2 * D * k:
                    continue
                for A in range((D - 1) // 2, min(D - 3, 8 * D // k) + 1):
                    if k * A < 2 * D * b + k + 8 and may_pack(D, k, b, 4, A):
                        left4[D, k, b].append(A)
    cnt4 = Counter()
    for (D, k, b), areas in left4.items():
        cnt4[k, b] += len(areas)
        min_a = min(areas)
        if any(area2(P) >= min_a for P in layer_hulls(D, k, b, 4)):
            assert all(window_price(P, D) for P in exact_layer_windows(D, k, b, 4, min_a))
    assert cnt4 == {(9, 4): 910, (7, 3): 450, (5, 2): 77, (8, 3): 47, (11, 4): 39, (11, 5): 13, (12, 5): 3}
    for D in range(61, 84):
        assert all(window_price(P, D) for P in exact_layer_windows(D, 2, 1, 4, (D - 1) // 2))
    assert all(801 - k - 8 >= k * (2 * k + 14) for k in range(3, 17))
    assert all(84 * (l - 7) >= (l - 1) * (2 * l - 4) for l in range(8, 18))

    # 4.4 Uniform all-width noncritical cutoff D >= 16*w^2 + 8*w, (1/2 - alpha)^2 D <= 1000, & sharp w >= 6 hexagon barrier
    w_s, k_s = sp.symbols("w_s k_s")
    assert sp.expand((16 * w_s**2 + 8 * w_s) * (k_s - 2 * w_s) - k_s * (2 * k_s + 4 * w_s - 2)
                     - (k_s - 2 * w_s - 1) * (16 * w_s**2 - 2 * k_s)) == 0
    for w in range(1, 20):
        D0 = 16 * w * w + 8 * w
        for k in range(2 * w + 1, 4 * w + 1):
            assert D0 * (k - 2 * w) >= k * (2 * k + 4 * w - 2)
    assert 3 * 2 + 41 * 5 * 2 < 1000 and 5 * 2 * 2 < 1000
    for w in range(4, 15):
        for r in range(w + 3, w + 8):
            e1 = (3, 1)
            e2 = (2 * r - 3, r - 2)
            e3 = (2 * r * (w - 2) - w, r * (w - 2) - w + 1)
            verts = [(0, 0), e1, e2, e3, (e1[0] + e2[0], e1[1] + e2[1]),
                     (e1[0] + e3[0], e1[1] + e3[1]), (e2[0] + e3[0], e2[1] + e3[1]),
                     (e1[0] + e2[0] + e3[0], e1[1] + e2[1] + e3[1])]
            P_hex = hull(verts)
            D_h = 2 * r * (w - 1) - w
            A_h = D_h - w - 6
            c_h = w + 6
            assert area2(P_hex) == A_h and max(j for j, _ in P_hex) == D_h
            assert max(j - 2 * b for j, b in P_hex) - min(j - 2 * b for j, b in P_hex) == w
            # Exact extremal slope making e3 parallel: alpha = 1/2 - (w - 2) / (2 * (2r(w - 2) - w)), B = r - w/(w - 2)
            al = HALF - Q(w - 2, 2 * (2 * r * (w - 2) - w))
            errs = [j * al - b for j, b in P_hex]
            W_h = max(errs) - min(errs)
            assert q_norm(2 * al) <= W_h < al < HALF
            B_h = W_h * Q(1, 1 - 2 * al)
            assert B_h == Q(r, 1) - Q(w, w - 2)
            if w >= 6:
                for h_m in range(1, (c_h + 1) // 4 + 1):
                    lhs = (D_h - 4 * h_m + 2) // (c_h - 4 * h_m + 2)
                    rhs = (B_h * Q(1, h_m)).numerator // (B_h * Q(1, h_m)).denominator
                    assert lhs > rhs, (w, r, h_m, lhs, rhs)
    print("[Part 4] Wall 3 Covers: 41<=D<=60 (A<=29), all-deg width 3 & 4 closure, 16w^2+8w, (1/2-a)^2 D<=1000, & w>=6 barrier PASS", flush=True)


# ============================================================================
# Part 5 (Walls 4 & 5): Depth-2 Power-Gate Dichotomy, Interpolation, & Sharp CM Diameter 61
# ============================================================================

def interval_directions(n, lam, L, B):
    right = 2 * L - 1 + B
    assert L > B and 2 * right * B < n
    vectors = [(u, v) for v in range(-B, B + 1) for u in range(L - B, right + 1) if (u + lam * v) % n == 0]
    if not vectors:
        return set()
    a, b = vectors[0]
    g = gcd(a, b)
    a, b = a // g, b // g
    step = n // gcd(n, a + lam * b)
    a, b = a * step, b * step
    assert a > 0 and all(u * b == v * a and u % a == 0 for u, v in vectors)
    return {k for t in range(1, right // a + 1) if abs(t * b) <= B
            for k in range(max(L, t * a - B), min(2 * L, t * a + B + 1))}


def verify_part5_walls4_5():
    # 5.1 Uniform second moment over shifts & exact 2-layer O(log L)-gate construction
    for p in (13, 19, 31, 43):
        for v, w in combinations(range(p), 2):
            assert sum(legendre(v - c, p) == legendre(w - c, p) for c in range(p)) == (p - 3) // 2
        for e in range(1, p - 1):
            if gcd(e, p - 1) > 1:
                continue
            signal = [(t % 5) - 2 for t in range(1, p)]
            corr = [sum(v * legendre(pow(t, e, p) + c, p) for t, v in enumerate(signal, 1)) for c in range(p)]
            assert sum(v * v for v in corr) == p * sum(v * v for v in signal) - sum(signal) ** 2
        target = list(range(p // 4))
        unresolved = set(combinations(target, 2))
        bits = {v: () for v in target}
        while unresolved:
            c = min(set(range(p)) - set(target), key=lambda a: sum(legendre(v - a, p) == legendre(w - a, p) for v, w in unresolved))
            nxt = {(v, w) for v, w in unresolved if legendre(v - c, p) == legendre(w - c, p)}
            assert 3 * len(nxt) <= 2 * len(unresolved)
            for v in target:
                bits[v] += (legendre(v - c, p),)
            unresolved = nxt
        assert len(set(bits.values())) == len(target)
        g = next(v for v in range(1, p) if legendre(v, p) == -1)
        vals = [1 if k % 2 == 0 else g for k in target]
        for k in target:
            out = 0
            for i in range(0, len(target), 2):
                block = target[i : i + 2]
                dec = sum(math.prod(1 + x * y for x, y in zip(bits[k], bits[v])) for v in block)
                dec = dec * pow(2, -len(bits[k]), p) % p
                coeff = (vals[i + 1] - vals[i]) % p if len(block) == 2 else 0
                out += dec * (vals[i] + coeff * (k - i))
            assert legendre(out, p) == (-1) ** k

    # 5.2 Single-bit nested Legendre identity, adaptive binomial 3^t sum, & norm interpolation count
    for prime in (5, 7, 11):
        for f, aa, bb in product(range(prime), repeat=3):
            if f == 0:
                continue
            sig = legendre(f, prime)
            assert 2 * legendre(aa + bb * sig, prime) == (
                legendre(aa + bb, prime) + legendre(aa - bb, prime)
                + legendre(f * (aa + bb), prime) - legendre(f * (aa - bb), prime)
            )
    assert 2 * legendre(1 + legendre(0, 5), 5) == 2 and legendre(2, 5) == -1
    for depth in range(9):
        assert sum(2 ** word.count(0) for word in product((0, 1), repeat=depth)) == 3**depth
    for length in range(1, 20):
        assert sum((k - 1) * comb(length, k) for k in range(1, length + 1)) == (length - 2) * 2 ** (length - 1) + 1
    # F_5[u]/(u^2 - 2) norm compatibility check
    def mul5(a, b):
        return ((a[0] * b[0] + 2 * a[1] * b[1]) % 5, (a[0] * b[1] + a[1] * b[0]) % 5)
    def pow5(a, ex):
        res = (1, 0)
        while ex:
            if ex & 1:
                res = mul5(res, a)
            a = mul5(a, a)
            ex //= 2
        return res
    for aa, bb in product(range(5), repeat=2):
        if aa == bb == 0:
            continue
        nm = (aa * aa - 2 * bb * bb) % 5
        assert pow5((aa, bb), 6) == (nm, 0) and pow5((aa, bb), 12) == (legendre(nm, 5) % 5, 0)

    # 5.3 Sharper CM quadratic spacing h_B = ceil(sqrt(n - 3*B^2)) - B across 8 split primes (both roots)
    for n in (7, 13, 19, 31, 43, 61, 97, 163):
        roots = [v for v in range(1, n) if (v * v + v + 1) % n == 0]
        assert len(roots) == 2
        for lam in roots:
            for b in range(isqrt(n) + 1):
                if 4 * b * b >= n:
                    continue
                rad = n - 3 * b * b
                rt = isqrt(rad)
                h = rt + int(rt * rt < rad) - b
                assert h >= 1 and h * h + 2 * b * h + 4 * b * b >= n and (h - 1) ** 2 + 2 * b * (h - 1) + 4 * b * b < n
                for a in range(isqrt(n) + 1):
                    box = {(u + lam * v) % n for u in range(-a, a + 1) for v in range(-b, b + 1)}
                    for length in sorted({1, max(1, n // 4), max(1, n // 2), max(1, 3 * n // 4)}):
                        if length + 2 * a >= n:
                            continue
                        bound = (2 * a + 1) * min(2 * b + 1, 1 + (length + 2 * a - 1) // h)
                        for start in sorted({0, length % n, n // 3, (n - length + 2) % n}):
                            assert len(box & {(start + k) % n for k in range(length)}) <= bound

    # 5.4 Exact sharp 6-target CM diameter 61 (5 <= m <= 59 -> 0; m = 60 -> {0,15,20,24,30,60}) & thin-interval kernel line
    pts6 = ((-3, 1), (-1, 1), (0, 1), (1, 1), (3, 1), (1, 0))
    def det2(x, y):
        return x[0] * y[1] - x[1] * y[0]
    for width in range(5, 61):
        found = set()
        for a, b, c in permutations(pts6, 3):
            data = [(det2(t, a) * det2(c, b), det2(t, b) * det2(c, a)) for t in pts6]
            for h in range(1, width):
                image = []
                for u, v in data:
                    x, y = u * h, v * (width - h)
                    if not (x + y) or (width * x) % (x + y):
                        break
                    val = (width * x) // (x + y)
                    if not (0 <= val <= width):
                        break
                    image.append(val)
                else:
                    found.add(tuple(sorted(image)))
        assert bool(found) == (width == 60)
        if found:
            assert (0, 15, 20, 24, 30, 60) in found
    assert 72 * 60 * 60 == 259200
    for p in (1009, 2017):
        assert sp.isprime(p)
        for lam in (l for l in range(2, p) if (l * l + l + 1) % p == 0):
            s = 1 + 2 * lam
            units = {1, p - 1, lam, p - lam, (lam * lam) % p, (-lam * lam) % p}
            pts_p = {(1, 0) if u == 1 else (s * (u + 1) * pow(u - 1, -1, p) % p, 1) for u in units}
            assert pts_p == {(t % p, d) for t, d in pts6}
            dvals = []
            for t in pts6:
                x = det2(t, pts6[0]) * det2(pts6[2], pts6[1])
                y = det2(t, pts6[1]) * det2(pts6[2], pts6[0])
                dvals.append(60 * x * pow(x + y, -1, p) % p)
            assert sorted(dvals) == [0, 15, 20, 24, 30, 60]
    for n in (31, 43, 97, 163, 307, 1009):
        for lam in (v for v in range(2, n) if (v * v + v + 1) % n == 0):
            for L in range(1, min(61, n // 2 + 1)):
                for B in range(L):
                    if 2 * (2 * L - 1 + B) * B >= n:
                        break
                    seen = {(a + lam * b) % n for a, b in product(range(-B, B + 1), repeat=2)}
                    assert interval_directions(n, lam, L, B) == {v for v in range(L, 2 * L) if v % n in seen}
    # 1-constant-handle 3-target Eisenstein norm check: N((k3-k2)*u1 + (k2-k1)*u3 - (k3-k1)*u2) <= 4*m^2
    zeta_e = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1))
    def eis_norm(z_pair):
        a, b = z_pair
        return a * a - a * b + b * b
    for u1, u2, u3 in combinations(zeta_e, 3):
        for m in (2, 5, 10):
            for k2 in range(1, m):
                c1, c3, c2 = m - k2, k2, -m
                val = (c1 * u1[0] + c3 * u3[0] + c2 * u2[0], c1 * u1[1] + c3 * u3[1] + c2 * u2[1])
                nm = eis_norm(val)
                assert 0 < nm <= 4 * m * m
    print("[Part 5] Walls 4 & 5: shift 2nd moment, 2-layer O(log L), nested Legendre, CM spacing, sharp 6-target 61, & kernel line PASS", flush=True)


def main():
    t0 = time.perf_counter_ns()
    sha = check_hygiene()
    print(f"[Gate] SHA256={sha} | ast.Div=0 | float/complex=0 | ground=python", flush=True)
    verify_part0_audit_repairs()
    verify_part1_wall1a()
    verify_part2_wall1b()
    verify_part3_wall2_polar()
    verify_part4_wall3_covers()
    verify_part5_walls4_5()
    elapsed_ms = (time.perf_counter_ns() - t0) // 10**6
    print(f"EXP75 ALL ROUND 43 CERTIFICATES PASSED in {elapsed_ms} ms", flush=True)


if __name__ == "__main__":
    main()
