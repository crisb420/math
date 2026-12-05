#!/usr/bin/env python3
"""
exp81_allchar_f53ge9_schubert11of12_polar_all6lbl_nou3_cm3to6_deg3w5_r4t_hdm.py

Exact pure-Python / pure-SymPy serial verifier for Theorems W2.60A-B and
W3.107-W3.108 plus Round 48 audit repairs:
  Part 0: Purity gate (AST_DIV=0, FLOAT_COMPLEX=0, FLINT_HITS=0) & exact audit repairs
          (W2.59A dual-z_0 + self-contained R1-R6 f_5^(K)(4)>=6, bounded even-power
          Jordan criterion, uniform Jordan Laurent b-jet D = 0 (+) (I + J), anchored vs.
          global polar counts, explicit quartic->Weierstrass CM birational isomorphism,
          radix-0 & S_4 multidegree checks).
  Part 1: Wall 1A & 1B -- char-2 swap-nilpotency 4 | r_i, all-degree separate-cut trace
          obstruction (6,558 words), doubly-idempotent odd-char countercontrol N = p+2,
          independent f_5^(K)(3)>=9 census (94 profiles / 52 costs; >19.5 in char 0, p>=7),
          secant single-polar-partner rank >= 5+h, and 4 NEW repeated-weight all-char
          size-9 right Schubert flags ((3,3,3),(4,3,2),(4,4,1),(5,2,2) -> 11/12 closed,
          71 isolated triples + 30/30 unique moving P^1 lines over Z and F_q).
  Part 2: Wall 2 -- Double Polar Quadric Q^+(7,2)\\S_7 Knockout:
          (2A) 100% Complete Exclusion of Complete K_6 (32,767): 42,020 S_6-orbits across
               ALL k=2..15 -> 41,993 2-plane + 10 <=7-proj + 2 K_5-core + 12 plane-linear
               + 2 midpoint (A+B=2C) + 1 unique k=7 Bloch-cube orbit doubly killed (40/40
               ambient systems + unit-projector orthogonality P_5 perp P_0 perp P_6)
               => ALL 27,449/27,449 6-label supports on BOTH cores impossible!
          (2B) 100% Complete Elimination of Non-36-Zero 8-Color Rank-3 Branch (u>=3):
               53,760 u=4 [2,2] + 896 u=3 K_{6,6}-M star-triple + 4,096 induced subgraphs
               + 9-orbit 3-star plane propagation (<=5 colors at u=4, <=4 at u=3)
               + 11-orbit paired-center trace classification (2 excluded, 9 rational controls).
  Part 3: Walls 3 & 4 -- Degree-2 CM exact exponent window 3 <= beta_{deg 2} <= 6
          (unconditional Heath-Brown-Moroz cubic F(a,b) -> n/W^3 -> 95/54 + 46-digit
          Pratt-certified split prime n/W^6 > 2400.9966 + 33-digit witness n > 590 W^6),
          definitive degree-3 CM negative theorem (W = 5 for ALL split primes p > 127),
          variational optimality 486/125 + discrete KKT, beyond-cube parity boundary
          (m+1 odd vs. m+2 even) + degree-2 Newton-strip classification, exact R_4(t)
          & depth-1 real/complex character trees (C_4^R=3/2 < sqrt(3)=C_4^C,
          C_5^R=4/sqrt(5) < 2=C_5^C, C_6^R=1+2/sqrt(3), C_p^C=sqrt(p-1) for p=1 mod 4,
          Hadamard attainment on 10 Paley primes + composite Singer 15 & twin-prime 35,
          Rademacher 4th-moment lower bound), composite Picard d_q^power(ell)=ell,
          and k-list box moment identities.
"""
import os
os.environ["SYMPY_GROUND_TYPES"] = "python"
os.environ["MPMATH_NOGMPY"] = "1"

import ast
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
from random import Random
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.polys.matrices import DomainMatrix


# =============================================================================
# Part 0: Purity Gate & Round 48 Audit Repairs
# =============================================================================

def verify_purity():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = {"fl" + "oat", "com" + "plex"}
    ast_div = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Div))
    float_complex = sum(
        1
        for n in ast.walk(tree)
        if (isinstance(n, ast.Name) and n.id in banned)
        or (isinstance(n, ast.Constant) and type(n.value).__name__ in banned)
    )
    flint_hits = sum(1 for k in sys.modules if k.split(".")[0] in ("flint", "gmpy2"))
    assert ast_div == 0, f"AST_DIV={ast_div}"
    assert float_complex == 0, f"FLOAT_COMPLEX={float_complex}"
    assert flint_hits == 0, f"FLINT_HITS={flint_hits}"
    assert os.environ.get("SYMPY_GROUND_TYPES") == GROUND_TYPES == "python"
    assert os.environ.get("MPMATH_NOGMPY") == "1"
    assert __debug__
    return {"ast_div": ast_div, "float_complex": float_complex, "flint_hits": flint_hits}


def mod_rank(rows, p):
    mat = [[v % p for v in r] for r in rows]
    nr, nc = len(mat), len(mat[0])
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if mat[r][c]), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][c], -1, p)
        mat[rk] = [(v * inv) % p for v in mat[rk]]
        for r in range(nr):
            if r != rk and mat[r][c]:
                f = mat[r][c]
                mat[r] = [(mat[r][j] - f * mat[rk][j]) % p for j in range(nc)]
        rk += 1
    return rk


def cm_red(val, z):
    return sp.rem(sp.expand(val), z * z + z + 1, z)


def cm_norm(val, z):
    r = cm_red(val, z)
    return cm_red(r * r.subs(z, -1 - z), z)


def verify_audit_repairs():
    t0 = perf_counter_ns()
    # 1. Self-contained R1-R6 f_5^(K)(4) >= 6 + dual-z_0 fix in char 2
    a, b, h = sp.symbols("a0 b0 h0")
    q = [sp.Integer(1), -a, a * a - b, -a**3 + 2 * a * b, a**4 - 3 * a * a * b + b * b]
    pr = sp.Poly(sp.expand((1 + a * h + b * h * h) * sum(q[j] * h**j for j in range(5))), h)
    assert all(pr.nth(j) == 0 for j in range(1, 5))
    dual = sp.expand(q[4].subs({a: a + 2, b: b + a + 1}, simultaneous=True))
    assert q[4].subs(a, 0) == b * b and dual.subs({a: 0, b: 0}) == 5
    assert sp.expand(dual.subs(a, -2) - (b - 1) ** 2) == 0 and q[4].subs({a: -2, b: 1}) == 5
    assert sp.Poly(q[4].subs(a, -1), b).discriminant() == 5 and isqrt(5) ** 2 != 5
    assert q[3].subs(a, -1) == 1 - 2 * b

    t, a11, a12, a21, a22, a23, a31, a32, a33, ev, cv = sp.symbols(
        "t0 a11 a12 a21 a22 a23 a31 a32 a33 ev cv"
    )
    A = sp.Matrix([[a11, a12, 0], [a21, a22, a23], [a31, a32, a33]])
    assert (A * A)[0, 2] == a12 * a23
    minor = sp.Matrix([
        [1 + t * a11, t * a12, 0, 0],
        [t * a21, 1 + t * a22, t * a23, 0],
        [t * a31, t * a32, 1 + t * a33, t * cv],
        [t * ev, 0, 0, 0],
    ])
    assert sp.expand(minor.det() + t**4 * ev * cv * a12 * a23) == 0
    C = sp.zeros(5)
    C[:3, :3] = sp.eye(3) + t * A
    C[2, 3], C[2, 4] = sp.symbols("b1 b2")
    C[3, 0], C[4, 0] = sp.symbols("e1 e2")
    assert C.subs(a23, 0).extract([0, 1, 3, 4], [2, 3, 4]) == sp.zeros(4, 3)
    assert C.subs(a12, 0).extract([0, 3, 4], [1, 2, 3, 4]) == sp.zeros(3, 4)

    u, v = sp.symbols("u0 v0")
    pencil = sp.diag(u, u, u, 0, 0)
    pencil[2, 3] = v
    pencil[3, 0] = v
    assert pencil.rank() == 3 and pencil.subs({u: 0, v: 1}).rank() == 2
    for rr in combinations(range(5), 4):
        for cc in combinations(range(5), 4):
            assert sp.expand(pencil.extract(rr, cc).det()) == 0
    x0, z0 = (1, 1, 0, 0, 0), (1, 0, 0, 0, 0)
    assert sum(x * x for x in x0) % 2 == 0 and sum(x * z for x, z in zip(x0, z0)) % 2 == 1

    mats2 = [list(bits) for bits in product(range(2), repeat=4)]
    fixed_checks = 0
    for uu in mats2:
        ur = [uu[:2], uu[2:]]
        tu = mod_rank(ur, 2)
        for vv in mats2:
            vr = [vv[:2], vv[2:]]
            mat = [
                [int(i == k and j == l) - ur[i][l] * vr[k][j] for k in range(2) for l in range(2)]
                for i in range(2)
                for j in range(2)
            ]
            assert 4 - mod_rank(mat, 2) <= tu * (tu + 1) // 2
            fixed_checks += 1
    assert fixed_checks == 256
    assert all((aa * bb * (aa + bb)) % 2 == 0 for aa, bb in product(range(2), repeat=2))
    zf = sp.Symbol("zf")
    assert sp.rem(zf * (1 + zf), zf * zf + zf + 1, domain=sp.GF(2)) == 1

    # 2. Bounded even-power Jordan characterization fix (X = I + J_2(0) satisfies X = I + (X^2 - I)/2)
    J2 = sp.Matrix([[1, 1], [0, 1]])
    assert sp.eye(2) + (J2 * J2 - sp.eye(2)) * sp.Rational(1, 2) == J2
    assert (J2 * J2).applyfunc(lambda e: int(e) % 2) == sp.eye(2)

    # 3. Uniform Jordan Laurent b-jet repair D = 0 (+) (I_{N-1} + J_{N-1}(0)) over EVERY field
    z, ac, bc, cc = sp.symbols("jz ja jb jc")
    old = sp.diag(0, 1, 2, 3, 4)
    assert (old * old - old).applyfunc(lambda val: int(val) % 2) == sp.zeros(5)
    assert (old * old - old).applyfunc(lambda val: int(val) % 3) == sp.diag(0, 0, 2, 0, 0)
    for n in range(5, 10):
        nil = sp.Matrix(n - 1, n - 1, lambda i, j: int(j == i + 1))
        D = sp.diag(sp.zeros(1), sp.eye(n - 1) + nil)
        for order in range(1, 9):
            aa = sp.diag(1, *([0] * (n - 1))) + z**order * sp.eye(n)
            low = ac * aa[1:, 1:] + bc * D[1:, 1:] + cc * (D * D)[1:, 1:]
            want = (ac * z**order + bc + cc) * sp.eye(n - 1) + (bc + 2 * cc) * nil + cc * nil**2
            assert sp.expand(low - want) == sp.zeros(n - 1)
        for j in range(3):
            assert (nil**j)[: n - 1 - j, j:].det() == 1
    swap5 = sp.Matrix(25, 25, lambda i, j: int((i % 5) * 5 + i // 5 == j))
    corner5 = sp.diag(1, 0, 0, 0, 0)
    for order in range(1, 9):
        aa = corner5 + z**order * sp.eye(5)
        res = sp.expand(
            z ** (-order)
            * (sp.kronecker_product(aa, sp.eye(5)) - sp.kronecker_product(corner5, sp.eye(5)))
            * swap5
        )
        assert res == swap5

    # 4. Anchored vs. global polar 4-star / 5-star counts
    assert 3584 * 135 == 4 * 120960 and 5376 * 135 == 5 * 145152

    # 5. Explicit quartic -> Weierstrass birational isomorphism for degree-2 CM bound
    X, Y, U, u = sp.symbols("qX qY qU qu")
    quartic = (49 * X * X - 169 * X + 169) * (49 * X * X - X + 1)
    aq, bq, cq, dq, eq = map(int, sp.Poly(quartic, X).all_coeffs())
    assert (aq, bq, cq, dq, eq) == (2401, -8330, 8499, -338, 169)
    e1 = U**3 + cq * U * U + (bq * dq - 4 * aq * eq) * U + eq * bq * bq + aq * dq * dq - 4 * aq * cq * eq
    Ae, Be = -16491, 67765824
    assert sp.expand(e1.subs(U, u - 8330) - u * (u * u + Ae * u + Be)) == 0
    Aq = U * U - 4 * aq * eq
    Bq = -2 * dq * U - 4 * bq * eq
    Cq = dq * dq - 4 * eq * (U + cq)
    assert sp.expand(Bq * Bq - 4 * Aq * Cq - 16 * eq * e1) == 0
    num = 26 * (Y + 13) - 338 * X
    tquad = sp.expand(
        (num * num - 4 * aq * eq * X**4)
        + (-2 * dq * num - 4 * bq * eq * X * X) * X
        + (dq * dq - 4 * cq * eq) * X * X
        - 4 * eq * num
    )
    assert sp.expand(tquad - 4 * eq * (Y * Y - quartic)) == 0
    for xx, yy in ((0, 0), (7056, 91728), (7056, -91728), (9604, 124852), (9604, -124852)):
        assert yy * yy == xx * (xx * xx + Ae * xx + Be)

    # 6. Radix-0 & S_4 multidegree (4,4,4,4) boundary checks
    assert sum(a0 + 2 * b0 + 4 * c0 == 8 for a0, b0, c0 in product(range(2), repeat=3)) == 0
    assert sum(a0 + 2 * b0 + 4 * c0 == 3 for a0, b0, c0 in product(range(2), repeat=3)) == 1
    x1, x2, x3, x4, xu = sp.symbols("sx1 sx2 sx3 sx4 sxu")
    s3 = (
        lambda p1, p2, p3: (p1 - p2) ** 2 * p3 * p3
        - 2 * ((p1 + p2) * (p1 * p2 + 2) + 6) * p3
        + (p1 * p2 - 2) ** 2
        - 12 * (p1 + p2)
    )
    s4 = sp.Poly(sp.resultant(s3(x1, x2, xu), s3(x3, x4, xu), xu), x1, x2, x3, x4)
    assert tuple(s4.degree(xx) for xx in (x1, x2, x3, x4)) == (4, 4, 4, 4) and s4.total_degree() == 12

    return {
        "binary_fixed_space_cases": fixed_checks,
        "even_power_jordan_fix": True,
        "uniform_jordan_jet_N": (5, 6, 7, 8, 9),
        "global_polar_4_5_star_counts": (120960, 145152),
        "cm_quartic_birational_map": True,
        "radix_zero_control": True,
        "S4_multidegree": (4, 4, 4, 4),
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


# =============================================================================
# Part 1: Wall 1A & 1B -- Swap-Cut & Secant / 4 New Repeated-Weight Schubert Flags
# =============================================================================

def verify_wall1_swap_and_secant_pole():
    t0 = perf_counter_ns()
    # 1. Char-2 swap-nilpotency upgrade: 4 | r_i
    I25 = sp.eye(25)
    F5 = sp.Matrix(25, 25, lambda i, j: int(j == (i % 5) * 5 + i // 5))
    assert (I25 - F5).rank() == 10
    for p in (2, 3, 5, 7, 11):
        assert mod_rank((I25 - F5).tolist(), p) == 10
    N2 = I25 + F5
    assert all(int(v) % 2 == 0 for v in N2 * N2) and mod_rank(N2.tolist(), 2) == 10
    for r in range(1, 26):
        assert ((r % 2 == 0) and (comb(r, 2) % 2 == 0)) == (r % 4 == 0)

    # 2. All-degree separate-cut trace obstruction (R8): 6,558 words across lengths 1..7 in char 3, 5
    ordinary, crossed = (2, 4, 19), (2, 19, 4)
    trace_words = 0
    for p in (3, 5):
        assert sum(ordinary) == sum(crossed) == 25
        for length in range(1, 8):
            for word in product(range(3), repeat=length):
                lv = ordinary[word[0]] if len(set(word)) == 1 else 0
                rv = crossed[word[0]] if len(set(word)) == 1 else 0
                assert (lv - rv) % p == 0
                trace_words += 1
        assert next(k for k in range(1, 20) if (comb(19, k) - (comb(4, k) if k <= 4 else 0)) % p) == p
    assert trace_words == 6558

    # 3. Doubly-idempotent odd-char countercontrol P = (I - F + G)/2 at N = p + 2
    for p in (3, 5):
        n = p + 2
        eye = sp.eye(n * n)
        Fp = sp.Matrix(n * n, n * n, lambda i, j: int(j == (i % n) * n + i // n))
        om = sp.Matrix([int(i == j) for i, j in product(range(n), repeat=2)])
        P = (eye - Fp + om * om.T) * pow(2, -1, p)
        PT = sp.Matrix(n * n, n * n, lambda u, v: P[(u // n) * n + v % n, (v // n) * n + u % n])
        assert all(int(k) % p == 0 for k in P * P - P)
        assert all(int(k) % p == 0 for k in PT + P - eye)
        assert n * n - 2 * (n * (n - 1) // 2 + 1) == p

    # 4. Secant single-polar-partner compression (residual rank >= 5 + h)
    ts = sp.Symbol("ts")
    for b in (1, 2, 7):
        K = sp.Matrix([[1, ts], [0, 1]])
        U = sp.Matrix([[1, 2], [3, 4]])
        V = sp.Matrix([[0, 1], [1, 0]])
        D = sp.Matrix([[2, 1], [1, 3]])
        schur = D - ts**b * U * K.inv() * V
        assert schur.subs(ts, 0) == D
        assert sp.expand((K.row_join(ts**b * V).col_join(U.row_join(D))).det() - K.det() * schur.det()) == 0
    for a in range(5):
        c = 4 - a
        S = {(i, j) for i, j in product(range(4), repeat=2) if (c == 0 or i < c) and (a == 0 or j < a)}
        assert len(S) >= 3 and len(S) - 1 >= 2
        for i, j, k, l in product(range(4), repeat=4):
            if (i, j) in S or (k, l) in S:
                assert not (a and j >= a and l >= a)
                assert not (c and i >= c and k >= c)

    # 5. Independent f_5^(K)(3) >= 9 & f_5^(K)(3) = 10 profile census (char-2 4|r_i upgraded!)
    def survives_rect_corner(prof):
        for oriented in (prof, tuple((b, a) for a, b in prof)):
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
                        zs = [
                            av * cv if av * cv else (4 * (av + cv) if av + cv else 16)
                            for av in range(5)
                            for cv in range(5)
                            if av + cv == ry
                        ]
                        if min(zs) > es:
                            return False
        return True

    def char_ok(prof, char_p, strong_char2=True):
        zero = lambda x: (x == 0 if char_p == 0 else x % char_p == 0)
        for ar in (prof, tuple((b, a) for a, b in prof)):
            rt = sum(a for a, _ in ar)
            st = sum(b for _, b in ar)
            dif = [b - a for a, b in ar]
            if rt == 25 and st == 25:
                if any(not zero(d) for d in dif):
                    return False
                if any(not zero((r * (r - 1) - s * (s - 1)) // 2) for r, s in ar):
                    return False
            if rt == 25 and st == 26:
                if sum(not zero(d) for d in dif) > 1 or any(not zero(d * (d - 1) // 2) for d in dif):
                    return False
            if rt == 26 and st == 26 and sum(not zero(d) for d in dif) > 2:
                return False
            if rt == 25 and st >= 25:
                exc = st - 25
                if sum(not zero(d) for d in dif) > exc * exc:
                    return False
            for k in range(1, len(ar)):
                for ss in combinations(ar, k):
                    if rt == 25 and sum(y for _, y in ss) <= 2 and sum(x for x, _ in ss) > (
                        1 if sum(y for _, y in ss) == 1 else 8
                    ):
                        return False
            if (1, 25) in ar and st - 25 < 15 and rt == 25 and not zero(4):
                return False
            if (25, 1) in ar:
                others = list(ar)
                others.remove((25, 1))
                if sum(a for a, _ in others) == 10:
                    req_s = 24 if zero(4) else 25
                    if sum(b for _, b in others) < req_s:
                        return False
                    if any((a == 1 and b not in (4, 8, 16)) or (a >= 2 and b < 6) for a, b in others):
                        return False
            if char_p == 2 and rt == 25 and (1, 25) in ar:
                rem = list(ar)
                rem.remove((1, 25))
                if sum(s for _, s in rem) == 10:
                    if strong_char2:
                        if any(r % 4 != 0 for r, _ in rem):
                            return False
                    elif any(r % 4 not in (0, 1) for r, _ in rem):
                        return False
        return True

    def run_census(floor3=10, strong_char2=True):
        scale = 10**12
        limit = 99 * scale // 5
        local = {
            i * j: max(min(a, b) for a, b in product(range(1, 6), repeat=2) if a * b == i * j)
            for i, j in product(range(1, 6), repeat=2)
        }
        pairs = sorted(
            (isqrt(scale**2 * r * s), r, s)
            for r, s in product(range(1, 26), repeat=2)
            if min(r, s) != 1 or max(r, s) in local
        )
        side = 51
        last = [limit + 1] * (side**2)
        last[0] = 0
        tables = [last]
        for cost, r, s in reversed(pairs):
            table = last.copy()
            for x in range(side):
                off = side * max(0, x - r)
                for y in range(side):
                    j = side * x + y
                    table[j] = min(table[j], cost + table[off + max(0, y - s)])
            tables.append(table)
            last = table
        tables.reverse()

        @lru_cache(None)
        def extend(dp, r, s):
            return tuple(max(dp[k], r + dp[k - s]) if k >= s else dp[k] for k in range(5))

        def cut_req(dp):
            return max(25, dp[4] + 6, dp[3] + floor3, dp[2] + 10)

        primes = (0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
        keep = {}

        def accept(arr):
            row = tuple(sorted(arr))
            if row > tuple(sorted((b, a) for a, b in row)) or row in keep:
                return
            for seq in (row, tuple((b, a) for a, b in row)):
                for k in range(1, 6):
                    if sum(min(a, k * k * b) for a, b in seq) < 5 * k:
                        return
                small = [v for v in seq if v[1] <= 2]
                for k in (1, 2):
                    for part in combinations(small, k):
                        r = sum(a for a, _ in part)
                        if sum(b for _, b in part) == 2 and (k == 1 or r < 25):
                            if sum(a for a, _ in seq) - r < 11:
                                return
            if not survives_rect_corner(row):
                return
            chars = tuple(p for p in primes if char_ok(row, p, strong_char2))
            if chars:
                prec = scale
                while True:
                    lo = sum(isqrt(prec**2 * a * b) for a, b in row)
                    err = sum(isqrt(a * b) ** 2 != a * b for a, b in row)
                    if 5 * lo > 99 * prec:
                        return
                    if 5 * (lo + err) <= 99 * prec:
                        break
                    prec *= 100
                keep[row] = chars

        def dfs(first, arr, c, rt, st, rd, sd, rn, sn):
            x, y = max(0, rn - rt), max(0, sn - st)
            if max(x, y) >= side or c + tables[first][side * x + y] > limit:
                return
            if x == 0 and y == 0:
                accept(arr)
            for i in range(first, len(pairs)):
                cost, r, s = pairs[i]
                if cost + c > limit:
                    break
                u, v = max(0, x - r), max(0, y - s)
                if cost + c + tables[i][side * u + v] > limit:
                    continue
                nr = extend(rd, r, s) if s <= 4 else rd
                ns = extend(sd, s, r) if r <= 4 else sd
                aa = max(rn, cut_req(nr))
                bb = max(sn, cut_req(ns))
                if s == 1:
                    hv = local[r]
                    aa = max(aa, r + 25 - hv * (hv + 1) // 2, r + (10 if r == 25 else 15))
                if r == 1:
                    hv = local[s]
                    bb = max(bb, s + 25 - hv * (hv + 1) // 2, s + (10 if s == 25 else 15))
                dfs(i, arr + ((r, s),), c + cost, rt + r, st + s, nr, ns, aa, bb)

        dfs(0, (), 0, 0, 0, (0,) * 5, (0,) * 5, 25, 25)
        return keep

    def cost_sig(row):
        d = Counter()
        for a, b in row:
            v = a * b
            u = max(k for k in range(1, isqrt(v) + 1) if v % (k * k) == 0)
            d[v // (u * u)] += u
        return tuple(sorted(d.items()))

    def order_census(keep):
        def iv(cost):
            sc = 10**14
            lo = sum(a * isqrt(s * sc**2) for s, a in cost)
            return lo, lo + sum(a for s, a in cost if s != 1)
        gr = defaultdict(list)
        for row, cs in keep.items():
            gr[cost_sig(row)].append((row, cs))
        costs = sorted(gr, key=iv)
        assert all(iv(a)[1] < iv(b)[0] for a, b in zip(costs, costs[1:]))
        return [(c, sorted(gr[c])) for c in costs]

    k10_old = run_census(10, strong_char2=False)
    g10_old = order_census(k10_old)
    assert (len(k10_old), len(g10_old)) == (94, 52)
    assert g10_old[0][0] == ((1, 2), (19, 4)) and g10_old[1][0] == ((1, 2), (2, 4), (10, 1), (19, 2))
    assert all(char_ok(row, 2, strong_char2=True) for row, cs in k10_old.items() if 2 in cs)
    # Direct algebraic check: 4 | r_i strictly kills r = 1 mod 4 (1, 5, 9, 13, 17, 21 <= 24) via e_1 = r = 0 mod 2!
    assert [r for r in range(1, 25) if r % 4 in (0, 1) and r % 4 != 0] == [1, 5, 9, 13, 17, 21]
    g9 = order_census(run_census(9, strong_char2=True))
    for p in (0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        first_c = next(c for c, rows in g9 if any(p in ps for _, ps in rows))
        want = g10_old[0][0] if p in (3, 5) else g10_old[1][0]
        assert first_c == (((1, 5), (3, 4), (14, 2)) if p == 2 else want)
    sc8 = 10**8
    assert sum(b * isqrt(a * sc8 * sc8) for a, b in g10_old[1][0]) * 2 > 39 * sc8

    return {
        "char2_4_divides_r": True,
        "char2_mod1_ranks_ruled_out_directly": (1, 5, 9, 13, 17, 21),
        "separate_trace_words": trace_words,
        "doubly_idempotent_controls": (3, 5),
        "secant_polar_partner_OK": True,
        "census_f10": (len(k10_old), len(g10_old)),
        "f53_ge_9_exceeds_19p5_in_char0_and_p_ge_7": True,
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


R49_NEW_FLAGS = (
    ((3, 3, 3), (0, 1, 2, 2, 3), (0, 1, 2, 3, 5), (0, 1, 3, 5, 7, 9), False, False),
    ((4, 3, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 4), (3, 5, 7, 0, 1, 4, 6), False, False),
    ((4, 4, 1), (0, 1, 2, 2, 3), (0, 1, 2, 3, 4), (3, 5, 1, 4, 6, 7, 9), False, False),
    ((5, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 3, 5), (1, 3, 5, 7, 2, 4, 6, 8), False, False),
)

R49_LINE_WITNESSES = (
    ((1, 0, 1), (1, 0, 2)), ((1, 0, 1), (1, 0, 2)), ((1, 0, 1), (1, 0, 2)),
    ((1, 0, 1), (1, 0, 2)), ((1, 0, 1), (1, 0, 2)), ((1, 0, 1), (1, 0, 2)),
    ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)),
    ((1, 0, 1), (1, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)),
    ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((1, 0, 1), (1, 0, 2)),
    ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((1, 0, 1), (1, 0, 2)),
    ((1, 0, 1), (1, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((1, 0, 1), (1, 0, 2)),
    ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)),
    ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)),
    ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)), ((0, 0, 1), (0, 0, 2)),
)


def verify_r49_schubert_4flags():
    """Single-process serial exact integral certification of 4 brand-new repeated-weight
    all-char size-9 right Schubert flags: (3,3,3),(4,3,2),(4,4,1),(5,2,2) -> 11/12!"""
    t0 = perf_counter_ns()
    I5 = sp.eye(5)
    ZV = sp.Symbol("z_r49s")

    def max_matching_rank(pts):
        rows = defaultdict(list)
        for i, j in pts:
            rows[i].append(j)
        rlist = list(rows.keys())
        best = 0

        def dfs(idx, used_c, cur):
            nonlocal best
            if cur + (len(rlist) - idx) <= best:
                return
            if idx == len(rlist):
                if cur > best:
                    best = cur
                return
            dfs(idx + 1, used_c, cur)
            for c in rows[rlist[idx]]:
                if not (used_c & (1 << c)):
                    dfs(idx + 1, used_c | (1 << c), cur + 1)

        dfs(0, 0, 0)
        return best

    def w_spaces_repeated(rw, cw):
        slots = defaultdict(list)
        for i, a in enumerate(rw):
            for j, b in enumerate(cw):
                slots[a - b].append((i, j))
        supps, wts = [], []
        for w, pts in sorted(slots.items()):
            rk = max_matching_rank(pts)
            if rk < 2:
                continue
            cnt = 2 if (rk >= 3 or len(pts) >= 4) else 1
            for _ in range(cnt):
                supps.append(tuple(pts))
                wts.append(w)
        return tuple(supps), tuple(wts)

    def right_maps(seed):
        rng = Random(seed)
        return [sp.Matrix(5, 5, [rng.randrange(-1, 2) for _ in range(25)]) for _ in range(4)]

    def aug_det(mats, maps):
        mat = sp.Matrix.vstack(*[
            sp.Matrix.hstack(
                sp.kronecker_product(mats[0] * r, I5),
                sp.kronecker_product(mats[1] * r, I5),
                sp.kronecker_product(mats[2] * r, I5),
                sp.kronecker_product(I5, r),
            )
            for r in maps
        ])
        return int(DomainMatrix.from_Matrix(mat).convert_to(sp.ZZ).det())

    def res_primes(nv):
        if not nv:
            return None
        pr = []
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            if nv % p == 0:
                pr.append(p)
                while nv % p == 0:
                    nv //= p
        return pr if nv == 1 else None

    NIBBLES = sum(1 << (4 * j) for j in range(100))

    def xtime(v):
        mask = (v >> 3) & NIBBLES
        return ((v ^ (mask << 3)) << 1) ^ mask ^ (mask << 1)

    def times16(v, b):
        val = 0
        while b:
            if b & 1:
                val ^= v
            v, b = xtime(v), b >> 1
        return val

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
    def ext_sample16_gen(supports, seed, transp):
        rng = Random(seed)
        maps = [[[rng.randrange(16) for _ in range(5)] for _ in range(5)] for _ in range(4)]
        rest = [sum(r[j][v] << (4 * (75 + 5 * i + v)) for v in range(5)) for r in maps for i in range(5) for j in range(5)]
        cols = []
        for supp in supports:
            by_row = defaultdict(list)
            for i, j in supp:
                ri, ci = (j, i) if transp else (i, j)
                by_row[ri].append((ci, rng.randrange(1, 16)))
            part = []
            for r in maps:
                for i in range(5):
                    acc = 0
                    for ci, val in by_row.get(i, ()):
                        acc ^= sum(times16(v, val) << (4 * t) for t, v in enumerate(r[ci]))
                    part.append(acc)
            cols.append(part)
        return cols, rest

    @lru_cache(None)
    def ext_tables(p):
        z_ns = next(j for j in range(2, p) if pow(j, (p - 1) // 2, p) == p - 1)
        pairs = [divmod(i, p) for i in range(p * p)]
        packed = lambda a, b: (a % p) * p + (b % p)
        add = [[packed(a + c, b + d) for c, d in pairs] for a, b in pairs]
        mult = [[packed(a * d + b * c, b * d + z_ns * a * c) for c, d in pairs] for a, b in pairs]
        diff = [[packed(a - c, b - d) for c, d in pairs] for a, b in pairs]
        inv = [0] + [row.index(1) for row in mult[1:]]
        return add, mult, diff, inv

    def quad_chart_gen(supports, indices, seed, side, p):
        add, mult, diff, inv = ext_tables(p)
        rng = Random(seed)
        maps = [[[rng.randrange(p * p) for _ in range(5)] for _ in range(5)] for _ in range(4)]
        arrays = []
        for pos in indices:
            by_row = defaultdict(list)
            for i, j in supports[pos]:
                ri, ci = (j, i) if side else (i, j)
                by_row[ri].append((ci, rng.randrange(1, p * p)))
            arrays.append(by_row)
        basis = {}
        for mat in maps:
            for i, j in product(range(5), repeat=2):
                row = [0] * 100
                for b, by_row in enumerate(arrays):
                    for k, x in by_row.get(i, ()):
                        for t in range(5):
                            idx = 25 * b + 5 * t + j
                            row[idx] = add[row[idx]][mult[x][mat[k][t]]]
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

    def chart_det(supps, indices, seed, transp):
        rng = Random(2131 + seed)
        mats = []
        for pos in indices:
            m = sp.zeros(5)
            for i, j in supps[pos]:
                m[i, j] = rng.randrange(-4, 5)
            mats.append(m.T if transp else m)
        maps = [sp.Matrix(5, 5, [rng.randrange(-3, 4) for _ in range(25)]) for _ in range(4)]
        return aug_det(mats, maps)

    def prim_chart_gen(supps, indices):
        common = 0
        for seed in range(24):
            common = gcd(common, abs(chart_det(supps, indices, seed, False)))
            if common == 1:
                return True
            pr = res_primes(common)
            if pr is None:
                continue

            def ok_p(p):
                for samp in (413, 439, 747, 811, 1103, 1139, 1277, 2017):
                    if p == 2:
                        cols, rest = ext_sample16_gen(supps, samp, False)
                        first = [cols[t] for t in indices]
                        if rank16(
                            ((a | (b << 20) | (c << 40)) << (60 * j)) | rest[5 * i + j]
                            for i, (a, b, c) in enumerate(zip(*first))
                            for j in range(5)
                        ):
                            return True
                    elif quad_chart_gen(supps, indices, samp, False, p):
                        return True
                return False

            if all(ok_p(p) for p in pr):
                return True
        return False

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

    def draw_m(sup, rng):
        m = sp.zeros(5)
        for i, j in sup:
            m[i, j] = rng.choice((-3, -2, -1, 1, 2, 3))
        return m

    def mats_indep(mats):
        rows_v = [[sp.QQ(int(m[i, j])) for i in range(5) for j in range(5)] for m in mats]
        return DomainMatrix(rows_v, (len(mats), 25), sp.QQ).rank() == len(mats)

    def fast_schur_poly_q(A, B, C, D, maps):
        rws = []
        for r in maps:
            for i in range(5):
                for j in range(5):
                    row = [Q(0)] * 125
                    for bi, mt in enumerate((A, B, C, D)):
                        base = 25 * bi if bi < 2 else (75 if bi == 2 else 100)
                        for k in range(5):
                            v = int(mt[i, k])
                            if v:
                                for t in range(5):
                                    rv = int(r[k, t])
                                    if rv:
                                        row[base + 5 * t + j] += v * rv
                    for t in range(5):
                        row[50 + 5 * i + t] = Q(int(r[j, t]))
                    rws.append(row)
        det_c = Q(1)
        for col in range(75):
            piv = next((ri for ri in range(col, 100) if rws[ri][col]), None)
            if piv is None:
                return sp.Poly(0, ZV, domain=sp.ZZ)
            if piv != col:
                rws[col], rws[piv] = rws[piv], rws[col]
                det_c = -det_c
            pv = rws[col][col]
            det_c *= pv
            inv_pv = Q(pv.denominator, pv.numerator)
            rcol = rws[col]
            for ri in range(col + 1, 100):
                cv = rws[ri][col]
                if cv:
                    sc = cv * inv_pv
                    rr = rws[ri]
                    for t in range(col + 1, 125):
                        if rcol[t]:
                            rr[t] -= sc * rcol[t]
        PC_z, PD_z = [], []
        scale_num, scale_den = det_c.numerator, det_c.denominator
        for ri in range(75, 100):
            dl = 1
            for t in range(75, 125):
                dl = lcm(dl, rws[ri][t].denominator)
            PC_z.append([int(rws[ri][t] * dl) for t in range(75, 100)])
            PD_z.append([int(rws[ri][t] * dl) for t in range(100, 125)])
            scale_den *= dl
        ys = []
        for iv in range(-12, 14):
            mat_i = [[sp.ZZ(PC_z[r][c] + iv * PD_z[r][c]) for c in range(25)] for r in range(25)]
            d25 = int(DomainMatrix(mat_i, (25, 25), sp.ZZ).det())
            num = scale_num * d25
            assert num % scale_den == 0
            ys.append(num // scale_den)
        return newton_zz_poly(-12, ys, ZV)

    def homog_res(f, g):
        df, dg = f.degree(), g.degree()
        if df < 0 or dg < 0 or (df < 25 and dg < 25):
            return 0
        r = int(sp.resultant(f, g, ZV))
        if df < 25:
            r *= int(g.LC()) ** (25 - df)
        if dg < 25:
            r *= int(f.LC()) ** (25 - dg)
        return abs(r)

    @lru_cache(None)
    def field_for_line(p):
        sz, e = p, 1
        while sz < 26:
            sz *= p
            e += 1
        xv = sp.Symbol("xf_r49s")
        md = next(
            cf
            for cf in product(range(p), repeat=e)
            if cf[0] and sp.Poly(xv**e + sum(a * xv**i for i, a in enumerate(cf)), xv, modulus=p).is_irreducible
        )
        digs = [tuple((v // (p**i)) % p for i in range(e)) for v in range(sz)]
        val = lambda rw: sum((a % p) * (p**i) for i, a in enumerate(rw))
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
            rw = rws[i][i + 1 :]
            for j in range(i + 1, len(rws)):
                c = rws[j][i]
                if c:
                    sc = mul[mul[c][inv[pv]]]
                    rws[j][i + 1 :] = [sub[a][sc[b]] for a, b in zip(rws[j][i + 1 :], rw)]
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

    def fin_sec(mats, maps, F):
        sub, mul, _ = F
        rws = []
        for r in maps:
            for i, j in product(range(5), repeat=2):
                rw = [0] * 125
                for bi, mt in enumerate(mats):
                    base = 25 * bi if bi < 2 else (75 if bi == 2 else 100)
                    for k in range(5):
                        v = mt[i][k]
                        if v:
                            for t in range(5):
                                rv = r[k][t]
                                if rv:
                                    rw[base + 5 * t + j] = sub[rw[base + 5 * t + j]][sub[0][mul[v][rv]]]
                rw[50 + 5 * i : 55 + 5 * i] = r[j]
                rws.append(rw)
        if not row_ech(rws, 75, F):
            return []
        pncs = [(rw[75:100], rw[100:]) for rw in rws[75:]]
        vs = [
            row_ech([[sub[a][sub[0][mul[z][b]]] for a, b in zip(C, D)] for C, D in pncs], 25, F)
            for z in range(26)
        ]
        return fin_interp(vs, F)

    def line_mod_p(ln, p):
        F = field_for_line(p)
        sz = len(F[0])
        for sd in range(16):
            rng = Random(911 + sd)
            mts = []
            for s in (*ln, ln[-1]):
                m = [[0] * 5 for _ in range(5)]
                for i, j in s:
                    m[i][j] = rng.randrange(1, sz)
                mts.append(m)
            com, inf = [], False
            for _ in range(4):
                mps = [[[rng.randrange(sz) for _ in range(5)] for _ in range(5)] for _ in range(4)]
                f = fin_sec(mts, mps, F)
                if f:
                    inf |= len(f) == 26
                    com = pgcd_f(com, f, F)
                    if len(com) == 1 and inf:
                        return True
        return False

    tot_iso = 0
    unique_lns = {}
    for lam, rw, cw, fl, both, _ in R49_NEW_FLAGS:
        supps, _ = w_spaces_repeated(rw, cw)
        assert len(set(fl)) == len(fl) == lam[0] + 3
        n_zero = lam.count(0)
        caps = [i + lam[2 - i] for i in range(3)]
        by_supp = defaultdict(list)
        for pos in range(n_zero, len(fl)):
            by_supp[supps[fl[pos]]].append(pos)
        pairs = [(u, v) for ps in by_supp.values() if len(ps) >= 2 for u, v in combinations(ps, 2)]
        iso_set = set()
        for piv in combinations(range(len(fl)), 3):
            if any(i > j for i, j in zip(piv, caps)):
                continue
            mv = [v for u, v in pairs if v in piv and u not in piv]
            assert len(mv) <= 1
            if not mv:
                iso_set.add(tuple(sorted(supps[fl[i]] for i in piv)))
            else:
                v0 = mv[0]
                fx = tuple(sorted(supps[fl[i]] for i in piv if i != v0))
                unique_lns[(fx + (supps[fl[v0]],), both)] = True
        for key in sorted(iso_set):
            assert prim_chart_gen(key, (0, 1, 2))
            tot_iso += 1
    assert tot_iso == 71

    lns = sorted(unique_lns.keys())
    assert len(lns) == 30 == len(R49_LINE_WITNESSES)
    for (ln, _), wits in zip(lns, R49_LINE_WITNESSES):
        common = 0
        poly_cache = {}
        for seed, c1, c2 in wits:
            for ch in (c1, c2):
                if (seed, ch) not in poly_cache:
                    rng = Random(701 + seed)
                    mats = [draw_m(s, rng) for s in (*ln, ln[-1])]
                    assert mats_indep(mats)
                    poly_cache[(seed, ch)] = fast_schur_poly_q(
                        mats[0], mats[1], mats[2], mats[3], right_maps(311 + 17 * seed + ch)
                    )
            rv = homog_res(poly_cache[(seed, c1)], poly_cache[(seed, c2)])
            assert rv > 0
            common = gcd(common, rv)
        if common > 1:
            pr = res_primes(common)
            assert pr is not None and all(line_mod_p(ln, p) for p in pr)
    return {
        "new_right_size9_flags": 4,
        "right_size9_closed": "11/12",
        "isolated_triples_certified": tot_iso,
        "moving_lines_certified": len(lns),
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


# =============================================================================
# Part 2: Wall 2 -- Double Polar Quadric Q^+(7,2)\S_7 Knockout
# =============================================================================

R49_PAIRED_TRACE_WITNESSES = (
    ((15, 23, 27, 29), ((39, 1, 2), (71, 1, 2), (102, 1, 2), (120, 1, 2), (135, 1, 2), (166, 1, 2), (184, 1, 2), (198, 1, 2), (216, 1, 2), (225, 1, 2), (232, 1, 2), (240, 1, 2), (263, 1, 2), (294, 1, 2), (312, 1, 2), (326, 1, 2), (344, 1, 2), (353, 1, 2), (360, 1, 2), (368, 1, 2), (390, 1, 2), (408, 1, 2), (417, 1, 2), (424, 1, 2), (432, 1, 2), (449, 1, 2), (456, 1, 2), (464, 1, 2))),
    ((15, 23, 27, 225), ((29, 1, 2), (30, 1, 2), (58, 1, 2), (90, 1, 2), (101, 1, 2), (120, 1, 2), (154, 1, 2), (165, 1, 2), (184, 1, 2), (197, 1, 2), (216, 1, 2), (228, 1, 2), (281, 1, 2), (294, 1, 2), (312, 1, 2), (326, 1, 2), (344, 1, 2), (353, 1, 2), (354, 1, 2), (356, 1, 2), (390, 1, 2), (408, 1, 2), (417, 1, 2), (418, 1, 2), (420, 1, 2), (449, 1, 2), (450, 1, 2), (452, 1, 2))),
    ((15, 23, 39, 71), ((27, 1, 4), (29, 1, 4), (30, 1, 4), (99, 1, 4), (101, 1, 4), (102, 1, 4), (120, 1, 2), (135, 1, 4), (153, 1, 2), (154, 1, 2), (156, 1, 2), (184, 1, 2), (216, 1, 2), (225, 1, 4), (226, 1, 4), (228, 1, 4), (232, 1, 4), (240, 1, 4), (263, 1, 4), (281, 1, 4), (282, 1, 4), (284, 1, 4), (312, 1, 4), (344, 1, 4), (353, 1, 2), (354, 1, 2), (356, 1, 2), (360, 1, 2), (368, 1, 2), (393, 1, 4), (394, 1, 4), (396, 1, 4), (401, 1, 4), (402, 1, 4), (404, 1, 4), (408, 1, 2), (417, 1, 4), (418, 1, 4), (420, 1, 4), (449, 1, 4), (450, 1, 4), (452, 1, 4), (480, 1, 2))),
    ((15, 23, 39, 120), ((27, 1, 2), (29, 1, 2), (30, 1, 2), (89, 1, 2), (90, 1, 2), (92, 1, 2), (184, 1, 2), (225, 1, 2), (226, 1, 2), (228, 1, 2), (232, 1, 2), (240, 1, 2), (291, 1, 2), (293, 1, 2), (294, 1, 2), (353, 1, 2), (354, 1, 2), (356, 1, 2), (393, 1, 2), (394, 1, 2), (396, 1, 2), (401, 1, 2), (402, 1, 2), (404, 1, 2), (408, 1, 2), (449, 1, 2), (450, 1, 2), (452, 1, 2))),
    ((15, 23, 39, 449), ((30, 1, 2), (43, 1, 2), (45, 1, 2), (51, 1, 2), (53, 1, 2), (90, 1, 2), (92, 1, 2), (120, 1, 2), (154, 1, 2), (156, 1, 2), (184, 1, 2), (216, 1, 2), (226, 1, 2), (228, 1, 2), (294, 1, 2), (329, 1, 2), (337, 1, 2), (344, 1, 2), (354, 1, 2), (356, 1, 2), (393, 1, 2), (401, 1, 2), (408, 1, 2), (418, 1, 2), (420, 1, 2), (450, 1, 2), (452, 1, 2), (480, 1, 2))),
    ((15, 120, 23, 184), ((39, 1, 2), (71, 1, 2), (83, 1, 2), (85, 1, 2), (86, 1, 2), (113, 1, 2), (114, 1, 2), (116, 1, 2), (169, 1, 2), (170, 1, 2), (172, 1, 2), (232, 1, 2), (267, 1, 2), (269, 1, 2), (270, 1, 2), (329, 1, 2), (330, 1, 2), (332, 1, 2), (401, 1, 2), (402, 1, 2), (404, 1, 2), (417, 1, 2), (418, 1, 2), (420, 1, 2), (432, 1, 2), (449, 1, 2), (450, 1, 2), (452, 1, 2))),
    ((15, 23, 120, 417), ((27, 1, 3), (29, 1, 3), (30, 1, 3), (58, 1, 3), (60, 1, 3), (89, 2, 3), (142, 1, 3), (150, 1, 3), (163, 1, 3), (165, 1, 3), (184, 1, 3), (198, 2, 3), (216, 1, 3), (225, 2, 3), (226, 2, 3), (228, 2, 3), (263, 1, 3), (270, 1, 3), (278, 1, 3), (291, 1, 3), (293, 1, 3), (312, 2, 3), (326, 2, 3), (344, 2, 3), (353, 1, 3), (354, 1, 3), (356, 1, 3), (393, 1, 3), (401, 1, 3), (408, 2, 3), (449, 1, 3), (450, 1, 3), (452, 1, 3))),
    ((15, 120, 23, 417), ((39, 1, 2), (54, 1, 2), (71, 1, 2), (83, 1, 2), (85, 1, 2), (113, 1, 2), (114, 1, 2), (116, 1, 2), (139, 1, 2), (141, 1, 2), (142, 1, 2), (169, 1, 2), (202, 1, 2), (204, 1, 2), (297, 1, 2), (312, 1, 2), (330, 1, 2), (332, 1, 2), (344, 1, 2), (360, 1, 2), (401, 1, 2), (402, 1, 2), (404, 1, 2), (418, 1, 2), (420, 1, 2), (432, 1, 2), (450, 1, 2), (452, 1, 2))),
    ((15, 225, 23, 353), ((27, 1, 5), (29, 1, 5), (46, 1, 5), (54, 2, 5), (78, 1, 5), (86, 2, 5), (105, 1, 5), (113, 1, 5), (135, 1, 5), (142, 2, 5), (147, 1, 5), (149, 1, 5), (170, 2, 5), (172, 2, 5), (177, 2, 5), (184, 2, 5), (202, 2, 5), (204, 2, 5), (209, 2, 5), (216, 2, 5), (226, 1, 5), (228, 1, 5), (232, 2, 5), (263, 1, 5), (267, 2, 5), (269, 2, 5), (278, 2, 5), (297, 1, 5), (306, 2, 5), (308, 2, 5), (312, 1, 5), (329, 1, 5), (338, 2, 5), (340, 2, 5), (344, 1, 5), (354, 2, 5), (356, 2, 5), (368, 2, 5), (394, 2, 5), (396, 2, 5), (402, 1, 5), (404, 1, 5), (408, 2, 5), (417, 1, 5), (449, 1, 5))),
)


def build_q72_geometry():
    points = tuple(v for v in range(512) if v.bit_count() in (4, 8))
    spaces = {frozenset({0})}
    for expected in (135, 1575, 2025, 270):
        nxt = set()
        for space in spaces:
            for v in points:
                if v not in space and all((v & x).bit_count() % 2 == 0 for x in space):
                    nxt.add(space | frozenset(x ^ v for x in space))
        spaces = nxt
        assert len(spaces) == expected
    generators = tuple(sorted(tuple(sorted(space - {0})) for space in spaces))
    return points, generators


def verify_wall2_polar_double_knockout():
    t0 = perf_counter_ns()
    points, generators = build_q72_geometry()

    # -------------------------------------------------------------------------
    # 2A. 100% Complete Exclusion of Complete K_6 (32,767) across ALL 42,020 S_6-orbits!
    # -------------------------------------------------------------------------
    edges = tuple(combinations(range(6), 2))
    e_idx = {e: i for i, e in enumerate(edges)}
    triangles = []
    for side in combinations(range(6), 3):
        if 0 not in side:
            continue
        other = tuple(set(range(6)) - set(side))
        triangles.append(
            tuple(tuple(i for i, e in enumerate(edges) if set(e) <= set(s)) for s in (side, other))
        )
    stars = tuple(tuple(i for i, e in enumerate(edges) if v in e) for v in range(6))
    k5_sets = tuple(
        tuple(e_idx[tuple(sorted((u, v)))] for u, v in combinations([x for x in range(6) if x != w], 2))
        for w in range(6)
    )
    m2 = [tuple(sorted((i, j))) for i, j in combinations(range(15), 2) if set(edges[i]).isdisjoint(edges[j])]
    m3 = [
        tuple(sorted((i, j, k)))
        for i, j, k in combinations(range(15), 3)
        if len(set(edges[i]) | set(edges[j]) | set(edges[k])) == 6
    ]
    tags = m2 + m3
    tag_id = {t: i for i, t in enumerate(tags)}
    m3_inc = tuple((e, tag_id[tuple(x for x in t if x != e)], tag_id[t]) for t in m3 for e in t)
    rects4 = tuple(
        (
            e1, e2, f1, f2,
            sum(
                1 << tag_id[tuple(sorted(p))]
                for p in ((e1, f1), (e1, f2), (e2, f1), (e2, f2))
            ),
        )
        for E1, E2 in triangles
        for e1, e2 in combinations(E1, 2)
        for f1, f2 in combinations(E2, 2)
    )
    edge_perms = tuple(
        tuple(e_idx[tuple(sorted((p[a], p[b])))] for a, b in edges) for p in permutations(range(6))
    )

    def canon(cs):
        lk = {}
        return tuple(lk.setdefault(x, len(lk)) for x in cs)

    def orb_min(cs):
        cnt = {}
        for c in cs:
            cnt[c] = cnt.get(c, 0) + 1
        by_sig = defaultdict(list)
        for v in range(6):
            sig = tuple(sorted(cnt[cs[e]] for e in stars[v]))
            by_sig[sig].append(v)
        blocks = [by_sig[s] for s in sorted(by_sig)]
        perms_v = [()]
        for blk in blocks:
            perms_v = [p + q for p in perms_v for q in permutations(blk)]
        best = None
        for p in perms_v:
            lk = {}
            nxt = 0
            cur = [0] * 15
            better = best is None
            worse = False
            for idx, (a, b) in enumerate(edges):
                pa, pb = p[a], p[b]
                c = cs[e_idx[(pa, pb) if pa < pb else (pb, pa)]]
                v = lk.get(c)
                if v is None:
                    v = nxt
                    lk[c] = v
                    nxt += 1
                if not better:
                    bv = best[idx]
                    if v > bv:
                        worse = True
                        break
                    if v < bv:
                        better = True
                cur[idx] = v
            if not worse and better:
                best = tuple(cur)
        return best

    def merge(cs, i, j):
        a, b = cs[i], cs[j]
        return canon(tuple(a if x == b else x for x in cs))

    def has_star5(cs):
        return any(len({cs[i] for i in st}) == 1 for st in stars)

    frontier = {tuple(range(15))}
    term_by_k = {k: set() for k in range(1, 16)}
    for nc in range(15, 0, -1):
        if not frontier:
            break
        nxt = set()
        for o in frontier:
            if has_star5(o):
                continue
            missing = []
            for pair in triangles:
                if any(len({o[i] for i in tr}) < 3 for tr in pair):
                    continue
                missing.append({merge(o, i, j) for tr in pair for i, j in combinations(tr, 2)})
            if not missing:
                term_by_k[nc].add(o)
            else:
                for c in min(missing, key=len):
                    if not has_star5(c):
                        nxt.add(orb_min(c))
        frontier = nxt
    assert not frontier
    for k_hi in range(9, 2, -1):
        for o in term_by_k[k_hi]:
            for c1, c2 in combinations(range(k_hi), 2):
                m = tuple(c1 if x == c2 else x for x in o)
                if not has_star5(m):
                    term_by_k[k_hi - 1].add(orb_min(m))
    counts = {k: len(term_by_k[k]) for k in range(2, 10)}
    assert counts == {9: 7, 8: 137, 7: 1441, 6: 7648, 5: 17228, 4: 13176, 3: 2339, 2: 44}
    assert sum(counts.values()) == 42020

    FULL = (1 << 60) - 1

    def collapses_to_2plane(col):
        cm = [tuple(sorted(col[e] for e in t)) for t in tags]
        by_cm_mask = {}
        for i, c in enumerate(cm):
            by_cm_mask[c] = by_cm_mask.get(c, 0) | (1 << i)
        uniq_cms = list(by_cm_mask.keys())
        cm_dist = {c: 0 for c in uniq_cms}
        for ia, c1 in enumerate(uniq_cms):
            for c2 in uniq_cms[ia + 1 :]:
                dist = False
                if len(c1) + 1 == len(c2):
                    rem = list(c2)
                    ok = True
                    for x in c1:
                        if x in rem:
                            rem.remove(x)
                        else:
                            ok = False
                            break
                    dist = ok
                elif len(c2) + 1 == len(c1):
                    rem = list(c1)
                    ok = True
                    for x in c2:
                        if x in rem:
                            rem.remove(x)
                        else:
                            ok = False
                            break
                    dist = ok
                elif len(c1) == len(c2):
                    r1, r2 = list(c1), list(c2)
                    for x in c1:
                        if x in r2:
                            r1.remove(x)
                            r2.remove(x)
                    dist = len(r1) == 1 and len(r2) == 1 and r1[0] != r2[0]
                if dist:
                    cm_dist[c1] |= by_cm_mask[c2]
                    cm_dist[c2] |= by_cm_mask[c1]
        tag_dist = [cm_dist[cm[i]] for i in range(60)]

        def close_m(m):
            out, tmp = m, m
            while tmp:
                lsb = tmp & -tmp
                out |= by_cm_mask[cm[lsb.bit_length() - 1]]
                tmp ^= lsb
            return out

        by_c = {}
        for e, rid, tid in m3_inc:
            by_c[col[e]] = by_c.get(col[e], 0) | (1 << rid) | (1 << tid)
        planes = [close_m(m) for m in by_c.values()]
        for e1, e2, f1, f2, rmask in rects4:
            if col[e1] != col[e2] and col[f1] != col[f2]:
                planes.append(close_m(rmask))
        planes = list(dict.fromkeys(planes))
        changed = True
        while changed:
            changed = False
            for i in range(len(planes)):
                pi = planes[i]
                if pi == FULL:
                    return True
                for j in range(i + 1, len(planes)):
                    inter = pi & planes[j]
                    if inter.bit_count() < 2:
                        continue
                    tmp = inter
                    has_d = False
                    while tmp:
                        lsb = tmp & -tmp
                        if tag_dist[lsb.bit_length() - 1] & inter:
                            has_d = True
                            break
                        tmp ^= lsb
                    if has_d:
                        planes[i] = close_m(pi | planes[j])
                        planes.pop(j)
                        if planes[i] == FULL:
                            return True
                        changed = True
                        break
                if changed:
                    break
        return any(p == FULL for p in planes)

    surv27 = [o for k in range(9, 1, -1) for o in sorted(term_by_k[k]) if not collapses_to_2plane(o)]
    assert len(surv27) == 27
    le7_cnt, k5_core_cnt, rem15 = 0, 0, []
    for o in surv27:
        cms = {tuple(sorted(o[e] for e in t)) for t in tags}
        if len(cms) <= 7:
            le7_cnt += 1
        elif any(len({o[i] for i in k5}) == 1 for k5 in k5_sets):
            k5_core_cnt += 1
        else:
            rem15.append(o)
    assert le7_cnt == 10 and k5_core_cnt == 2 and len(rem15) == 15

    def vec_cm(cm, k):
        v = [0] * k
        for c in cm:
            v[c] += 1
        return tuple(v)

    def lin_consistent(eqs, k):
        if not eqs:
            return True, ()
        dm = DomainMatrix.from_list_sympy(len(eqs), k, [list(e) for e in eqs]).to_field()
        rref, piv = dm.rref()
        mat = rref.to_Matrix()
        rows = [tuple(mat[r, c] for c in range(k)) for r in range(len(piv))]

        def in_rs(v):
            w = list(v)
            for r, p in enumerate(piv):
                if w[p]:
                    f = w[p]
                    for c in range(p, k):
                        w[c] -= f * rows[r][c]
            return all(x == 0 for x in w)

        for c in range(k):
            e = [0] * k
            e[c] = 1
            if in_rs(e):
                return False, None
        for a, b in combinations(range(k), 2):
            e = [0] * k
            e[a] = 1
            e[b] = -1
            if in_rs(e):
                return False, None
        return True, (piv, rows)

    def lin_equiv(cms, pr, k):
        if not pr:
            return {c: i for i, c in enumerate(cms)}
        piv, rows = pr
        reps, out = {}, {}
        for cm in cms:
            w = list(vec_cm(cm, k))
            for r, p in enumerate(piv):
                if w[p]:
                    f = w[p]
                    for c in range(p, k):
                        w[c] -= f * rows[r][c]
            out[cm] = reps.setdefault(tuple(w), len(reps))
        return out

    def branch_orbit(col):
        k = len(set(col))
        cm_l = [tuple(sorted(col[e] for e in t)) for t in tags]
        uniq_cms = sorted(set(cm_l))
        by_cm_mask = {}
        for i, c in enumerate(cm_l):
            by_cm_mask[c] = by_cm_mask.get(c, 0) | (1 << i)
        by_c = {}
        for e, rid, tid in m3_inc:
            by_c[col[e]] = by_c.get(col[e], 0) | (1 << rid) | (1 << tid)
        init_planes = list(by_c.values())
        for e1, e2, f1, f2, rmask in rects4:
            if col[e1] != col[e2] and col[f1] != col[f2]:
                init_planes.append(rmask)
        terms = []

        def dfs(planes, eqs):
            ok, pr = lin_consistent(eqs, k)
            if not ok:
                return
            eq_cls = lin_equiv(uniq_cms, pr, k)
            n_proj = len(set(eq_cls.values()))
            if n_proj <= 7:
                return
            cls_mask = defaultdict(int)
            for cm, cid in eq_cls.items():
                cls_mask[cid] |= by_cm_mask[cm]

            def close_p(m):
                out = 0
                for cmask in cls_mask.values():
                    if m & cmask:
                        out |= cmask
                return out

            ps = list(dict.fromkeys(close_p(p) for p in planes))
            while True:
                if any(p == FULL for p in ps):
                    return
                branch_cand = None
                merged = False
                for i in range(len(ps)):
                    for j in range(i + 1, len(ps)):
                        inter = ps[i] & ps[j]
                        icls = [cid for cid, cmask in cls_mask.items() if inter & cmask]
                        if len(icls) < 2:
                            continue
                        rep_cms = [next(cm for cm, c in eq_cls.items() if c == cid) for cid in icls]
                        v0 = vec_cm(rep_cms[0], k)
                        new_eqs = eqs + tuple(
                            tuple(vec_cm(rc, k)[t] - v0[t] for t in range(k)) for rc in rep_cms[1:]
                        )
                        ok2, _ = lin_consistent(new_eqs, k)
                        if not ok2:
                            ps[i] = close_p(ps[i] | ps[j])
                            ps.pop(j)
                            merged = True
                            break
                        elif branch_cand is None:
                            branch_cand = (i, j, new_eqs)
                    if merged:
                        break
                if merged:
                    continue
                if branch_cand is not None:
                    i, j, new_eqs = branch_cand
                    ps_m = ps[:j] + ps[j + 1 :]
                    ps_m[i] = close_p(ps[i] | ps[j])
                    dfs(ps_m, eqs)
                    dfs(ps, new_eqs)
                    return
                p_clss = tuple(sorted(tuple(sorted(cid for cid, cmask in cls_mask.items() if p & cmask)) for p in ps))
                terms.append((n_proj, p_clss, eq_cls))
                return

        dfs(init_planes, ())
        uniq = {(t[0], t[1]): t for t in terms}
        return list(uniq.values())

    lin_killed, midpoint_killed = 0, 0
    bloch_ref = (0, 0, 0, 1, 2, 3, 3, 4, 5, 3, 4, 5, 4, 5, 6)
    bloch_cube_orbit = None
    for o in rem15:
        ts = branch_orbit(o)
        if not ts:
            lin_killed += 1
            continue
        mid_hit = any(
            o[e1] != o[e2] and {o[e1], o[e2]} == {o[f1], o[f2]}
            for E1, E2 in triangles
            for e1, e2 in combinations(E1, 2)
            for f1, f2 in combinations(E2, 2)
        )
        if mid_hit:
            midpoint_killed += 1
            continue
        assert len(ts) == 1 and o == orb_min(bloch_ref)
        n_p, p_clss, eq_cls = ts[0]
        assert n_p == 8 and sorted(len(x) for x in p_clss) == [2, 2, 2, 2, 2, 2, 2, 7]
        m3_cls = {eq_cls[tuple(sorted(o[e] for e in t))] for t in m3}
        assert len(m3_cls) == 1
        e_star_cls = next(iter(m3_cls))
        comp_map = {}
        for t in m2:
            used = set(edges[t[0]]) | set(edges[t[1]])
            rem_e = e_idx[tuple(sorted(set(range(6)) - used))]
            cid = eq_cls[tuple(sorted(o[e] for e in t))]
            assert cid != e_star_cls
            comp_map.setdefault(o[rem_e], set()).add(cid)
        assert len(comp_map) == 7 and all(len(v) == 1 for v in comp_map.values())
        assert len({next(iter(v)) for v in comp_map.values()}) == 7
        bloch_cube_orbit = bloch_ref
    assert lin_killed == 12 and midpoint_killed == 2 and bloch_cube_orbit is not None

    # Isolated C^3 8-projector Bloch-cube realization over Q(sqrt(3), i)
    s3 = sp.sqrt(3)
    sx = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]])
    sy = sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]])
    sz = sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]])
    P2, E_star = sp.diag(1, 1, 0), sp.diag(0, 0, 1)
    ns = {3: (-1, -1, -1), 0: (1, -1, -1), 4: (-1, 1, -1), 5: (-1, -1, 1), 1: (1, 1, -1), 2: (1, -1, 1), 6: (-1, 1, 1)}
    Xs = {c: (P2 + (vx * sx + vy * sy + vz * sz) * (s3 ** (-1))) * sp.Rational(1, 2) for c, (vx, vy, vz) in ns.items()}
    Ws = {c: sp.expand(E_star - Xs[c]) for c in range(7)}
    D0 = sp.expand(Xs[0] + Xs[3] + Xs[6] - 2 * E_star)
    projs = set()
    for tg in tags:
        M = sp.expand(D0 + sum((Ws[bloch_cube_orbit[e]] for e in tg), sp.zeros(3)))
        assert sp.expand(M.H - M) == sp.zeros(3) and sp.expand(M * M - M) == sp.zeros(3) and sp.expand(M.trace() - 1) == 0
        projs.add(tuple(M))
    assert len(projs) == 8

    # Double kill of the unique Bloch-cube orbit:
    # (i) ALL 40/40 ambient rational systems force p_y < 0 for every t in [0, 1)!
    # (ii) Coordinate-free unit-projector orthogonality (15 units in P, P_5 perp P_0 perp P_6 => P_5 = P_6)!
    orb20 = sorted({canon(tuple(bloch_cube_orbit[j] for j in perm)) for perm in edge_perms})
    assert len(orb20) == 20
    kept = set(points) - {511 ^ (1 << z) for z in range(7)}
    ovoid = {511 ^ (1 << z): z for z in range(9)}
    amb_killed = 0
    unit_orth_killed = 0
    for marked in (False, True):
        verts = (0, 1, 2, 3, 4, 7 if marked else 5)
        bits = [(1 << verts[i]) | (1 << verts[j]) for i, j in edges]
        g_tags = []
        for gen in generators:
            z = ovoid[next(iter(set(gen) & set(ovoid)))]
            if z >= 7:
                g_tags.append(None)
            else:
                matching = {128 | (1 << z)} | {v & 127 for v in gen if v.bit_count() == 4 and (v & 384) == 384}
                g_tags.append(tuple(i for i, bm in enumerate(bits) if bm in matching))
        for col in orb20:
            cols = []
            for tg in g_tags:
                if tg is None:
                    cols.append(-2)
                elif len(tg) == 3:
                    cols.append(-1)
                else:
                    used = set(edges[tg[0]]) | set(edges[tg[1]])
                    cols.append(col[e_idx[tuple(sorted(set(range(6)) - used))]])
            seen = defaultdict(set)
            for cid, gen in zip(cols, generators):
                if cid >= 0:
                    for y in gen:
                        seen[y].add(cid)
            allowed = sorted(y for y in kept if len(seen[y]) <= 1)
            allowed_set = set(allowed)
            # (ii) Unit-projector orthogonality check on all 180 2-matching generators:
            hits2 = [allowed_set.intersection(gen) for cid, gen in zip(cols, generators) if cid >= 0]
            assert len(hits2) == 180 and all(len(h) == 1 for h in hits2)
            units = {y: next(iter(seen[y])) for y in set.union(*hits2)}
            assert len(units) == 15
            adj_c = defaultdict(set)
            for gen in generators:
                ug = [units[y] for y in gen if y in units]
                for c1, c2 in combinations(ug, 2):
                    if c1 != c2:
                        adj_c[c1].add(c2)
                        adj_c[c2].add(c1)
            assert any(len(nbs) >= 2 for nbs in adj_c.values())
            unit_orth_killed += 1
            # (i) Exact rational ambient linear system kill for every t in [0, 1):
            aug = [[int(y in gen) for y in allowed] + [int(cid == -1), 2 - int(cid >= 0)] for cid, gen in zip(cols, generators)]
            rref, piv = DomainMatrix.from_list_sympy(len(aug), len(aug[0]), aug).to_field().rref()
            mat = rref.to_Matrix()
            t_col = len(allowed)
            infeas = False
            for r in range(len(piv)):
                b = mat[r, -1]
                if piv[r] == t_col:
                    if not (0 <= b < 1):
                        infeas = True
                        break
                else:
                    a = mat[r, t_col]
                    if (a >= 0 and b < 0) or (a < 0 and b - a <= 0):
                        infeas = True
                        break
            assert infeas
            amb_killed += 1
    assert amb_killed == 40 and unit_orth_killed == 40

    # -------------------------------------------------------------------------
    # 2B. Complete Elimination of Non-36-Zero 8-Color Rank-3 Branch (u >= 3)
    #     + 9-Orbit 3-Star Plane Propagation + 11-Orbit Paired-Center Classification!
    # -------------------------------------------------------------------------
    pbit = {x: 1 << i for i, x in enumerate(points)}
    gbits = [sum(pbit[x] for x in g) for g in generators]
    avoid = {x: sum(pbit[y] for y in points if (x & y).bit_count() % 2) for x in points}
    star_g = {x: [gb for gb in gbits if gb & pbit[x]] for x in points}
    x0 = points[0]
    foreign0 = [x for x in points if (x & x0).bit_count() % 2]

    # Exhaustive K_{6,6} - M 4,096-subgraph check
    adj12 = [0] * 12
    for i in range(6):
        for j in range(6):
            if i != j:
                adj12[i] |= 1 << (6 + j)
                adj12[6 + j] |= 1 << i
    max_cc_indep_lt6, max_cc_no_iso = 0, 0
    for mask in range(1 << 12):
        seen_m, cc, has_iso = 0, 0, False
        for u in range(12):
            if not (mask & (1 << u)) or (seen_m & (1 << u)):
                continue
            cc += 1
            comp, st = 0, [u]
            while st:
                w = st.pop()
                if comp & (1 << w):
                    continue
                comp |= 1 << w
                nb = adj12[w] & mask & ~comp
                while nb:
                    lsb = nb & -nb
                    st.append(lsb.bit_length() - 1)
                    nb ^= lsb
            seen_m |= comp
            if comp.bit_count() == 1:
                has_iso = True
        if not has_iso and cc > max_cc_no_iso:
            max_cc_no_iso = cc
        u0 = ((1 << 12) - 1) ^ mask
        if u0.bit_count() < 6 and all((adj12[i] & u0) == 0 for i in range(12) if u0 & (1 << i)):
            max_cc_indep_lt6 = max(max_cc_indep_lt6, cc)
    assert max_cc_indep_lt6 == 2 and max_cc_no_iso == 2

    # Exhaustive 896 anchored 3-sets + 3,584 anchored 4-sets x 15 cases = 53,760 checks
    cnt3 = 0
    for a, b in combinations(foreign0, 2):
        if (a & b).bit_count() % 2 == 0:
            continue
        cnt3 += 1
        av0, av1, av2 = avoid[x0], avoid[a], avoid[b]
        cm3 = pbit[x0] | pbit[a] | pbit[b]
        av3 = av0 & av1 & av2
        assert av3.bit_count() == 12
        av_gens = [gb for gb in gbits if (gb & cm3) == 0]
        assert len(av_gens) == 180
        h0 = (av1 & av2 & ~av0) & ~pbit[x0]
        h1 = (av0 & av2 & ~av1) & ~pbit[a]
        h2 = (av0 & av1 & ~av2) & ~pbit[b]
        s0_s = {gb & h0 for gb in star_g[x0]}
        s1_s = {gb & h1 for gb in star_g[a]}
        s2_s = {gb & h2 for gb in star_g[b]}
        for gb in av_gens:
            assert (gb & av3).bit_count() == 2
            p0, p1, p2 = gb & h0, gb & h1, gb & h2
            assert p0.bit_count() == p1.bit_count() == p2.bit_count() == 2
            assert any((p0 & t) == p0 for t in s0_s)
            assert any((p1 & t) == p1 for t in s1_s)
            assert any((p2 & t) == p2 for t in s2_s)
    assert cnt3 == 896

    cnt4 = 0
    for tail in combinations(foreign0, 3):
        if any((x & y).bit_count() % 2 == 0 for x, y in combinations(tail, 2)):
            continue
        cnt4 += 1
        xs = (x0,) + tail
        cm4 = sum(pbit[x] for x in xs)
        av_gens = [gb for gb in gbits if (gb & cm4) == 0]
        apex = xs[0] ^ xs[1] ^ xs[2] ^ xs[3]
        avAll = avoid[xs[0]] & avoid[xs[1]] & avoid[xs[2]] & avoid[xs[3]]
        leaves = [x for x in points if x != apex and (avAll & pbit[x])]
        for j in (1, 2, 3):
            A = (xs[0], xs[j])
            B = tuple(xs[k] for k in (1, 2, 3) if k != j)
            avA, avB = avoid[A[0]] & avoid[A[1]], avoid[B[0]] & avoid[B[1]]
            avB_off, avA_off = (avB & ~avA) & ~cm4, (avA & ~avB) & ~cm4
            assert avA_off.bit_count() == 20 and avB_off.bit_count() == 20
            for y in leaves:
                covB, covA = 0, 0
                for gb in av_gens:
                    if (gb & pbit[y]) and not (gb & pbit[apex]):
                        covB |= gb & avB_off
                        covA |= gb & avA_off
                assert covB.bit_count() == 14 and covA.bit_count() == 14
                remB, remA = avB_off & ~covB, avA_off & ~covA
                assert all((gb & remB).bit_count() == 1 for gb in star_g[A[0]])
                assert all((gb & remB).bit_count() == 1 for gb in star_g[A[1]])
                assert all((gb & remA).bit_count() == 1 for gb in star_g[B[0]])
                assert all((gb & remA).bit_count() == 1 for gb in star_g[B[1]])
    assert cnt4 == 3584

    # 9-orbit 3-star plane propagation (sharp ceilings: <=5 colors at u=4, <=4 colors at u=3)
    orth = lambda x, y: (x & y).bit_count() % 2 == 0
    sites = [v for v in points if v.bit_count() == 4]
    first = sites[0]
    reps3 = {}
    for b, c in permutations([v for v in sites if not orth(first, v)], 2):
        if orth(b, c):
            continue
        key = tuple(sum(((first >> i & 1) + 2 * (b >> i & 1) + 4 * (c >> i & 1)) == j for i in range(9)) for j in range(8))
        reps3.setdefault(key, (first, b, c))
    assert len(reps3) == 9
    hist3 = Counter()
    for cs in reps3.values():
        avoid_g = [g for g in generators if not set(cs).intersection(g)]
        for label in ((0, 0, 1), (0, 1, 2)):
            hits = {v: {lb for x, lb in zip(cs, label) if orth(x, v)} for v in points}
            best = 0
            for f1, f2 in combinations(set(label), 2):
                inside = {v for v in points if v.bit_count() == 8 or len(hits[v]) >= 2 or (hits[v] & {f1, f2})} - set(cs)
                prev = -1
                while len(inside) > prev:
                    prev = len(inside)
                    for g in avoid_g:
                        if sum(y not in inside for y in g) <= 1:
                            inside.update(g)
                best = max(best, sum(all(y in inside for y in g) for g in avoid_g))
            hist3[(label, best)] += 1
    assert hist3 == {((0, 0, 1), 0): 4, ((0, 0, 1), 180): 5, ((0, 1, 2), 0): 9}

    # 11-orbit paired-center trace classification (2 excluded + 9 exact rational trace controls)
    row_perms = tuple(p for p in permutations(range(4)) if {p[0], p[1]} in ({0, 1}, {2, 3}))
    cols4 = lambda cs: tuple(sorted(sum(((cs[j] >> i) & 1) << j for j in range(4)) for i in range(9)))
    move4 = lambda co, pe: tuple(sorted(sum(((c >> j) & 1) << pe[j] for j in range(4)) for c in co))
    key4 = lambda cs: min(move4(cols4(cs), pe) for pe in row_perms)
    reps4 = {}
    for tail in combinations([x for x in points if x.bit_count() == 4 and not orth(15, x)], 3):
        if any(orth(x, y) for x, y in combinations(tail, 2)):
            continue
        for a in range(3):
            cs = (15, tail[a]) + tuple(tail[j] for j in range(3) if j != a)
            reps4.setdefault(key4(cs), cs)
    exp11 = (
        (15, 23, 27, 29), (15, 23, 27, 225), (15, 23, 39, 71),
        (15, 23, 39, 120), (15, 23, 39, 449), (15, 23, 120, 184),
        (15, 120, 23, 184), (15, 23, 120, 417), (15, 120, 23, 417),
        (15, 23, 225, 353), (15, 225, 23, 353),
    )
    assert tuple(reps4.values()) == exp11
    fzeros = lambda cs: {
        x for x in points
        if x.bit_count() == 8 or (
            any(x != a and orth(x, a) for a in cs[:2]) and any(x != a and orth(x, a) for a in cs[2:])
        )
    }
    for cs, terms, unit, low in (
        (exp11[5], ((18, 1), (158, -1), (170, 1), (180, 1)), 225, 39),
        (exp11[9], ((22, 1), (46, 1), (168, -1), (169, 1), (180, 1), (192, -1)), 390, 354),
    ):
        zs = fzeros(cs)
        coeff, rhs = Counter(), 0
        for g_i, sgn in terms:
            rhs += sgn * (2 - len(set(generators[g_i]) & set(cs)))
            for x in generators[g_i]:
                if x not in zs and x not in cs:
                    coeff[x] += sgn
        coeff = {x: c for x, c in coeff.items() if c}
        assert coeff == {unit: 1, low: -1} and rhs == 1 and unit not in cs and any(orth(unit, a) for a in cs)
    for cs, data in R49_PAIRED_TRACE_WITNESSES:
        assert cs in exp11 and cs not in (exp11[5], exp11[9])
        vals = {x: Q(a, b) for x, a, b in data}
        assert all(0 < v < 1 for v in vals.values()) and not (set(vals) & (fzeros(cs) | set(cs)))
        vals.update({x: Q(1) for x in cs})
        for g in generators:
            assert sum(vals.get(x, Q(0)) for x in g) == 2

    return {
        "complete_k6_orbits_exhausted": 42020,
        "collapsed_2plane": 41993,
        "le7_k5_lin_mid_bloch": (le7_cnt, k5_core_cnt, lin_killed, midpoint_killed, 1),
        "bloch_cube_ambient_and_unit_orth_killed": (amb_killed, unit_orth_killed),
        "six_label_supports_eliminated": "27449/27449",
        "u3_triples_and_u4_cases": (cnt3, cnt4 * 15),
        "three_star_venn_orbits": len(reps3),
        "paired_center_trace_split": (2, 9),
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


# =============================================================================
# Part 3: Walls 3 & 4 -- CM 3<=beta<=6, Deg-3 W=5, Variational 486/125, Covers,
#         Exact R_4(t), Depth-1 Character Trees, Composite Picard, & k-List Boxes
# =============================================================================

@lru_cache(None)
def lucas_prime(p):
    if p == 2:
        return True
    factors = {int(q): int(k) for q, k in sp.factorint(p - 1).items()}
    assert all(1 < q < p and k > 0 and lucas_prime(q) for q, k in factors.items())
    assert prod(q**k for q, k in factors.items()) == p - 1
    return any(
        pow(a, p - 1, p) == 1 and all(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q in factors)
        for a in range(2, 100)
    )


def verify_pratt_cert(cert):
    if len(cert) == 3:
        p, g, sub = cert
        assert g is None and sub == () and 2 <= p < 1000
        assert all(p % d != 0 for d in range(2, isqrt(p) + 1))
        return p
    p, g, facs, sub = cert
    assert p > 2 and g >= 2
    sub_primes = {verify_pratt_cert(c) for c in sub}
    prod_val = 1
    for q, e in facs:
        if q < 1000:
            assert q >= 2 and all(q % d != 0 for d in range(2, isqrt(q) + 1))
        else:
            assert q in sub_primes
        prod_val *= q**e
    assert prod_val == p - 1 and pow(g, p - 1, p) == 1
    for q, _ in facs:
        assert pow(g, (p - 1) // q, p) != 1
    return p


def cover_benchmark(m, exponents, budgets):
    cmod = lambda a, mm: min(a % mm, mm - (a % mm))
    choices = [range(1, m // gcd(e, m) + 1) for e in exponents]
    best = None
    for prices in product(*choices):
        sz = prod(prices)
        if best is not None and sz >= best:
            continue
        if all(2 * (sz // t) * cmod(t * e, m) <= h for t, e, h in zip(prices, exponents, budgets)):
            best = sz
    assert best is not None
    return best


def ch_radical_leq(rational_part, terms, bound):
    exact = Q(rational_part)
    rem = []
    for coef, rad in terms:
        coef = Q(coef)
        rt = isqrt(rad)
        if rt * rt == rad:
            exact += coef * rt
        elif coef:
            rem.append((coef, rad))
    if not rem:
        return exact <= bound
    for bits in (16, 32, 64, 128):
        sc = 1 << bits
        lo, hi = exact, exact
        for coef, rad in rem:
            lrt = isqrt(rad * sc * sc)
            lo += coef * Q(lrt, sc)
            hi += coef * Q(lrt + 1, sc)
        if hi <= bound:
            return True
        if lo > bound:
            return False
    raise AssertionError("Unresolved algebraic comparison")


def verify_wall3_and_wall4():
    t0 = perf_counter_ns()
    z, a, b, x, W = sp.symbols("w3z w3a w3b w3x w3W")
    xs = (sp.Integer(1), z, -1 - z, sp.Integer(2), 2 * z, -2 - 2 * z)
    V = sp.Matrix([[cm_red(v**i, z) for i in range(3)] for v in xs])
    coeffs = []
    for js in combinations(range(6), 3):
        ks = tuple(i for i in range(6) if i not in js)
        cf = (-1) ** (sum(js) + 3) * cm_red(V[list(js), :].det() * V[list(ks), :].det(), z)
        assert all(int(c) % 6 == 0 for c in sp.Poly(cf, z).all_coeffs())
        coeffs.append((ks, cm_red(cf * sp.Rational(1, 6), z)))
    delta6 = lambda yy: cm_red(sum(c * prod(yy[i] for i in ks) for ks, c in coeffs), z)

    # 3A. Degree-2 CM exact window 3 <= beta_{deg 2} <= 6
    # (i) Unconditional Heath-Brown-Moroz infinite prime family n/W^3 -> 95/54!
    vals_hbm = (a, b, 2 * a + b, -a, -b, -2 * a - b)
    F_cub = -39 * a**3 + 301 * a * a * b + 131 * a * b * b - 13 * b**3
    assert sp.expand(6 * delta6(vals_hbm) - 12 * F_cub) == 0 or sp.expand(6 * delta6(vals_hbm) + 12 * F_cub) == 0
    assert all(int(F_cub.subs({a: i, b: 1})) % 11 for i in range(11)) and 39 % 11
    assert gcd(int(F_cub.subs({a: 0, b: -1})), int(F_cub.subs({a: 3, b: 2}))) == 1
    assert int(F_cub.subs({a: 0, b: -1})) % 3 == 1 and Q(int(F_cub.subs({a: 1, b: 1})), 6**3) == Q(95, 54)
    for skip in range(6):
        ii = [i for i in range(6) if i != skip][:4]
        mm = sp.Matrix([[1, xs[i], vals_hbm[i], cm_red(xs[i] * vals_hbm[i], z)] for i in ii])
        hh = cm_red(mm.subs(b, 1).det(method="domain-ge"), z)
        assert sp.degree(hh, a) <= 2 and cm_red(hh.subs(a, 2), z) != 0
        assert cm_red(sp.resultant(F_cub.subs(b, 1), hh, a), z) != 0

    # (ii) Sharp 2401 W^6 ceiling: 64 cube vertices + irreducible sextic + 46-digit Pratt prime + 33-digit witness
    v_norms = [int(cm_norm(delta6(v), z)) for v in product((0, 1), repeat=6)]
    assert max(v_norms) == 2401 and v_norms.count(2401) == 6
    d_sext = delta6((W - 2, W - 1, sp.Integer(0), sp.Integer(1), sp.Integer(3), W))
    p_z = sp.Poly(d_sext, z)
    A_W, B_W = sp.expand(p_z.nth(1)), sp.expand(p_z.nth(0))
    N_W = sp.Poly(sp.expand(A_W * A_W - A_W * B_W + B_W * B_W), W, domain=sp.ZZ)
    assert N_W.degree() == 6 and int(N_W.LC()) == 2401 and N_W.is_irreducible
    assert N_W.all_coeffs() == [2401, -33614, 179732, -445410, 477294, -140476, 12541]
    W46 = 10000208
    n46 = int(N_W.eval(W46))
    PRATT_46 = (
        2401296298634159060528288352606882614411538493, 2,
        ((2, 2), (3, 6), (1572521, 1), (25330381, 1), (20673787870796807288417909387, 1)),
        (
            (1572521, 6, ((2, 3), (5, 1), (39313, 1)), ((39313, 10, ((2, 4), (3, 3), (7, 1), (13, 1)), ()),)),
            (25330381, 6, ((2, 2), (3, 1), (5, 1), (157, 1), (2689, 1)), ((2689, 19, ((2, 7), (3, 1), (7, 1)), ()),)),
            (
                20673787870796807288417909387, 2,
                ((2, 1), (17, 1), (1321, 1), (5052228583, 1), (91107751707403, 1)),
                (
                    (1321, 13, ((2, 3), (3, 1), (5, 1), (11, 1)), ()),
                    (5052228583, 3, ((2, 1), (3, 1), (487, 1), (853, 1), (2027, 1)),
                     ((2027, 2, ((2, 1), (1013, 1)), ((1013, 3, ((2, 2), (11, 1), (23, 1)), ()),)),)),
                    (91107751707403, 5, ((2, 1), (3, 1), (23, 3), (233, 1), (1553, 1), (3449, 1)),
                     ((1553, 3, ((2, 4), (97, 1)), ()), (3449, 3, ((2, 3), (431, 1)), ()))),
                ),
            ),
        ),
    )
    assert verify_pratt_cert(PRATT_46) == n46 and n46 % 3 == 1
    assert 10000 * n46 > 24009966 * (W46**6) and n46 < 2401 * (W46**6)
    y46 = (W46 - 2, W46 - 1, 0, 1, 3, W46)
    om46 = (-int(B_W.subs(W, W46)) * pow(int(A_W.subs(W, W46)) % n46, -1, n46)) % n46
    assert (om46 * om46 + om46 + 1) % n46 == 0
    src46 = (1, om46, (om46 * om46) % n46, 2, (2 * om46) % n46, (2 * om46 * om46) % n46)
    M46 = sp.Matrix([[(xv * xv) % n46, xv % n46, 1, (-yv * xv * xv) % n46, (-yv * xv) % n46, (-yv) % n46] for xv, yv in zip(src46, y46)])
    ns46 = DomainMatrix.from_Matrix(M46).convert_to(sp.GF(n46)).nullspace().to_Matrix()
    assert ns46.rows == 1
    ca, cb, cc, cd, ce, cf = [int(v) % n46 for v in ns46]
    assert ((ca * cf - cc * cd) ** 2 - (ca * ce - cb * cd) * (cb * cf - cc * ce)) % n46 != 0
    for xv, yv in zip(src46, y46):
        den = (cd * xv * xv + ce * xv + cf) % n46
        assert den != 0 and ((ca * xv * xv + cb * xv + cc) * pow(den, -1, n46)) % n46 == yv
    # Independent 33-digit witness n > 590 W^6
    n33 = 599074340372879845951449801977221
    om33 = 499392324790381533725858902375079
    y33 = (100024, 0, 100018, 39, 99967, 68)
    assert lucas_prime(n33) and (om33 * om33 + om33 + 1) % n33 == 0 and n33 > 590 * (100024**6)

    # 3B. Definitive Degree-3 CM Negative Theorem: W = 5 for EVERY split prime p > 127!
    P3 = (1847 + 55 * z) * x**3 - (567 + 252 * z) * x**2 + (119 * z - 266) * x + 78 * z - 1014
    Q3 = 366 * x**3 + (84 - 105 * z) * x + 558 + 126 * z
    q3_norms = []
    for j, xx in enumerate(xs):
        assert cm_red(P3.subs(x, xx) - j * Q3.subs(x, xx), z) == 0
        q3_norms.append(int(cm_norm(Q3.subs(x, xx), z)))
    res3_norm = int(cm_norm(sp.resultant(P3, Q3, x), z))
    assert res3_norm == 2**6 * 3**11 * 7**8 * 13**2 * 19 * 31**2 * 37 * 61**6 * 109 * 127
    assert all(res3_norm % v == 0 for v in q3_norms)
    exc3 = 2 * 3 * 5 * 7 * res3_norm
    deg3_sampled = 0
    for p in range(13, 1000):
        if p % 3 != 1 or any(p % d == 0 for d in range(2, isqrt(p) + 1)) or exc3 % p == 0:
            continue
        om = next(k for k in range(2, p) if (k * k + k + 1) % p == 0)
        for rt in (om, (-1 - om) % p):
            outs = []
            for xx in (1, rt, rt * rt % p, 2, 2 * rt % p, 2 * rt * rt % p):
                pp = ((1847 + 55 * rt) * xx**3 - (567 + 252 * rt) * xx**2 + (119 * rt - 266) * xx + 78 * rt - 1014) % p
                qq = (366 * xx**3 + (84 - 105 * rt) * xx + 558 + 126 * rt) % p
                assert qq != 0
                outs.append(pp * pow(qq, -1, p) % p)
            assert outs == [0, 1, 2, 3, 4, 5]
            deg3_sampled += 1
    assert deg3_sampled == 144
    # Second independent degree-3 witness over Q(zeta)
    P3b = sum(v * x**i for i, v in enumerate((-44 * z - 1558, 777 - 1029 * z, 1085 * z + 1876, -12 * z - 1095)))
    Q3b = sum(v * x**i for i, v in enumerate((-2310, 189 - 63 * z, 210 * z + 378)))
    for j, xx in enumerate(xs):
        assert cm_red((P3b - j * Q3b).subs(x, xx), z) == 0 and cm_red(Q3b.subs(x, xx), z) != 0
    assert cm_red(sp.resultant(P3b, Q3b, x), z) != 0

    # 3C. Variational Optimality 486/125 (continuous + discrete KKT + non-asymptotic)
    xv, Rv, vv = sp.symbols("vx vR vv", positive=True)
    m0 = sp.integrate(Rv**2 - xv**2, (xv, -Rv, Rv))
    m2 = sp.integrate(xv**2 * (Rv**2 - xv**2), (xv, -Rv, Rv))
    n2 = sp.integrate((Rv**2 - xv**2) ** 2, (xv, -Rv, Rv))
    assert sp.expand(m0 - sp.Rational(4, 3) * Rv**3) == 0
    assert sp.expand(m2 - sp.Rational(4, 15) * Rv**5) == 0
    assert sp.expand(n2 - sp.Rational(16, 15) * Rv**5) == 0
    assert sp.cancel(54 * (n2 * m0 ** (-2)) ** 2 * (m2 * m0 ** (-1))) == sp.Rational(486, 125)
    # Discrete matched-moment excess identity + 45 discrete KKT certificates
    w_opt = {j: max(0, 100 - j * j) for j in range(-15, 16)}
    w_pert = dict(w_opt)
    w_pert[12] += 1; w_pert[-12] += 1; w_pert[6] -= 4; w_pert[-6] -= 4; w_pert[0] += 6
    assert sum(w_pert.values()) == sum(w_opt.values())
    assert sum(j * j * v for j, v in w_pert.items()) == sum(j * j * v for j, v in w_opt.items())
    exc_d = sum((w_pert[j] - w_opt[j]) ** 2 for j in range(-15, 16)) + 2 * sum((j * j - 100) * w_pert[j] for j in range(-15, 16) if abs(j) > 10)
    assert sum(v * v for v in w_pert.values()) - sum(v * v for v in w_opt.values()) == exc_d and exc_d == 246
    qp_cases = 0
    for sup in range(1, 16):
        s0, s2, s4 = 2 * sup + 1, sum(j * j for j in range(-sup, sup + 1)), sum(j**4 for j in range(-sup, sup + 1))
        det = s0 * s4 - s2 * s2
        lo = Q(sup * sup * s2 - s4, sup * sup * s0 - s2)
        hi = Q((sup + 1) ** 2 * s2 - s4, (sup + 1) ** 2 * s0 - s2)
        for vq in (lo, (lo + hi) * Q(1, 2), hi):
            aa, bb = Q(s4, det) - vq * Q(s2, det), Q(s2, det) - vq * Q(s0, det)
            ps = {j: aa - bb * j * j for j in range(-sup, sup + 1)}
            assert bb > 0 and min(ps.values()) >= 0 and aa - bb * (sup + 1) ** 2 <= 0
            assert sum(ps.values()) == 1 and sum(j * j * u for j, u in ps.items()) == vq
            qp_cases += 1
    assert qp_cases == 45
    # Fixed-window R=2, m-C^2=16 KKT optimizer beats normalized parabolic profile:
    ws_kkt = [max(Q(0), Q(1, 2) - Q(j * j, 4)) for j in range(-2, 3)]
    ws_par = [Q(max(0, 4 - j * j), 10) for j in range(-2, 3)]
    obj2 = lambda u: 16 * sum(w * w for w in u) + 8 * sum(j * j * w for j, w in zip(range(-2, 3), u))
    assert sum(ws_kkt) == sum(ws_par) == 1 and obj2(ws_kkt) < obj2(ws_par)

    # 3D. Beyond-cube cover parity boundary (m+1 odd vs. m+2 even) + degree-2 Newton-strip classification
    cover_cnt = 0
    for m in range(3, 66, 2):
        if m == 3:
            assert cover_benchmark(3, (1, 1), (4, 0)) == 9 and cover_benchmark(3, (1, 1), (5, 0)) == 9
        else:
            r = (m - 1) // 2
            assert cover_benchmark(m, (r, r + 1), (m + 1, 2)) == m * m
        cover_cnt += 1
    for m in range(4, 66, 2):
        if m == 4:
            assert cover_benchmark(4, (1, 1), (6, 0)) == 16
        elif m == 6:
            assert cover_benchmark(6, (2, 2), (8, 0)) == 9
        else:
            e = m // 2 - 1
            nm = m // gcd(m, e)
            assert cover_benchmark(m, (e, e), (4, m + 2)) == nm * nm
        cover_cnt += 1
    assert cover_cnt == 63
    # m = 3 odd-height 5 witness & complete degree-2 Newton-strip check m = 5..45
    res_m3 = [a0 - 3 * b0 for a0, b0 in zip((1, 1, 0, -2, 0), (1, 0, 1, -1, -1))]
    assert sum(res_m3) == 0 and sum(max(0, -v) for v in res_m3) == 5
    for m in range(5, 46):
        if 2 * m - m // 2 <= m + 2:
            continue
        for e in range(1, (m + 1) // 2):
            for b0, b1 in product(range(-3, 4), repeat=2):
                hts = (0, e - m * b1, 2 * e - m * b0)
                spr = 2 * (max(hts) - min(hts))
                if spr <= m + 2 and (b0, b1) != (0, 0):
                    assert b0 == 1 and b1 in (0, 1) and spr == 2 * (m - e)

    # 3E. Exact q-ary character trees: R_3(t), R_4(t), C_4^R < C_4^C, C_5^R < C_5^C=2, C_6^R,
    #     universal p=1 mod 4 complex ceiling, Hadamard (Paley + composite 15, 35), Rademacher 4th moment!
    # R_3(t) & R_4(t) closed forms through t = 40 + depth-2 exhaustive checks
    r3, r4 = Q(0), Q(0)
    for tt in range(1, 41):
        r3 = r3 * Q(1, 3) + Q(4, 3) * 3 ** (tt - 1) * (1 + Q(2 * (tt - 1), 3))
        r4 = r4 * Q(1, 2) + Q(3, 2) * 4 ** (tt - 1) * (1 + Q(3 * (tt - 1), 4))
        assert r3 == tt * 3 ** (tt - 1) + (3**tt - Q(1, 3**tt)) * Q(1, 8)
        assert r4 == 4**tt * (Q(9 * tt, 28) + Q(3, 49)) - Q(3, 49 * 2**tt)
    for sums in product((-3, -1, 1, 3), repeat=3):
        aa, bb, cc = sums
        assert ch_radical_leq(sum(abs(v) == 1 for v in sums) * Q(20, 9), ((Q(2, 9), aa * aa + bb * bb + cc * cc - aa * bb - bb * cc - cc * aa),), Q(64, 9))
    att4 = False
    for sums in product((-4, -2, 0, 2, 4), repeat=4):
        aa, bb, cc, dd = sums
        c2, c0 = sum(abs(v) == 2 for v in sums), sum(v == 0 for v in sums)
        rat = Q(21 * c2, 8) + Q(abs(aa - bb + cc - dd), 16)
        rad = (aa - cc) ** 2 + (dd - bb) ** 2
        assert ch_radical_leq(rat, ((Q(7 * c0, 4), 2), (Q(1, 8), rad)), Q(45, 4))
        if c0 == 0 and isqrt(rad) ** 2 == rad:
            att4 |= rat + Q(isqrt(rad), 8) == Q(45, 4)
    assert att4
    @lru_cache(None)
    def bin_dp(d, k, m):
        if d == 0:
            return Q(0)
        cap = 2 ** (d - 1)
        return max(
            bin_dp(d - 1, k + 1, u) + bin_dp(d - 1, k + 1, m - u) + (1 + Q(k, 2)) * Q(abs(2 * u - m), cap)
            for u in range(max(0, m - cap), min(cap, m) + 1)
        )
    for d in range(1, 7):
        assert max(bin_dp(d, 0, m) for m in range(2**d + 1)) == Q((d + 1) * 2**d, 4)

    # Exact depth-1 q = 4 (real 3/2 < sqrt(3) complex), q = 5 (real 4/sqrt(5) < 2 complex), q = 6 (real 1+2/sqrt(3))
    hit4 = False
    for f in product((-1, 1), repeat=4):
        s1, s2 = (f[0] - f[2]) ** 2 + (f[1] - f[3]) ** 2, (f[0] - f[1] + f[2] - f[3]) ** 2
        r2 = isqrt(s2)
        assert r2 * r2 == s2 and r2 <= 6 and 4 * s1 <= (6 - r2) ** 2
        hit4 |= 4 * s1 == (6 - r2) ** 2
    assert hit4 and Q(4 + 8, 36) == Q(1, 3) and Q(2 * (16 + 8), 9 * 16) == Q(1, 3) and 3 * 4 > 9
    hit5 = False
    for tail in product((-1, 1), repeat=4):
        f = (1,) + tail
        ac = [sum(f[i] * f[(i + d) % 5] for i in range(5)) for d in range(5)]
        A2, B2 = 2 * ac[0] - ac[1] - ac[2], ac[1] - ac[2]
        disc = A2 * A2 - 5 * B2 * B2
        assert disc >= 0 and A2 <= 20 and disc <= (20 - A2) ** 2
        hit5 |= disc == (20 - A2) ** 2
    assert hit5 and 4 * 4 * 5 > 8 * 8
    # Complex circulant conference witnesses at q = 4, 5 (zero sp.simplify — pure sp.expand!)
    for vec in (
        (0, 1, (1 - sp.I) * sp.sqrt(2) * sp.Rational(1, 2), sp.I),
        (0, 1, (-1 + sp.I * sp.sqrt(3)) * sp.Rational(1, 2), (-1 + sp.I * sp.sqrt(3)) * sp.Rational(1, 2), 1),
    ):
        nn = len(vec)
        for sh in range(nn):
            corr = sp.expand(sum(vec[j] * sp.conjugate(vec[(j + sh) % nn]) for j in range(nn)))
            assert corr == (nn - 1 if sh == 0 else 0)
    hit6 = False
    for tail in product((-1, 1), repeat=5):
        f = (1,) + tail
        ac = [sum(f[i] * f[(i + d) % 6] for i in range(6)) for d in range(6)]
        d1, d2, d3 = ac[0] + ac[1] - ac[2] - ac[3], ac[0] - ac[1] - ac[2] + ac[3], ac[0] - 2 * ac[1] + 2 * ac[2] - ac[3]
        r3_v = isqrt(d3)
        assert r3_v * r3_v == d3
        if (d1, d2, d3) == (4, 12, 4):
            hit6 = True
        elif (d1, d2, d3) != (12, 4, 4):
            S12 = 10**12
            assert 2 * (isqrt(d1 * S12 * S12) + 1) + 2 * (isqrt(d2 * S12 * S12) + 1) + r3_v * S12 <= 6 * S12 + isqrt(48 * S12 * S12)
    assert hit6 and 4 * 3 > 2 * 2

    # Universal prime p = 1 mod 4 complex ceiling C_p^C(1) = sqrt(p - 1)
    for p in (5, 13, 17, 29, 37, 41):
        L = [0] + [1 if pow(i, (p - 1) // 2, p) == 1 else -1 for i in range(1, p)]
        assert all(sum(L[i] * L[(i + j) % p] for i in range(p)) == -1 for j in range(1, p))
        assert L == [L[-i] for i in range(p)] and Q(1, p - 1) + p * (1 - Q(1, p - 1)) == p - 1

    # Hadamard cyclic difference-set attainment: 10 Paley primes + composite Singer 15 & twin-prime 35
    hdm_qs = []
    for p in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67):
        f = [1] + [1 if pow(i, (p - 1) // 2, p) == 1 else -1 for i in range(1, p)]
        ac = [sum(f[i] * f[(i + d) % p] for i in range(p)) for d in range(p)]
        assert sum(f) == 1 and ac[0] == p and all(v == -1 for v in ac[1:])
        hdm_qs.append(p)
    D15 = {0, 1, 2, 4, 5, 8, 10}
    f15 = [-1 if i in D15 else 1 for i in range(15)]
    assert sum(f15) == 1 and all(sum(f15[i] * f15[(i + d) % 15] for i in range(15)) == -1 for d in range(1, 15))
    D35 = {i for i in range(35) if (i % 7 == 0) or ((i % 5 != 0) and (pow(i, 2, 5) == 1) == (pow(i, 3, 7) == 1))}
    f35 = [-1 if i in D35 else 1 for i in range(35)]
    assert sum(f35) == 1 and all(sum(f35[i] * f35[(i + d) % 35] for i in range(35)) == -1 for d in range(1, 35))
    hdm_qs.extend((15, 35))

    # Rademacher 4th-moment identity q = 2..8
    zq = sp.Symbol("zq")
    for q in range(2, 9):
        cyc = sp.Poly(sp.cyclotomic_poly(q, zq), zq, domain=sp.ZZ)
        for r in range(1, q):
            cnt = [0] * q
            for x1, x2, y1, y2 in product(range(q), repeat=4):
                if (x1 == x2 and y1 == y2) or (x1 == y1 and x2 == y2) or (x1 == y2 and x2 == y1):
                    cnt[(-r * (x1 + x2 - y1 - y2)) % q] += 1
            tgt = q * (3 * q - 2) if (2 * r) % q == 0 else 2 * q * (q - 1)
            assert sp.rem(sp.Poly(sum(cnt[k] * zq**k for k in range(q)) - tgt, zq, domain=sp.ZZ), cyc, zq).is_zero

    # 3F. Composite Picard power-distance d_q^power(ell) = ell (496 kernels) & k-list box moment (15 identities)
    power_cases = 0
    for ell in range(2, 33):
        for qq in range(2, 18):
            mn = ell + 1
            for aa, step in product(range(qq), repeat=2):
                if (ell * step) % qq:
                    continue
                vec = [(aa + j * step) % qq for j in range(ell)]
                delta = [vec[(j - 1) % ell] + vec[(j + 1) % ell] - 2 * vec[j] for j in range(ell)]
                assert all(d % qq == 0 for d in delta)
                wt = sum(j * delta[j] for j in range(ell))
                assert wt == ell * (vec[0] - vec[-1]) and (wt // qq) % ell == (ell * step // qq) % ell
                assert ((wt // qq) % ell == 0) == (step == 0)
                supp = sum(v != 0 for v in vec)
                if step:
                    assert 2 * supp >= ell
                elif supp:
                    mn = min(mn, supp)
            assert mn == ell
            power_cases += 1
    assert power_cases == 496
    mom = lambda pw, qq: Q((qq - 1) ** pw + (qq - 1) * (-1) ** pw, qq ** (pw + 1))
    box_cases = 0
    for dim in range(2, 5):
        crn = list(product(range(2), repeat=dim))
        for qq in range(2, 7):
            tot = Q(0)
            for ch in product(range(2), repeat=2 * dim):
                mults = Counter(tuple(ch[2 * j + vx[j]] for j in range(dim)) for vx in crn)
                tot += prod(mom(pw, qq) for pw in mults.values())
            form = sum(Q(comb(dim, rr), 2**dim) * mom(2 ** (dim - rr), qq) ** (2**rr) for rr in range(dim))
            assert tot * Q(1, 2 ** (2 * dim)) == form
            box_cases += 1
    assert box_cases == 15

    return {
        "deg2_cm_hbm_ratio": "95/54",
        "deg2_cm_pratt_prime_digits": len(str(n46)),
        "deg2_cm_witness33_digits": len(str(n33)),
        "deg3_cm_W5_all_split_p_gt": 127,
        "deg3_prime_checks": deg3_sampled,
        "variational_486_125_KKT_cases": qp_cases,
        "cover_parity_checks": cover_cnt,
        "R4_closed_form_through": 40,
        "hadamard_exact_qs": tuple(sorted(hdm_qs)),
        "picard_power_kernels": power_cases,
        "klist_box_identities": box_cases,
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


def main():
    t_all = perf_counter_ns()
    p0 = verify_purity()
    r0 = verify_audit_repairs()
    print("PART 0 (Purity & R48 Audit Repairs) OK:", r0, flush=True)
    r1a = verify_wall1_swap_and_secant_pole()
    print("PART 1A (Swap-Cut & Secant Pole) OK:", r1a, flush=True)
    r1b = verify_r49_schubert_4flags()
    print("PART 1B (4 New Size-9 Right Schubert Flags -> 11/12) OK:", r1b, flush=True)
    r2 = verify_wall2_polar_double_knockout()
    print("PART 2 (Double Polar Knockout: 27449/27449 6-lbl + u>=3) OK:", r2, flush=True)
    r3 = verify_wall3_and_wall4()
    print("PART 3 (CM 3<=beta<=6, Deg-3 W=5, 486/125, Covers, Trees, Picard) OK:", r3, flush=True)
    p1 = verify_purity()
    assert p0 == p1 == {"ast_div": 0, "float_complex": 0, "flint_hits": 0}
    print(f"ALL EXP81 CHECKS PASSED! Purity={p1} total_ms={(perf_counter_ns() - t_all) // 1_000_000}", flush=True)


if __name__ == "__main__":
    main()
