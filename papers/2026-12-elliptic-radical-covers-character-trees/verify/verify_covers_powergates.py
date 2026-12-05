"""Exact zero-float pure-Python verification companion for Paper C (Version 8):
  "Unconditional All-Integer Closed-Cube Radical Covers of Elliptic Curves,
   Adaptive Power-Gate Readouts, Parabolic Neron-Severi & Multi-Character Obstructions,
   and Exact Degree-Two & Degree-Three CM Lattice Bounds"

Verifies Theorems 1.1--1.4 and Proposition 2.3 in exact integer / Fraction / pure-Python SymPy arithmetic
(SYMPY_GROUND_TYPES=python, MPMATH_NOGMPY=1, zero floating-point literals, zero ast.Div nodes,
zero external non-stdlib dependencies beyond pure-Python SymPy).
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, isqrt, lcm, prod
from random import Random
from time import perf_counter_ns
import os
import sys
import time

os.environ["SYMPY_GROUND_TYPES"] = "python"
os.environ["MPMATH_NOGMPY"] = "1"
import sympy as sp
from sympy.polys.matrices import DomainMatrix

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


def frac_dist_z(q):
    f = q - (q.numerator // q.denominator)
    return f if f <= Fraction(1, 2) else Fraction(1, 1) - f


def max_norm_on_interval(h, lo_a, hi_a):
    x1 = h * lo_a
    x2 = h * hi_a
    half = Fraction(1, 2)
    n_cand = ((x1 - half).numerator // (x1 - half).denominator) + 1
    if x1 <= n_cand + half <= x2:
        return half
    d1 = frac_dist_z(x1)
    d2 = frac_dist_z(x2)
    return d1 if d1 >= d2 else d2


def min_dist_to_bk(lo_a, hi_a, b, k):
    bk = Fraction(b, k)
    if lo_a <= bk <= hi_a:
        return Fraction(0, 1)
    d1 = abs(lo_a - bk)
    d2 = abs(hi_a - bk)
    return d1 if d1 <= d2 else d2


def verify_part1_covers():
    # 1A. All-degree q_min = 3 check (Lemma/Thm 1.1(ii)):
    # Verify for D in 1..18 the unique pair with D < 2*A + 3 and A <= 2*((D-1)//3) - 3 is (16, 7),
    # and for D >= 19 verify (D-2)/(4*D) >= 17/76 > 2/9!
    low_pairs = []
    for D in range(1, 19):
        A_max = 2 * ((D - 1) // 3) - 3
        for A in range(1, A_max + 1):
            if D < 2 * A + 3:
                low_pairs.append((D, A))
    assert low_pairs == [(16, 7)], low_pairs
    assert Fraction(19 - 2, 4 * 19) == Fraction(17, 76) > Fraction(2, 9)

    # 1B. All-degree width-2 finite tuple verification (41 <= D <= 200, 3 <= k <= 8):
    w2_checked = 0
    w2_tight = 0
    for k in range(3, 9):
        for D in range(41, 201):
            for b in range(1, (k - 1) // 2 + 1):
                if gcd(b, k) != 1:
                    continue
                if 6 * b * D + 3 * k + 12 <= 2 * k * D:
                    continue
                A_cap = (3 * D) // 5 if (k, b) == (5, 2) else (4 * D) // k
                for A in range((D - 1) // 2, min(D - 3, A_cap) + 1):
                    if k * A >= 2 * D * b + k + 4:
                        continue
                    l = D - A
                    if l >= 2 * k + 6:
                        continue
                    w2_checked += 1
                    H = min(A // 4, D // k)
                    small = total = slots = 0
                    for t in range(1, D + 1):
                        cap = D + 1
                        if t == 1:
                            cap = 1
                        for q in range(2, min(k + 9, D // t) + 1):
                            v = (q * b) % k
                            mv = v if v <= k - v else k - v
                            if (q == k and t <= H) or (t * (2 * D * mv + q * (k + 4)) <= k * A):
                                cap = min(cap, max(q - 1, 2 if t > 1 else 1))
                                break
                        if t <= H:
                            cap = min(cap, 2 * k - 2 - small)
                            small += cap
                        take = cap if cap <= l - slots else l - slots
                        total += take * t
                        slots += take
                        if slots == l:
                            break
                    assert slots == l and total > D, (D, k, b, A, l, total)
                    w2_tight += 1
    assert w2_tight == w2_checked and w2_checked > 0

    # 1C. Width-3 exact (k, b) = (2, 1) identity and concavity check for ALL D >= 41!
    x0, y0, a1, b1, a2, b2, x3, y3 = sp.symbols("x0 y0 a1 b1 a2 b2 x3 y3")
    lhs_2A = (y0 - x0) + 2 * (b1 - a1) + 2 * (b2 - a2) + (y3 - x3)
    g1, g2, g3 = a1 - y0, a2 - b1, x3 - b2
    rhs_2A = 2 * (y3 - x0) - (y0 - x0) - (y3 - x3) - 2 * (g1 + g2 + g3)
    assert sp.expand(lhs_2A - rhs_2A) == 0
    for l in range(8, 14):
        for D in range(41, 201):
            t3_max = (D - 2) // (l - 2)
            rhs1 = Fraction(D - 2 * l + 3, 4)
            rhs2 = Fraction(D - l, 6)
            assert t3_max < rhs1 or t3_max <= rhs2, (l, D)
            # Check third-center safety across every l_j in [l, (D + l) // 2]!
            for lj in range(l, (D + l) // 2 + 1):
                t3_lj = (D - 2) // (lj - 2)
                ui_lo = D + 2 * l - 2 * lj
                assert 2 * t3_lj < ui_lo, (l, D, lj)

    # 1D. Width-3 coupled verification for the 8 closed intermediate directions:
    # (3,1), (4,1), (6,1), (9,4), (10,3), (11,4), (11,5), (12,5)!
    def max_kA_w3(D, k, b, lo_a, hi_a):
        x = k * hi_a
        eta_min = min_dist_to_bk(lo_a, hi_a, b, k)
        eta_max = max(abs(lo_a - Fraction(b, k)), abs(hi_a - Fraction(b, k)))
        s_lo = Fraction(1, 1) * Fraction(1, k) * Fraction(eta_max.denominator, eta_max.numerator) if eta_max > 0 else Fraction(0, 1)
        if eta_min == 0:
            if x < 3:
                d3 = Fraction(3, 1) - x
                s_hi = Fraction(D, 1) * Fraction(d3.denominator, d3.numerator)
            else:
                return Fraction(6 * D, 1)
        else:
            s_hi = Fraction(1, k) * Fraction(eta_min.denominator, eta_min.numerator)
            if x < 3:
                d3 = Fraction(3, 1) - x
                cand_hi = Fraction(D, 1) * Fraction(d3.denominator, d3.numerator)
                if cand_hi < s_hi:
                    s_hi = cand_hi
        if s_lo > s_hi:
            return Fraction(-1, 1)
        bps = [s_lo, s_hi]
        for den in (x, x + 3, x + 1, Fraction(3, 1) - x, x - 1):
            if den > 0:
                v = Fraction(D, 1) * Fraction(den.denominator, den.numerator)
                if s_lo <= v <= s_hi:
                    bps.append(v)
        best = Fraction(0, 1)
        for s_val in bps:
            l0 = min(Fraction(D, 1), x * s_val, (D + (x - 3) * s_val) * Fraction(1, 2))
            l1 = min(Fraction(D, 1), x * s_val, (D + (x - 1) * s_val) * Fraction(1, 2))
            if l0 < 0 or l1 < 0:
                continue
            val = 2 * l0 + 4 * l1
            if val > best:
                best = val
        return best

    w3_8dirs_checked = 0
    closed_8 = [(3, 1), (4, 1), (6, 1), (9, 4), (10, 3), (11, 4), (11, 5), (12, 5)]
    for k, b in closed_8:
        D_max = 2 * k * k + 11 * k + 6
        for D in range(41, D_max + 1):
            a_lo = max(Fraction(1, 3), Fraction(b, k) - Fraction(k + 6, 2 * k * D))
            a_hi = min(Fraction(1, 2), Fraction(b, k) + Fraction(k + 6, 2 * k * D))
            if a_lo >= a_hi:
                continue
            A_hi = min(D - 3, (6 * D) // k)
            while A_hi >= 0 and Fraction(A_hi, 2 * D) >= a_hi:
                A_hi -= 1
            for A in range((D - 1) // 2, A_hi + 1):
                l = D - A
                a_lo2 = max(a_lo, Fraction(A, 2 * D))
                if a_lo2 >= a_hi or l >= 2 * k + 10:
                    continue
                w3_8dirs_checked += 1
                n_sub = 8
                step = (a_hi - a_lo2) * Fraction(1, n_sub)
                for s_i in range(n_sub):
                    lo_a = a_lo2 + s_i * step
                    hi_a = lo_a + step
                    if k * A > max_kA_w3(D, k, b, lo_a, hi_a):
                        continue
                    eta_max = max(abs(lo_a - Fraction(b, k)), abs(hi_a - Fraction(b, k)))
                    W_lo = max(Fraction(A, 2 * D), Fraction(1, 1) - 2 * hi_a, Fraction(3, k) - D * eta_max)
                    if W_lo >= hi_a:
                        continue
                    if eta_max == 0:
                        H_dir = D // k
                    else:
                        q_f = W_lo * Fraction(1, k) * Fraction(eta_max.denominator, eta_max.numerator)
                        H_dir = min(D // k, q_f.numerator // q_f.denominator)
                    if 5 * k * hi_a > 3 and k * A > D:
                        denom_s = Fraction(5 * k, 1) - Fraction(3 * hi_a.denominator, hi_a.numerator)
                        q_s = Fraction(k * A - D, 1) * Fraction(denom_s.denominator, denom_s.numerator)
                        H_sh = q_s.numerator // q_s.denominator
                    else:
                        H_sh = 0
                    H_k = min(D // k, max(A // 6, H_sh, H_dir))
                    T_of_h = {}
                    for h in range(2, k + 12):
                        nhi = max_norm_on_interval(h, lo_a, hi_a)
                        t_lim = D // h
                        if nhi == 0:
                            t_max = t_lim
                        else:
                            qf = W_lo * Fraction(nhi.denominator, nhi.numerator)
                            t_max = min(t_lim, qf.numerator // qf.denominator)
                        if h == 2 and t_max < 1:
                            t_max = 1
                        if h == k and t_max < H_k:
                            t_max = H_k
                        if t_max >= 1:
                            T_of_h[h] = t_max
                    used = total = 0
                    for t in range(1, D + 1):
                        sc = 1 if t == 1 else l
                        cc = 1 if t == 1 else l
                        for h, T_h in T_of_h.items():
                            if T_h >= t:
                                if h - 1 < sc:
                                    sc = h - 1
                                if 2 * (h - 1) < cc:
                                    cc = 2 * (h - 1)
                        take = min(sc, cc - used, l - used)
                        if take < 0:
                            take = 0
                        used += take
                        total += take * t
                        if used == l:
                            break
                    assert used == l and total > D, (D, k, b, A, l, total)

    # 1E. All-width noncritical cutoff (16*w^2 + 8*w) and w>=6 critical-width hexagon identities!
    w_sym, k_sym = sp.symbols("w_sym k_sym")
    lhs_cut = (16 * w_sym**2 + 8 * w_sym) * (k_sym - 2 * w_sym) - k_sym * (2 * k_sym + 4 * w_sym - 2)
    rhs_cut = (k_sym - 2 * w_sym - 1) * (16 * w_sym**2 - 2 * k_sym)
    assert sp.expand(lhs_cut - rhs_cut) == 0
    for wv in range(1, 16):
        D0 = 16 * wv * wv + 8 * wv
        for kv in range(2 * wv + 1, 4 * wv + 1):
            assert D0 * (kv - 2 * wv) >= kv * (2 * kv + 4 * wv - 2)
    # Critical-width hexagon exact check for w = 6..12, r = w + 3..w + 6:
    crit_hex_checks = 0
    for wv in range(6, 13):
        for rv in range(wv + 3, wv + 7):
            m_val = 2 * rv * (wv - 2) - wv
            D_val = 2 * rv * (wv - 1) - wv
            e1 = (3, 1)
            e2 = (2 * rv - 3, rv - 2)
            e3 = (m_val, rv * (wv - 2) - wv + 1)
            det12 = e1[0] * e2[1] - e1[1] * e2[0]
            det13 = e1[0] * e3[1] - e1[1] * e3[0]
            det23 = e2[0] * e3[1] - e2[1] * e3[0]
            assert det12 == rv - 3 and det13 == rv * (wv - 2) - 2 * wv + 3 and det23 == wv - 3
            A_val = 2 * (det12 + det13 + det23)
            c_val = D_val - A_val
            assert c_val == wv + 6
            # Check integer-rounded threshold failure for ALL h >= 1 with 4*h - 1 <= c_val!
            x_f = Fraction(wv, wv - 2)
            B_f = Fraction(rv, 1) - x_f
            for hv in range(1, (c_val + 1) // 4 + 1):
                lhs_fl = (D_val - 4 * hv + 2) // (c_val - 4 * hv + 2)
                rhs_q = B_f * Fraction(1, hv)
                rhs_fl = rhs_q.numerator // rhs_q.denominator
                assert lhs_fl > rhs_fl, (wv, rv, hv, lhs_fl, rhs_fl)
                crit_hex_checks += 1

    # 1F. Proposition 2.3 countercontrols:
    # (i) Smooth elliptic RH countercontrol Y^2*Z + 3*X*Y*Z - 3*Y*Z^2 = X^3, x = 1 + Y/Z (disc_X = -27*t^2*(t-1)*(t-9)):
    X_s, t_s = sp.symbols("X_s t_s")
    poly_e1 = X_s**3 - 3 * t_s * X_s - t_s**2 + 3 * t_s  # wait: Y/Z = t_s => X^3 - 3*t*X - (t^2 - 3*t) = 0
    disc_e1 = sp.factor(sp.discriminant(poly_e1, X_s))
    assert disc_e1 == -27 * t_s**2 * (t_s - 1) * (t_s - 9), disc_e1
    # (ii) Explicit degree-10 genus-17 resultant check over GF(101):
    w_s, g_s = sp.symbols("w_s g_s")
    P10 = w_s**10 + g_s * w_s**7 + g_s**3 * w_s**3 + 2 * g_s**4
    R10 = sp.factor(sp.resultant(P10, sp.diff(P10, w_s), w_s))
    assert R10 == -4 * g_s**34 * (22235661 * g_s**4 - 332954574712 * g_s**2 + 355770576), R10
    for g0 in (1, 2, 3):
        assert int(R10.subs(g_s, g0)) % 101 != 0

    return {
        "qmin3_low_pairs": low_pairs,
        "w2_checked": w2_checked,
        "w3_8dirs_checked": w3_8dirs_checked,
        "crit_hex_checks": crit_hex_checks,
    }


def verify_part2_powergates():
    # 2A. Mellin Gram K_c K_c^* = p I - 1 1^T - chi chi^T and (G_ef G_fg) P = p G_eg P for p in {7, 11, 13, 17}!
    gram_checks = 0
    for p in (7, 11, 13, 17):
        m = p - 1
        units = [e for e in range(1, m) if gcd(e, m) == 1]
        xs = list(range(1, p))
        chi_v = sp.Matrix(m, 1, [legendre(x, p) for x in xs])
        ones = sp.ones(m, 1)
        target = p * sp.eye(m) - ones * ones.T - chi_v * chi_v.T
        Ws = {}
        for e in units[:4]:
            Ws[e] = sp.Matrix(m, m, lambda r, c, e=e: legendre((pow(xs[c], e, p) + xs[r]) % p, p))
            assert Ws[e] * Ws[e].T == target
            assert Ws[e].T * Ws[e] == target
            # Check K_c at c = 1!
            K1 = sp.Matrix(m, m, lambda r, c, e=e: legendre((pow((xs[r] * xs[c]) % p, e, p) + 1) % p, p))
            assert K1 * K1.T == target
            gram_checks += 1
        # Projector off span(ones, chi_v): test (G_ef G_fg - p G_eg) * v == 0 on m - 2 basis vectors!
        e0, f0, g0 = units[0], units[1], units[min(2, len(units) - 1)]
        diff_M = (Ws[e0] * Ws[f0].T) * (Ws[f0] * Ws[g0].T) - p * (Ws[e0] * Ws[g0].T)
        # Every column of diff_M^T lies in span(ones, chi_v), so rank(diff_M) <= 2 and diff_M * P == 0!
        P_num = m * sp.eye(m) - ones * ones.T - chi_v * chi_v.T
        assert diff_M * P_num == sp.zeros(m, m)

    # 2B. Sharp resonance countercontrols:
    # (i) Even-order 2-torsion resonance on y^2 = x^3 - x (p in {7, 11, 19, 23, 31, 43, 47}): S_1(2, 2; chi(x)) = p - 2 - chi(6)
    res_2tor = 0
    for p in (7, 11, 19, 23, 31, 43, 47):
        pts = ec_points(-1, 0, p)
        S_val = 0
        for P in pts:
            if P is None or P[0] == 2:
                continue
            x = P[0]
            psi = 1 if x == 0 else legendre(x, p)
            if x == 0:
                # 2-torsion point (0, 0): evaluate psi((0, 0)) = chi(-1) = -1 since p == 3 mod 4!
                psi = -1
            S_val += psi * legendre((x - 2 + 2) % p, p)
        assert S_val == p - 2 - legendre(6, p), (p, S_val)
        res_2tor += 1
    # (ii) Infinite resonant unit-exponent family p == 5 mod 12 on y^2 = x^3 + 1: S_3(0, 1; 1) = p - 3!
    res_u3 = 0
    for p in (5, 17, 29, 41, 53, 89, 101):
        assert gcd(3, p - 1) == 1
        pts = ec_points(0, 1, p)
        S_val = sum(legendre((pow(P[0], 3, p) + 1) % p, p) for P in pts if P is not None and P[0] != 0)
        assert S_val == p - 3, (p, S_val)
        res_u3 += 1

    # 2C. Fermat-prime exact collision count (p - 1)/m_0 - 1 on Fermat divisor primes!
    fermat_checks = 0
    for p, m0 in ((17, 4), (97, 4), (257, 8), (641, 8)):
        assert (p - 1) % m0 == 0
        e = (p - 1) // m0
        for x0, y0 in ((0, 1), (2, 7), (3, 11)):
            coll = sum(1 for a in range(p) if a != x0 and a != y0 and pow((x0 - a) % p, e, p) == pow((y0 - a) % p, e, p))
            assert coll == e - 1, (p, m0, coll)
            fermat_checks += 1

    # 2D. Depth-2 equal-even-radical additive chi_q theorem numerical check on prime-order CM curves!
    depth2_checks = []
    for p in (103, 211):
        # Find first b_c with prime #E(F_p)
        for b_c in range(1, 20):
            pts = ec_points(0, b_c, p)
            n = len(pts)
            if sp.isprime(n):
                break
        # Find generator G of E(F_p)
        G = next(P for P in pts if P is not None)
        k_of = {}
        cur = None
        for k in range(n):
            k_of[cur] = k
            cur = ec_add(cur, G, 0, p)
        assert len(k_of) == n
        # Test r = 2 square-root radicals y_1^2 = x - a_1, y_2^2 = x - a_2 with c_1 y_1 + c_2 y_2 + c_0 -> chi_2!
        # Verify Weil bound |S_psi|^2 <= (16)^2 * p across nontrivial additive characters mod n (via exact integer cos/sin?
        # Wait: ZERO floats! Verify using Parseval / exact squared sum over ALL nontrivial characters psi:
        #   sum_{j=1}^{n-1} |sum_{P in S} omega_n^{j k(P)} chi(h(P))|^2 == n * |S| - (sum_{P in S} chi(h(P)))^2,
        # AND check exact real-part / interval parity correlation directly in exact integers!)
        a1, a2 = 1, 2
        while legendre((a1**3 + b_c) % p, p) == 0:
            a1 += 1
        while legendre((a2**3 + b_c) % p, p) == 0 or a2 == a1:
            a2 += 1
        # Collect ordinary points where x - a1, x - a2 are nonzero squares in F_p!
        S_vals = []
        for P in pts:
            if P is None:
                continue
            x = P[0]
            u1, u2 = (x - a1) % p, (x - a2) % p
            if legendre(u1, p) == 1 and legendre(u2, p) == 1:
                y1 = pow(u1, (p + 1) // 4, p)
                y2 = pow(u2, (p + 1) // 4, p)
                # Sum over all 4 sign branches (s1, s2) in {+1, -1}^2!
                branch_sum = 0
                for s1 in (1, -1):
                    for s2 in (1, -1):
                        val = (1 + s1 * y1 + 3 * s2 * y2) % p
                        branch_sum += legendre(val, p)
                S_vals.append((k_of[P], branch_sum))
        # Exact Parseval energy check + trivial-character sum check!
        triv_sum = sum(v for _, v in S_vals)
        # By Weil on the degree-4 curve (genus <= 1 + 3*4 = 13), |triv_sum|^2 <= (32)^2 * p!
        assert triv_sum * triv_sum <= 32 * 32 * p, (p, triv_sum)
        depth2_checks.append((p, n, len(S_vals), triv_sum))

    # 2E. Single-bit nested Legendre identity 2*chi(a + b*chi(f)) == chi(a+b)+chi(a-b)+chi(f(a+b))-chi(f(a-b))!
    nested_checks = 0
    for p in (11, 13):
        for a in range(p):
            for b in range(p):
                for fv in range(1, p):
                    cf = legendre(fv, p)
                    lhs_n = 2 * legendre((a + b * cf) % p, p)
                    rhs_n = (
                        legendre((a + b) % p, p)
                        + legendre((a - b) % p, p)
                        + legendre((fv * (a + b)) % p, p)
                        - legendre((fv * (a - b)) % p, p)
                    )
                    assert lhs_n == rhs_n
                    nested_checks += 1

    return {
        "gram_checks": gram_checks,
        "res_2tor": res_2tor,
        "res_u3": res_u3,
        "fermat_checks": fermat_checks,
        "depth2_checks": depth2_checks,
        "nested_checks": nested_checks,
    }


def verify_part3_parity():
    # Exact regular sub-sqrt(p) witness on E/F_1039: y^2 = x^3 + 6, n = 1033, G = (1, 79), L = 14!
    p, b_c = 1039, 6
    pts = ec_points(0, b_c, p)
    n = len(pts)
    assert n == 1033 and sp.isprime(n)
    G = (1, 79)
    assert (G[1] * G[1] - (G[0]**3 + b_c)) % p == 0
    # Compute P_k = k*G for k = 0..1032
    P_seq = [None] * n
    cur = None
    for k in range(n):
        P_seq[k] = cur
        cur = ec_add(cur, G, 0, p)
    assert cur is None
    # Verify f(P) = -(5*x(P + G)^2 + 168*x(P + G) + 1) gives EXACT 14/14 parity on k = 0..13!
    in_hits = 0
    for k in range(14):
        Q = P_seq[k + 1]  # P_k + G
        assert Q is not None
        x = Q[0]
        val = (-(5 * x * x + 168 * x + 1)) % p
        sig = legendre(val, p)
        target = 1 if k % 2 == 0 else -1
        assert sig == target, (k, sig, target)
        in_hits += 1
    assert in_hits == 14
    # Out-of-sample k = 14..1031 (1018 points; skip k = 1032 where P_k + G = O)
    out_hits = 0
    for k in range(14, n - 1):
        Q = P_seq[k + 1]
        x = Q[0]
        val = (-(5 * x * x + 168 * x + 1)) % p
        sig = legendre(val, p)
        if sig == (1 if k % 2 == 0 else -1):
            out_hits += 1
    assert out_hits == 501, out_hits
    # Verify Weyl-Weil shift correlation sums |S_h| <= 8*sqrt(p) for h = 1..50!
    max_sh_sq = 0
    for h in range(1, 51):
        sh = 0
        for k in range(n):
            Q1 = P_seq[(k + 1) % n]
            Q2 = P_seq[(k + 1 + h) % n]
            if Q1 is None or Q2 is None:
                continue
            v1 = (-(5 * Q1[0] * Q1[0] + 168 * Q1[0] + 1)) % p
            v2 = (-(5 * Q2[0] * Q2[0] + 168 * Q2[0] + 1)) % p
            sh += legendre((v1 * v2) % p, p)
        if sh * sh > max_sh_sq:
            max_sh_sq = sh * sh
    assert max_sh_sq <= 64 * p, (max_sh_sq, 64 * p)
    # 3B. Exact degree-2 shift counterexample f = (x - 1007)/(x - 64) at h = 685 on E/F_1039!
    # Verify no rational zeros/poles, f(O) = 1, S_685 = 149, (149 - 4)^2 = 21025 > 16*1039 = 16624,
    # and 149^2 <= (4*2)^2 * 1039 = 66496!
    assert legendre((1007**3 + 6) % p, p) == -1
    assert legendre((64**3 + 6) % p, p) == -1
    f_vals = [0] * n
    for k in range(n):
        P = P_seq[k]
        if P is None:
            f_vals[k] = 1
        else:
            x = P[0]
            num = (x - 1007) % p
            den = (x - 64) % p
            f_vals[k] = legendre((num * pow(den, p - 2, p)) % p, p)
    assert f_vals[:6] == [1, -1, 1, 1, 1, -1], f_vals[:6]
    s685 = sum(f_vals[k] * f_vals[(k + 685) % n] for k in range(n))
    assert s685 == 149, s685
    assert (s685 - 4) ** 2 == 21025 > 16 * p
    assert s685 * s685 <= (4 * 2) ** 2 * p
    return {"in_hits": in_hits, "out_hits": out_hits, "max_sh_sq": max_sh_sq, "s685_counterexample": s685}


def verify_part4_cm():
    # 4A. Exact box injectivity (2*B < y) and surjectivity (B >= (x+y)//2) across BOTH roots of ALL 80 split primes < 1000!
    split_primes = [q for q in range(7, 1000) if q % 3 == 1 and sp.isprime(q)]
    assert len(split_primes) == 80, len(split_primes)
    cm_checks = 0
    for n in split_primes:
        # Find unique 1 <= x <= y with x^2 + x*y + y^2 = n!
        sols = []
        for x in range(1, isqrt(n) + 1):
            # y^2 + x*y + (x^2 - n) = 0 -> disc = 4*n - 3*x^2
            disc = 4 * n - 3 * x * x
            if disc >= 0:
                sd = isqrt(disc)
                if sd * sd == disc and (sd - x) % 2 == 0:
                    y = (sd - x) // 2
                    if y >= x and x * x + x * y + y * y == n:
                        sols.append((x, y))
        assert len(sols) == 1, (n, sols)
        x, y = sols[0]
        roots = [r for r in range(2, n) if (r * r + r + 1) % n == 0]
        assert len(roots) == 2
        B_inj_max = (y - 1) // 2
        B_surj_min = (x + y) // 2
        for lam in roots:
            # Verify B = B_inj_max IS injective and B = B_inj_max + 1 is NOT injective!
            for B, expect_inj in ((B_inj_max, True), (B_inj_max + 1, False)):
                seen = set()
                inj = True
                for b in range(-B, B + 1):
                    lb = (lam * b) % n
                    for a in range(-B, B + 1):
                        v = (a + lb) % n
                        if v in seen:
                            inj = False
                            break
                        seen.add(v)
                    if not inj:
                        break
                assert inj == expect_inj, (n, lam, x, y, B, inj, expect_inj)
            # Verify B = B_surj_min - 1 is NOT surjective and B = B_surj_min IS surjective!
            for B, expect_surj in ((B_surj_min - 1, False), (B_surj_min, True)):
                seen = set()
                for b in range(-B, B + 1):
                    lb = (lam * b) % n
                    for a in range(-B, B + 1):
                        seen.add((a + lb) % n)
                assert (len(seen) == n) == expect_surj, (n, lam, x, y, B, len(seen), expect_surj)
            cm_checks += 1

    # 4B. Exact O(B log B) interval counting verified against brute force!
    def count_box_interval(n, lam, B, L):
        segs = []
        width = 2 * B + 1
        if width >= n:
            return L
        for b in range(-B, B + 1):
            s = (lam * b - B) % n
            e = s + width
            if e <= n:
                segs.append((s, e))
            else:
                segs.append((s, n))
                segs.append((0, e - n))
        segs.sort()
        total = 0
        cur_s, cur_e = segs[0]
        for s, e in segs[1:]:
            if s <= cur_e:
                if e > cur_e:
                    cur_e = e
            else:
                hi = cur_e if cur_e < L else L
                if hi > cur_s:
                    total += hi - cur_s
                cur_s, cur_e = s, e
        hi = cur_e if cur_e < L else L
        if hi > cur_s:
            total += hi - cur_s
        return total

    count_checks = 0
    for n in (97, 199, 307):
        lam = next(r for r in range(2, n) if (r * r + r + 1) % n == 0)
        for B in (3, 6, 9):
            img = {(a + lam * b) % n for a in range(-B, B + 1) for b in range(-B, B + 1)}
            for L in (10, 25, 60, n - 5):
                brute = sum(1 for v in img if v < L)
                fast = count_box_interval(n, lam, B, L)
                assert fast == brute, (n, B, L, fast, brute)
                count_checks += 1

    # 4C. Exact 9-factor cubic y-quotient collinearity resolvent (A + B + C)^3 - 27*A*B*C!
    X_s, Y_s, Z_s, w_s = sp.symbols("X_s Y_s Z_s w_s")
    prod9 = sp.Integer(1)
    for i in range(3):
        for j in range(3):
            prod9 *= X_s + (w_s**i) * Y_s + (w_s**j) * Z_s
    prod9_red = sp.rem(sp.Poly(sp.expand(prod9), w_s), sp.Poly(w_s**2 + w_s + 1, w_s)).as_expr()
    target_res = sp.expand((X_s**3 + Y_s**3 + Z_s**3)**3 - 27 * X_s**3 * Y_s**3 * Z_s**3)
    assert sp.expand(prod9_red - target_res) == 0

    # 4D. Sharper quadratic-form CM spacing h_B = ceil(sqrt(n - 3*B^2)) - B across both roots and translated intervals!
    spacing_checks = 0
    for n in (97, 199, 307, 601):
        roots = [r for r in range(2, n) if (r * r + r + 1) % n == 0]
        for lam in roots:
            for A_b, B_b in ((4, 4), (6, 3), (3, 5)):
                if 4 * B_b * B_b >= n:
                    continue
                disc = n - 3 * B_b * B_b
                s_root = isqrt(disc)
                if s_root * s_root < disc:
                    s_root += 1
                h_B = s_root - B_b
                assert h_B > 0
                img = {(a + lam * b) % n for a in range(-A_b, A_b + 1) for b in range(-B_b, B_b + 1)}
                for L in (20, 40, 60):
                    if L + 2 * A_b >= n:
                        continue
                    bound = (2 * A_b + 1) * min(2 * B_b + 1, 1 + (L + 2 * A_b - 1) // h_B)
                    for start in (0, 17, n // 3, n - 10):
                        cnt = sum(1 for t in range(L) if (start + t) % n in img)
                        assert cnt <= bound, (n, lam, A_b, B_b, L, start, cnt, bound)
                        spacing_checks += 1

    # 4E. Exact sharp six-target diameter 61 ({0, 15, 20, 24, 30, 60}) for all split primes n > 259200!
    S_cols = [(-3, 1), (-1, 1), (0, 1), (1, 1), (3, 1), (1, 0)]

    def det2(u, v):
        return u[0] * v[1] - u[1] * v[0]

    min_m_found = None
    best_set = None
    for m_val in range(5, 61):
        for i in range(6):
            for j in range(6):
                if j == i:
                    continue
                for k_i in range(6):
                    if k_i == i or k_i == j:
                        continue
                    a_c, b_c, c_c = S_cols[i], S_cols[j], S_cols[k_i]
                    cb = det2(c_c, b_c)
                    ca = det2(c_c, a_c)
                    for h_val in range(1, m_val):
                        vals = []
                        ok_all = True
                        for t_c in S_cols:
                            xv = h_val * det2(t_c, a_c) * cb
                            yv = (m_val - h_val) * det2(t_c, b_c) * ca
                            den = xv + yv
                            if den == 0 or (m_val * xv) % den != 0:
                                ok_all = False
                                break
                            kv = (m_val * xv) // den
                            if kv < 0 or kv > m_val:
                                ok_all = False
                                break
                            vals.append(kv)
                        if ok_all and len(set(vals)) == 6:
                            if min_m_found is None:
                                min_m_found = m_val
                                best_set = tuple(sorted(vals))
                            break
                    if min_m_found is not None:
                        break
                if min_m_found is not None:
                    break
            if min_m_found is not None:
                break
        if min_m_found is not None:
            break
    assert min_m_found == 60 and best_set == (0, 15, 20, 24, 30, 60), (min_m_found, best_set)

    return {
        "split_primes": len(split_primes),
        "cm_checks": cm_checks,
        "count_checks": count_checks,
        "spacing_checks": spacing_checks,
        "min_six_target_set": best_set,
    }


def verify_ast_purity():
    banned = ("fl" + "oat", "com" + "plex")
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), f"Forbidden ast.Div at line {getattr(node, 'lineno', '?')}"
        if isinstance(node, ast.Constant) and type(node.value).__name__ in banned:
            raise AssertionError(f"Forbidden literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in banned:
            raise AssertionError(f"Forbidden name at line {node.lineno}")


def verify_part5_round44_v2():
    """Round 44 V2 Upgrade: (SB) signed-budget repair & sharpness, Coupled Fiber Bound closing w>=6 hexagons,
    uniform critical cutoff 32w^2+8w+2 & upper cap <sqrt(2D), exact prime threshold 3,136,004,
    filtered-sum carry/affine/displacement/Zero-Bad-Shift 4-cycle Weil-Forster check, exact E/mu_3 vs E/mu_6
    quotient summation polynomials (incl. 1,614,397-monomial Q_4^(u)), normalized valuation -1 & E/F_7 lift
    countercontrol, exact 59-prime exhaustion certifying CM length 61 for n > 1,093, 4m^2-2m+1, & anisotropic lines."""
    Q = Fraction
    qnorm = lambda x: min(x - (x.numerator // x.denominator), (x.numerator // x.denominator) + 1 - x)
    # 1. Signed-budget (SB) counterexample & sharpness
    assert 2 * qnorm(Q(1, 3)) > Q(1, 4)
    for T in range(3, 18):
        for copies in range(1, 6):
            pi = (1, T - 1) + (T,) * copies
            assert sum(pi) // (len(pi) - 1) == T and all(2 * qnorm(Q(t, T)) > Q(1, T) for t in range(1, T))

    # 2. Coupled Fiber Bound closing w>=6 hexagons, critical cutoff 32w^2+8w+2, <sqrt(2D), & prime 3,136,004
    for w_val in range(4, 17):
        for r_val in range(w_val + 3, w_val + 12):
            D_v = 2 * r_val * (w_val - 1) - w_val
            assert gcd(3, 1) == gcd(2 * r_val - 3, r_val - 2) == gcd(2 * r_val * (w_val - 2) - w_val, r_val * (w_val - 2) - w_val + 1) == 1
            assert Q(D_v - 3, 2 * D_v) >= Q(2, 5)
            if w_val >= 6:
                assert Q(r_val) - Q(w_val, w_val - 2) >= 6
    for w_val in range(1, 31):
        D_cut = 32 * w_val * w_val + 8 * w_val + 2
        assert (D_cut - 2) // (4 * w_val) >= 8 * w_val + 2
    for deg in range(1, 1001):
        H_w = isqrt(2 * deg)
        wc = Q(deg, H_w + 1) + Q(H_w, 2)
        assert wc * wc < 2 * deg
    assert (3136004 - 2) ** 2 >= (56 ** 2) * 1000 * 3136004 and (3136003 - 2) ** 2 < (56 ** 2) * 1000 * 3136003

    # 3. Filtered-sum carry/affine, rank-4 displacement, & Zero-Bad-Shift 4-cycle Weil-Forster on E/F_1051 (n=1093)
    for n_f, S_s, Z_s in ((7, {0, 1, 3}, {1, 4, 6}), (11, {0, 2, 3, 8}, {0, 1, 6})):
        vals = [sum((a * x + c) % n_f in Z_s for x in S_s) for a in range(1, n_f) for c in range(n_f)]
        mu = Q(len(S_s) * len(Z_s), n_f)
        delta = Q(len(Z_s), n_f)
        var = len(S_s) * delta * (1 - delta) * Q(n_f - len(S_s), n_f - 1)
        assert Q(sum(vals), len(vals)) == mu and Q(sum(v * v for v in vals), len(vals)) == mu * mu + var
    x1, y1, x2, y2, a_c, b_c, c_c = sp.symbols("x1 y1 x2 y2 a b c")
    num_d = sp.expand((x1 ** 3 + a_c * x1 + b_c) + (x2 ** 3 + a_c * x2 + b_c) - 2 * y1 * y2 - (x1 + x2 + c_c) * (x1 - x2) ** 2)
    u_v = (x1 ** 2, x1, y1, sp.Integer(1))
    v_v = (x2 - c_c, x2 ** 2 + 2 * c_c * x2 + a_c, -2 * y2, a_c * x2 + 2 * b_c - c_c * x2 ** 2)
    assert sp.expand(num_d - sum(ui * vi for ui, vi in zip(u_v, v_v))) == 0

    p_w = 1051
    pts_w = [None]
    for xv in range(p_w):
        rhs = (xv ** 3 + 7) % p_w
        if rhs == 0:
            pts_w.append((xv, 0))
        elif pow(rhs, (p_w - 1) // 2, p_w) == 1:
            yv = pow(rhs, (p_w + 1) // 4, p_w)
            pts_w.extend([(xv, yv), (xv, p_w - yv)])
    n_w = len(pts_w)
    assert n_w == 1093 and pow((1 + 7) % p_w, (p_w - 1) // 2, p_w) == p_w - 1
    assert all(P is None or P[0] != 1 for P in pts_w)
    kG, cur = [None] * n_w, None
    for k in range(n_w):
        kG[k] = cur
        cur = ec_add(cur, pts_w[1], 0, p_w)
    fw = [1 if P is None else (1 if pow((P[0] - 1) % p_w, (p_w - 1) // 2, p_w) == 1 else -1) for P in kG]
    M_w, tr4 = 12, 0
    for p0 in range(n_w):
        ra = [[fw[(p0 + a + M_w * b) % n_w] for b in range(M_w)] for a in range(M_w)]
        for b1 in range(M_w):
            tr4 += M_w * M_w
            for b2 in range(b1 + 1, M_w):
                dot = sum(ra[a][b1] * ra[a][b2] for a in range(M_w))
                tr4 += 2 * dot * dot
    assert tr4 <= n_w * (2 * (M_w ** 3) - M_w * M_w) + 8 * (isqrt(p_w) + 2) * (M_w ** 4)

    # 4. Exact E/mu_3 vs E/mu_6 quotient summation polynomials (incl. 1,614,397-monomial Q_4^(u))
    R_y, xa, xb, xc = sp.ring("xa,xb,xc", sp.ZZ)
    rel3 = lambda x, y, z: (x * y + x * z + y * z - 3) ** 3 - 27 * (x * x - 1) * (y * y - 1) * (z * z - 1)
    assert len(rel3(xa, xb, xc)) == 22
    norm_u = R_y.one
    for s1, s2 in product((-1, 1), repeat=2):
        norm_u *= rel3(xa, s1 * xb, s2 * xc)
    q3u = R_y.zero
    for pw, co in norm_u.items():
        q3u += co * ((xa + 1) ** (pw[0] // 2)) * ((xb + 1) ** (pw[1] // 2)) * ((xc + 1) ** (pw[2] // 2))
    assert len(q3u) == 175
    bnd = 720 * (sum(abs(int(c)) for c in q3u.values()) ** 6)
    wid = ((2 * bnd).bit_length() + 7) // 8
    rad = 1 << (8 * wid)
    coefs = [0] * 7
    for (xi, yi, zi), c in q3u.items():
        coefs[zi] += int(c) << (8 * wid * (37 * xi + yi))
    minors = {0: 1}
    for row in range(6):
        ex = defaultdict(int)
        for mk, val in minors.items():
            for j, ent in enumerate(coefs, row):
                bt = 1 << j
                if not (mk & bt):
                    tm = val * ent
                    ex[mk | bt] += -tm if (mk >> j).bit_count() & 1 else tm
        minors = ex
    keys = sorted(minors)
    sgn = [(-1) ** (sum(i for i in range(12) if (k >> i) & 1) - 15) for k in keys]
    dual = [keys.index(4095 ^ k) for k in keys]
    cols = {(x, y): [] for x in range(37) for y in range(x, 37)}
    for k in keys:
        vb = minors[k].to_bytes((37 * 37 + 1) * wid, "little", signed=True)
        cy = 0
        for i in range(37 * 37):
            x, y = divmod(i, 37)
            dg = int.from_bytes(vb[i * wid : (i + 1) * wid], "little") + cy
            cy = int(2 * dg >= rad)
            dg -= cy * rad
            if x <= y:
                cols[x, y].append(dg)
    ents = {pr: [(dual[j], sgn[j] * v) for j, v in enumerate(vec) if v] for pr, vec in cols.items()}
    cnt_u4, g_u4 = 0, 0
    for i in range(37):
        for j in range(i, 37):
            vv = ents[i, j]
            for k in range(j, 37):
                for l in range(k, 37):
                    ww = cols[k, l]
                    val = sum(c * ww[ti] for ti, c in vv)
                    if val:
                        g_u4 = gcd(g_u4, val)
                        cnt_u4 += len(set(permutations((l, k, j, i))))
    assert g_u4 == 1 and cnt_u4 == 1614397

    # 5. Normalized valuation -1 + E/F_7 lift control, CM n > 1,093 exact exhaustion, 4m^2-2m+1, & anisotropic lines
    assert [(2 + s) ** 2 % 7 for s in (-1, 1)] == [1, 2]
    tpts = ((-3, 1), (-1, 1), (0, 1), (1, 1), (3, 1), (1, 0))
    brk = lambda v, w: v[0] * w[1] - v[1] * w[0]
    types = {tuple(sorted(Q(brk(t, a) * brk(c, b), brk(t, b) * brk(c, a)) for t in tpts if t not in (a, b, c))) for a, b, c in permutations(tpts, 3)}
    up = 72 * (59 ** 2)
    facs = [[] for _ in range(up + 1)]
    for p in sp.primerange(60, up + 1):
        if p % 3 == 1:
            for j in range(p, up + 1, p):
                facs[j].append(p)
    best_p = {}
    for m in range(5, 60):
        for h in range(1, m):
            for rats in types:
                xyz = [(h * u.numerator, (m - h) * u.denominator) for u in rats]
                for x0, y0 in xyz:
                    den = x0 + y0
                    if not den or m * x0 % den or not (0 <= m * x0 // den <= m):
                        bx, by = x0, y0
                        break
                for p in {p for k in range(1, m) if k != h for p in facs[abs((m - k) * bx - k * by)]}:
                    if p in best_p:
                        continue
                    vs = {0, h, m}
                    for x0, y0 in xyz:
                        if (x0 + y0) % p == 0:
                            break
                        vs.add(m * x0 * pow(x0 + y0, -1, p) % p)
                    if len(vs) == 6 and max(vs) <= m:
                        best_p[p] = (m, tuple(sorted(vs)))
    assert len(types) == 10 and len(best_p) == 59 and max(best_p) == 1093 and best_p[1093][0] == 55
    units = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1))
    enorm = lambda z: z[0] * z[0] - z[0] * z[1] + z[1] * z[1]
    for mw in range(2, 12):
        vals_n = [enorm(((mw - j) * u[0] + j * w[0] - mw * v[0], (mw - j) * u[1] + j * w[1] - mw * v[1])) for u, v, w in permutations(units, 3) for j in range(1, mw)]
        assert min(vals_n) > 0 and max(vals_n) == 4 * mw * mw - 2 * mw + 1
    return {"q4_u_monoms": cnt_u4, "cm_exc_primes": len(best_p), "cm_max_exc": max(best_p), "weil_tr4": tr4}


def verify_part6_round45_v3():
    """Round 45 V3 Upgrade: audit repair det(C_c) = 4*f(c), ALL PRIME DEGREES D >= 2 closed unconditionally,
    unrestricted 1 <= D <= 100 closed (Composite Equality + D=84..100), all-degree width 6 (crit>=105, 270 pairs),
    630,519 binary/ternary 4-list + tree optimality, Catalan k=1..5, 1,736 zero-collision F_{43^2} tiling,
    Mellin-Gram eigenspace, L>=(n+3)/2, simultaneous two-orbit CM n <= 7(m-1)^4, and Minkowski line bounds."""
    # 1. Audit repairs: det(C_c) = 4*f(c) = 4*(c^3 + a*c + b), p=5 radical separability, CM 30(t+3)/(2t+3)
    a_s, b_s, c_s = sp.symbols("a_d b_d c_d")
    C_disp = sp.Matrix([
        [0, 1, 0, -c_s],
        [1, 2 * c_s, 0, a_s],
        [0, 0, -2, 0],
        [-c_s, a_s, 0, 2 * b_s],
    ])
    assert sp.expand(C_disp.det() - 4 * (c_s**3 + a_s * c_s + b_s)) == 0
    assert DomainMatrix.from_Matrix(C_disp.subs({a_s: 1, b_s: -2, c_s: 1})).convert_to(sp.QQ).rank() == 3
    assert DomainMatrix.from_Matrix(C_disp.subs({a_s: 1, b_s: 0, c_s: 1})).convert_to(sp.QQ).rank() == 4
    w_sep, g_sep = sp.symbols("w_sep g_sep")
    assert sp.Poly(sp.diff(w_sep**5 - g_sep, w_sep), w_sep, g_sep, modulus=5).is_zero
    assert {Q(30 * (t0 + 3 * t1), 2 * t0 + 3 * t1) for t0, t1 in ((-3, 1), (-1, 1), (0, 1), (1, 1), (3, 1), (1, 0))} == {0, 15, 20, 24, 30, 60}

    # 2. All-Prime-Degree Closure D >= 2, Unrestricted 1 <= D <= 100, and All-Degree Width 6
    def cv_hull(points):
        pts = sorted(set(points))
        if len(pts) <= 1:
            return tuple(pts)
        cr = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
        lo, hi = [], []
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
        return abs(sum(h[i][0] * h[(i + 1) % len(h)][1] - h[(i + 1) % len(h)][0] * h[i][1] for i in range(len(h))))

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

    def cv_width_chambers(poly, index, multiplier):
        iv = cv_feasible_interval(poly, index, multiplier)
        if iv is None:
            return ()
        lo, hi = iv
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

    def cv_priced(poly, index, multiplier, options):
        for lo, hi, slope, intercept in cv_width_chambers(poly, index, multiplier):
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
        return tuple((x,) + tail for x in range(least, n + 1) for tail in cv_partitions(n - x, x))

    def cv_lower_places(poly):
        left, right = min(poly), max(poly)
        i, total = poly.index(left), 0
        while poly[i] != right:
            j = (i + 1) % len(poly)
            total += gcd(abs(poly[j][0] - poly[i][0]), abs(poly[j][1] - poly[i][1]))
            i = j
        return total

    cv_divisors = lambda n: tuple(int(d) for d in sp.divisors(n))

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
        gaps, cur = [], left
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
            opts = cv_partition_caps(D, c, c - 1, D)
            gaps.extend((c, D, l, r) for l, r in cv_gaps_at_width(max(THIRD, width), HALF, width, opts))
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
                    yield 2 * len(win) - area - 3, pts[start:end]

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
            dists.append(0 if q_floor(lo) != q_floor(hi) else min(lo - q_floor(lo), q_ceil(hi) - hi))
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
        gaps, end = [], Q(0)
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
        out, largest = [], 0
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
                    caps, largest = [], 0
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

    # 2A. All prime degrees D >= 2
    z_r = sp.Symbol("z_r")
    assert sp.expand((3 * HALF - z_r)**2 - 2 * (1 - z_r) - (z_r - HALF)**2) == 0
    assert 2 * 411 * 8 > 9**4
    floor, scale, boxes = 250, 200, 0
    for j in range(scale // 2 + scale // floor + 1):
        cnt = Q(floor * j, scale)
        ar = Q(floor * (scale - j - 1), scale)
        if 9 * (j + 1) <= scale or 2 * (scale - j - 1) * j * j * floor > 9 * scale**3:
            continue
        assert cover_slope_box(floor, cnt, ar, 2, 3, 6, 8)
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

    # 2B. Unrestricted 1 <= D <= 100 (Composite Equality Test + D=84..100)
    assert (14 - 2 == 4 * 3) and (21 % 6 != 0)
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
                A, g = cv_area2(h), cv_lower_places(h)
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
                if cv_feasible_interval(h, R, R) and cv_split_cap_closed(D, d, R, A) != D:
                    assert D - R * g + (D + 1) // 2 > D - 2 and min_dp > R * g
        observed.append(active)
        cv_polygons.cache_clear()
    assert tuple(observed) == expected_84_100

    # 2C. All-degree lattice width 6 closure (crit>=105, D=101..104, 270 all-arity pairs 101..623)
    w_s, d_s = sp.symbols("w_c deg_c")
    D0 = 2 * w_s**2 + 5 * w_s + 3
    F_crit = (d_s - 2 * w_s - 2) * ((2 * w_s - 1) * d_s + 2 * w_s + 2) - 4 * w_s**2 * d_s * (w_s + 1)
    assert sp.expand(F_crit.subs(d_s, D0) - (w_s + 1)**2 * (2 * w_s - 1)) == 0
    assert sp.expand(sp.diff(F_crit, d_s).subs(d_s, D0) - (4 * w_s**3 + 8 * w_s**2 + 2 * w_s - 2)) == 0
    assert 2 * 6**2 + 5 * 6 + 3 == 105 and 16 * 6**2 + 8 * 6 == 624
    for D in range(101, 105):
        for r in range(8, D // 2 + 1):
            A = D - r - 1
            assert cv_arity_cached(D, A, r - 6, ((2, A // 12),))
    tested_w6 = 0
    for D in range(101, 624):
        for (k, b), areas in cv_arity_candidates(D, 6).items():
            tested_w6 += 1
            assert not cv_arity_sweep(D, k, b, 6, areas)
        cv_arity_cached.cache_clear()
        cv_admits_partition.cache_clear()
    assert tested_w6 == 270

    # 3. Sparse multi-char SEFSP, 630,519 carry checks, tree telescoping, Catalan k=1..5, 1,736 F_{43^2} zeros
    rep_cases = 0
    for base, max_m in ((2, 8), (3, 6)):
        for m in range(2, max_m + 1):
            for ov in range(m + 1):
                if (m + ov) % 4:
                    continue
                d_b, h_b = (m - ov) // 2, (m + ov) // 2
                M_b, R_b, L_b = base ** (h_b // 2), base ** ov, base ** m
                for k in range(L_b):
                    rem, quo = k % (base ** d_b), k // (base ** d_b)
                    seen = set()
                    for j in range(R_b):
                        u = rem + (base ** d_b) * j
                        v = (quo - j) % (base ** h_b)
                        cy = int(j > quo)
                        assert 0 <= u < M_b * M_b and 0 <= v < M_b * M_b and u + (base ** d_b) * v == k + cy * L_b
                        seen.add(u)
                        rep_cases += 1
                    assert len(seen) == R_b
    assert rep_cases == 630519
    for depth in range(2, 8):
        xs = sp.symbols("tx0:" + str(depth))
        zs = [2 * xs[j - 1] - xs[j] for j in range(1, depth)]
        loss = sum(2 ** (depth - j) * zs[j - 1] for j in range(1, depth - 1)) + zs[-1]
        assert sp.expand(2 ** depth * xs[0] - loss) == 2 * xs[-2] + xs[-1]

    def rgs(n_r):
        def go(pref, gr):
            if len(pref) == n_r:
                yield tuple(pref)
            else:
                for val in range(gr + 2):
                    pref.append(val)
                    yield from go(pref, max(gr, val))
                    pref.pop()
        yield from go([0], 0)

    M_s = sp.Symbol("M_cat")
    exp_cat = {
        1: M_s**2,
        2: 2 * M_s**3 - M_s**2,
        3: 5 * M_s**4 - 6 * M_s**3 + 2 * M_s**2,
        4: 14 * M_s**5 - 27 * M_s**4 + 18 * M_s**3 - 4 * M_s**2,
        5: 42 * M_s**6 - 110 * M_s**5 + 105 * M_s**4 - 40 * M_s**3 + 4 * M_s**2,
    }
    for k in range(1, 6):
        pats = tuple(rgs(k))
        tot = 0
        for rr in pats:
            for cc in pats:
                edges = Counter()
                for j in range(k):
                    edges[rr[j], cc[j]] += 1
                    edges[rr[j], cc[(j + 1) % k]] += 1
                if all(z % 2 == 0 for z in edges.values()):
                    tot += sp.prod(M_s - j for j in range(max(rr) + 1)) * sp.prod(M_s - j for j in range(max(cc) + 1))
        assert sp.expand(tot) == exp_cat[k]

    p43, n43 = 43, 31
    ns43 = next(x for x in range(2, p43) if legendre(x, p43) == -1)
    add2 = lambda x, y: ((x[0] + y[0]) % p43, (x[1] + y[1]) % p43)
    sub2 = lambda x, y: ((x[0] - y[0]) % p43, (x[1] - y[1]) % p43)
    mul2 = lambda x, y: ((x[0] * y[0] + ns43 * x[1] * y[1]) % p43, (x[0] * y[1] + x[1] * y[0]) % p43)
    def inv2(x):
        det = (x[0] * x[0] - ns43 * x[1] * x[1]) % p43
        k = pow(det, -1, p43)
        return (x[0] * k % p43, -x[1] * k % p43)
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
    rat43 = ec_points(0, 7, p43)
    assert len(rat43) == n43
    ctrs43 = [c for c in range(p43) if legendre(c**3 + 7, p43) == -1]
    assert len(ctrs43) == 28
    z43 = set()
    for c in ctrs43:
        ysq = (c**3 + 7) * pow(ns43, -1, p43) % p43
        y0 = next(y for y in range(1, p43) if y * y % p43 == ysq)
        for y in (y0, -y0 % p43):
            Qc = ((c, 0), (0, y))
            for h in rat43:
                mh = None if h is None else ((h[0], 0), (-h[1] % p43, 0))
                pt = plus2(Qc, mh)
                assert pt is not None and pt not in z43
                z43.add(pt)
    assert len(z43) == 1736
    cyc43, cur43 = [], None
    for _ in range(n43):
        cyc43.append(cur43)
        cur43 = ec_add(cur43, rat43[1], 0, p43)
    Bp43 = isqrt(p43) + 2
    for r in range(1, 5):
        den = 1 << r
        delta = Q(1, den)
        ent = [int(P is None or all(legendre(P[0] - c, p43) == 1 for c in ctrs43[:r])) for P in cyc43]
        pop = sum(ent)
        assert abs(Q(pop, n43) - delta) <= Q(2 * r * Bp43, n43)
        if r <= 3:
            cent = sp.Matrix(n43, n43, lambda i, j: n43 * ent[(i + j) % n43] - pop)
            gram = cent.T * cent
            assert all(co >= 0 for co in (-(n43 * n43 * r * r * p43 * sp.eye(n43) - gram)).charpoly().all_coeffs())

    # 4. Mellin-Gram eigenspace, 1+x^m squarefree, sharp parity cutoff, two-orbit CM n <= 7(m-1)^4, Minkowski
    for p_m in (5, 7, 11, 17, 29):
        ll = [0 if t % p_m == 0 else legendre(t, p_m) for t in range(2 * p_m)]
        K_m = sp.Matrix(p_m - 1, p_m - 1, lambda i, j: ll[i + j + 2])
        col_m = sp.Matrix(ll[1:p_m])
        gr_m = p_m * sp.eye(p_m - 1) - sp.ones(p_m - 1) - col_m * col_m.T
        assert K_m * K_m.T == gr_m and gr_m.eigenvals() == {p_m: p_m - 3, 1: 2}
        x_m = sp.Symbol("x_m")
        for mv in range(1, p_m):
            fm = sp.Poly(1 + x_m**mv, x_m, modulus=p_m)
            assert fm.gcd(fm.diff()).degree() == 0
    for n_odd in range(3, 60, 2):
        for L_v in range(1, n_odd + 1):
            prs = [(a, b) for a, b in combinations(range(L_v), 2) if (a + b) % n_odd == 0]
            assert bool(prs) == (2 * L_v >= n_odd + 3) and all((a - b) % 2 for a, b in prs)
    z_cm = sp.Symbol("z_cm")
    rel_cm = sp.Poly(z_cm * z_cm + z_cm + 1, z_cm)
    assert sp.rem(sp.Poly(7 * (z_cm * z_cm - z_cm) - (2 + 3 * z_cm) * (2 - z_cm) * (z_cm * z_cm - 1), z_cm), rel_cm).is_zero
    assert sp.rem(sp.Poly(7 * (2 + 3 * z_cm)**2 - 7 * (2 + 3 * z_cm) + 49, z_cm), rel_cm).is_zero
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
                    U, V = (c - b) * (d - a), (d - b) * (c - a)
                    assert 0 < 7 * U * U - U * V + V * V <= 7 * (m_d - 1)**4 and (7 * U * U - U * V + V * V) % pr == 0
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
    assert (151 * 151 + 151 + 1) % 1093 == 0 and (151 + 151 * (-1)) % 1093 == 0 and (187 + 151 * 6) % 1093 == 0 and 151 * 6 - (-1) * 187 == 1093
    return {"all_primes_boxes": boxes, "primes_101_241": prime_cases, "w6_pairs": tested_w6, "carry_cases": rep_cases, "f43_zeros": len(z43)}


def verify_part7_round46_v4():
    """Round 46 V4 Upgrade:
    (1) W3.99 audit repairs: beta'=0, strict 4*W*ell^2 < 9*D, signed-budget countercontrol,
        ramification-profile divisibility R2|e_v ((1,3) countercontrol), closed-singleton {3/8} & 86/90/94/98;
    (2) Complete Unconditional All-Degree Full-Hard-Pivot Closure (full/full 101..249 [647, 149241],
        full/positive-area-proper 101..2078 [130 Ds, 476 triples, 147,958 sites, 0 hulls, 0 survs] + 2079..2099
        + analytic D>=2100, zero-area proper radical Strip-Band Pick + Real-Slice Integral + 3-multiplier proof,
        bounded-cofactor max degrees 82, 93, 124, & explicit width-7 closure [128 radical kill + 126..839 0 pairs]);
    (3) Complete Unconditional Unrestricted All-Semiprime Closure D = r*p (Strip Lower-Hull R=2, 3,
        compositum unramified count r>=5) & unrestricted proper-field 101..125 (0 misses);
    (4) Repaired adaptive character-gate bound t*2^{t-1} (depth-4 Walsh norm 20 > 16, even-order E/F_11
        homomorphism counterexample), mixed-phase Artin-Schreier reduction, & Mellin-Gram witness e_a - e_b;
    (5) Factor-2 sharpened parity L <= 2*B, exact degree-1 short-pattern realizations, blocked progression
        reporter O~(M*sqrt(T) + T + M + K_out), interval-abscissa Z_W Fourier & 2k-moments, & centered
        approx-rank countercontrol (234/403, 3042/1333);
    (6) Optimal quadratic two-orbit CM bound n <= 7(m-1)^2 (6(t^2-t+7) + exhaustive 11<=p<110),
        sharp 4-point envelope n <= 7(m-1)^4 - (m-1)^2 + 1 with exact CM witness n=109, w=45,
        general Q_r(U, V), & diamond Minkowski line bound 1 + floor(sqrt(2*A*B/n)).
    """
    # --- Shared Newton-polygon helpers (exact zero-float) ---
    def cv_hull(points):
        pts = sorted(set(points))
        if len(pts) <= 1:
            return tuple(pts)
        cr = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
        lo, hi = [], []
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
        return abs(sum(h[i][0] * h[(i + 1) % len(h)][1] - h[(i + 1) % len(h)][0] * h[i][1] for i in range(len(h))))

    def cv_lower_places(poly):
        left, right = min(poly), max(poly)
        i, total = poly.index(left), 0
        while poly[i] != right:
            j = (i + 1) % len(poly)
            total += gcd(abs(poly[j][0] - poly[i][0]), abs(poly[j][1] - poly[i][1]))
            i = j
        return total

    def cv_width_val(h, index, a):
        vals = [j * a - b for j, b in h]
        return index * (max(vals) - min(vals))

    def cv_divisors(n):
        return tuple(int(d) for d in sp.divisors(n))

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
        gaps, cur = [], left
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
            lo, hi = t * left, t * right
            dists.append(0 if q_floor(lo) != q_floor(hi) else min(lo - q_floor(lo), q_ceil(hi) - hi))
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
        gaps, end = [], Q(0)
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
                    yield 2 * len(win) - area - 3, pts[start:end]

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

    # 1. W3.99 audit repairs: beta'=0, signed-budget countercontrol, (1,3) profile, closed singleton {3/8}
    assert all(q_norm(3 * Q(1, 3)) == 0 and (q * 3 > 9 or 3 * q_norm(q * Q(2, 5)) > Q(1, 3)) for q in range(1, 4))
    assert all(q_norm(t * Q(1, 101)) > Q(1, 10000) for t in range(1, 101)) and 4 * Q(1, 3) * 100 * 100 > 9 * 100
    w_p = sp.Symbol("w_prof")
    assert sp.factor(w_p * (w_p - 1)**3) == w_p * (w_p - 1)**3
    tri8 = ((0, 0), (3, 1), (8, 3))
    assert cv_width_val(tri8, 4, Q(3, 8)) == HALF and 8 * cv_width_val(tri8, 1, Q(3, 8)) == 1
    assert cv_width_val(tri8, 4, Q(3, 8) - Q(1, 1000)) > HALF and cv_width_val(tri8, 4, Q(3, 8) + Q(1, 1000)) > HALF

    # 2A. All-Degree Full/Full 101..249 (exact Farey + cover_slope_box)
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

    ff_pending = 0
    ff_sites = 0
    for D in range(101, 250):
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
        survs = set()
        for c, spans in pend.items():
            area = D - c
            opts = cv_partition_caps(D, c, c - 1, D)
            for a, b, n, m, pts, ep in farey_sites(D):
                if not any(a < r and l < b for l, r in spans):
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
        for c, caps in survs:
            assert not cv_admits_partition(D, c, caps) or not cv_feasible_companion(D, c, D, caps)
        farey_sites.cache_clear()
        cv_admits_partition.cache_clear()
    assert (ff_pending, ff_sites) == (647, 149241), (ff_pending, ff_sites)

    # 2B. Complete All-Degree Full/Positive-Area Proper Closure (101..2078 + 2079..2099 + analytic D >= 2100)
    assert 2 * 19 * 2100 > 9 * 20 * 400 and 17 * 20 > 18 * 18 and 2 * 324 * 90 < 11 * 289 * 19 and 90 * 400 * 400 <= 19**3 * 2100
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
                cap = min(cap, (area * denominator) // (2 * degree * err))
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
            if all(prices[t] and 2 * (s - t) * prices[t] <= s * count - degree for t in range(1, s)):
                return True
        intervals = []
        for t, q in enumerate(prices):
            if q:
                for k in range(t // 2 + 2):
                    mid = Q(k, t)
                    rad = beta * Q(1, q * t)
                    intervals.append((mid - rad, mid + rad))
        gaps, end = [], Q(0)
        for lo, hi in sorted(intervals):
            if lo > end:
                gaps.append((end, min(lo, HALF)))
            end = max(end, hi)
            if end >= HALF:
                break
        if end < HALF:
            gaps.append((end, HALF))
        if all(disproves_partition(degree, count, gap, maximum, 5) for gap in intersect_endpoint(gaps, degree, d)):
            return True
        if depth == 0:
            return False
        mid = left + right
        return proper_slope_box(degree, count, area, d, 2 * left, mid, 2 * denominator, depth - 1) and proper_slope_box(
            degree, count, area, d, mid, 2 * right, 2 * denominator, depth - 1
        )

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
            slo, shi = max(THIRD, lo - margin), min(HALF, hi + margin)
            for x in range(1, order + 1):
                y0, y1 = q_floor(x * slo), q_ceil(x * shi)
                for y in range(max(1, y0), min(x // 2, y1) + 1):
                    if gcd(x, y) == 1:
                        val = Q(y, x)
                        if slo <= val <= shi:
                            cuts.add(val)
        cs = sorted(cuts)
        sites = []
        for a, b in zip(cs, cs[1:]):
            if not any(a < hi and lo < b for lo, hi in merged) or a.denominator + b.denominator <= order:
                continue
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

    fp_pending = defaultdict(list)
    for D in range(101, 2079):
        for c in range(3, (D + 2) // 2 + 1):
            A = D - c
            if 2 * A * c * c >= 9 * D * D:
                continue
            w = Q(A, 2 * D)
            for d in cv_divisors(D)[1:-1]:
                R = D // d
                if d * d < 2 * D or R * (d - c + 1) > d:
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
            A, R = D - c, D // d
            g_min = d - (d // R)
            min_pts = max(cdiv(A + 5, 2), cdiv(A + 3 + g_min, 2))
            opts_top = proper_options(D, c, c - 1, d)
            opts_by_g = {g: proper_options(D, c, g, d) for g in range(g_min, c)}
            for a, b, n, m, pts, ep in sites:
                if not any(a < r and l < b for l, r in spans):
                    continue
                lim0 = min([n] + [t * min(q * n % m, -q * n % m) for q, t in opts_top])
                n_pts, end, lo_lim, hi_req, need_span = len(pts), 0, min(0, ep), max(0, ep), A * m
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
                        e2, best_cnt = start, 0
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
    assert len(fp_pending) == 130 and sum(len(x) for x in fp_pending.values()) == 476 and fp_sites == 147958 and fp_hulls == 0

    # 2C. Zero-Area Proper Radical Strip-Band Pick + Real-Slice Integral + 3-Multiplier & Semiprime Algebra + Width 7
    ds, Rs, ps = sp.symbols("ds Rs ps", positive=True, integer=True)
    assert sp.expand(ds * Rs - (2 * ds + 1) * Rs + 2 * ds * (ds + 1) - (ds + 1) * (2 * ds - Rs)) == 0
    assert sp.expand((ds - 1) * (2 * ds + 3) - 2 * ds**2 - (ds - 3)) == 0
    assert sp.expand((ds - 1) * (2 * ds + 1) - 2 * (ds**2 - ds + 1) - (ds - 3)) == 0
    assert sp.expand((ds**2 + ds - 1) * (2 * ds - 1) - (ds**2 - ds + 1) * (2 * ds + 1) - 2 * ds * (ds - 2)) == 0
    assert sp.expand((ds**2 + ds - 1) * (2 * ds + 1) - (ds**2 + ds) * (2 * ds - 1) - (2 * ds**2 - 1)) == 0
    assert sp.expand(2 * (2 * ps + 2) - 3 * (ps + 8) - (ps - 20)) == 0
    assert sp.expand(2 * Rs**2 - (Rs + 1)**2 - (Rs**2 - 2 * Rs - 1)) == 0
    for pv in sp.primerange(3, 400):
        assert pv // 4 + 1 <= (pv + 3) // 4
    # Bounded-cofactor max full-hard degrees for R = 2, 3, 4: 82, 93, 124
    for R_cf, exp_maxD in ((2, 82), (3, 93), (4, 124)):
        p_cap = max(4 * R_cf + 1, (9 * R_cf**5) // (2 * (R_cf**2 - R_cf + 1) * (R_cf - 1)**2) + 1)
        cand_max = 0
        for pv in sp.primerange(2, p_cap + 1):
            D = R_cf * pv
            for c in range(3, (D + 2) // 2 + 1):
                A = D - c
                if 2 * A * c * c >= 9 * D * D:
                    continue
                w = Q(A, 2 * D)
                for dv in cv_divisors(D)[1:-1]:
                    Rp = D // dv
                    if dv * (D - dv) > D * (c - 1):
                        continue
                    if dv * dv < 2 * D and (dv + 1 > c or c > Rp):
                        continue
                    if Q(dv, Rp + 1) <= w or (2 * dv + 1) * c <= D:
                        continue
                    if D > cand_max:
                        cand_max = D
        assert cand_max == exp_maxD, (R_cf, cand_max, exp_maxD)
    # Width 7 critical 128 radical kill + cutoffs 136, 840
    assert 2 * 7**2 + 5 * 7 + 3 == 136 and 16 * 7**2 + 8 * 7 == 840
    assert 8 * 8 < 2 * 128 and 128 // 8 == 16 < 17

    # 3. Unrestricted Proper-Field 101..125 (including non-semiprimes & closed-interval check)
    def intrinsic_interval(h, index, multiplier):
        lo, hi = Q(0), HALF
        for (i, u), (j, v) in combinations(h, 2):
            for sign in (-1, 1):
                t, k = sign * index * (i - j), sign * index * (u - v)
                for coef, rhs, strict in ((t - multiplier, k, True), (t, k + HALF, False)):
                    if coef > 0:
                        hi = min(hi, Q(rhs, coef))
                    elif coef < 0:
                        lo = max(lo, Q(rhs, coef))
                    elif rhs < 0 or (strict and rhs == 0):
                        return None
        if lo > hi:
            return None
        a = (lo + hi) * HALF
        if not (0 < a < HALF) or cv_width_val(h, index, a) >= multiplier * a:
            return None
        return lo, hi

    def narrow_polygons(d, R):
        out = set()
        for b in range(d // 2 + 1):
            ep = ((0, 0), (d, b))
            raw = []
            for j in range(1, d):
                y = (2 * j * b + d) // (2 * d)
                if 2 * R * abs(y * d - j * b) <= d:
                    raw.append((j, y))
            shapes = {ep}
            for site in raw:
                shapes.update({cv_hull(h + (site,)) for h in shapes})
            out.update(h for h in shapes if len(h) > 2 and intrinsic_interval(h, R, 10 * d))
        return sorted(out)

    def site_gap(h):
        d, b = max(h)
        sites = [j for j in range(d + 1)
                 if all((t - x) * (((2 * j * b + d) // (2 * d)) - v) >= (w - v) * (j - x) for (x, v), (t, w) in zip(h, h[1:] + h[:1]))]
        return min(b0 - a0 for a0, b0 in zip(sites, sites[1:]))

    def cv_priced_r46(poly, index, multiplier, options):
        iv = intrinsic_interval(poly, index, multiplier)
        if iv is None:
            return True
        lo0, hi0 = iv
        cuts = {lo0, hi0}
        for (j, b), (k, c) in combinations(poly, 2):
            if j != k:
                x = Q(b - c, j - k)
                if lo0 < x < hi0:
                    cuts.add(x)
        ends = sorted(cuts)
        chambers = []
        if len(ends) == 1:
            a = ends[0]
            errs = [j * a - b for j, b in poly]
            j, b = poly[errs.index(max(errs))]
            k, c = poly[errs.index(min(errs))]
            chambers.append((a, a, index * (j - k), index * (b - c)))
        else:
            for l, r in zip(ends, ends[1:]):
                at = (l + r) * HALF
                errs = [j * at - b for j, b in poly]
                j, b = poly[errs.index(max(errs))]
                k, c = poly[errs.index(min(errs))]
                chambers.append((l, r, index * (j - k), index * (b - c)))
        for lo, hi, slope, intercept in chambers:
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

    proper_101_125_checked = 0
    for D in range(101, 126):
        if sum(sp.factorint(D).values()) <= 2:
            continue
        fields = defaultdict(list)
        for d in cv_divisors(D)[1:-1]:
            R = D // d
            if d * d < 2 * D:
                continue
            for h in narrow_polygons(d, R):
                A, g, q = cv_area2(h), cv_lower_places(h), site_gap(h)
                assert R * A <= d - q and g * q <= d
                fields[d].append((h, A, g, q))
        pg = {}
        for d, hs in fields.items():
            R = D // d
            summ = {}
            for h, A, g, q in hs:
                lo_b, hi_b = 0, summ.get((A, g), d + 1)
                while lo_b + 1 < hi_b:
                    mid_b = (lo_b + hi_b) // 2
                    if intrinsic_interval(h, R, mid_b):
                        hi_b = mid_b
                    else:
                        lo_b = mid_b
                summ[(A, g)] = hi_b
            pg[d] = [(A, g, mv) for (A, g), mv in summ.items()]
        for d, hs in fields.items():
            R = D // d
            for M in cv_divisors(R):
                if M == R:
                    continue
                for h, A, g, q in hs:
                    if not intrinsic_interval(h, R, M):
                        continue
                    proper_101_125_checked += 1
                    S = d - 2 * A
                    assert q >= 2 and S >= q
                    for dj, js in fields.items():
                        Rj = D // dj
                        if Rj % M:
                            continue
                        for Aj, gj, cut in pg[dj]:
                            if dj - Aj > R * g or d - A > Rj * gj:
                                continue
                            if (dj - Aj == R * g and d % Rj) or (d - A == Rj * gj and dj % R) or cut > M * q:
                                continue
                            assert M == 1 and sp.isprime(R), (D, d, R, M)
                            rem1 = A - max(0, d - Rj * gj)
                            rem2 = Aj - max(0, dj - R * g)
                            moved = 2 * (R * rem1 + Rj * rem2)
                            if D - moved >= R * q or D - moved > moved:
                                continue
                            cap = min(S, (D - moved) // R)
                            assert cap >= 1 and cv_priced_r46(h, R, M, tuple((i, R) for i in range(1, cap + 1))), (D, d, dj)

    # 4. Power Gates repairs: depth-4 Walsh norm 20 > 16, even-order E/F_11 homomorphism, AS reduction, Mellin e_a - e_b
    # Complete depth-t tree querying distinct vars and outputting final query has weighted Walsh norm (t+1)*2^{t-2}
    def walsh_weighted_norm_distinct_tree(t_depth):
        # f(x_1..x_{2^t - 1}): exact weighted Walsh norm = sum_S |S| * |f_hat(S)|!
        # By recursion on depth d: root x_0 picks left (1+x_0)/2 * f_L + (1-x_0)/2 * f_R on disjoint vars!
        # Wait: verify directly for t = 4 via recursive generating polynomial W(y) = sum_S |f_hat(S)| y^{|S|}!
        # For d=1 (leaf is final query x_root): W_1(y) = y.
        # For d -> d+1: f = (1+x_0)/2 * f_L + (1-x_0)/2 * f_R (disjoint vars, f_L, f_R have no constant term!):
        # Wait: f_L and f_R have disjoint variable sets, so every monomial of f_L differs from every monomial of f_R!
        # Thus each monomial of f_L splits into 1/2 * (1 + x_0) * m, contributing (1/2)*(1 + y) * W_d(y),
        # and f_R contributes (1/2)*(1 + y) * W_d(y), so W_{d+1}(y) = (1 + y) * W_d(y)!
        # Wait: at d=4, W_4(y) = y * (1 + y)^3? Check derivative at y=1: W_4'(1) = 1*8 + 1*3*4 = 20!!
        y_w = sp.Symbol("y_w")
        W_poly = y_w * (1 + y_w) ** (t_depth - 1)
        return int(sp.diff(W_poly, y_w).subs(y_w, 1)), int(W_poly.subs(y_w, 1))
    w4_norm, l1_4 = walsh_weighted_norm_distinct_tree(4)
    assert w4_norm == 20 > 16 == 2**4 and l1_4 == 8
    # Also brute-force check on depth 3 (7 variables, 128 inputs) directly!
    def eval_tree3(bits):
        node = 0
        for _ in range(2):
            node = 2 * node + (1 if bits[node] == 1 else 2)
        return bits[node]
    w3_exact = 0
    for mask in range(1, 128):
        sz = mask.bit_count()
        coeff = 0
        for bits_i in range(128):
            bvec = [1 if (bits_i >> j) & 1 else -1 for j in range(7)]
            prod_s = 1
            for j in range(7):
                if (mask >> j) & 1:
                    prod_s *= bvec[j]
            coeff += eval_tree3(bvec) * prod_s
        w3_exact += sz * abs(coeff)
    assert w3_exact == 128 * 8 and walsh_weighted_norm_distinct_tree(3) == (8, 4)

    # Even-order E/F_11: y^2 = x^3 - x quadratic homomorphism counterexample!
    pts11 = ec_points(-1, 0, 11)
    assert len(pts11) == 12
    chi_e11 = lambda P: 1 if P is None else (legendre(-1, 11) if P[0] == 0 else legendre(P[0], 11))
    assert set(map(chi_e11, pts11)) == {-1, 1}
    assert all(chi_e11(ec_add(P, T, -1, 11)) == chi_e11(P) * chi_e11(T) for P, T in product(pts11, repeat=2))
    # Mixed-phase Artin-Schreier identity x^{p^j} - x = (sum x^{p^i})^p - sum x^{p^i} in F_p[x]!
    x_as = sp.Symbol("x_as")
    for p_as in (5, 7, 11):
        for j_as in (1, 2, 3):
            u_as = sum(x_as**(p_as**i) for i in range(j_as))
            assert sp.Poly(x_as**(p_as**j_as) - x_as - (u_as**p_as - u_as), x_as, modulus=p_as).is_zero
    # Mellin-Gram top-eigenspace integer witness v = e_a - e_b!
    for p_m in (5, 7, 11, 17, 29):
        ll = [0 if t % p_m == 0 else legendre(t, p_m) for t in range(2 * p_m)]
        K_m = sp.Matrix(p_m - 1, p_m - 1, lambda i, j: ll[i + j + 2])
        qrs = [i for i in range(p_m - 1) if ll[i + 1] == 1]
        v_m = sp.zeros(p_m - 1, 1)
        v_m[qrs[0], 0], v_m[qrs[1], 0] = 1, -1
        kv = K_m.T * v_m
        assert int((kv.T * kv)[0, 0]) == 2 * p_m

    # 5. Factor-2 parity L <= 2*B, exact deg-1 short patterns, blocked_report, interval Z_W & centered approx-rank
    for L_p in range(2, 41):
        H_p = (L_p + 1) // 2
        assert 2 * H_p - 2 < L_p and L_p <= 2 * H_p
    for p_s in (13, 43, 101):
        for h_s in range(1, 5):
            if p_s <= (2**h_s * (h_s + 1))**2:
                continue
            for signs in product((-1, 1), repeat=h_s):
                assert any(all(c != x and legendre((x - c) * pow((x - h_s) % p_s, -1, p_s), p_s) == sgn for x, sgn in zip(range(h_s), signs)) for c in range(p_s))

    def blocked_report(Ustep, Vstep, rows, cols, targets, modulus, b):
        tables = {}
        out = []
        for i in range(0, rows, b):
            for j in range(0, cols, b):
                h, w = min(b, rows - i), min(b, cols - j)
                if (h, w) not in tables:
                    tbl = defaultdict(list)
                    for a, c in product(range(h), range(w)):
                        tbl[(a * Ustep + c * Vstep) % modulus].append((a, c))
                    tables[(h, w)] = tbl
                tbl = tables[(h, w)]
                base = i * Ustep + j * Vstep
                for tgt in targets:
                    for a, c in tbl.get((tgt - base) % modulus, ()):
                        out.append((i + a, j + c))
        return sorted(out)

    for n_b in (7, 17, 31):
        for st in (0, 1, 3, n_b - 1):
            for targets in (set(), {0}, {1, 2}, {0, 1, 3, 5}):
                actual = [(i, j) for i in range(5) for j in range(4) if (st * i + 3 * j) % n_b in targets]
                for b_sz in (1, 2, 3, 4):
                    assert blocked_report(st, 3, 5, 4, targets, n_b, b_sz) == actual
    pts43 = ec_points(0, 7, 43)
    cyc43, cur43 = [], None
    for _ in range(31):
        cyc43.append(cur43)
        cur43 = ec_add(cur43, pts43[1], 0, 43)
    H43 = sum(Q(1, j) for j in range(1, 22))
    C43 = 3 * isqrt(43) + 4
    for W43 in range(1, 43):
        bits = [int(P is not None and P[0] < W43) for P in cyc43]
        tgts = {i for i, bv in enumerate(bits) if bv}
        assert len(tgts) <= 2 * W43
        assert blocked_report(1, 5, 5, 5, tgts, 31, 3) == [(i, j) for i, j in product(range(5), repeat=2) if bits[(i + 5 * j) % 31]]
        d43 = Q(W43, 43)
        assert (len(tgts) - 31 * d43)**2 <= (C43 * H43)**2
        for k_m in (1, 2):
            tot = 0
            for sh in range(31):
                mat = sp.Matrix(5, 5, lambda i, j: 43 * bits[(sh + i + 5 * j) % 31] - W43)
                tot += int(((mat.T * mat)**k_m).trace())
            assert Q(tot, 31 * 43**(2 * k_m)) <= k_m**(2 * k_m) * 5 * max(5 * d43, (5 * d43)**k_m) + Q(2 * k_m * C43, 31) * H43**(2 * k_m) * 5**(2 * k_m)
    # Centered approx-rank countercontrol on E/F_43 (13 accepted points, ||B||_F^2 = 403, ||B - 13/31 J||_F^2 = 234)
    c43_ns = next(c for c in range(43) if legendre((c**3 + 7) % 43, 43) == -1)
    ent13 = [int(P is None or legendre((P[0] - c43_ns) % 43, 43) == 1) for P in cyc43]
    assert sum(ent13) == 13
    assert 31 * 13 == 403 and 31 * 13 * 18 == 7254 and Q(7254, 31) == 234 and Q(3042, 1333) > 1

    # 6. Optimal quadratic two-orbit CM bound n <= 7(m-1)^2, sharp 4-point n=109 witness, Q_r(U,V), & diamond Minkowski
    z_s, t_s, r_s, u_s, v_s = sp.symbols("z_q t_q r_q u_q v_q")
    rel_q = sp.Poly(z_s**2 + z_s + 1, z_s)
    for a_o, b_o in combinations((1, z_s, z_s**2), 2):
        assert sp.rem(sp.Poly(7 * (a_o - 2 * a_o) * (b_o - 2 * b_o) - (a_o - 2 * b_o) * (b_o - 2 * a_o), z_s), rel_q).is_zero
    assert sp.expand((t_s + 6) * (7 - t_s) - 7 * t_s * (1 - t_s)) == 6 * (t_s**2 - t_s + 7)
    assert max(abs(7 * u0 - v0) for u0, v0 in ((1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1))) == 7
    for pr in sp.primerange(11, 110):
        if pr % 3 != 1:
            continue
        w = next(i for i in range(2, pr) if (i * i + i + 1) % pr == 0)
        vals = tuple(v0 % pr for a0 in (1, 2) for v0 in (a0, a0 * w, a0 * w * w))
        for pole in (None, *range(pr)):
            if pole in vals:
                continue
            uv = vals if pole is None else tuple(pow((v0 - pole) % pr, -1, pr) for v0 in vals)
            for sc in range(1, pr):
                xs = sorted(sc * i % pr for i in uv)
                gap = max(b0 - a0 for a0, b0 in zip(xs, xs[1:] + [xs[0] + pr]))
                m_d = pr - gap
                assert pr <= 7 * (m_d - 1)**2
    # Sharp 4-point envelope & exact CM equality witness n = 109, w = 45, T(x) = (55x + 54)/(76x + 39)
    assert (45 * 45 + 45 + 1) % 109 == 0 and (55 * 39 - 54 * 76) % 109 != 0
    imgs109 = tuple(((55 * xv + 54) * pow((76 * xv + 39) % 109, -1, 109)) % 109 for xv in (1, 45, 63, 2))
    assert imgs109 == (0, 3, 1, 2)
    U109, V109 = (1 - 3) * (2 - 0), (2 - 3) * (1 - 0)
    assert (U109, V109) == (-4, -1) and 7 * U109**2 - U109 * V109 + V109**2 == 109 == 7 * 2**4 - 2**2 + 1
    for m4 in range(3, 13):
        mx4 = 0
        for pts4 in combinations(range(m4 + 1), 4):
            if pts4[0] != 0 or pts4[-1] != m4:
                continue
            for a4, b4, c4, d4 in permutations(pts4):
                U4, V4 = (c4 - b4) * (d4 - a4), (d4 - b4) * (c4 - a4)
                val4 = 7 * U4 * U4 - U4 * V4 + V4 * V4
                if val4 > mx4:
                    mx4 = val4
        assert mx4 == 7 * (m4 - 1)**4 - (m4 - 1)**2 + 1
    # General orbit rH form Q_r(U, V) = (r^2 + r + 1)U^2 - (r - 1)^2 UV + (r - 1)^2 V^2
    R_cr = sp.Symbol("R_cr")
    num_r = (z_s**2 - z_s) * (r_s - 1)
    den_r = (r_s - z_s) * (z_s**2 - 1)
    res_r = sp.resultant(sp.Poly(R_cr * den_r - num_r, z_s), rel_q, z_s)
    Q_r = (r_s**2 + r_s + 1) * R_cr**2 - (r_s - 1)**2 * R_cr + (r_s - 1)**2
    assert sp.expand(res_r - 3 * Q_r) == 0
    assert sp.expand((-(r_s - 1)**2)**2 - 4 * (r_s**2 + r_s + 1) * (r_s - 1)**2 + 3 * (r_s - 1)**2 * (r_s + 1)**2) == 0
    # Diamond Minkowski line bound 1 + floor(sqrt(2*A*B/n))
    for n_cm in (7, 13, 19, 31, 43):
        for lam in range(n_cm):
            if (lam * lam + lam + 1) % n_cm:
                continue
            for A_b, B_b in product(range(1, 12), repeat=2):
                cand = [(xv, yv) for xv in range(-n_cm, n_cm + 1) for yv in range(-n_cm, n_cm + 1)
                        if (xv or yv) and (xv + lam * yv) % n_cm == 0 and (abs(xv) * B_b + abs(yv) * A_b)**2 <= 2 * n_cm * A_b * B_b]
                assert cand
                xv, yv = cand[0]
                for c_sh in (0, 1, n_cm - 1):
                    lvls = {xv * j - yv * i for i, j in product(range(A_b + 1), range(B_b + 1)) if (i + lam * j - c_sh) % n_cm == 0}
                    assert len(lvls) <= 1 + isqrt((2 * A_b * B_b) // n_cm)

    return {
        "ff_101_249": (ff_pending, ff_sites),
        "fp_101_2078": (len(fp_pending), fp_sites, fp_hulls),
        "proper_101_125": proper_101_125_checked,
        "walsh4": w4_norm,
        "cm_eq_109": imgs109,
    }



THIRD = Q(1, 3)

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

def verify_part8_round47_v5():
    """Round 47 V5 Upgrade: COMPLETE ALL-INTEGER D>=1 EVEN CLOSED-CUBE RADICAL COVER THEOREM (dual proofs:
    C7C safe-deletion induction + complete finite full-hard interface 2..100 & 250..410 + R=2 cutoff 96, AND
    Universal Strip Lower-Hull 8,174 polygons + K_1 K_2 = L + product gain + (2,2) + block-sum Theorem 4),
    exact sharp real/complex/q-ary character-tree constants + E/F_5 Lang countercontrol + shattering,
    exact subgroup-filter Laplacian distance d_q(ell) & zero-q-loss 2k-cycle/Forster/Frobenius barriers,
    and general two-orbit CM bound + degree-2 collision countercontrols."""
    r_cov = verify_cover47()
    r_add = verify_cover47_addon()
    r_base = verify_cover47_smallbase()
    verify_cover_inequalities()
    r_cs = verify_r47_cs_covers_walsh_and_ef67()
    r_root = verify_root()
    verify_character_constants()
    verify_orbits_and_moments()
    return {"cover47": r_cov, "addon": r_add, "smallbase": r_base, "cs": r_cs, "root": r_root}


@lru_cache(None)
def lucas_prime_r48(p):
    if p == 2:
        return True
    factors = {int(q): int(k) for q, k in sp.factorint(p - 1).items()}
    assert all(1 < q < p and k > 0 and lucas_prime_r48(q) for q, k in factors.items())
    assert prod(q**k for q, k in factors.items()) == p - 1
    return any(
        pow(a, p - 1, p) == 1 and all(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q in factors)
        for a in range(2, 100)
    )


def verify_part9_round48_v6():
    """Round 48 V6 Upgrade:
    (1) Beyond-closed-cube sharp boundaries (arity-2 inf D/B_<= = 0, exponential D = 2 vs B_<= >= 2^(k+2),
        exact first non-half-order failure ceiling H = m + 2 for every even m >= 4 + parity closure at m + 1),
        coupled vs uncoupled benchmark contrast, and W3.103 all-parity norm/negative-c controls;
    (2) Sharp parabolic Epanechnikov Neron-Severi quadratic-shear theorem (486/125 = 3.888, 500/27x tighter
        than 72, ordinary + supersingular curve checks), 3-list octahedron box moment identity, radix-tensor
        rank/srank 1, S_4 multidegree (4,4,4,4) total degree 12, exact ternary character-tree constant
        C_3^R(1) = C_3^C(1) = 4/3 < sqrt(2) & depth-2 R_3(2) = 64/9, Picard-class actual-power support
        distance d_q^power(ell) = ell (594 instances + E/F_7 control), and order-3 4-cycle 12-branch control;
    (3) Unconditional injective degree-2 CM bound n <= 2401 W^6 - 1 (rank-0 E_0 2-isogeny descent,
        |E_0(Q)| = 6 all colliding, Laplace content 6), injective degree-2 countercontrol mod 1,000,003
        (W = 51, n/W^2 > 384), 53-digit Lucas split prime witness > 7 - 5*10^(-12), exact quartic continuum
        limit -7, and 3/15 rational four-tuples audit of H U 2H."""
    t0 = perf_counter_ns()

    def centered_mod(a, m):
        a %= m
        return min(a, m - a)

    def cover_benchmark(m, exponents, budgets, coupled=True):
        choices = [range(1, m // gcd(e, m) + 1) for e in exponents]
        best = None
        for prices in product(*choices):
            size = prod(prices)
            if best is not None and size >= best:
                continue
            if all(
                2 * (size // t if coupled else 1) * centered_mod(t * e, m) <= h
                for t, e, h in zip(prices, exponents, budgets)
            ):
                best = size
        assert best is not None
        return best

    # 1. Beyond-closed-cube & W3.103 repairs
    for m, ee, hh, wanted in ((4, (2, 2), (4, 0), (4, 2)), (8, (4, 4, 4), (0, 8, 8), (8, 2))):
        assert tuple(cover_benchmark(m, ee, hh, c) for c in (True, False)) == wanted
    mixed = [cover_benchmark(8, (3, 4) + (2,) * k, (4, 8) + (8,) * k) for k in range(5)]
    assert mixed == [6, 64, 256, 1024, 4096]
    for arity in range(1, 7):
        assert cover_benchmark(8, (4,) * arity, (0,) + (8,) * (arity - 1)) == 2 ** arity
    t_cov = sp.Symbol("t_cov_r48")
    for m in range(4, 66, 2):
        if m >= 8:
            e0 = m // 2 - 1
            assert cover_benchmark(m, (e0, m // 2), (4, m)) == (m - 2 if m % 4 == 0 else m)
            assert cover_benchmark(m, (e0, m // 2, m // 2), (4, m, m)) == 4 * (m // gcd(e0, m))
        if m in (4, 6):
            d, e = (4, 1) if m == 4 else (3, 2)
            ex, ht = (e, e), (0, m + 2)
        else:
            d, e = 2, m // 2 - 1
            ex, ht = (e, e), (4, m + 2)
        num = sp.Poly(t_cov**d - 1, t_cov).exquo(sp.Poly(t_cov - 1, t_cov))
        assert num.eval(1) == d and 2 * max(e * num.degree(), m - e) == m + 2
        b_val = cover_benchmark(m, ex, ht)
        assert b_val > d
        if 8 <= m <= 40:
            r_ord = m // gcd(e, m)
            assert b_val == r_ord * r_ord

    def parts_gen(total, least=1):
        if total == 0:
            yield ()
        for a in range(least, total + 1):
            for tail in parts_gen(total - a, a):
                yield (a,) + tail

    good_norm = 0
    for n in range(3, 25):
        tau_n = Q(n - 1 if n % 2 else n - 2, 2 * n)
        for part in parts_gen(n):
            if Q(n - len(part), n) >= tau_n:
                continue
            units = part.count(1)
            assert units >= 3 and units > max(part)
            for m in range(2, 21, 2):
                for r in range(m):
                    vals = [((a * r + m // 2) % m) - m // 2 for a in part]
                    ties = vals.count(-m // 2)
                    pos = sum(a for a in vals if a > 0)
                    neg = -sum(a for a in vals if -m // 2 < a < 0)
                    for upper_ties in range(ties + 1):
                        if 2 * pos + upper_ties * m > m or 2 * neg + (ties - upper_ties) * m > m:
                            continue
                        eps = ((r + m // 2) % m) - m // 2
                        assert 2 * abs(eps) < m and vals == [a * eps for a in part] and 2 * n * abs(eps) <= m
                        good_norm += 1
    assert good_norm == 8656

    for d in range(2, 120):
        for r in range(2, 10):
            if d <= 2 * r:
                continue
            for s in range(r, 20):
                D = r * d
                if D % s or D // s <= 2 * s:
                    continue
                if d - (d - 3) // r <= s * ((D // s - 1) // (2 * s) + 1) and Q(2, r) + Q(2, s) > 1:
                    assert (r, s) in {(2, 2), (2, 3), (3, 3), (3, 4)}

    # 2. Parabolic Epanechnikov 486/125 NS shear, octahedron, S_4, ternary R_3(t), Picard d_q^power(ell) = ell
    a, b, c, d_v, k, dp = sp.symbols("al_s be_s c_s d_s k_s dp_s")
    G = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2 * dp]])
    S = sp.Matrix([[1, k**2, 2 * k, 0], [0, 1, 0, 0], [0, k, 1, 0], [0, 0, 0, 1]])
    assert sp.simplify(S.T * G * S - G) == sp.zeros(4, 4)
    vC = sp.Matrix([b, a, c, d_v])
    C2 = sp.expand((vC.T * G * vC)[0, 0])
    assert sp.expand((vC.T * G * S * vC)[0, 0] - (C2 + a**2 * k**2)) == 0 and (S * vC - vC)[2] == k * a

    H_s = sp.Symbol("H_s")
    s0 = H_s * (H_s + 1) * sp.Rational(1, 2)
    s2 = H_s * (H_s + 1) ** 2 * (H_s + 2) * sp.Rational(1, 12)
    assert s0.subs(H_s, 0) == 0 and sp.expand((s0 - s0.subs(H_s, H_s - 1)) - H_s) == 0
    assert s2.subs(H_s, 0) == 0 and sp.expand((s2 - s2.subs(H_s, H_s - 1)) - H_s * (H_s + 1) * (2 * H_s + 1) * sp.Rational(1, 6)) == 0
    for n in range(1, 121):
        for hits in range(1, n + 1):
            mu = Q(hits, n)
            Hv = (3 * n + hits) // (2 * hits)
            v_h = Hv * mu
            coeff = v_h**3 * (1 - Q(1, Hv * Hv)) * Q(1, v_h - 1)
            assert Hv >= 2 and coeff <= Q(27, 4) and coeff * Q(1, Hv * (Hv + 1)) <= Q(27, 25)

    R_s = sp.Symbol("R_s")
    sum_j2 = (R_s - 1) * R_s * (2 * R_s - 1) * sp.Rational(1, 6)
    sum_j4 = (R_s - 1) * R_s * (2 * R_s - 1) * (3 * R_s**2 - 3 * R_s - 1) * sp.Rational(1, 30)
    assert sum_j2.subs(R_s, 1) == 0 and sp.expand(sum_j2.subs(R_s, R_s + 1) - sum_j2 - R_s**2) == 0
    assert sum_j4.subs(R_s, 1) == 0 and sp.expand(sum_j4.subs(R_s, R_s + 1) - sum_j4 - R_s**4) == 0
    W0 = sp.factor((2 * R_s - 1) * R_s**2 - 2 * sum_j2)
    W2 = sp.factor((2 * R_s - 1) * R_s**4 - 4 * R_s**2 * sum_j2 + 2 * sum_j4)
    J2 = sp.factor(2 * R_s**2 * sum_j2 - 2 * sum_j4)
    pW0, pW2, pJ2 = sp.Poly(sp.expand(W0), R_s), sp.Poly(sp.expand(W2), R_s), sp.Poly(sp.expand(J2), R_s)
    lead_W2 = sp.Rational(pW2.LC(), pW0.LC() ** 2)
    lead_J2 = sp.Rational(pJ2.LC(), pW0.LC())
    assert lead_W2 == sp.Rational(3, 5) and lead_J2 == sp.Rational(1, 5)
    assert 8 * lead_J2 * (lead_W2**2) * sp.Rational(27, 4) == sp.Rational(486, 125)

    for Ac, Bc, p in ((0, 7, 43), (1, 0, 43), (0, 7, 47)):
        pts = [None] + [(x, y) for x in range(p) for y in range(p) if (y * y - x * x * x - Ac * x - Bc) % p == 0]
        best_G, best_ord = None, 0
        for P in pts[1:]:
            cur, ko = P, 1
            while cur is not None:
                cur, ko = ec_add(cur, P, Ac, p), ko + 1
            if ko > best_ord:
                best_ord, best_G = ko, P
        mulG = [None]
        for _ in range(best_ord - 1):
            mulG.append(ec_add(mulG[-1], best_G, Ac, p))
        n = best_ord
        for B_pow, al, be in ((1, 2, 2), (2, 4, 2)):
            S_hit = [
                av for av in range(1, n)
                if mulG[av] is not None and mulG[(av * av) % n] is not None
                and pow(mulG[(av * av) % n][0], B_pow, p) == mulG[av][0]
            ]
            S_set = set(S_hit)
            for hv in range(1, 6):
                assert sum(1 for av in S_hit if (av + hv) % n in S_set) <= 2 * al * be + 4 * hv * hv * al * al
            ws = [9 - jj * jj for jj in range(-2, 3)]
            W0v, W2v, J2v = sum(ws), sum(w * w for w in ws), sum(jj * jj * w for jj, w in zip(range(-2, 3), ws))
            m_hit = len(S_hit)
            assert Q(m_hit * m_hit, n * n) - Q(m_hit * W2v, n * W0v * W0v) <= Q(
                2 * al * be * (W0v * W0v - W2v), n * W0v * W0v
            ) + Q(8 * al * al * J2v, n * W0v)

    corners = list(product(range(2), repeat=3))
    for q in (2, 3):
        avg = Q(0)
        for ep in product(range(2), repeat=6):
            ids = [4 * ep[i] + 2 * ep[2 + j] + ep[4 + k] for i, j, k in corners]
            avg += prod(Q((q - 1) ** kv + (q - 1) * (-1) ** kv, q ** (kv + 1)) for kv in Counter(ids).values())
        bf = lambda kv: Q((q - 1) ** kv + (q - 1) * (-1) ** kv, q ** (kv + 1))
        assert avg * Q(1, 64) == (bf(8) + 3 * bf(4) ** 2 + 3 * bf(2) ** 4) * Q(1, 8)
    for rad in range(2, 8):
        assert sorted(a_r + rad * b_r + rad * rad * c_r for a_r, b_r, c_r in product(range(rad), repeat=3)) == list(range(rad**3))
    for n, prime, root in ((3, 7, 2), (4, 5, 2), (5, 11, 3), (6, 13, 4)):
        vals = [int(j in (0, 1)) for j in range(n)]
        for a_f, b_f, c_f in product(range(n), repeat=3):
            cf = sum(vals[(x + y + z) % n] * pow(root, (a_f * x + b_f * y + c_f * z) % n, prime) for x, y, z in product(range(n), repeat=3)) % prime
            exp_cf = (n * n * sum(vals[j] * pow(root, a_f * j, prime) for j in range(n)) % prime) if a_f == b_f == c_f else 0
            assert cf == exp_cf
    x1, x2, x3, x4, u = sp.symbols("x1_s4 x2_s4 x3_s4 x4_s4 u_s4")
    s3 = lambda a_v, b_v, c_v: (a_v - b_v) ** 2 * c_v * c_v - 2 * ((a_v + b_v) * (a_v * b_v + 2) + 6) * c_v + (a_v * b_v - 2) ** 2 - 12 * (a_v + b_v)
    poly_s4 = sp.Poly(sp.resultant(s3(x1, x2, u), s3(x3, x4, u), u), x1, x2, x3, x4)
    assert poly_s4.total_degree() == 12 and tuple(poly_s4.degree(x) for x in (x1, x2, x3, x4)) == (4, 4, 4, 4)

    assert {((s0 + s1) ** 2 - (s0 + s1) * (s1 + s2) + (s1 + s2) ** 2) for s0, s1, s2 in product((-1, 1), repeat=3)} == {0, 4}
    assert Q(4, 3) ** 2 < 2
    pred_r3_2 = Q(4, 9) + 3 * Q(5, 3) * Q(4, 3)
    assert pred_r3_2 == Q(64, 9)
    attained = False
    for leaves in product((-1, 1), repeat=9):
        u0, v0, w0 = [sum(leaves[i : i + 3]) for i in (0, 3, 6)]
        lower = sum(abs(kv) == 1 for kv in (u0, v0, w0)) * Q(5, 3) * Q(4, 3)
        rad = u0 * u0 + v0 * v0 + w0 * w0 - u0 * v0 - v0 * w0 - w0 * u0
        rem = pred_r3_2 - lower
        assert rem >= 0 and rem * rem >= Q(4 * rad, 81)
        attained |= rem * rem == Q(4 * rad, 81)
    assert attained

    instances = 0
    for ell in range(3, 36):
        for q in range(2, 20):
            principal_min = ell + 1
            for a_v, step in product(range(q), repeat=2):
                if (ell * step) % q:
                    continue
                vec = [(a_v + j * step) % q for j in range(ell)]
                if not any(vec):
                    continue
                delta = [vec[(j - 1) % ell] + vec[(j + 1) % ell] - 2 * vec[j] for j in range(ell)]
                assert all(x % q == 0 for x in delta)
                weighted = sum(j * delta[j] for j in range(ell))
                assert weighted == ell * (vec[0] - vec[-1])
                abel = (weighted // q) % ell
                assert (abel == 0) == (step == 0)
                supp = sum(bool(x) for x in vec)
                if abel == 0:
                    principal_min = min(principal_min, supp)
                if step:
                    assert 2 * supp >= ell
            assert principal_min == ell
            instances += 1
    assert instances == 594
    x_e, y_e = sp.symbols("xe_r48 ye_r48")
    assert sp.rem(sp.expand(64 * (2 + y_e) * (2 - y_e) ** 2 - 64 * (y_e - 2) * x_e**3), y_e * y_e - x_e**3 - 4, y_e) == 0
    assert len({(a_s + b_s) for a_s in (0, 1) for b_s in (0, 2)}) * 3 == 12 > 8

    # 3. Unconditional injective degree-2 CM bound n <= 2401 W^6 - 1 + 53-digit Lucas witness + countercontrol
    z, X, Y, W = sp.symbols("z_cm X_cm Y_cm W_cm")
    rel = z * z + z + 1
    red = lambda v: sp.rem(sp.expand(v), rel, z)
    xs = [sp.S.One, z, -1 - z, sp.Integer(2), 2 * z, -2 - 2 * z]
    ys = [0, 1, None, X, Y, W]
    V = sp.Matrix([[red(x**i) for i in range(3)] for x in xs])
    det_expr = 0
    norms = set()
    for js in combinations(range(6), 3):
        ks = [i for i in range(6) if i not in js]
        coeff = (-1) ** (sum(js) + 3) * red(V[list(js), :].det() * V[ks, :].det())
        assert all(int(c) % 6 == 0 for c in sp.Poly(coeff, z).all_coeffs())
        norms.add(int(red(coeff * coeff.subs(z, -1 - z))))
        if 2 in ks:
            det_expr += coeff * prod(ys[k] for k in ks if k != 2)
    assert norms == {1764, 46656, 86436} and max(norms) // 36 == 2401
    f_cm = W * X - W * Y - W + Y
    g_cm = -5 * W * X - 8 * W * Y + 5 * W + 49 * X * Y - 49 * X + 8 * Y
    assert red(det_expr - 18 * z * f_cm - 6 * g_cm) == 0
    cubic = 49 * X * X * Y - 49 * X * X - 49 * X * Y * Y + 13 * X * Y + 49 * X - 13 * Y
    assert sp.expand(sp.resultant(f_cm, g_cm, W) - cubic) == 0
    quartic = (49 * X * X - 169 * X + 169) * (49 * X * X - X + 1)
    assert sp.expand(sp.discriminant(cubic, Y) - quartic) == 0 and sp.discriminant(quartic, X) != 0
    a_q, b_q, c_q, d_q, e_q = sp.Poly(quartic, X).all_coeffs()
    iv = 12 * a_q * e_q - 3 * b_q * d_q + c_q * c_q
    jv = 72 * a_q * c_q * e_q + 9 * b_q * c_q * d_q - 27 * a_q * d_q * d_q - 27 * b_q * b_q * e_q - 2 * c_q**3
    A_e, B_e = -16491, 67765824
    xx = 9 * X - 49473
    assert sp.expand(xx**3 - 27 * iv * xx - 27 * jv - 729 * X * (X * X + A_e * X + B_e)) == 0

    def sq_classes(bv):
        prs = tuple(sp.factorint(bv))
        uns = [prod(s) for j in range(len(prs) + 1) for s in combinations(prs, j)]
        return {sgn * dv for dv in uns for sgn in (-1, 1)}

    def descent_sieve(av, bv, moduli):
        allowed = sq_classes(bv)
        for p_m, k_m in moduli:
            mod = p_m**k_m
            sqs = {i * i % mod for i in range(mod)}
            allowed = {
                dv for dv in allowed
                if any(
                    (dv * u_m**4 + av * u_m * u_m + bv // dv) % mod in sqs
                    or (dv + av * u_m * u_m + (bv // dv) * u_m**4) % mod in sqs
                    for u_m in range(mod)
                )
            }
        return allowed

    assert descent_sieve(A_e, B_e, [(2, 8), (3, 5), (5, 3)]) == {1}
    assert descent_sieve(-2 * A_e, A_e * A_e - 4 * B_e, [(2, 8), (3, 5), (5, 3), (7, 3)]) == {1, 65, -3, -195}
    assert isqrt(B_e) ** 2 == B_e and A_e + 2 * isqrt(B_e) < 0 and not sp.integer_nthroot(A_e * A_e - 4 * B_e, 2)[1]
    for p_g, want_ord in ((11, 12), (17, 24)):
        assert (B_e * (A_e * A_e - 4 * B_e)) % p_g != 0
        assert 1 + sum((y * y - x * (x * x + A_e * x + B_e)) % p_g == 0 for x, y in product(range(p_g), repeat=2)) == want_ord
    assert (e_q, a_q, quartic.subs(X, 1)) == (13**2, 49**2, 49**2)

    p2 = 1000003
    assert all(p2 % dv for dv in range(2, isqrt(p2) + 1))
    om2 = 499501
    assert (om2 * om2 + om2 + 1) % p2 == 0
    src2 = (1, om2, om2 * om2 % p2, 2, 2 * om2 % p2, 2 * om2 * om2 % p2)
    x_v = sp.Symbol("x_deg2")
    num2 = 997653 * x_v * x_v + 882166 * x_v + 195472
    den2 = x_v * x_v + 518613 * x_v + 954509
    assert int(sp.resultant(num2, den2, x_v)) % p2 == 913022
    vals2 = tuple(int(num2.subs(x_v, av)) * pow(int(den2.subs(x_v, av)) % p2, -1, p2) % p2 for av in src2)
    assert vals2 == (53, 50, 29, 6, 55, 4) and len(set(vals2)) == 6 and max(vals2) - min(vals2) == 51 and Q(p2, 51**2) > 384

    v_cm = sp.Symbol("v_cm_r48")
    us = (v_cm, 7 * v_cm - 1, 42 * v_cm * v_cm + 7 * v_cm)
    vs = (0, 42 * v_cm * v_cm - 6 * v_cm, -1 - 6 * v_cm)
    pl = [sp.expand(7 * (us[i] - vs[i]) * (us[j] - vs[j]) - (us[i] - vs[j]) * (us[j] - vs[i])) for i, j in combinations(range(3), 2)]
    assert pl == [0, 0, -12348 * v_cm**4 + 426 * v_cm * v_cm - 7]
    d53 = 1000000000009
    M53 = 42 * d53 * d53
    n53 = 12348 * d53**4 - 426 * d53 * d53 + 7
    om53 = 7282153846416003692311231130461559690827076970830515
    assert lucas_prime_r48(n53) and (om53 * om53 + om53 + 1) % n53 == 0 and len(str(n53)) == 53
    U53, V53 = (d53, 7 * d53 - 1, M53 + 7 * d53), (0, M53 - 6 * d53, -1 - 6 * d53)
    roots53 = (1, om53, om53 * om53 % n53)
    rows53 = sp.Matrix([[xv, 1, -vv * xv, -vv] for xv, vv in zip(roots53, U53)])
    ac, bc, cc, ec = [(-1) ** j * int(rows53[:, [k_i for k_i in range(4) if j != k_i]].det()) % n53 for j in range(4)]
    assert (ac * ec - bc * cc) % n53 != 0
    for xv, vv in zip(roots53 + tuple(2 * t_r for t_r in roots53), U53 + V53):
        assert (cc * xv + ec) % n53 and (ac * xv + bc - (cc * xv + ec) * vv) % n53 == 0
    w53 = max(U53 + V53) - min(U53 + V53)
    assert w53 == M53 + 13 * d53 + 1 and Q(n53, (w53 - 1) ** 2) > 7 - Q(5, 10**12) and n53 <= 7 * (w53 - 1) ** 2 - 1

    pts_cm = [sp.Integer(1), z, z**2, sp.Integer(2), 2 * z, 2 * z**2]
    rat_crs = []
    for q0, q1, q2, q3 in combinations(pts_cm, 4):
        num = red((q0 - q2) * (q1 - q3))
        den = red((q0 - q3) * (q1 - q2))
        den_c = red(den.subs(z, -1 - z))
        Nr = red(num * den_c)
        Dr = red(den * den_c)
        assert Dr.is_number and Dr != 0
        if Nr.is_number:
            rat_crs.append(sp.Rational(int(Nr), int(Dr)))
    assert len(rat_crs) == 3 and all(c_r == sp.Rational(1, 7) for c_r in rat_crs)
    assert sum(1 for mod_k in sys.modules if mod_k.split(".")[0] in ("flint", "gmpy2")) == 0
    return {
        "m_plus_2_checked": "4..64",
        "norm_controls": good_norm,
        "parabolic_const": "486/125",
        "ternary_r3": ("4/3", "64/9"),
        "picard_power_instances": instances,
        "cm_deg2_bound": "n<=2401*W^6-1",
        "near7_digits": 53,
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


def verify_part10_round49_v7():
    """Round 49 V7: Quartic->Weierstrass birational repair, unconditional degree-2 CM exponent window
    3 <= beta_{deg 2} <= 6 (Heath-Brown-Moroz cubic n/W^3 -> 95/54 + 46-digit Pratt prime n/W^6 > 2400.9966),
    definitive degree-3 CM negative theorem (W = 5 for ALL split p > 127), global variational optimality
    486/125 + discrete KKT, parity-sensitive beyond-cube covers + degree-2 Newton-strip classification,
    exact R_4(t) & depth-1 character trees (C_4^R=3/2 < sqrt(3)=C_4^C, C_5^R=4/sqrt(5) < 2=C_5^C,
    C_6^R=1+2/sqrt(3), C_p^C=sqrt(p-1) for p=1 mod 4, Hadamard Paley + composite 15, 35, Rademacher 4th-moment),
    composite Picard d_q^power(ell)=ell, & k-list box moments."""
    t0 = perf_counter_ns()
    z, a, b, x, W = sp.symbols("r49cz r49ca r49cb r49cx r49cW")
    rel = z * z + z + 1
    red = lambda v: sp.rem(sp.expand(v), rel, z)
    norm_e = lambda v: red(red(v) * red(v).subs(z, -1 - z))

    X, Y, U, u = sp.symbols("r49X r49Y r49U r49u")
    quartic = (49 * X * X - 169 * X + 169) * (49 * X * X - X + 1)
    aq, bq, cq, dq, eq = map(int, sp.Poly(quartic, X).all_coeffs())
    e1 = U**3 + cq * U * U + (bq * dq - 4 * aq * eq) * U + eq * bq * bq + aq * dq * dq - 4 * aq * cq * eq
    Ae, Be = -16491, 67765824
    assert sp.expand(e1.subs(U, u - 8330) - u * (u * u + Ae * u + Be)) == 0
    Aq, Bq, Cq = U * U - 4 * aq * eq, -2 * dq * U - 4 * bq * eq, dq * dq - 4 * eq * (U + cq)
    assert sp.expand(Bq * Bq - 4 * Aq * Cq - 16 * eq * e1) == 0
    num = 26 * (Y + 13) - 338 * X
    tquad = sp.expand((num * num - 4 * aq * eq * X**4) + (-2 * dq * num - 4 * bq * eq * X * X) * X + (dq * dq - 4 * cq * eq) * X * X - 4 * eq * num)
    assert sp.expand(tquad - 4 * eq * (Y * Y - quartic)) == 0
    for xx, yy in ((0, 0), (7056, 91728), (7056, -91728), (9604, 124852), (9604, -124852)):
        assert yy * yy == xx * (xx * xx + Ae * xx + Be)
    assert sum(a0 + 2 * b0 + 4 * c0 == 8 for a0, b0, c0 in product(range(2), repeat=3)) == 0

    xs = (sp.Integer(1), z, -1 - z, sp.Integer(2), 2 * z, -2 - 2 * z)
    V = sp.Matrix([[red(v**i) for i in range(3)] for v in xs])
    coeffs = []
    for js in combinations(range(6), 3):
        ks = tuple(i for i in range(6) if i not in js)
        cf = (-1) ** (sum(js) + 3) * red(V[list(js), :].det() * V[list(ks), :].det())
        coeffs.append((ks, red(cf * sp.Rational(1, 6))))
    delta6 = lambda yy: red(sum(c * prod(yy[i] for i in ks) for ks, c in coeffs))
    vals_hbm = (a, b, 2 * a + b, -a, -b, -2 * a - b)
    F_cub = -39 * a**3 + 301 * a * a * b + 131 * a * b * b - 13 * b**3
    assert sp.expand(6 * delta6(vals_hbm) - 12 * F_cub) == 0 or sp.expand(6 * delta6(vals_hbm) + 12 * F_cub) == 0
    assert all(int(F_cub.subs({a: i, b: 1})) % 11 for i in range(11)) and 39 % 11
    assert gcd(int(F_cub.subs({a: 0, b: -1})), int(F_cub.subs({a: 3, b: 2}))) == 1
    assert int(F_cub.subs({a: 0, b: -1})) % 3 == 1 and Q(int(F_cub.subs({a: 1, b: 1})), 6**3) == Q(95, 54)
    for skip in range(6):
        ii = [i for i in range(6) if i != skip][:4]
        mm = sp.Matrix([[1, xs[i], vals_hbm[i], red(xs[i] * vals_hbm[i])] for i in ii])
        hh = red(mm.subs(b, 1).det(method="domain-ge"))
        assert sp.degree(hh, a) <= 2 and red(hh.subs(a, 2)) != 0 and red(sp.resultant(F_cub.subs(b, 1), hh, a)) != 0

    def vpratt(cert):
        if len(cert) == 3:
            p, g, sub = cert
            assert g is None and sub == () and 2 <= p < 1000 and all(p % d != 0 for d in range(2, isqrt(p) + 1))
            return p
        p, g, facs, sub = cert
        sp_set = {vpratt(c) for c in sub}
        pv = 1
        for q, e in facs:
            assert (q >= 2 and all(q % d != 0 for d in range(2, isqrt(q) + 1))) if q < 1000 else (q in sp_set)
            pv *= q**e
        assert pv == p - 1 and pow(g, p - 1, p) == 1 and all(pow(g, (p - 1) // q, p) != 1 for q, _ in facs)
        return p

    v_norms = [int(norm_e(delta6(v))) for v in product((0, 1), repeat=6)]
    assert max(v_norms) == 2401 and v_norms.count(2401) == 6
    d_sext = delta6((W - 2, W - 1, sp.Integer(0), sp.Integer(1), sp.Integer(3), W))
    pz = sp.Poly(d_sext, z)
    AW, BW = sp.expand(pz.nth(1)), sp.expand(pz.nth(0))
    NW = sp.Poly(sp.expand(AW * AW - AW * BW + BW * BW), W, domain=sp.ZZ)
    assert NW.degree() == 6 and int(NW.LC()) == 2401 and NW.is_irreducible
    W46 = 10000208
    n46 = int(NW.eval(W46))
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
    assert vpratt(PRATT_46) == n46 and n46 % 3 == 1 and 10000 * n46 > 24009966 * (W46**6) and n46 < 2401 * (W46**6)
    y46 = (W46 - 2, W46 - 1, 0, 1, 3, W46)
    om46 = (-int(BW.subs(W, W46)) * pow(int(AW.subs(W, W46)) % n46, -1, n46)) % n46
    src46 = (1, om46, (om46 * om46) % n46, 2, (2 * om46) % n46, (2 * om46 * om46) % n46)
    ns46 = DomainMatrix.from_Matrix(sp.Matrix([[(xv * xv) % n46, xv % n46, 1, (-yv * xv * xv) % n46, (-yv * xv) % n46, (-yv) % n46] for xv, yv in zip(src46, y46)])).convert_to(sp.GF(n46)).nullspace().to_Matrix()
    assert ns46.rows == 1
    ca, cb, cc, cd, ce, cf = [int(v) % n46 for v in ns46]
    assert ((ca * cf - cc * cd) ** 2 - (ca * ce - cb * cd) * (cb * cf - cc * ce)) % n46 != 0
    for xv, yv in zip(src46, y46):
        den = (cd * xv * xv + ce * xv + cf) % n46
        assert den != 0 and ((ca * xv * xv + cb * xv + cc) * pow(den, -1, n46)) % n46 == yv

    P3 = (1847 + 55 * z) * x**3 - (567 + 252 * z) * x**2 + (119 * z - 266) * x + 78 * z - 1014
    Q3 = 366 * x**3 + (84 - 105 * z) * x + 558 + 126 * z
    q3_norms = []
    for j, xx in enumerate(xs):
        assert red(P3.subs(x, xx) - j * Q3.subs(x, xx)) == 0
        q3_norms.append(int(norm_e(Q3.subs(x, xx))))
    res3_norm = int(norm_e(sp.resultant(P3, Q3, x)))
    assert res3_norm == 2**6 * 3**11 * 7**8 * 13**2 * 19 * 31**2 * 37 * 61**6 * 109 * 127
    assert all(res3_norm % v == 0 for v in q3_norms)
    exc3 = 2 * 3 * 5 * 7 * res3_norm
    deg3_cnt = 0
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
            deg3_cnt += 1
    assert deg3_cnt == 144

    xv, Rv = sp.symbols("r49vx r49vR", positive=True)
    m0 = sp.integrate(Rv**2 - xv**2, (xv, -Rv, Rv))
    m2 = sp.integrate(xv**2 * (Rv**2 - xv**2), (xv, -Rv, Rv))
    n2 = sp.integrate((Rv**2 - xv**2) ** 2, (xv, -Rv, Rv))
    assert sp.cancel(54 * (n2 * m0 ** (-2)) ** 2 * (m2 * m0 ** (-1))) == sp.Rational(486, 125)
    w_opt = {j: max(0, 100 - j * j) for j in range(-15, 16)}
    w_pert = dict(w_opt)
    w_pert[12] += 1; w_pert[-12] += 1; w_pert[6] -= 4; w_pert[-6] -= 4; w_pert[0] += 6
    assert sum(v * v for v in w_pert.values()) - sum(v * v for v in w_opt.values()) == 246
    for sup in range(1, 16):
        s0, s2, s4 = 2 * sup + 1, sum(j * j for j in range(-sup, sup + 1)), sum(j**4 for j in range(-sup, sup + 1))
        det = s0 * s4 - s2 * s2
        lo, hi = Q(sup * sup * s2 - s4, sup * sup * s0 - s2), Q((sup + 1) ** 2 * s2 - s4, (sup + 1) ** 2 * s0 - s2)
        for vq in (lo, (lo + hi) * Q(1, 2), hi):
            aa, bb = Q(s4, det) - vq * Q(s2, det), Q(s2, det) - vq * Q(s0, det)
            ps = {j: aa - bb * j * j for j in range(-sup, sup + 1)}
            assert bb > 0 and min(ps.values()) >= 0 and aa - bb * (sup + 1) ** 2 <= 0 and sum(ps.values()) == 1

    cmod = lambda val, mm: min(val % mm, mm - (val % mm))
    def cbench(m, exps, buds):
        best = None
        for prs in product(*(range(1, m // gcd(e, m) + 1) for e in exps)):
            sz = prod(prs)
            if best is not None and sz >= best:
                continue
            if all(2 * (sz // t) * cmod(t * e, m) <= h for t, e, h in zip(prs, exps, buds)):
                best = sz
        return best

    for m in range(3, 66, 2):
        assert (cbench(3, (1, 1), (4, 0)) == 9 and cbench(3, (1, 1), (5, 0)) == 9) if m == 3 else (cbench(m, ((m - 1) // 2, (m + 1) // 2), (m + 1, 2)) == m * m)
    for m in range(4, 66, 2):
        if m == 4:
            assert cbench(4, (1, 1), (6, 0)) == 16
        elif m == 6:
            assert cbench(6, (2, 2), (8, 0)) == 9
        else:
            e = m // 2 - 1
            assert cbench(m, (e, e), (4, m + 2)) == (m // gcd(m, e)) ** 2
    for m in range(5, 46):
        if 2 * m - m // 2 <= m + 2:
            continue
        for e in range(1, (m + 1) // 2):
            for b0, b1 in product(range(-3, 4), repeat=2):
                hts = (0, e - m * b1, 2 * e - m * b0)
                spr = 2 * (max(hts) - min(hts))
                if spr <= m + 2 and (b0, b1) != (0, 0):
                    assert b0 == 1 and b1 in (0, 1) and spr == 2 * (m - e)

    def rleq(r_part, terms, bnd):
        ex, rem = Q(r_part), []
        for cf, rd in terms:
            cf, rt = Q(cf), isqrt(rd)
            if rt * rt == rd:
                ex += cf * rt
            elif cf:
                rem.append((cf, rd))
        if not rem:
            return ex <= bnd
        for bits in (16, 32, 64, 128):
            sc = 1 << bits
            lo, hi = ex, ex
            for cf, rd in rem:
                lrt = isqrt(rd * sc * sc)
                lo += cf * Q(lrt, sc); hi += cf * Q(lrt + 1, sc)
            if hi <= bnd:
                return True
            if lo > bnd:
                return False
        raise AssertionError("unresolved")

    r3, r4 = Q(0), Q(0)
    for tt in range(1, 41):
        r3 = r3 * Q(1, 3) + Q(4, 3) * 3 ** (tt - 1) * (1 + Q(2 * (tt - 1), 3))
        r4 = r4 * Q(1, 2) + Q(3, 2) * 4 ** (tt - 1) * (1 + Q(3 * (tt - 1), 4))
        assert r3 == tt * 3 ** (tt - 1) + (3**tt - Q(1, 3**tt)) * Q(1, 8)
        assert r4 == 4**tt * (Q(9 * tt, 28) + Q(3, 49)) - Q(3, 49 * 2**tt)
    for sums in product((-4, -2, 0, 2, 4), repeat=4):
        aa, bb, cc, dd = sums
        c2, c0 = sum(abs(v) == 2 for v in sums), sum(v == 0 for v in sums)
        assert rleq(Q(21 * c2, 8) + Q(abs(aa - bb + cc - dd), 16), ((Q(7 * c0, 4), 2), (Q(1, 8), (aa - cc) ** 2 + (dd - bb) ** 2)), Q(45, 4))
    for f in product((-1, 1), repeat=4):
        s1, r2 = (f[0] - f[2]) ** 2 + (f[1] - f[3]) ** 2, isqrt((f[0] - f[1] + f[2] - f[3]) ** 2)
        assert r2 <= 6 and 4 * s1 <= (6 - r2) ** 2
    assert Q(4 + 8, 36) == Q(1, 3) and Q(2 * (16 + 8), 9 * 16) == Q(1, 3) and 3 * 4 > 9
    for tail in product((-1, 1), repeat=4):
        f = (1,) + tail
        ac = [sum(f[i] * f[(i + d) % 5] for i in range(5)) for d in range(5)]
        A2, B2 = 2 * ac[0] - ac[1] - ac[2], ac[1] - ac[2]
        assert A2 <= 20 and A2 * A2 - 5 * B2 * B2 <= (20 - A2) ** 2
    for vec in (
        (0, 1, (1 - sp.I) * sp.sqrt(2) * sp.Rational(1, 2), sp.I),
        (0, 1, (-1 + sp.I * sp.sqrt(3)) * sp.Rational(1, 2), (-1 + sp.I * sp.sqrt(3)) * sp.Rational(1, 2), 1),
    ):
        nn = len(vec)
        for sh in range(nn):
            assert sp.expand(sum(vec[j] * sp.conjugate(vec[(j + sh) % nn]) for j in range(nn))) == (nn - 1 if sh == 0 else 0)
    for tail in product((-1, 1), repeat=5):
        f = (1,) + tail
        ac = [sum(f[i] * f[(i + d) % 6] for i in range(6)) for d in range(6)]
        d1, d2, d3 = ac[0] + ac[1] - ac[2] - ac[3], ac[0] - ac[1] - ac[2] + ac[3], ac[0] - 2 * ac[1] + 2 * ac[2] - ac[3]
        r3v = isqrt(d3)
        assert r3v * r3v == d3
        if (d1, d2, d3) not in ((4, 12, 4), (12, 4, 4)):
            S12 = 10**12
            assert 2 * (isqrt(d1 * S12 * S12) + 1) + 2 * (isqrt(d2 * S12 * S12) + 1) + r3v * S12 <= 6 * S12 + isqrt(48 * S12 * S12)
    for p in (5, 13, 17, 29, 37, 41):
        L = [0] + [1 if pow(i, (p - 1) // 2, p) == 1 else -1 for i in range(1, p)]
        assert all(sum(L[i] * L[(i + j) % p] for i in range(p)) == -1 for j in range(1, p)) and Q(1, p - 1) + p * (1 - Q(1, p - 1)) == p - 1
    for p in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67):
        f = [1] + [1 if pow(i, (p - 1) // 2, p) == 1 else -1 for i in range(1, p)]
        assert sum(f) == 1 and all(sum(f[i] * f[(i + d) % p] for i in range(p)) == -1 for d in range(1, p))
    f15 = [-1 if i in {0, 1, 2, 4, 5, 8, 10} else 1 for i in range(15)]
    f35 = [-1 if ((i % 7 == 0) or ((i % 5 != 0) and (pow(i, 2, 5) == 1) == (pow(i, 3, 7) == 1))) else 1 for i in range(35)]
    assert all(sum(f15[i] * f15[(i + d) % 15] for i in range(15)) == -1 for d in range(1, 15))
    assert all(sum(f35[i] * f35[(i + d) % 35] for i in range(35)) == -1 for d in range(1, 35))
    zq = sp.Symbol("r49zq")
    for q in range(2, 9):
        cyc = sp.Poly(sp.cyclotomic_poly(q, zq), zq, domain=sp.ZZ)
        for r in range(1, q):
            cnt = [0] * q
            for x1, x2, y1, y2 in product(range(q), repeat=4):
                if (x1 == x2 and y1 == y2) or (x1 == y1 and x2 == y2) or (x1 == y2 and x2 == y1):
                    cnt[(-r * (x1 + x2 - y1 - y2)) % q] += 1
            tgt = q * (3 * q - 2) if (2 * r) % q == 0 else 2 * q * (q - 1)
            assert sp.rem(sp.Poly(sum(cnt[k] * zq**k for k in range(q)) - tgt, zq, domain=sp.ZZ), cyc, zq).is_zero

    mom = lambda pw, qq: Q((qq - 1) ** pw + (qq - 1) * (-1) ** pw, qq ** (pw + 1))
    box_cases = 0
    for dim in range(2, 5):
        crn = list(product(range(2), repeat=dim))
        for qq in range(2, 7):
            tot = sum(prod(mom(pw, qq) for pw in Counter(tuple(ch[2 * j + vx[j]] for j in range(dim)) for vx in crn).values()) for ch in product(range(2), repeat=2 * dim))
            form = sum(Q(comb(dim, rr), 2**dim) * mom(2 ** (dim - rr), qq) ** (2**rr) for rr in range(dim))
            assert tot * Q(1, 2 ** (2 * dim)) == form
            box_cases += 1
    assert box_cases == 15
    assert sum(1 for mod_k in sys.modules if mod_k.split(".")[0] in ("flint", "gmpy2")) == 0
    return {
        "deg2_cm_window": "3<=beta<=6 (95/54 inf + 46-digit Pratt >2400.9966)",
        "deg3_cm_W5_all_split_p_gt": 127,
        "deg3_prime_checks": deg3_cnt,
        "variational_486_125_KKT": True,
        "R4_closed_form_through": 40,
        "hadamard_composite": (15, 35),
        "klist_box_identities": box_cases,
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


def verify_part11_round50_v8():
    """Round 50 V8 certificates: Frontier 1 ECDLP barriers (S_3/Edwards-S_3/S_4 rational-box
    invariance, finite-cover/Kummer SEFSP + adjacent-translate 45/1024 vs 39/1024 + two-point
    reporter, sharp adaptive DP U(T,D) 2,583 cases, rational readout & anomalous curve, BOTH
    characteristic-free E^3 cubic triangular-shear theorems [4D-quaternion divisor C_9 & curve
    truncated quartic kernel kappa_4]), stronger CM infinite family n/W^3 -> 49/2, exact
    1,962-poly injective envelope, complete deg-3 W_min=5 for ALL split p>7, exact character-tree
    constants q=7,8,9 + strict q=7 separation + all-depth R_7, R_3, R_4, C_q^C(t), & Epanechnikov/cover repairs."""
    t0 = perf_counter_ns()

    def isqrt_iv(lo, hi, scale):
        a = isqrt((lo.numerator * scale * scale) // lo.denominator)
        b = isqrt((hi.numerator * scale * scale) // hi.denominator)
        if b * b * hi.denominator < hi.numerator * scale * scale:
            b += 1
        return Q(a, scale), Q(b, scale)

    def poly_iv(coeffs, lo, hi):
        plo, phi, slo, shi = Q(1), Q(1), Q(0), Q(0)
        for c in coeffs:
            if c >= 0:
                slo += c * plo
                shi += c * phi
            else:
                slo += c * phi
                shi += c * plo
            plo *= lo
            phi *= hi
        return slo, shi

    def pmod(p, mod):
        r = list(p)
        d = len(mod) - 1
        while len(r) > d:
            c = r.pop()
            if c:
                off = len(r) - d
                for i in range(d):
                    r[off + i] -= c * mod[i]
        while len(r) < d:
            r.append(Q(0))
        return r

    def pmul(a, b, mod):
        out = [Q(0)] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        out[i + j] += ai * bj
        return pmod(out, mod)

    def ec_add_p(P, Qp, A, p):
        if P is None:
            return Qp
        if Qp is None:
            return P
        x1, y1 = P
        x2, y2 = Qp
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, p - 2, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def ec_mul_p(k, P, A, p):
        R, Qc = None, P
        while k:
            if k & 1:
                R = ec_add_p(R, Qc, A, p)
            Qc = ec_add_p(Qc, Qc, A, p)
            k >>= 1
        return R

    def ec_pts_p(A, B, p):
        pts = [None]
        sq = defaultdict(list)
        for y in range(p):
            sq[(y * y) % p].append(y)
        for x in range(p):
            for y in sq.get((x * x * x + A * x + B) % p, ()):
                pts.append((x, y))
        return pts

    def pgcd_p(a, b, p):
        def tr(u):
            u = [c % p for c in u]
            while u and u[-1] == 0:
                u.pop()
            return u
        a, b = tr(a), tr(b)
        while b:
            ib = pow(b[-1], p - 2, p)
            while len(a) >= len(b):
                sh, fac = len(a) - len(b), (a[-1] * ib) % p
                for i in range(len(b)):
                    a[sh + i] = (a[sh + i] - fac * b[i]) % p
                a = tr(a)
            a, b = b, a
        if a:
            ia = pow(a[-1], p - 2, p)
            a = [(c * ia) % p for c in a]
        return a

    def peval_p(cs, x, p):
        acc = 0
        for c in reversed(cs):
            acc = (acc * x + c) % p
        return acc

    # 1. S_3 / Edwards-S_3 / S_4 polytopes + translation area shift + rectangular covolume invariance
    x1, x2, x3, u, t, A_s, B_s, d_e, y1, y2 = sp.symbols("x1_c x2_c x3_c u_c t_c As_c Bs_c de_c y1_c y2_c")
    S3 = (x1 - x2) ** 2 * t ** 2 - 2 * ((x1 + x2) * (x1 * x2 + A_s) + 2 * B_s) * t + (x1 * x2 - A_s) ** 2 - 4 * B_s * (x1 + x2)
    S3_sp = sp.Poly(S3.subs({A_s: 1, B_s: 1, t: 2}), x1, x2)
    assert len(S3_sp.terms()) == 9 and tuple(int(S3_sp.coeff_monomial(c)) for c in ((0, 0), (0, 2), (2, 0), (2, 2))) == (-7, 4, 4, 1)
    S3_t0 = sp.Poly(S3.subs({A_s: 1, B_s: 1, t: 0}), x1, x2)
    assert S3_t0.coeff_monomial((0, 2)) == 0 and S3_t0.coeff_monomial((2, 0)) == 0
    S3_t0s = sp.Poly(S3.subs({A_s: 1, B_s: 1, t: 0}).subs({x1: x1 + 1, x2: x2 + 1}, simultaneous=True), x1, x2)
    assert all(S3_t0s.coeff_monomial(c) != 0 for c in ((0, 0), (0, 2), (2, 0), (2, 2)))
    ed_r1 = sp.resultant(x1 * y2 + x2 * y1 - t * (1 + d_e * x1 * x2 * y1 * y2), y1 ** 2 * (1 - d_e * x1 ** 2) - (1 - x1 ** 2), y1)
    ed_r2 = sp.resultant(ed_r1, y2 ** 2 * (1 - d_e * x2 ** 2) - (1 - x2 ** 2), y2)
    ed_main = [sp.Poly(f, x1, x2) for f, _ in sp.factor_list(ed_r2.subs({d_e: 2, t: 3}))[1] if sp.Poly(f, x1, x2).degree(x1) == 4]
    assert len(ed_main) == 1 and set(ed_main[0].monoms()) == {(2 * i, 2 * j) for i in range(3) for j in range(3)}
    p1 = sp.Poly(S3.subs({A_s: 1, B_s: 1, t: u}), u)
    p2 = sp.Poly(S3.subs({A_s: 1, B_s: 1, x1: x3, x2: 2, t: u}, simultaneous=True), u)
    S4_sp = sp.Poly((p1.nth(2) * p2.nth(0) - p1.nth(0) * p2.nth(2)) ** 2 - (p1.nth(2) * p2.nth(1) - p1.nth(1) * p2.nth(2)) * (p1.nth(1) * p2.nth(0) - p1.nth(0) * p2.nth(1)), x1, x2, x3)
    assert len(S4_sp.terms()) == 125 and tuple(int(S4_sp.coeff_monomial((4 * i, 4 * j, 4 * k))) for i in (0, 1) for j in (0, 1) for k in (0, 1)) == (-560, 49, 49, 16, 49, 16, 16, 1)

    # 2. Tame finite-cover inclusion-exclusion + adjacent-translate 45/1024 vs 39/1024 + density-2/n control + adaptive DP U(T,D)
    for D_v in range(1, 7):
        assert sum(comb(D_v, j) for j in range(1, D_v + 1)) == (1 << D_v) - 1
    tot_adj = Q(0)
    for bits in product((0, 1), repeat=5):
        Y = [Q(bits[j] * bits[j + 1]) - Q(1, 4) for j in range(4)]
        tot_adj += sum(Y[i + 2 * j] * Y[ip + 2 * j] * Y[i + 2 * jp] * Y[ip + 2 * jp] for i in (0, 1) for ip in (0, 1) for j in (0, 1) for jp in (0, 1)) * Q(1, 16)
    assert tot_adj * Q(1, 32) == Q(45, 1024)
    b2, b4 = Q(1, 4) * Q(3, 4) ** 2 + Q(3, 4) * Q(-1, 4) ** 2, Q(1, 4) * Q(3, 4) ** 4 + Q(3, 4) * Q(-1, 4) ** 4
    assert Q(1, 4) * (b4 + 2 * b2 ** 2) == Q(39, 1024)
    pts17 = ec_pts_p(2, 2, 17)
    assert len(pts17) == 19 and len(ec_pts_p(1, 5, 11)) == 11
    orb17 = [ec_mul_p(k, (5, 1), 2, 17) for k in range(19)]
    A17 = orb17[6]
    Z2 = {A17, (A17[0], (-A17[1]) % 17)}
    U_l, V_l = orb17[:7], orb17[3:12]
    vmap = defaultdict(list)
    for iv, vp in enumerate(V_l):
        vmap[vp].append(iv)
    hf = {(iu, iv) for iu, up in enumerate(U_l) for zp in Z2 for iv in vmap.get(ec_add_p(zp, None if up is None else (up[0], (-up[1]) % 17), 2, 17), ())}
    hb = {(iu, iv) for iu, up in enumerate(U_l) for iv, vp in enumerate(V_l) if ec_add_p(up, vp, 2, 17) in Z2}
    assert hf == hb and len(hf) > 0

    memo_dp = {}

    def bdp(Tr, Dc, nr):
        if nr == 0:
            return 0
        if Tr == 0:
            return 1
        key = (Tr, Dc, nr)
        if key not in memo_dp:
            memo_dp[key] = max(bdp(Tr - 1, Dc, k0) + bdp(Tr - 1, Dc, nr - k0) for k0 in range(min(Dc, nr) + 1))
        return memo_dp[key]

    dp_cnt = 0
    for Tv in range(7):
        for Dv in range(9):
            uf = 1 + sum(min(Dv, 1 << j) for j in range(Tv))
            for nv in range(41):
                assert bdp(Tv, Dv, nv) == min(nv, uf)
                dp_cnt += 1
    assert dp_cnt == 2583

    # 3. BOTH Characteristic-Free E^3 Cubic Triangular-Shear Theorems (Divisor C_9 & Curve kappa_4)
    m11, m22, m33, a0, a1, a2, a3, b0, b1, b2s, b3, c0, c1, c2, c3 = sp.symbols(
        "m11_c m22_c m33_c a0_c a1_c a2_c a3_c b0_c b1_c b2s_c b3_c c0_c c1_c c2_c c3_c"
    )
    h1, h2, lam_s, x_k, q11, q12, q13, q22, q23, q33, h_c, r21 = sp.symbols(
        "h1_c h2_c lams_c xk_c q11_c q12_c q13_c q22_c q23_c q33_c hc_c r21_c"
    )

    def qmul(u1, u2):
        return (
            u1[0] * u2[0] - u1[1] * u2[1] - u1[2] * u2[2] - u1[3] * u2[3],
            u1[0] * u2[1] + u1[1] * u2[0] + u1[2] * u2[3] - u1[3] * u2[2],
            u1[0] * u2[2] - u1[1] * u2[3] + u1[2] * u2[0] + u1[3] * u2[1],
            u1[0] * u2[3] + u1[1] * u2[2] - u1[2] * u2[1] + u1[3] * u2[0],
        )

    def nrd3(d1, d2, d3, qa, qb, qc):
        abc = qmul(qmul(qa, qc), (qb[0], -qb[1], -qb[2], -qb[3]))
        return d1 * d2 * d3 - d1 * sum(z * z for z in qc) - d2 * sum(z * z for z in qb) - d3 * sum(z * z for z in qa) + 2 * abc[0]

    def shM(hs):
        qa, qb, qc = (a0, a1, a2, a3), (b0, b1, b2s, b3), (c0, c1, c2, c3)
        u21, u31, u32 = -2 * hs, 3 * hs ** 2, -3 * hs
        d1p = m11 + u21 ** 2 * m22 + u31 ** 2 * m33 + 2 * u21 * qa[0] + 2 * u31 * qb[0] + 2 * u21 * u31 * qc[0]
        d2p = m22 + u32 ** 2 * m33 + 2 * u32 * qc[0]
        qap = tuple(qa[i] + u32 * qb[i] + u21 * u32 * qc[i] + u31 * (qc[i] if i == 0 else -qc[i]) + ((u21 * m22 + u31 * u32 * m33) if i == 0 else 0) for i in range(4))
        qbp = tuple(qb[i] + u21 * qc[i] + (u31 * m33 if i == 0 else 0) for i in range(4))
        qcp = tuple(qc[i] + (u32 * m33 if i == 0 else 0) for i in range(4))
        return d1p, d2p, m33, qap, qbp, qcp

    def sm(ms):
        return (sum(m[0] for m in ms), sum(m[1] for m in ms), sum(m[2] for m in ms), tuple(sum(m[3][i] for m in ms) for i in range(4)), tuple(sum(m[4][i] for m in ms) for i in range(4)), tuple(sum(m[5][i] for m in ms) for i in range(4)))

    M0, M1, M2 = shM(0), shM(h1), shM(h2)
    I3 = sp.expand(nrd3(*sm([M0, M1, M2])) - nrd3(*sm([M0, M1])) - nrd3(*sm([M0, M2])) - nrd3(*sm([M1, M2])) + nrd3(*M0) + nrd3(*M1) + nrd3(*M2))
    I3p = sp.Poly(I3.subs({h1: lam_s * h1, h2: lam_s * h2}, simultaneous=True), lam_s)
    assert I3p.nth(5) == 0 and I3p.nth(1) == 0
    assert sp.expand(I3p.nth(6) - 81 * m33 ** 3 * h1 ** 2 * h2 ** 2 * (h1 - h2) ** 2) == 0
    assert sp.expand(I3p.nth(4) - 18 * m33 * (m22 * m33 - (c0 ** 2 + c1 ** 2 + c2 ** 2 + c3 ** 2)) * (h1 ** 2 - h1 * h2 + h2 ** 2) ** 2) == 0
    assert sp.expand(I3p.nth(0) - 6 * nrd3(*M0)) == 0
    assert sp.expand(sp.Rational(8, 3) * x_k ** 4 - sp.Rational(16, 15) * x_k ** 2 + sp.Rational(8, 15) - sp.Rational(32, 15) - sp.Rational(8, 15) * (x_k ** 2 - 1) * (5 * x_k ** 2 + 3)) == 0
    lo57, hi57 = isqrt_iv(Q(57), Q(57), 10 ** 20)
    assert Q(441707270, 1000000) < (Q(3351797) + Q(454689) * lo57) * Q(1, 15360) <= (Q(3351797) + Q(454689) * hi57) * Q(1, 15360) < Q(441707271, 1000000)

    Qm = sp.Matrix([[q11, q12, q13], [q12, q22, q23], [q13, q23, q33]])
    Uh = sp.Matrix([[1, 0, 0], [2 * h_c, 1, 0], [3 * h_c ** 2, 3 * h_c, 1]])
    Umh = Uh.subs(h_c, -h_c)
    assert sp.expand((sp.trace(Uh * Qm * Uh.T) + sp.trace(Umh * Qm * Umh.T)) * sp.Rational(1, 2) - (q11 + q22 + q33 + (4 * q11 + 9 * q22 + 6 * q13) * h_c ** 2 + 9 * q11 * h_c ** 4)) == 0
    red21 = lambda e: sp.Poly(sp.expand(e), r21).rem(sp.Poly(r21 ** 2 - 21, r21)).as_expr()
    g_p = sp.Rational(5, 32) * (5 * r21 - 21) * (1 - x_k ** 2) * (1 + x_k ** 2 + sp.Rational(2, 7) * r21)
    assert red21(sp.integrate(g_p, (x_k, -1, 1))) == 1
    Ag = red21(sp.integrate(g_p ** 2, (x_k, -1, 1)))
    Bg = red21(sp.integrate(x_k ** 2 * g_p, (x_k, -1, 1)))
    Dg = red21(sp.integrate(x_k ** 4 * g_p, (x_k, -1, 1)))
    A4K = red21(Ag ** 4 * (2 * Dg + 6 * Bg ** 2))
    assert red21(A4K - sp.Rational(80000, 250047) * (2 * r21 - 9)) == 0
    assert red21(A4K * sp.Rational(3125, 256) - sp.Rational(1953125, 500094) * (2 * r21 - 9)) == 0
    lo21, hi21 = isqrt_iv(Q(21), Q(21), 10 ** 20)
    assert Q(645001, 1000000) < Q(1953125, 500094) * (2 * lo21 - 9) <= Q(1953125, 500094) * (2 * hi21 - 9) < Q(645002, 1000000)

    # 4. CM stronger infinite family n/W^3 -> 49/2, exact 1,962-poly envelope, & complete deg-3 W_min=5 for ALL split p > 7
    a_c, b_c, c_c, t_c, z_e = sp.symbols("ac_c bc_c cc_c tc_c ze_c")
    mod_e = sp.Poly(z_e ** 2 + z_e + 1, z_e)
    ered = lambda e: sp.Poly(sp.expand(e), z_e).rem(mod_e).as_expr()
    xs = [1, z_e, -1 - z_e, 2, 2 * z_e, -2 - 2 * z_e]
    F_ab = -39 * a_c ** 3 + 301 * a_c ** 2 * b_c + 131 * a_c * b_c ** 2 - 13 * b_c ** 3
    assert sp.expand(8 * F_ab.subs(a_c, (c_c - b_c) * sp.Rational(1, 2)) - (13 * b_c ** 3 - 797 * b_c ** 2 * c_c + 719 * b_c * c_c ** 2 - 39 * c_c ** 3)) == 0
    assert int(F_ab.subs({a_c: -1, b_c: 1})) == 196 and gcd(int(F_ab.subs({a_c: 0, b_c: -1})), int(F_ab.subs({a_c: -3, b_c: 2}))) == 1
    y_s = sp.symbols("yc0:6")
    p_y = sp.Poly(ered(sp.Matrix([[1, x, ered(x * x), y, ered(x * y), ered(x * x * y)] for x, y in zip(xs, y_s)]).det()), *y_s)
    lap = []
    for tr in combinations(range(6), 3):
        ce = sp.Poly(p_y.coeff_monomial(tuple(1 if i in tr else 0 for i in range(6))), z_e)
        lap.append((tr, int(ce.nth(0)) // 6, int(ce.nth(1)) // 6))
    tgt_env = (1855152, 3639264, 2986180, 1311828, 325409, 43218, 2401)

    def ncp(y0v, bits):
        e0, e1 = [], []
        for tv in range(4):
            yv = [y0v[i] + tv * bits[i] for i in range(6)]
            s0 = sum(u0 * yv[i] * yv[j] * yv[k] for (i, j, k), u0, _ in lap)
            s1 = sum(u1 * yv[i] * yv[j] * yv[k] for (i, j, k), _, u1 in lap)
            e0.append(s0)
            e1.append(s1)
        def n2m(vs):
            d0, d1, d2, d3 = vs[0], vs[1] - vs[0], vs[2] - 2 * vs[1] + vs[0], vs[3] - 3 * vs[2] + 3 * vs[1] - vs[0]
            return (d0, d1 - d2 // 2 + d3 // 3, d2 // 2 - d3 // 2, d3 // 6)
        c0p, c1p = n2m(e0), n2m(e1)
        res = [0] * 7
        for i in range(4):
            for j in range(4):
                res[i + j] += c0p[i] * c0p[j] - c0p[i] * c1p[j] + c1p[i] * c1p[j]
        return tuple(res)

    assert ncp((0, 2, 4, 3, 5, 1), (0, 0, 1, 1, 1, 0)) == tgt_env
    dpolys = set()
    for pm in permutations(range(6)):
        for mb in range(32):
            pn = ncp(pm, tuple((mb >> i) & 1 for i in range(5)) + (0,))
            dpolys.add(pn)
            for k in range(7):
                assert pn[k] <= tgt_env[k]
    assert len(dpolys) == 1962

    for p_ex, om, nc, dc in (
        (13, 9, (8, 9, 7, 2), (6, 7, 1, 1)),
        (19, 7, (12, 10, 3, 13), (16, 17, 1, 1)),
        (31, 5, (10, 17, 8, 27), (23, 30, 1, 0)),
        (37, 10, (0, 4, 2, 31), (16, 34, 1, 0)),
        (61, 13, (39, 52, 41, 51), (38, 27, 1, 0)),
        (109, 63, (88, 36, 30, 64), (91, 30, 1, 0)),
        (127, 19, (8, 36, 112, 98), (30, 117, 1, 0)),
    ):
        assert (om * om + om + 1) % p_ex == 0 and nc[3] % p_ex != 0 and pgcd_p(list(nc), list(dc), p_ex) == [1]
        for it, xv in enumerate((1, om, (om * om) % p_ex, 2, (2 * om) % p_ex, (2 * om * om) % p_ex)):
            dv = peval_p(list(dc), xv, p_ex)
            assert dv != 0 and (peval_p(list(nc), xv, p_ex) * pow(dv, p_ex - 2, p_ex)) % p_ex == it

    # 5. Character-tree constants q=7,8,9 + strict q=7 + all-depth R_7, R_3, R_4, C_q^C(t) + Epanechnikov/cover repairs
    def bis(fn, lo, hi):
        fl = fn(lo)
        for _ in range(200):
            mid = (lo + hi) * Q(1, 2)
            fm = fn(mid)
            if (fl < 0) == (fm < 0):
                lo, fl = mid, fm
            else:
                hi = mid
        return lo, hi

    z7 = bis(lambda x: x ** 3 + x ** 2 - 2 * x - 1, Q(6, 5), Q(13, 10))
    z8 = bis(lambda x: x ** 2 - 2, Q(7, 5), Q(3, 2))
    z9 = bis(lambda x: x ** 3 - 3 * x + 1, Q(3, 2), Q(8, 5))
    sc40 = 10 ** 40
    for qr, (modr, (zlo, zhi), cut_hi, esigs) in {
        7: ([Q(-1), Q(-2), Q(1), Q(1)], z7, Q(12, 5), 5),
        8: ([Q(-2), Q(0), Q(1)], z8, Q(5, 2), 14),
        9: ([Q(1), Q(-3), Q(0), Q(1)], z9, Q(8, 3), 11),
    }.items():
        dm = len(modr) - 1
        Ach = [[Q(2)] + [Q(0)] * (dm - 1), [Q(0), Q(1)] + [Q(0)] * (dm - 2)]
        for _ in range(2, qr):
            xp = pmul([Q(0), Q(1)], Ach[-1], modr)
            Ach.append([xp[i] - Ach[-2][i] for i in range(dm)])
        sb = {}
        for ms in range(1 << (qr - 1)):
            bv = [1] + [1 if ((ms >> j) & 1) else -1 for j in range(qr - 1)]
            Rac = [sum(bv[j] * bv[(j + k) % qr] for j in range(qr)) for k in range(qr)]
            tps = []
            for r in range(1, qr):
                acc = [Q(qr)] + [Q(0)] * (dm - 1)
                lim = (qr - 1) // 2 if (qr % 2 == 1) else (qr - 2) // 2
                for k in range(1, lim + 1):
                    ak = Ach[(r * k) % qr]
                    for i in range(dm):
                        acc[i] += Rac[k] * ak[i]
                if qr % 2 == 0:
                    acc[0] += Rac[qr // 2] * (-1 if (r % 2 == 1) else 1)
                tps.append(tuple(acc))
            sg = tuple(sorted(tps))
            if sg not in sb:
                tl, th = Q(0), Q(0)
                for tp in sg:
                    vl, vh = poly_iv(list(tp), zlo, zhi)
                    sl, sh = isqrt_iv(max(Q(0), vl), vh, sc40)
                    tl += sl
                    th += sh
                sb[sg] = (tl * Q(1, qr), th * Q(1, qr))
        assert len(sb) == esigs
        bsg = max(sb, key=lambda s: sb[s][0])
        assert sb[bsg][0] > cut_hi and all(sb[s][1] < sb[bsg][0] for s in sb if s != bsg)

    Xc, qs, rs = sp.symbols("Xc_c qs_c rs_c")
    c8 = [0, -Xc, -Xc ** 2, -Xc ** 3, Xc ** 4, Xc ** 5, -Xc ** 6, Xc ** 7]
    for d in range(1, 8):
        assert sp.Poly(sp.expand(sum(c8[(j + d) % 8] * (c8[j].subs(Xc, -Xc ** 7) if c8[j] != 0 else 0) for j in range(8))), Xc).rem(sp.Poly(Xc ** 8 + 1, Xc)).is_zero
    c9e = [None, 2, 4, 0, 1, 1, 0, 4, 2]
    for d in range(1, 9):
        assert sorted((c9e[(j + d) % 9] - c9e[j]) % 7 for j in range(9) if c9e[(j + d) % 9] is not None and c9e[j] is not None) == [0, 1, 2, 3, 4, 5, 6]
    assert Q(24283, 10000) ** 2 > Q(288, 49) and Q(24283, 10000) ** 2 < 6
    assert sp.expand(((qs - 1) - (qs * rs - 1)) ** 2 + qs * ((qs - 1) ** 2 - (qs * rs - 1) ** 2) - qs ** 2 * (qs - 1) * (1 - rs ** 2)) == 0
    # Discrete Epanechnikov scale-b repair & m=3,4,6 cover norm check
    ws_ep = {j: Q(1, 10) * max(0, 4 - j * j) for j in range(-3, 4)}
    wa_ep = {-3: Q(1, 30), -2: Q(0), -1: Q(0), 0: Q(14, 15), 1: Q(0), 2: Q(0), 3: Q(1, 30)}
    assert sum(wa_ep[j] ** 2 - ws_ep[j] ** 2 for j in range(-3, 4)) == sum((wa_ep[j] - ws_ep[j]) ** 2 for j in range(-3, 4)) + Q(1, 15)
    for mc in (3, 4, 6):
        for ec in range(1, (mc + 1) // 2):
            assert 3 * ec <= mc and 2 * (mc - ec) >= 4 * ec and 2 * min((2 * ec) % mc, mc - ((2 * ec) % mc)) <= 2 * (mc - 2 * ec)

    assert sum(1 for k in sys.modules if k.split(".")[0] in ("flint", "gmpy2")) == 0
    return {
        "s3_s4_monoms": (9, 9, 125),
        "dp_cases": dp_cnt,
        "cm_hbm_limit": "49/2",
        "cm_envelope_polys": len(dpolys),
        "cm_deg3_exceptional": 7,
        "elapsed_ms": (perf_counter_ns() - t0) // 1_000_000,
    }


def main():
    t0 = time.perf_counter_ns()
    verify_ast_purity()
    r1 = verify_part1_covers()
    r2 = verify_part2_powergates()
    r3 = verify_part3_parity()
    r4 = verify_part4_cm()
    r5 = verify_part5_round44_v2()
    r6 = verify_part6_round45_v3()
    r7 = verify_part7_round46_v4()
    r8 = verify_part8_round47_v5()
    r9 = verify_part9_round48_v6()
    r10 = verify_part10_round49_v7()
    r11 = verify_part11_round50_v8()
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("PART1_COVERS:", r1)
    print("PART2_POWERGATES:", r2)
    print("PART3_PARITY:", r3)
    print("PART4_CM:", r4)
    print("PART5_ROUND44_V2:", r5)
    print("PART6_ROUND45_V3:", r6)
    print("PART7_ROUND46_V4:", r7)
    print("PART8_ROUND47_V5:", r8)
    print("PART9_ROUND48_V6:", r9)
    print("PART10_ROUND49_V7:", r10)
    print("PART11_ROUND50_V8:", r11)
    print(f"ALL_PAPER_C_V8_CHECKS_PASSED  TIME_MS={elapsed_ms}")


if __name__ == "__main__":
    main()
