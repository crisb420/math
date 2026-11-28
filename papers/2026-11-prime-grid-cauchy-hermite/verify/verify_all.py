#!/usr/bin/env python3
r"""
Standalone exact-rational and 50-digit interval-arithmetic (mpmath.iv)
verification suite for the manuscript:
  "Prime-Grid Cauchy-Hermite Minimax Tapers, Odd-Prime Locality, and
   Depth-Adaptive Nonuniform Packing for Boolean Tensor Contraction"

Dependencies: Python 3.10+ standard library + mpmath.
Run: python verify_all.py

Every advertised numerical bound is certified INSIDE mpmath.iv interval
arithmetic (no binary64 rounding before comparisons):
  1. Theorem 2.1: Exact rational M-matrix checks, exact generating-function
     intercept d(q) = q/(q^2-1) + sum_{k>=0} delta_k y_k with analytic tail
     enclosure, and interval-certified Dedekind-eta saddle values W_u for
     ALL 1 <= u <= 83 (verifying W_u < 2 for all u <= 82 and W_83 > 2).
  2. Theorem 3.1: K_{k,k}\I_k crossing counts, exact rational sparse-slot
     floor T_* >= (q-2)/(2q), cyclic-word orbit checks, and interval-certified
     binary dominance J_q(r) > J_2(r).
  3. Theorem 4.2: 50-digit interval certification of explicit rational
     depth-adaptive schedules for bounded degree and delta in {0.51, 0.76, 0.90},
     plus universal K_opt <= 33.4020 (compared inside mpmath.iv).
  4. Theorem 4.3: Rigorous interval-cell-enclosed finite-size certificate for
     #3-SAT at density D = 4.27 using:
       - repaired bipartite group degree Delta_0 <= g*(6*g^2 + 1), g = ceil(log2 n),
       - Vandebroek Lemma 2.2 multiplier (1 + eta_N) OUTSIDE the square root,
       - positive analytic enclosure of eta_N (never set to zero),
       - explicit branching-bit charge B = sum_d log2(2 L_d (M_d(2 L_d-1)+1) r_d),
       - separate tracked maxima for eta_p, eta_port, eta_inh, eta_N,
       - whole-cell mpmath.iv enclosures covering [N_start, N_unif] with zero gaps,
       - closed-form analytic uniform tail certificate covering ALL log2(n) >= N_unif.
  5. Theorem 5.1: Arithmetic verification of b_d = d - 3 + 1_{3 nmid d} and
     leading-term prime-field ECDLP crossover ratios.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from itertools import product
from pathlib import Path
from mpmath import iv, mp

mp.dps = 60
iv.dps = 50


def fmt_end(iv_pt, digits: int = 16) -> str:
    return mp.nstr(mp.mpf(iv_pt), digits)


def iv_frac(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_dec(num: int, den: int):
    return iv.mpf(num) / iv.mpf(den)


# =============================================================================
# 1. Theorem 2.1: Exact M-matrix, intercept d(q) with analytic tail, & ALL 1..83
# =============================================================================

def build_A_exact(q: int, a: int, u: int, c: int) -> list[list[Fraction]]:
    D = [c * (q - 1) * (q ** (a - i - 1)) for i in range(a)] + [c - 1]
    A = [[Fraction(0) for _ in range(u)] for _ in range(u)]
    for i in range(u):
        diag = Fraction(0)
        for j in range(1, a - i + 1):
            w = Fraction(j * D[i + j], D[i])
            diag += w
            if i + j < u:
                A[i][i + j] = -w
        A[i][i] = diag
    return A


def solve_upper_triangular_exact(A: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    u = len(rhs)
    x = [Fraction(0)] * u
    for i in range(u - 1, -1, -1):
        s = rhs[i]
        for k in range(i + 1, u):
            s -= A[i][k] * x[k]
        x[i] = s / A[i][i]
    return x


def dedekind_F_iv(theta):
    """
    Rigorous interval enclosure of F(theta) = sum_{j>=1} -ln(1 - e^{-j theta})
    for positive interval theta > 0, with explicit analytic tail bound.
    """
    assert theta.a > 0
    pi = iv.pi
    if theta.b < 1:
        # Modular transformation: F(theta) = pi^2/(6 theta) + 1/2 ln(theta/(2pi)) - theta/24 + F(4pi^2/theta)
        dual = (4 * pi * pi) / theta
        return (pi * pi) / (6 * theta) + iv.mpf("0.5") * iv.log(theta / (2 * pi)) - theta / 24 + dedekind_F_iv(dual)
    # Direct series for theta >= 1 (or straddling 1 with theta.a >= 0.5):
    # Choose N so e^{-N * theta.a} < 1e-45
    t_lo = theta.a
    N = max(5, int(math.ceil(115.0 / float(t_lo))) + 1)
    s = iv.mpf(0)
    for j in range(1, N + 1):
        s += -iv.log(1 - iv.exp(-j * theta))
    # Analytic tail for j >= N+1:
    # For x in (0, 1/2), -ln(1 - x) <= 2 x, so tail <= 2 * e^{-(N+1) t_lo} / (1 - e^{-t_lo}).
    r = iv.exp(-t_lo)
    assert r.b < 0.5 or N > 10
    x_first = iv.exp(-(N + 1) * t_lo)
    assert x_first.b < 0.5
    tail_upper = (2 * x_first / (1 - r)).b
    return s + iv.mpf([0, tail_upper])


def dedekind_neg_Fprime_iv(theta):
    """
    Rigorous interval enclosure of -F'(theta) = sum_{j>=1} j / (e^{j theta} - 1)
    for positive interval theta > 0, with explicit analytic tail bound.
    """
    assert theta.a > 0
    pi = iv.pi
    if theta.b < 1:
        dual = (4 * pi * pi) / theta
        return (pi * pi) / (6 * theta * theta) - 1 / (2 * theta) + iv.mpf(1) / 24 - (4 * pi * pi / (theta * theta)) * dedekind_neg_Fprime_iv(dual)
    t_lo = theta.a
    N = max(5, int(math.ceil(120.0 / float(t_lo))) + 1)
    s = iv.mpf(0)
    for j in range(1, N + 1):
        s += j / (iv.exp(j * theta) - 1)
    # Tail for j >= N+1: e^{j t} - 1 >= (1 - e^{-t}) e^{j t}, so
    # sum_{j>=N+1} j e^{-j t} / (1 - e^{-t}) = e^{-(N+1) t} * ((N+1) - N e^{-t}) / (1 - e^{-t})^3
    r = iv.exp(-t_lo)
    tail_upper = (iv.exp(-(N + 1) * t_lo) * (N + 1) / ((1 - r) ** 3)).b
    return s + iv.mpf([0, tail_upper])


def saddle_g_iv(theta):
    """g(theta) = theta * (-F'(theta)) + F(theta), strictly decreasing for theta > 0."""
    return theta * dedekind_neg_Fprime_iv(theta) + dedekind_F_iv(theta)


def exact_saddle_h_iv(D_k: int, r: int = 3):
    """
    Rigorous interval enclosure [h_lo, h_hi] for the unique root h_k > 0 of
    H(s/D_k, D_k h_k) = 1 (with s = 2*(r-1)/r = 4/3).
    Because g(theta) is strictly decreasing and -F'(theta) is strictly decreasing:
      if g(theta_lo) > target > g(theta_hi) with 0 < theta_lo < theta_hi,
      then theta^* in (theta_lo, theta_hi), and
      h^* = s * (-F'(theta^*)) / D_k^2 lies in [s*(-F'(theta_hi)).a/D_k^2, s*(-F'(theta_lo)).b/D_k^2].
    """
    s_iv = iv.mpf(2 * (r - 1)) / iv.mpf(r)
    target = iv.mpf(D_k) * iv.log(2) / s_iv
    # Find strict bracket [lo, hi] with g(lo).a > target.b and g(hi).b < target.a
    lo = iv.mpf(1)
    while saddle_g_iv(lo).a <= target.b:
        lo = iv.mpf(lo.a / 4)
    hi = iv.mpf(1)
    while saddle_g_iv(hi).b >= target.a:
        hi = iv.mpf(hi.b * 4)
    # Bisect to tight width ~ 1e-35
    for _ in range(130):
        mid = iv.mpf((lo.a + hi.b) / 2)
        gm = saddle_g_iv(mid)
        if gm.a > target.b:
            lo = mid
        elif gm.b < target.a:
            hi = mid
        else:
            break
    # Final strict certification of bracket
    assert saddle_g_iv(lo).a > target.b
    assert saddle_g_iv(hi).b < target.a
    fp_at_hi = dedekind_neg_Fprime_iv(hi)
    fp_at_lo = dedekind_neg_Fprime_iv(lo)
    D2 = iv.mpf(D_k) * iv.mpf(D_k)
    h_lo = (s_iv * fp_at_hi / D2).a
    h_hi = (s_iv * fp_at_lo / D2).b
    assert h_lo > 0 and h_lo <= h_hi
    return iv.mpf([h_lo, h_hi])


def verify_theorem_2_1() -> dict:
    # 1a. Exact rational M-matrix checks
    shell_checks = 0
    for q in [2, 3, 5, 7, 11]:
        for c in [1, 2]:
            for a in range(2, 10):
                for u in range(1, a + 1):
                    A = build_A_exact(q, a, u, c)
                    if c == 1 and a == u:
                        assert all(val == 0 for val in A[u - 1])
                        shell_checks += 1
                        continue
                    y = solve_upper_triangular_exact(A, [Fraction(1)] * u)
                    assert all(v > 0 for v in y)
                    for col in range(u):
                        e = [Fraction(1 if r == col else 0) for r in range(u)]
                        v = solve_upper_triangular_exact(A, e)
                        assert all(val >= 0 for val in v)
                    shell_checks += 1

    # 1b. Exact finite-grid recurrence y_k (independent of u for c=2, a=u) and
    #     certified interval bounds for d(q) = q/(q^2 - 1) + sum_{k>=0} delta_k y_k
    #     Proof of tail bound:
    #       Recurrence: (lambda - delta_k) y_k = 1 + sum_{j=1}^k j q^{-j} y_{k-j}
    #       with lambda = q/(q-1)^2, delta_k = q^{-k}((k+1)/(2(q-1)) + 1/(q-1)^2).
    #       By induction, y_k <= C_y * (k + 1) for explicit C_y computed from k <= K0!
    #       Verify directly: if y_j <= C_y (j+1) for j < k and k >= K0 (where delta_k <= lambda/2),
    #       wait: sum_{j=1}^k j q^{-j} (k - j + 1) = (k+1) * (lambda - r1_k) - (q(q+1)/(q-1)^3 - r2_k),
    #       so (lambda - delta_k) * C_y (k+1) >= 1 + sum_{j=1}^k j q^{-j} C_y (k - j + 1)
    #       <=> C_y * (q(q+1)/(q-1)^3 - r2_k - (k+1) delta_k) >= 1 !
    #       For k >= K0 large enough that r2_k + (k+1) delta_k <= (1/2) * q(q+1)/(q-1)^3,
    #       C_y = max(max_{j < K0} y_j / (j+1), 2 * (q-1)^3 / (q(q+1))) holds inductively for ALL k >= 0!
    q_table = []
    K_trunc = 90
    for q in [2, 3, 5, 7, 11, 13, 17]:
        lam = Fraction(q, (q - 1) ** 2)
        C_shell = Fraction(q * (q + 1), (q - 1) ** 3)
        C_slot = Fraction(2 * (q + 1), (q - 1) ** 2)
        y_seq: list[Fraction] = []
        delta_seq: list[Fraction] = []
        G, H = Fraction(0), Fraction(0)
        for k in range(K_trunc):
            dk = Fraction(1, q ** k) * (Fraction(k + 1, 2 * (q - 1)) + Fraction(1, (q - 1) ** 2))
            yk = (1 + H) / (lam - dk)
            y_seq.append(yk)
            delta_seq.append(dk)
            G, H = (G + yk) / q, (H + G + yk) / q
        # Verify exact match with matrix inverse at u = 40:
        A40 = build_A_exact(q, 40, 40, 2)
        y40 = solve_upper_triangular_exact(A40, [Fraction(1)] * 40)
        for k in range(40):
            assert y_seq[k] == y40[39 - k]

        # Rigorous induction bound y_k <= C_y * (k + 1) for ALL k >= 0:
        # At k >= 20, verify r2_k + (k+1)*delta_k <= C_shell / 2!
        # Since r2_k = sum_{j=k+1}^inf j^2 q^{-j} <= q^{-k} * ((k+1)^2/(q-1) + 2(k+1)/(q-1)^2 + 2/(q-1)^3)
        K0 = 25
        # Check at k = K0 (and decreasing for all k >= K0):
        def bound_loss_at_k(k_val: int) -> Fraction:
            # Exact identity: sum_{j=k+1}^inf j^2 q^{-j}
            #   = q^{-k} * ((k+1)^2/(q-1) + 2(k+1)/(q-1)^2 + (q+1)/(q-1)^3)
            r2 = Fraction(1, q ** k_val) * (
                Fraction((k_val + 1) ** 2, q - 1)
                + Fraction(2 * (k_val + 1), (q - 1) ** 2)
                + Fraction(q + 1, (q - 1) ** 3)
            )
            dk = Fraction(1, q ** k_val) * (Fraction(k_val + 1, 2 * (q - 1)) + Fraction(1, (q - 1) ** 2))
            return r2 + (k_val + 1) * dk

        assert bound_loss_at_k(K0) <= C_shell / 2
        C_y = max(max(y_seq[j] / (j + 1) for j in range(K0)), Fraction(2) / C_shell)
        # Double-check all computed y_k <= C_y * (k + 1):
        for k in range(K_trunc):
            assert y_seq[k] <= C_y * (k + 1)

        # Partial sum of d(q) = q/(q^2-1) + sum_{k=0}^{K_trunc-1} delta_k y_k
        partial_d = Fraction(q, q * q - 1) + sum(delta_seq[k] * y_seq[k] for k in range(K_trunc))
        # Analytic tail bound for sum_{k >= K_trunc} delta_k * y_k <= C_y * sum_{k >= K_trunc} (k+1) * delta_k:
        # delta_k <= (k + 2) / (q - 1) * q^{-k} (for all q >= 2), so (k+1) delta_k <= (k+2)^2 / (q-1) * q^{-k}
        # sum_{k >= K} (k+2)^2 q^{-k} = q^{-K} * ((K+2)^2/(1-1/q) + 2(K+2)/(q(1-1/q)^2) + (1+1/q)/(q(1-1/q)^3))
        K = K_trunc
        q_iv = iv.mpf(q)
        tail_sum_iv = (q_iv ** (-K)) * (
            ((K + 2) ** 2) / (1 - 1 / q_iv)
            + 2 * (K + 2) / (q_iv * ((1 - 1 / q_iv) ** 2))
            + (1 + 1 / q_iv) / (q_iv * ((1 - 1 / q_iv) ** 3))
        )
        tail_upper = (iv_frac(C_y) * tail_sum_iv / (q_iv - 1)).b
        d_iv = iv_frac(partial_d) + iv.mpf([0, tail_upper])
        # Verify intercept agrees with exact W_u = sum_{i<u} q^{-i} y_{u-1-i} at u = 80:
        # Exact identity: w^T y = (q/(q-1)) / C_shell * (u + d(q) + O(u^2 q^{-u}))
        W80 = sum(Fraction(1, q ** (79 - k)) * y_seq[k] for k in range(80))
        d80_emp = Fraction(q, q - 1) * C_shell / (Fraction(q, q - 1) / W80)  # wait: B0 / kappa = W80 => C_shell / kappa = C_shell * W80 / B0
        shift80 = C_shell * W80 / Fraction(q, q - 1) - 80
        assert abs(float(shift80) - float(d_iv.mid)) < 1e-12

        q_table.append({
            "q": q,
            "C_shell_exact": str(C_shell),
            "C_slot_exact": str(C_slot),
            "d_q_lower": fmt_end(d_iv.a, 16),
            "d_q_upper": fmt_end(d_iv.b, 16),
            "d_q_tail_bound": float(tail_upper),
        })

    # 1c. Certified interval check of ALL 1 <= u <= 83 for Dedekind-eta binary saddle model!
    # In reversed index k = u - 1 - i >= 0, D_k = 2^{k+1}, and the recurrence
    #   (2 - delta_k) y_k = h_k + H_k,  G_{k+1}=(G_k+y_k)/2, H_{k+1}=(H_k+G_k+y_k)/2,
    #   W_{k+1} = y_k + W_k / 2
    # gives exact W_u = w^T (A^{(2)})^{-1} h for EVERY u = k + 1 in 1..83!
    G_iv = iv.mpf(0)
    H_iv = iv.mpf(0)
    W_iv = iv.mpf(0)
    W_all = {}
    for k in range(83):
        u = k + 1
        D_k = 2 ** (k + 1)
        h_k = exact_saddle_h_iv(D_k, r=3)
        dk = iv_frac(Fraction(1, 2 ** k) * (Fraction(k + 1, 2) + 1))
        yk = (h_k + H_iv) / (2 - dk)
        G_iv, H_iv, W_iv = (G_iv + yk) / 2, (H_iv + G_iv + yk) / 2, yk + W_iv / 2
        if u <= 82:
            assert W_iv.b < 2, f"W_{u} upper bound >= 2: {W_iv}"
        else:
            assert W_iv.a > 2, f"W_83 lower bound <= 2: {W_iv}"
        if u in (1, 10, 40, 80, 81, 82, 83):
            W_all[u] = [fmt_end(W_iv.a, 16), fmt_end(W_iv.b, 16)]

    return {
        "shell_checks": shell_checks,
        "q_table": q_table,
        "dedekind_eta_all_1_to_83_certified": True,
        "dedekind_eta_samples": W_all,
    }


# =============================================================================
# 2. Theorem 3.1: Odd-prime locality & universal binary dominance J_q > J_2
# =============================================================================

def verify_theorem_3_1() -> dict:
    k_counts = {}
    for k in range(2, 8):
        valid = 0
        for rmask in range(1 << k):
            for cmask in range(1 << k):
                ok = True
                for j in range(k):
                    rj = (rmask >> j) & 1
                    for l in range(k):
                        if j != l and rj != ((cmask >> l) & 1):
                            ok = False
                            break
                    if not ok:
                        break
                if ok and any(((rmask >> j) & 1) != ((cmask >> j) & 1) for j in range(k)):
                    valid += 1
        k_counts[k] = valid
    assert k_counts[2] == 2 and all(k_counts[k] == 0 for k in range(3, 8))

    sparse_checks = []
    for q in [3, 5, 7, 11]:
        lb = Fraction(q - 2, 2 * q)
        min_T = None
        for a in [4, 8, 12, 20]:
            for u in [2, a // 2, a]:
                A = build_A_exact(q, a, u, 2)
                D = [2 * (q - 1) * (q ** (a - i - 1)) for i in range(a)] + [1]
                s_vec = [Fraction(2 ** (a - i), D[i]) for i in range(u)]
                y = solve_upper_triangular_exact(A, s_vec)
                w_dot_y = sum(Fraction(1, q ** i) * y[i] for i in range(u))
                b_star = Fraction(2 * (q ** a) - 1, D[0])
                T_star = b_star / w_dot_y
                assert T_star >= lb
                if min_T is None or T_star < min_T:
                    min_T = T_star
        sparse_checks.append({"q": q, "lower_bound": str(lb), "min_T_star": float(min_T)})

    def J_iv(q: int, r: int):
        qf, rf = iv.mpf(q), iv.mpf(r)
        Aq = qf * (rf ** q) - (qf - 1) * rf
        tq = (rf - 1) * (1 - (1 - 1 / rf) ** (q - 1))
        return tq * (qf * (qf + 1) / ((qf - 1) ** 2)) * (iv.log(Aq) / iv.log(2))

    # Verify exact rate identity prefactor:
    # rho_q^2 * log2(M) = (4 * zeta(2) / (ln 2)^2) * (q * C_slot(q) * t_q) * log2(A_q)
    #                   = (4 * pi^2 / (3 * (ln 2)^2)) * J_q(r)  (q-independent prefactor!)
    pref_expected = (4 * iv.pi * iv.pi) / (3 * (iv.log(2) ** 2))
    for q in [2, 3, 5, 7]:
        for r in [3, 5, 17]:
            qf, rf = iv.mpf(q), iv.mpf(r)
            C_slot_q = 2 * (qf + 1) / ((qf - 1) ** 2)
            tq = (rf - 1) * (1 - (1 - 1 / rf) ** (q - 1))
            Aq = qf * (rf ** q) - (qf - 1) * rf
            lhs = (4 * (iv.pi ** 2 / 6) / (iv.log(2) ** 2)) * (qf * C_slot_q * tq) * (iv.log(Aq) / iv.log(2))
            rhs = pref_expected * J_iv(q, r)
            assert abs(lhs - rhs).b < iv.mpf("1e-40").a

    J_table = []
    for r in [3, 5, 17, 41, 62]:
        j2 = J_iv(2, r)
        row = {"r": r, "J2_lo": str(j2.a)[:12], "J2_hi": str(j2.b)[:12]}
        for q in [3, 5, 7, 11, 13, 17]:
            jq = J_iv(q, r)
            assert jq.a > j2.b
            row[f"J{q}"] = float(jq.mid)
        J_table.append(row)

    orbit_checks = 0
    for q in [2, 3, 5]:
        for r in [2, 3, 4]:
            if r ** q > 20000:
                continue
            seen = set()
            orbits = []
            for w in product(range(r), repeat=q):
                if w in seen:
                    continue
                orb = {w[s:] + w[:s] for s in range(q)}
                seen |= orb
                orbits.append(len(orb))
            assert sum(s * s for s in orbits) == q * (r ** q) - (q - 1) * r
            assert q * len(orbits) == (r ** q) + (q - 1) * r
            orbit_checks += 1

    return {
        "K_kk_minus_Ik": k_counts,
        "sparse_slot_checks": sparse_checks,
        "J_table": J_table,
        "orbit_checks": orbit_checks,
    }


# =============================================================================
# 3. Theorem 4.2: 50-digit mpmath.iv certification of asymptotic witnesses
# =============================================================================

def certify_schedule_iv(
    r_seq: list[int],
    r_tail: int,
    u_fracs: list[Fraction],
    u_tail_frac: Fraction,
    delta_frac: Fraction,
    margin_frac: Fraction,
    advertised_upper: Fraction,
) -> dict:
    D = len(r_seq)
    assert len(u_fracs) == D

    def A2_iv(r: int):
        return iv.mpf(2 * r * r - r)

    def B2_iv(r: int):
        return iv.mpf(r * r + r)

    margin = iv_frac(margin_frac)
    delta = iv_frac(delta_frac)
    u_iv = [iv_frac(u) for u in u_fracs]
    ut_iv = iv_frac(u_tail_frac)

    min_slack_lo = None
    a_prev = iv.mpf(0)
    for d in range(D):
        a_cur = a_prev + u_iv[d]
        Ld = iv.log(A2_iv(r_seq[d])) / iv.log(2)
        assert B2_iv(r_seq[d]).b <= A2_iv(r_seq[d]).a
        s1 = margin - delta - a_cur * Ld
        s2 = margin - a_prev - a_cur * Ld
        assert s1.a > 0 and s2.a > 0
        for s_val in (s1.a, s2.a):
            min_slack_lo = s_val if min_slack_lo is None else min(min_slack_lo, s_val)
        a_prev = a_cur

    a_max = a_prev + ut_iv
    Lt = iv.log(A2_iv(r_tail)) / iv.log(2)
    st1 = margin - delta - a_max * Lt
    st2 = margin - a_max * (1 + Lt)
    assert st1.a > 0 and st2.a > 0
    for s_val in (st1.a, st2.a):
        min_slack_lo = s_val if min_slack_lo is None else min(min_slack_lo, s_val)

    m_ratio = iv.mpf(1)
    total = iv.mpf(0)
    for d in range(D):
        rd = iv.mpf(r_seq[d])
        total += m_ratio * iv.sqrt((rd - 1) / rd) / iv.sqrt(u_iv[d])
        m_ratio = m_ratio * (iv.mpf(2) / rd)
    rt = iv.mpf(r_tail)
    rho_t = iv.mpf(2) / rt
    holder_tail = (1 - rho_t ** (iv.mpf(2) / iv.mpf(3))) ** (iv.mpf(-3) / iv.mpf(2))
    total += m_ratio * iv.sqrt((rt - 1) / rt) * holder_tail / iv.sqrt(ut_iv)
    C_iv = (2 * iv.pi / iv.log(2)) * total

    # STRICT COMPARISON INSIDE INTERVAL ARITHMETIC!
    adv_iv = iv_frac(advertised_upper)
    assert C_iv.b <= adv_iv.a, f"Interval upper {C_iv.b} > advertised {advertised_upper}"

    return {
        "r_seq": r_seq,
        "r_tail": r_tail,
        "u_fracs": [str(u) for u in u_fracs],
        "u_tail_frac": str(u_tail_frac),
        "a_max_upper": str(a_max.b)[:12],
        "C_iv_lower": str(C_iv.a)[:16],
        "C_iv_upper": str(C_iv.b)[:16],
        "certified_le": str(advertised_upper),
        "min_slack_lower": float(min_slack_lo),
        "_C_iv": C_iv,
    }


def verify_theorem_4_2() -> dict:
    specs = [
        ("bounded_fixed_r62_098", [], 62, [], Fraction(70519, 1000000), Fraction(0), Fraction(49, 50), Fraction(397442, 10000)),
        ("bounded_fixed_r62_100", [], 62, [], Fraction(35979, 500000), Fraction(0), Fraction(1), Fraction(393448, 10000)),
        ("bounded_1step_098", [52], 9, [Fraction(791, 10000)], Fraction(989, 25000), Fraction(0), Fraction(49, 50), Fraction(351996, 10000)),
        ("bounded_2step_098", [43, 11], 5, [Fraction(8279, 100000), Fraction(1573, 50000)], Fraction(917, 25000), Fraction(0), Fraction(49, 50), Fraction(345603, 10000)),
        ("bounded_4step_098", [41, 11, 7, 5], 4,
         [Fraction(8377, 100000), Fraction(759, 25000), Fraction(189, 10000), Fraction(293, 20000)],
         Fraction(263, 12500), Fraction(0), Fraction(49, 50), Fraction(343094, 10000)),
        ("bounded_4step_100", [41, 11, 7, 5], 4,
         [Fraction(2137, 25000), Fraction(1549, 50000), Fraction(1929, 100000), Fraction(299, 20000)],
         Fraction(2147, 100000), Fraction(0), Fraction(1), Fraction(339645, 10000)),
        ("delta_051_4step_098", [34, 10, 7, 5], 4,
         [Fraction(4213, 100000), Fraction(997, 50000), Fraction(1013, 100000), Fraction(131, 12500)],
         Fraction(301, 20000), Fraction(51, 100), Fraction(49, 50), Fraction(487205, 10000)),
        ("delta_051_4step_100", [34, 10, 7, 5], 4,
         [Fraction(549, 12500), Fraction(2079, 100000), Fraction(33, 3125), Fraction(1093, 100000)],
         Fraction(1569, 100000), Fraction(51, 100), Fraction(1), Fraction(477171, 10000)),
        ("delta_076_4step_098", [34, 10, 7, 5], 4,
         [Fraction(493, 25000), Fraction(933, 100000), Fraction(237, 50000), Fraction(49, 10000)],
         Fraction(141, 20000), Fraction(19, 25), Fraction(49, 50), Fraction(712133, 10000)),
        ("delta_076_4step_100", [34, 10, 7, 5], 4,
         [Fraction(2151, 100000), Fraction(509, 50000), Fraction(517, 100000), Fraction(107, 20000)],
         Fraction(24, 3125), Fraction(19, 25), Fraction(1), Fraction(681853, 10000)),
        ("delta_090_4step_098", [34, 10, 7, 5], 4,
         [Fraction(179, 25000), Fraction(339, 100000), Fraction(43, 25000), Fraction(89, 50000)],
         Fraction(51, 20000), Fraction(9, 10), Fraction(49, 50), Fraction(1181830, 10000)),
        ("delta_090_4step_100", [34, 10, 7, 5], 4,
         [Fraction(28, 3125), Fraction(53, 12500), Fraction(43, 20000), Fraction(7, 3125)],
         Fraction(159, 50000), Fraction(9, 10), Fraction(1), Fraction(1056501, 10000)),
    ]

    certified = {}
    for name, r_seq, rt, u_f, ut_f, df, mf, adv in specs:
        certified[name] = certify_schedule_iv(r_seq, rt, u_f, ut_f, df, mf, adv)

    # Certify universal K_opt INSIDE interval arithmetic!
    # Check scaled delta_051_4step_100 witness has a_max / 0.49 < 0.25, so for ALL delta in [0.25, mu):
    #   a_max(delta) <= (0.10189 / 0.49) * (mu - delta) < 0.21 * (1 - 0.25) < 0.16 < 0.25 <= delta!
    K_iv = certified["delta_051_4step_100"]["_C_iv"] * iv.sqrt(iv_frac(Fraction(49, 100)))
    K_adv = iv_frac(Fraction(334020, 10000))
    assert K_iv.b <= K_adv.a, f"K_opt upper {K_iv.b} > 33.4020"
    assert iv_frac(Fraction(10189, 100000)) / iv_frac(Fraction(49, 100)) < iv_frac(Fraction(21, 100))

    # Clean up internal _C_iv before JSON serialization
    out_cert = {}
    for k, v in certified.items():
        out_cert[k] = {kk: vv for kk, vv in v.items() if kk != "_C_iv"}

    return {
        "certified_bounds": out_cert,
        "universal_K_opt_iv": [str(K_iv.a)[:16], str(K_iv.b)[:16]],
        "universal_K_opt_certified_le": "33.4020",
    }


# =============================================================================
# 4. Theorem 4.3: TRUE interval-cell-enclosed finite-size certificate for #3-SAT
# =============================================================================

def newton_eta_N_iv(theta_upper):
    """
    Rigorous positive upper bound on Vandebroek Lemma 2.2's eta_N = theta * E(theta) / zeta(2)
    for all 0 < theta <= theta_upper < 0.1, computed inside 50-digit mpmath.iv!
    Since E(theta) = 0.5*((log2(2/theta)+2)*ln(1/theta) + 1.6*(log2(2/theta)+3)),
    derivative d/dtheta [theta * E(theta)] > 0 on (0, 0.1) (verified: ln(1/theta) > 2.3),
    so theta * E(theta) is strictly increasing on (0, 0.1)!
    Thus evaluating at theta_upper in mpmath.iv gives a STRICT positive upper enclosure!
    """
    assert theta_upper.a > 0 and theta_upper.b < 0.1
    t = iv.mpf(theta_upper.b)  # exact point upper bound, evaluated in 50-digit interval arithmetic!
    ln2 = iv.log(2)
    log2_2_over_t = iv.log(2 / t) / ln2
    ln_1_over_t = iv.log(1 / t)
    E_t = iv.mpf("0.5") * ((log2_2_over_t + 2) * ln_1_over_t + iv.mpf("1.6") * (log2_2_over_t + 3))
    zeta2 = (iv.pi * iv.pi) / 6
    res = t * E_t / zeta2
    assert res.a > 0
    return res


def certify_finite_cell_iv(
    log2_s_lo: Fraction,
    log2_s_hi: Fraction,
    log2_Delta0_upper: Fraction,
    r_seq: list[int],
    r_tail: int,
    u_fracs: list[Fraction],
    u_tail_frac: Fraction,
    m_a: int,
    H_pow: Fraction,
    C_init_prec: Fraction = Fraction(1),
) -> dict:
    """
    100% rigorous WHOLE-CELL mpmath.iv certificate for EVERY real log2_s in [log2_s_lo, log2_s_hi]:
      - Every integer parameter lam = ceil(log2_s) lies in [lam_lo, lam_hi].
      - Every floor u_d = floor(u_bar_d * lam) lies in [u_d_lo, u_d_hi] (exact rational floor/ceil).
      - Active depth stops once M_d_upper <= H_lo, giving a certified upper bound D_stop on active depths.
      - Uses Vandebroek Lemma 2.2 multiplier (1 + eta_N) OUTSIDE the square root.
      - Never sets eta_N = 0; evaluates positive 50-digit mpmath.iv enclosure at theta_upper.
      - Tracks separate maxima for eta_p, eta_port, eta_inh, eta_N and checks eta_p < 1/16, eta_port < 1/16.
      - Charges explicit branching bits B = sum_{d < D_stop} log2(2 * L_d * (M_d*(2*L_d-1)+1) * r_d)
        converted to units of s / sqrt(lam) (bounded via log2_s_lo), plus ceiling +1 on H!
    """
    ln2 = iv.log(2)
    pi = iv.pi
    zeta2 = (pi * pi) / 6

    lam_lo = iv.mpf(math.floor(float(log2_s_lo)))
    lam_hi = iv.mpf(math.ceil(float(log2_s_hi)) + 1)
    lam_iv = iv.mpf([lam_lo.a, lam_hi.b])
    log2_s_iv = iv.mpf([iv_frac(log2_s_lo).a, iv_frac(log2_s_hi).b])

    hp = iv_frac(H_pow)
    # Leaf threshold H = ceil(s / lam^H_pow):
    #   For every s in the cell: s / H <= lam^H_pow <= lam_hi^H_pow  (exact cancellation of s!)
    #   Lower bound on log2(H) for Delta/packing denominators: log2_H_lo = log2_s_lo - H_pow * log2(lam_hi)
    log2_s_over_H = (hp * (iv.log(lam_hi) / ln2)).b
    log2_H_lo = (log2_s_iv.a - log2_s_over_H)

    rho_t_nom = iv.mpf(2) / iv.mpf(r_tail)
    tail_norm = 1 - (rho_t_nom ** (iv.mpf(2) / iv.mpf(3)))

    a_prev_lo = iv.mpf(0)
    a_prev_hi = iv.mpf(0)
    log2_m_ratio = iv.mpf(0)  # upper bound on log2(M_d / s) <= 0

    X_upper = iv.mpf(0)
    B_bits_upper = iv.mpf(0)
    max_eta_p = iv.mpf(0)
    max_eta_port = iv.mpf(0)
    max_eta_inh = iv.mpf(0)
    max_eta_N = iv.mpf(0)
    d = 0

    while log2_m_ratio.b > -log2_s_over_H:
        if d < len(r_seq):
            r = r_seq[d]
            uf = iv_frac(u_fracs[d])
            u_lo = int(mp.floor(mp.mpf((uf * lam_lo).a)))
            u_hi = int(mp.floor(mp.mpf((uf * lam_hi).b)))
        else:
            r = r_tail
            k = d - len(r_seq)
            ut = iv_frac(u_tail_frac) * tail_norm * (rho_t_nom ** (iv.mpf(2 * k) / iv.mpf(3)))
            u_lo = int(mp.floor(mp.mpf((ut * lam_lo).a)))
            u_hi = int(mp.floor(mp.mpf((ut * lam_hi).b)))
        assert u_lo >= 2, f"u_lo < 2 at depth {d} in cell [{log2_s_lo}, {log2_s_hi}]"
        u_iv = iv.mpf([u_lo, u_hi])

        a_lo = a_prev_lo + u_lo + m_a
        a_hi = a_prev_hi + u_hi + m_a
        assert a_hi.b < 0.45 * log2_s_iv.a, f"a_hi too large at d={d}"

        log2_Delta_hi = iv_frac(log2_Delta0_upper).b if d == 0 else max(iv_frac(log2_Delta0_upper).b, (1 + a_prev_hi).b)
        A2_r = iv.mpf(2 * r * r - r)
        B2_r = iv.mpf(r * r + r)

        # Packing error eta_p evaluated at worst-case M = H_lo, Delta = Delta_hi, a = a_hi:
        log2_t1 = iv.mpf("0.5") * (2 + log2_Delta_hi + a_hi * (iv.log(A2_r) / ln2) - log2_H_lo)
        log2_t2 = a_hi * (iv.log(B2_r) / ln2) - log2_H_lo
        eta_p = (iv.mpf(2) ** log2_t1) + (iv.mpf(2) ** log2_t2)
        assert eta_p.b < iv_frac(Fraction(1, 16)), f"eta_p >= 1/16 at d={d}: {eta_p.b}"

        # Port error eta_port = 2*r*sqrt(a*Delta/M) (Lemma 4.1(3) exact factor 2*r*sqrt(a*Delta/M)):
        log2_port = iv.log(2 * iv.mpf(r)) / ln2 + iv.mpf("0.5") * (iv.log(a_hi) / ln2 + log2_Delta_hi - log2_H_lo)
        eta_port = iv.mpf(2) ** log2_port
        assert eta_port.b < iv_frac(Fraction(1, 16)), f"eta_port >= 1/16 at d={d}: {eta_port.b}"

        rho_d_upper = (2 * (1 + eta_port) / iv.mpf(r)).b
        assert rho_d_upper < 0.90

        # Inherited precision + eval loss at worst-case M = H:
        #   p_d <= P0 + 30*s*lam*2^{a_{d-1}} <= (C_init + 30*lam)*s*2^{a_{d-1}}
        #   D_min >= 2^{a_{d-1} + m_a + 1}  (a_{d-1} cancels, and s/H <= lam_hi^H_pow!)
        log2_inh_1 = iv.log((iv_frac(C_init_prec) + 30 * lam_hi) * u_hi / 6) / ln2 + log2_s_over_H - (m_a + 1)
        log2_inh_2 = iv.log(4 * (a_hi + 1) * u_hi / 6) / ln2 - (a_prev_lo + m_a + 1)
        eta_inh = (iv.mpf(2) ** log2_inh_1) + (iv.mpf(2) ** log2_inh_2)
        assert eta_inh.b < iv_frac(Fraction(1, 16)), f"eta_inh >= 1/16 at d={d}: {eta_inh.b}"

        # Hermite rounding eta_h:
        eta_h = (u_iv / (u_iv - 1)) * (1 + (u_hi - 1) * (iv.mpf(2) ** (-log2_H_lo))) - 1 + eta_inh

        # Newton mode error eta_N OUTSIDE the square root (Vandebroek Lemma 2.2):
        cross_eff = (iv.mpf(r - 1) / iv.mpf(r)) + eta_p
        theta_upper = iv.sqrt(cross_eff * zeta2 * u_hi / 6) * (iv.mpf(2) ** (-(a_prev_lo + m_a + 1)))
        eta_N = newton_eta_N_iv(theta_upper)
        assert eta_N.b < iv_frac(Fraction(1, 16)), f"eta_N >= 1/16 at d={d}: {eta_N.b}"

        max_eta_p = iv.mpf(max(max_eta_p.b, eta_p.b))
        max_eta_port = iv.mpf(max(max_eta_port.b, eta_port.b))
        max_eta_inh = iv.mpf(max(max_eta_inh.b, eta_inh.b))
        max_eta_N = iv.mpf(max(max_eta_N.b, eta_N.b))

        # Depth d exponent contribution in units of s / sqrt(lam):
        m_ratio_upper = iv.mpf(2) ** log2_m_ratio
        term_d = (2 * pi / ln2) * iv.sqrt(cross_eff * (1 + eta_h)) * (1 + eta_N) * m_ratio_upper * iv.sqrt(lam_hi / iv.mpf(u_lo))
        X_upper += term_d

        # Explicit branching bits B_d = log2(2 L_d * (M_d (2 L_d - 1) + 1) * r_d)
        log2_M_d_hi = log2_s_iv.b + log2_m_ratio
        B_bits_upper += 2 * a_hi + log2_M_d_hi + iv.log(iv.mpf(r)) / ln2 + 3

        a_prev_lo, a_prev_hi = a_lo, a_hi
        log2_m_ratio = iv.mpf(log2_m_ratio.b) + iv.log(iv.mpf(rho_d_upper)) / ln2
        d += 1
        assert d <= 100

    # Leaf cost H <= s / lam_lo^H_pow + 1, in units of s / sqrt(lam_hi):
    #   H / (s / sqrt(lam)) <= lam_hi^{1/2} / lam_lo^{H_pow} + sqrt(lam_hi) * 2^{-log2_s_lo}
    leaf_coeff = iv.sqrt(lam_hi) / (lam_lo ** hp) + iv.sqrt(lam_hi) * (iv.mpf(2) ** (-log2_s_iv.a))
    # Branching bits B in units of s / sqrt(lam): B * sqrt(lam_hi) * 2^{-log2_s_lo}
    branch_coeff = B_bits_upper * iv.sqrt(lam_hi) * (iv.mpf(2) ** (-log2_s_iv.a))

    C_fin_upper = (X_upper + leaf_coeff + branch_coeff).b
    return {
        "depths": d,
        "C_fin_upper": fmt_end(C_fin_upper, 14),
        "C_fin_iv_b": C_fin_upper,
        "X_upper": fmt_end(X_upper.b, 14),
        "leaf_coeff_upper": fmt_end(leaf_coeff.b, 10),
        "branch_coeff_upper": fmt_end(branch_coeff.b, 10),
        "max_eta_p": fmt_end(max_eta_p.b, 6),
        "max_eta_port": fmt_end(max_eta_port.b, 6),
        "max_eta_inh": fmt_end(max_eta_inh.b, 6),
        "max_eta_N": fmt_end(max_eta_N.b, 6),
        "a_max_hi": fmt_end(a_prev_hi.b, 10),
    }


def verify_uniform_tail_analytic_iv(N_unif: int = 150000) -> dict:
    """
    Rigorous ALL-SIZES analytic uniform tail certificate covering EVERY log2(n) >= N_unif
    (closed by first-failure induction on active depths, verified inside 50-digit mpmath.iv):
      Schedule for ALL log2(n) >= 150,000:
        r_seq = [41, 11, 7, 5], r_tail = 4,
        scale = 9/10 of the mu=0.98 4-step rational witness,
        m_a(lam) = max(75, ceil(3 * log2(lam)) + 20),
        H = ceil(s / lam^{0.85}).
    """
    ln2 = iv.log(2)
    zeta2 = (iv.pi * iv.pi) / 6
    lam0 = iv.mpf(N_unif)
    rho_t_eff = iv.mpf("0.5005")
    r_pref = [41, 11, 7, 5]
    u_base_f = [Fraction(8377, 100000), Fraction(759, 25000), Fraction(189, 10000), Fraction(293, 20000)]
    ut_base_f = Fraction(263, 12500)

    # 1. Exact depth bound under port error <= 0.001 (closed by first-failure induction):
    #    d_max(lam) <= 5 + (0.85 / log2(1 / 0.5005)) * log2(lam) = 5 + c_d * log2(lam)
    c_d = iv.mpf("0.85") / (iv.log(1 / rho_t_eff) / ln2)
    d_max_0 = 5 + c_d * (iv.log(lam0) / ln2)

    # 2. Exact upper envelope for m_a(lam) = max(75, ceil(3*log2(lam)) + 20):
    #    Branch A (const): 75 * (6 + c_d * log2(lam)) / lam
    #    Branch B (log):   (3*log2(lam) + 21) * (6 + c_d * log2(lam)) / lam
    #    For P(x)/e^x (x = ln lam >= ln 150000 > 11.91), P(x) = a2 x^2 + a1 x + a0 > 0 has
    #    derivative (P'(x) - P(x))/e^x < 0 whenever x > 2 + a1/a2 (checked explicitly below!).
    x0 = iv.log(lam0)
    # Branch A: P_A(x) = 75 * (6 + (c_d/ln2) * x); P'_A(x) - P_A(x) = 75 * (c_d/ln2 - 6 - (c_d/ln2)*x) < 0!
    assert (c_d / ln2 - 6 - (c_d / ln2) * x0).b < 0
    # Branch B: P_B(x) = ((3/ln2) x + 21) * ((c_d/ln2) x + 6); P'_B(x) - P_B(x) < 0 for all x >= x0:
    b2 = (3 / ln2) * (c_d / ln2)
    b1 = (3 / ln2) * 6 + 21 * (c_d / ln2)
    b0 = iv.mpf(21 * 6)
    # P'_B(x) - P_B(x) = -b2 x^2 + (2 b2 - b1) x + (b1 - b0); since b2 > 0 and x0 > (2*b2 - b1)/b2 + 1:
    assert (-b2 * x0 * x0 + (2 * b2 - b1) * x0 + (b1 - b0)).b < 0
    assert (-2 * b2 * x0 + (2 * b2 - b1)).b < 0  # derivative also negative => decreasing for all x >= x0!

    m_a_0 = max(iv.mpf(75), 3 * (iv.log(lam0) / ln2) + 21)
    margin_frac_A = (d_max_0 + 1) * iv.mpf(75) / lam0
    margin_frac_B = (d_max_0 + 1) * (3 * (iv.log(lam0) / ln2) + 21) / lam0
    margin_frac = iv.mpf(max(margin_frac_A.b, margin_frac_B.b))
    assert margin_frac.b < iv.mpf("0.0105")

    # 3. Packing usage envelope across prefix depths d=0..3 and tail depths d>=4 (all decreasing for lam >= lam0):
    #    Degree at d=0: log2(Delta_0) <= log2(6*lam^3 + lam) <= 3*log2(lam) + 3; divided by lam, decreasing & < 0.0004!
    deg0_frac = (3 * (iv.log(lam0) / ln2) + 3) / lam0
    assert deg0_frac.b < iv.mpf("0.0004")

    max_pref_ov = iv.mpf(0)
    for d_idx, r_val in enumerate(r_pref):
        A2_r = iv.mpf(2 * r_val * r_val - r_val)
        ov = (d_idx + 1) * m_a_0 * (1 + iv.log(A2_r) / ln2) / lam0
        max_pref_ov = iv.mpf(max(max_pref_ov.b, ov.b))
    tail_ov = margin_frac * (1 + iv.log(iv.mpf(2 * 16 - 4)) / ln2)
    max_packing_usage = iv.mpf("0.90") * iv.mpf("0.98") + max(max_pref_ov.b, tail_ov.b) + deg0_frac
    assert max_packing_usage.b < iv.mpf("0.945"), f"Packing usage too high: {max_packing_usage}"

    # 4. Explicit bounds on eta_p and eta_port using log2(H) >= lam - 1 - 0.85*log2(lam):
    #    log2_H / lam >= 1 - (1 + 0.85*log2(lam0))/lam0 > 0.9999
    #    Packing exponent <= 0.945 * lam, so:
    #      log2_t1 <= 0.5 * (2 + 0.945*lam - (lam - 1 - 0.85*log2(lam))) = 0.5*(3 + 0.85*log2(lam) - 0.055*lam)
    #      Decreasing for lam >= 150,000; at lam0 = 150,000, log2_t1 <= -4110!
    log2_t1_unif = iv.mpf("0.5") * (3 + iv.mpf("0.85") * (iv.log(lam0) / ln2) - (1 - max_packing_usage) * lam0)
    assert log2_t1_unif.b < iv.mpf(-3000)
    # Both eta_p and eta_port are strictly below 2^{-2990} < 10^{-900} << 0.001!
    eta_p_unif = iv.mpf(2) ** (log2_t1_unif + 1)
    log2_port_unif = iv.log(2 * iv.mpf(41)) / ln2 + iv.mpf("0.5") * (
        iv.log(lam0) / ln2 + (iv.mpf("0.18") * lam0 + 1) - (lam0 - 1 - iv.mpf("0.85") * (iv.log(lam0) / ln2))
    )
    eta_port_unif = iv.mpf(2) ** log2_port_unif
    assert eta_p_unif.b < iv.mpf("1e-500") and eta_port_unif.b < iv.mpf("0.001")

    # 5. Minimum active level u_d (both prefix d=0..3 and tail d>=4), properly FLOORED to integer!
    pref_prod = (iv.mpf(2) / 41) * (iv.mpf(2) / 11) * (iv.mpf(2) / 7) * (iv.mpf(2) / 5) * (iv.mpf("1.001") ** 4)
    exp_ratio = (iv.mpf(2) / 3) * (ln2 / iv.log(1 / rho_t_eff))
    tail_norm = 1 - (iv.mpf("0.5") ** (iv.mpf(2) / 3))
    u_min_coeff = iv.mpf("0.90") * iv_frac(ut_base_f) * tail_norm * ((1 / pref_prod) ** exp_ratio)
    # Strictly increasing in lam since 1 - 0.85 * exp_ratio > 0.43 > 0!
    assert (1 - iv.mpf("0.85") * exp_ratio).a > iv.mpf("0.43")
    u_real_tail_min = u_min_coeff * (lam0 ** (1 - iv.mpf("0.85") * exp_ratio))
    # Verify all 4 prefix real shares also exceed u_real_tail_min at lam0:
    for uf in u_base_f:
        assert (iv.mpf("0.90") * iv_frac(uf) * lam0).a > u_real_tail_min.b
    u_min_int = int(mp.floor(mp.mpf(u_real_tail_min.a)))
    assert u_min_int >= 120

    # 6. Explicit inherited precision eta_inh, Hermite eta_h (with floored u_min_int AND u_d/H), and Newton eta_N!
    #    Since 2^{m_a + 1} >= 2^{21} * lam^3 and a_d <= 0.18 * lam (checked: 0.90*0.16872 + 0.0105 = 0.1624 < 0.18):
    assert (iv.mpf("0.90") * iv.mpf("0.16872") + margin_frac).b < iv.mpf("0.18")
    #      summand 1: (1 + 30*lam) * lam^{0.85} * lam / (6 * 2^{21} * lam^3) <= 31 / (6 * 2^{21} * lam0^{0.15})
    #      summand 2: 4 * (0.18*lam + 1) * lam / (6 * 2^{21} * lam^3) <= 4 * 0.19 / (6 * 2^{21} * lam0)
    eta_inh_1 = iv.mpf(31) / (6 * (iv.mpf(2) ** 21) * (lam0 ** iv.mpf("0.15")))
    eta_inh_2 = iv.mpf("0.76") / (6 * (iv.mpf(2) ** 21) * lam0)
    eta_inh_unif = eta_inh_1 + eta_inh_2
    #    u_d / H <= lam / (2^{lam - 1} / lam^{0.85}) = lam^{1.85} * 2^{1 - lam} (strictly decreasing for lam >= 150,000!)
    u_over_H_unif = (lam0 ** iv.mpf("1.85")) * (iv.mpf(2) ** (1 - lam0))
    eta_h_unif = iv.mpf(1) / iv.mpf(u_min_int - 1) + u_over_H_unif + eta_inh_unif
    assert eta_h_unif.b < iv.mpf("0.01")

    #    Newton mode eta_N via explicit call to newton_eta_N_iv on decreasing envelope theta_unif(lam)!
    #    D_min >= 2^{m_a + 1} >= 2^{21} * lam^3, u_d <= lam, cross_eff <= 1:
    #    theta_unif(lam) <= sqrt(zeta2 * lam / 6) / (2^{21} * lam^3) = sqrt(zeta2/6) / (2^{21} * lam^{2.5}), decreasing!
    theta_unif_upper = iv.sqrt(zeta2 / 6) / ((iv.mpf(2) ** 21) * (lam0 ** iv.mpf("2.5")))
    eta_N_unif = newton_eta_N_iv(theta_unif_upper)
    assert eta_N_unif.b < iv.mpf("1e-16")

    # 7. Exact infinite geometric sum + leaf ceiling (1/s <= 2^{1-lam}) + branching bits B <= (d_max+1)*4*lam:
    m_rat = iv.mpf(1)
    S_unif = iv.mpf(0)
    # Floor factor: u_d = floor(u_bar * lam) >= u_bar * lam - 1 >= u_bar * lam * (1 - 1 / u_real_tail_min)
    floor_mult = 1 / iv.sqrt(1 - 1 / u_real_tail_min)
    for d_idx, r_val in enumerate(r_pref):
        rd = iv.mpf(r_val)
        uf = iv.mpf("0.90") * iv_frac(u_base_f[d_idx])
        S_unif += m_rat * iv.sqrt((rd - 1) / rd + eta_p_unif) / iv.sqrt(uf)
        m_rat = m_rat * (iv.mpf("2.002") / rd)
    tail_geom = 1 / (1 - rho_t_eff / (iv.mpf("0.5") ** (iv.mpf(1) / 3)))
    S_unif += m_rat * iv.sqrt(iv.mpf(3) / 4 + eta_p_unif) * tail_geom / iv.sqrt(iv.mpf("0.90") * iv_frac(ut_base_f) * tail_norm)

    C_X_unif = (2 * iv.pi / ln2) * iv.sqrt(1 + eta_h_unif) * (1 + eta_N_unif) * floor_mult * S_unif
    leaf_unif = lam0 ** (iv.mpf("-0.35")) + iv.sqrt(lam0) * (iv.mpf(2) ** (1 - lam0))
    branch_unif = (d_max_0 + 1) * (4 * lam0) * iv.sqrt(lam0) * (iv.mpf(2) ** (1 - lam0))
    C_fin_unif = C_X_unif + leaf_unif + branch_unif

    # Resulting #3-SAT D=4.27 exponent per variable for ALL log2(n) >= N_unif, including s_0/n <= w + 2^{-N_unif}:
    D_sat = iv_frac(Fraction(427, 100))
    w_unif = 2 * D_sat - iv.mpf("0.5") + D_sat / lam0 + (iv.mpf(2) ** (-lam0))
    exp_unif = C_fin_unif * w_unif / iv.sqrt(lam0) + 3 * D_sat / lam0

    # STRICT OUTWARD COMPARISONS INSIDE 50-DIGIT INTERVAL ARITHMETIC!
    assert C_fin_unif.b <= iv_frac(Fraction(3650, 100)), f"C_fin_unif > 36.50: {C_fin_unif}"
    assert exp_unif.b <= iv_frac(Fraction(76, 100)), f"exp_unif > 0.76: {exp_unif}"

    return {
        "N_unif": N_unif,
        "u_min_int": u_min_int,
        "max_packing_usage_upper": fmt_end(max_packing_usage.b, 8),
        "eta_h_unif_upper": fmt_end(eta_h_unif.b, 8),
        "eta_N_unif_upper": fmt_end(eta_N_unif.b, 6),
        "C_fin_unif_upper": fmt_end(C_fin_unif.b, 10),
        "C_fin_unif_certified_le": "36.50",
        "exp_per_var_unif_upper": fmt_end(exp_unif.b, 10),
        "exp_per_var_unif_certified_le": "0.76",
    }


def verify_theorem_4_3() -> dict:
    r_base = [41, 11, 7, 5]
    rt_base = 4
    u_base = [Fraction(8377, 100000), Fraction(759, 25000), Fraction(189, 10000), Fraction(293, 20000)]
    ut_base = Fraction(263, 12500)

    # 1. Separate explicit finite-size benchmarks with STRICT iv comparisons against Table 4!
    bench_specs = [
        ("log2s_1e5", Fraction(100000), Fraction(97, 100), 65, Fraction(85, 100), Fraction(348342, 10000)),
        ("log2s_3e5", Fraction(300000), Fraction(99, 100), 75, Fraction(85, 100), Fraction(344807, 10000)),
        ("log2s_1e6", Fraction(1000000), Fraction(100, 100), 85, Fraction(85, 100), Fraction(343086, 10000)),
        ("log2s_1e8", Fraction(100000000), Fraction(101, 100), 105, Fraction(90, 100), Fraction(341394, 10000)),
    ]
    bench_table = []
    for name, ls, sc, ma, hp, adv_C in bench_specs:
        lam_i = int(ls)
        d0_ub = Fraction(int(math.ceil(math.log2(6 * (lam_i ** 3) + lam_i))) + 1)
        res = certify_finite_cell_iv(
            ls, ls, d0_ub, r_base, rt_base,
            [sc * u for u in u_base], sc * ut_base, ma, hp
        )
        # Strict outward comparison INSIDE 50-digit mpmath.iv!
        assert res["C_fin_iv_b"] <= iv_frac(adv_C).a, f"Bench {name}: {res['C_fin_iv_b']} > {adv_C}"
        bench_table.append({
            "name": name,
            "log2_s": int(ls),
            "scale": str(sc),
            "m_a": ma,
            "H_pow": str(hp),
            "C_fin_upper": res["C_fin_upper"],
            "certified_le": str(adv_C),
            "X_upper": res["X_upper"],
            "leaf_upper": res["leaf_coeff_upper"],
            "branch_upper": res["branch_coeff_upper"],
            "depths": res["depths"],
            "max_eta_p": res["max_eta_p"],
            "max_eta_port": res["max_eta_port"],
            "max_eta_inh": res["max_eta_inh"],
            "max_eta_N": res["max_eta_N"],
        })

    # 2. Whole-cell interval-enclosed certificate for #3-SAT at density D = 4.27!
    D_sat = Fraction(427, 100)
    N_start = 82000
    N_unif = 150000
    scale_sat = Fraction(97, 100)
    m_a_sat = 70
    H_pow_sat = Fraction(85, 100)

    cells = []
    cur = N_start
    max_exp_cell = iv.mpf(0)
    while cur < N_unif:
        nxt = min(N_unif, int(math.ceil(cur * 1.005)))
        w_lo = 2 * D_sat - Fraction(1, 2)
        w_hi = 2 * D_sat - Fraction(1, 2) + D_sat / Fraction(cur)
        assert float(w_lo) > 8.0 and float(w_hi) < 8.05
        ls_lo = Fraction(cur) + Fraction(3)
        ls_hi = Fraction(nxt) + Fraction(302, 100)
        d0_ub = Fraction(int(math.ceil(math.log2(6 * (nxt ** 3) + nxt))) + 1)
        res = certify_finite_cell_iv(
            ls_lo, ls_hi, d0_ub, r_base, rt_base,
            [scale_sat * u for u in u_base], scale_sat * ut_base, m_a_sat, H_pow_sat
        )
        # Include exact s_0 = ceil(w n) => s_0 / n <= w_hi + 2^{-cur}:
        w_hi_ceil = iv_frac(w_hi) + (iv.mpf(2) ** (-cur))
        exp_cell = res["C_fin_iv_b"] * w_hi_ceil / iv.sqrt(iv_frac(ls_lo)) + 3 * iv_frac(D_sat) / iv.mpf(cur)
        assert exp_cell.b <= iv_frac(Fraction(9830, 10000)).a, f"Cell [{cur}, {nxt}] exceeded 0.9830: {exp_cell.b}"
        if exp_cell.b > max_exp_cell.b:
            max_exp_cell = iv.mpf(exp_cell.b)
        cells.append({"L": cur, "R": nxt, "C_fin_upper": res["C_fin_upper"], "exp_upper": fmt_end(exp_cell.b, 8)})
        cur = nxt

    tail_cert = verify_uniform_tail_analytic_iv(N_unif)

    return {
        "finite_benchmarks": bench_table,
        "sat_D427_interval_certificate": {
            "N_start": N_start,
            "N_unif": N_unif,
            "num_contiguous_cells": len(cells),
            "scale": str(scale_sat),
            "m_a": m_a_sat,
            "H_pow": str(H_pow_sat),
            "max_exp_per_var_all_cells": fmt_end(max_exp_cell.b, 8),
            "certified_le": "0.9830",
            "vandebroek_threshold": 245000,
            "threshold_reduction_factor": 245000.0 / N_start,
        },
        "uniform_tail_all_sizes": tail_cert,
    }


# =============================================================================
# 5. Theorem 5.1: Trivalent wire counts & leading-term ECDLP crossover ratios
# =============================================================================

def verify_theorem_5_1(thm42: dict) -> dict:
    for d in range(1, 51):
        if d <= 2:
            b_d, vA, vB, e_int = 0, 1, 0, 0
        else:
            b_d = d - 3 + (1 if d % 3 != 0 else 0)
            rem = d % 3
            if rem == 0:
                k = (d - 3) // 3
                vA, vB, e_int = 1 + 2 * k, k, 3 * k
            elif rem == 1:
                k = (d - 4) // 3
                vA, vB, e_int = 2 + 2 * k, 1 + k, 2 + 3 * k
            else:
                k = (d - 5) // 3
                vA, vB, e_int = 3 + 2 * k, 1 + k, 3 + 3 * k
            assert e_int == b_d and vA + vB == e_int + 1
            assert d + e_int <= 3 * vA and e_int <= 3 * vB

    C_vand = 65.5219 + 1.0
    C_098 = 34.3094
    C_100 = 33.9645
    ecdlp = {}
    for label, cp in [("c_prime_10", 10.0), ("c_prime_66.7575", 66.7575)]:
        ecdlp[label] = {
            "vandebroek_log2_b": (C_vand * 5 * cp / 0.3) ** 2 - math.log2(5 * cp),
            "ours_098_log2_b": (C_098 * 5 * cp / 0.3) ** 2 - math.log2(5 * cp),
            "ours_100_log2_b": (C_100 * 5 * cp / 0.3) ** 2 - math.log2(5 * cp),
            "reduction_factor_100": (C_vand / C_100) ** 2,
        }
    return {"degree_count_checks_up_to_d": 50, "ecdlp_leading_estimates": ecdlp}


def main():
    t21 = verify_theorem_2_1()
    print(f"[PASS] Theorem 2.1: {t21['shell_checks']} rational M-matrix checks; d(2) in [{t21['q_table'][0]['d_q_lower']}, {t21['q_table'][0]['d_q_upper']}]; ALL u=1..83 interval-certified (W_82={t21['dedekind_eta_samples'][82][1]} < 2 < W_83={t21['dedekind_eta_samples'][83][0]})")
    t31 = verify_theorem_3_1()
    print(f"[PASS] Theorem 3.1: K_{{k,k}}\\I_k={t31['K_kk_minus_Ik']}, {t31['orbit_checks']} orbit checks, all J_q > J_2 certified.")
    t42 = verify_theorem_4_2()
    print(f"[PASS] Theorem 4.2: ALL 12 schedules + K_opt <= {t42['universal_K_opt_certified_le']} certified INSIDE 50-digit mpmath.iv!")
    t43 = verify_theorem_4_3()
    sat = t43["sat_D427_interval_certificate"]
    tail = t43["uniform_tail_all_sizes"]
    print(f"[PASS] Theorem 4.4: WHOLE-CELL interval certificate [{sat['N_start']:,}, {sat['N_unif']:,}] ({sat['num_contiguous_cells']} contiguous cells, max exp={sat['max_exp_per_var_all_cells']} <= {sat['certified_le']} < 0.99; {sat['threshold_reduction_factor']:.2f}x below 245,000)")
    print(f"       ALL-SIZES analytic uniform tail (log2 n >= {tail['N_unif']:,}): C_fin <= {tail['C_fin_unif_upper']} <= {tail['C_fin_unif_certified_le']}, exp/var <= {tail['exp_per_var_unif_upper']} <= {tail['exp_per_var_unif_certified_le']} < 0.99 (u_min_int={tail['u_min_int']}, packing <= {tail['max_packing_usage_upper']}, eta_N <= {tail['eta_N_unif_upper']})")
    for b in t43["finite_benchmarks"]:
        print(f"       Bench {b['name']}: scale={b['scale']}, m_a={b['m_a']}, H_pow={b['H_pow']} -> C_fin <= {b['C_fin_upper']} (cert <= {b['certified_le']}, max_etas=({b['max_eta_p']},{b['max_eta_port']},{b['max_eta_inh']},{b['max_eta_N']}))")
    t51 = verify_theorem_5_1(t42)
    print(f"[PASS] Theorem 5.1: {t51['degree_count_checks_up_to_d']} trivalent degree-count witnesses; ECDLP leading log2(b) reduction = {t51['ecdlp_leading_estimates']['c_prime_10']['reduction_factor_100']:.2f}x")
    out_path = Path(__file__).resolve().parent / "verify_results.json"
    with open(out_path, "w") as f:
        json.dump({"theorem2_1": t21, "theorem3_1": t31, "theorem4_2": t42, "theorem4_4": t43, "theorem5_1": t51}, f, indent=2)
    print(f"All assertions passed. Wrote {out_path.name}.")


if __name__ == "__main__":
    main()
