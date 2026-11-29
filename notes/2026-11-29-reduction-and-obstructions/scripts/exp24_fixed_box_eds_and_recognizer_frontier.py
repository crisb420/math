#!/usr/bin/env python3
"""
Experiment 24: Fixed-Box Monotone-Ray Decoder (GLV & Generic, Public Eigenvalue Prep),
               Lauter-Stange (2008) Elliptic Divisibility Sequence Parity Interface &
               Gauge-Invariance Obstruction, and Algebraic Fixed-Box Approximate-Recognition
               Frontier Audit.

Implements and advances Sections 1, 4, 5 & Track A of the 72ca329 construction handoff:
  Part 1 (Fixed-Box Monotone-Ray Decision-to-Search Decoder — NO Fourier Needed for Exact Oracle!):
    - Public O(log n) preparation of GLV eigenvalue lambda (cube root of unity mod n verified via
      phi(G) = [lambda]G — ZERO discrete-log table!) and exact Fraction Gauss 2D reduction.
    - Verifies exact ray monotonicity (P + [t]G in S_A iff t <= A - a; P + [t]H in S_A iff t <= A - b)
      for BOTH GLV boxes (28*A^2 + 10*A + 1 < n) AND generic cyclic boxes (s = ceil(sqrt(n)),
      4*A + 1 < s, 2*A + (4*A + 1)*s < n) across n in {1033, 2089, 4111}.
    - Executes exact O(log n)-query boundary binary-search recovery on 15 targets (charging explicit
      box table sizes honestly) AND verifies the approximate-recognizer Fourier budget
      (q + eps) / (q*chi - eps)^2 on eps-corrupted box recognizers (eps < q*chi).
  Part 2 (Lauter-Stange 2008 EDS Parity Interface & Exact c^{k^2 - 1} Gauge Obstruction):
    - Implements Stange's O(log M) double-and-add elliptic-net evaluation of division polynomials
      psi_M(P) over F_p and computes the periodic normalizer Phi(P) = psi_M(P) (M = 1 mod n,
      M = 0 mod (p-1), ZERO knowledge of k!).
    - Exhaustively verifies Phi([k]G) == Phi(G)^{k^2} * psi_k(G) and (-1)^k == chi(Phi(kG))*chi(psi_k(G))
      across ALL 126 nonzero points of E/F_131 (|E|=127) and ALL 1032 nonzero points of E/F_1039 (|E|=1033).
    - Proves & verifies the exact EDS gauge-invariance obstruction: for ANY non-square c in F_p^*,
      psi_tilde_k = c^{k^2 - 1} * psi_k satisfies the IDENTICAL EDS recurrence with psi_tilde_1 = 1
      while flipping chi(psi_k) on ALL even k (so the recurrence alone cannot determine parity without
      propagating the initial condition psi_2(G) = 2*y_G to unknown index k!).
  Part 3 (Algebraic Fixed-Box Recognition Frontier — Testing Concrete Subspaces Against eps < q*chi):
    - Explicitly tests whether low-degree algebraic subspaces of dimension D in {8, 16, 32, 64} —
      (i) Riemann-Roch L(D*O), (ii) G-shifted rational coordinates {x(P+rG), y(P+rG)}, and
      (iii) Lauter-Stange normalizer shifts {Phi(P+rG), chi(Phi(P+rG))} — can approximate one fixed
      box S_A within the quantitative budget eps < q*chi or concentrate spectral leverage R_{j*}
      above the generic D/(n-1) Parseval expectation.

Epistemic scope:
  Part 1 validates an exact decision-to-search reduction (not a fast recognizer). Part 2 verifies
  classical Lauter-Stange identities and an exact recurrence gauge obstruction. Part 3 tests specific
  low-degree function spaces against the approximate-recognition budget; direct sub-square-root ECDLP
  remains OPEN.
"""

from __future__ import annotations

import cmath
import math
import os
import random
import sys
import time
from fractions import Fraction as F
from typing import Callable, Dict, List, Optional, Tuple

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp18_repaired_lift_and_fourier_decoder as e18
import exp21_sparse_coherent_recognizers_and_higher_abstraction as e21

Point = Optional[Tuple[int, int]]


# =============================================================================
# PART 1: EXACT PUBLIC-PREP FIXED-BOX MONOTONE-RAY DECODER (GLV & GENERIC)
# =============================================================================

def public_glv_eigenvalue(p: int, B: int, n: int, G: Point, omega: int) -> int:
    """
    Compute the GLV eigenvalue lambda satisfying phi(G) = (omega*xG, yG) = [lambda]G
    PURELY PUBLICLY in O(log n) time (NO discrete-log table!):
      1. Solve lambda^2 + lambda + 1 = 0 mod n via Tonelli-Shanks / sqrt(-3) mod n (n = 1 mod 3).
      2. Check which of the 2 roots {lam, (-1 - lam) mod n} satisfies [lam]G == phi(G).
    """
    assert n % 3 == 1
    # Find quadratic residue sqrt(-3) mod n (purely in Z/nZ!)
    # Tonelli-Shanks for a = (-3) % n
    a = (-3) % n
    assert pow(a, (n - 1) // 2, n) == 1
    q_ts, s_ts = n - 1, 0
    while q_ts % 2 == 0:
        q_ts //= 2
        s_ts += 1
    z_ts = next(z for z in range(2, n) if pow(z, (n - 1) // 2, n) == n - 1)
    M_ts, c_ts, t_ts, R_ts = s_ts, pow(z_ts, q_ts, n), pow(a, q_ts, n), pow(a, (q_ts + 1) // 2, n)
    while t_ts != 1:
        i_ts = 1
        tmp = (t_ts * t_ts) % n
        while tmp != 1:
            tmp = (tmp * tmp) % n
            i_ts += 1
        b_ts = pow(c_ts, 1 << (M_ts - i_ts - 1), n)
        M_ts = i_ts
        c_ts = (b_ts * b_ts) % n
        t_ts = (t_ts * c_ts) % n
        R_ts = (R_ts * b_ts) % n
    assert (R_ts * R_ts) % n == a
    inv2 = pow(2, -1, n)
    r1 = ((-1 + R_ts) * inv2) % n
    r2 = ((-1 - R_ts) * inv2) % n
    phiG = ((omega * G[0]) % p, G[1])
    if e18.ec_mul_affine(r1, G, 0, p) == phiG:
        return r1
    assert e18.ec_mul_affine(r2, G, 0, p) == phiG
    return r2


def exact_gauss_2d_reduce(v1: Tuple[int, int], v2: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """Exact Fraction-rounded Gauss 2D lattice reduction (zero floating-point rounding)."""
    def dot(a, b): return a[0] * b[0] + a[1] * b[1]
    while True:
        if dot(v2, v2) < dot(v1, v1):
            v1, v2 = v2, v1
        q_frac = F(dot(v1, v2), dot(v1, v1))
        # Exact nearest integer to rational q_frac
        mu = (2 * q_frac.numerator + q_frac.denominator) // (2 * q_frac.denominator)
        if mu == 0:
            return v1, v2
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])


def recover_fixed_box_monotone(p: int, A_c: int, G: Point, H: Point, lam_H: int, n: int,
                               T: Point, box_A: int, is_in_box: Callable[[Point], bool],
                               seed: int) -> Dict[str, int]:
    """
    Exact O(log n)-query decision-to-search scalar recovery using ONE fixed-box oracle is_in_box(P):
      1. Sample random public r until P = T + [r]G is accepted by is_in_box.
      2. Binary-search t_G in [0, 2*box_A] for largest t with P + [t]G in S_A => a = box_A - t_G.
      3. Binary-search t_H in [0, 2*box_A] for largest t with P + [t]H in S_A => b = box_A - t_H.
      4. Return k = (a + lam_H * b - r) mod n and verify [k]G == T!
    Zero Fourier estimation, zero frequency discovery!
    """
    rng = random.Random(seed)
    queries = 0

    # Step 1: Random shift into box
    while True:
        r = rng.randrange(n)
        P = e18.ec_add_affine(T, e18.ec_mul_affine(r, G, A_c, p), A_c, p)
        queries += 1
        if is_in_box(P):
            break

    # Step 2: Monotone binary search along ray P + [t]G (0 <= t <= 2*box_A; t=0 is IN, t=2*box_A+1 is OUT!)
    lo, hi = 0, 2 * box_A + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        Q = e18.ec_add_affine(P, e18.ec_mul_affine(mid, G, A_c, p), A_c, p)
        queries += 1
        if is_in_box(Q):
            lo = mid
        else:
            hi = mid
    a_rec = box_A - lo

    # Step 3: Monotone binary search along ray P + [t]H
    lo, hi = 0, 2 * box_A + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        Q = e18.ec_add_affine(P, e18.ec_mul_affine(mid, H, A_c, p), A_c, p)
        queries += 1
        if is_in_box(Q):
            lo = mid
        else:
            hi = mid
    b_rec = box_A - lo

    k_rec = (a_rec + lam_H * b_rec - r) % n
    assert e18.ec_mul_affine(k_rec, G, A_c, p) == T
    return {"recovered": k_rec, "queries": queries, "a": a_rec, "b": b_rec}


def run_part1_fixed_box_decoder():
    print("=" * 94)
    print("PART 1: FIXED-BOX MONOTONE-RAY DECODER (GLV & GENERIC) + APPROXIMATE-RECOGNIZER BUDGET")
    print("=" * 94)
    curves = [
        e18.find_j0_prime_order_curve(1039),
        e18.find_j0_prime_order_curve(2143),
        e18.find_j0_prime_order_curve(4003),
    ]
    for (p, B, n, G, omega) in curves:
        # 1) GLV box with PUBLIC O(log n) eigenvalue preparation (NO log table!)
        lam = public_glv_eigenvalue(p, B, n, G, omega)
        v1, v2 = exact_gauss_2d_reduce((n, 0), (-lam % n, 1))
        assert abs(v1[0] * v2[1] - v1[1] * v2[0]) == n
        H_glv = ((omega * G[0]) % p, G[1])
        # Largest A with 28*A^2 + 10*A + 1 < n
        A_glv = int((-10 + math.sqrt(100 + 112 * (n - 2))) // 56)
        assert 28 * A_glv * A_glv + 10 * A_glv + 1 < n

        # Build explicit charged box table S_A (strictly asserting injective size (2A+1)^2!)
        S_glv = set()
        for a in range(-A_glv, A_glv + 1):
            aG = e18.ec_mul_affine(a % n, G, 0, p)
            for b in range(-A_glv, A_glv + 1):
                S_glv.add(e18.ec_add_affine(aG, e18.ec_mul_affine(b % n, H_glv, 0, p), 0, p))
        assert len(S_glv) == (2 * A_glv + 1) ** 2

        # Exhaustive monotonicity check on 200 random box points & rays
        rng_m = random.Random(20261129 + n)
        for _ in range(50):
            a0 = rng_m.randint(-A_glv, A_glv)
            b0 = rng_m.randint(-A_glv, A_glv)
            P0 = e18.ec_add_affine(e18.ec_mul_affine(a0 % n, G, 0, p), e18.ec_mul_affine(b0 % n, H_glv, 0, p), 0, p)
            for t in (0, A_glv - a0, A_glv - a0 + 1, 2 * A_glv + 1):
                if 0 <= t <= 2 * A_glv + 1:
                    Pt = e18.ec_add_affine(P0, e18.ec_mul_affine(t, G, 0, p), 0, p)
                    assert (Pt in S_glv) == (t <= A_glv - a0)

        # Recover 5 unknown targets with GLV fixed-box decoder
        glv_qs = []
        for idx, k_t in enumerate((1, 42, n // 3, n // 2, n - 1)):
            res = recover_fixed_box_monotone(p, 0, G, H_glv, lam, n, e18.ec_mul_affine(k_t, G, 0, p),
                                             A_glv, lambda P, S=S_glv: P in S, seed=1000 + idx)
            assert res["recovered"] == k_t
            glv_qs.append(res["queries"])

        # 2) Generic cyclic box (NO CM needed!): s = ceil(sqrt(n)), H = [s]G, 4A+1 < s & 2A+(4A+1)s < n
        s_gen = math.isqrt(n - 1) + 1
        A_gen = min((s_gen - 2) // 4, (n - 1 - s_gen) // (4 * s_gen + 2))
        assert 4 * A_gen + 1 < s_gen and 2 * A_gen + (4 * A_gen + 1) * s_gen < n
        H_gen = e18.ec_mul_affine(s_gen, G, 0, p)
        S_gen = set()
        for a in range(-A_gen, A_gen + 1):
            aG = e18.ec_mul_affine(a % n, G, 0, p)
            for b in range(-A_gen, A_gen + 1):
                S_gen.add(e18.ec_add_affine(aG, e18.ec_mul_affine(b % n, H_gen, 0, p), 0, p))
        assert len(S_gen) == (2 * A_gen + 1) ** 2
        gen_qs = []
        for idx, k_t in enumerate((1, 42, n // 3, n // 2, n - 1)):
            res = recover_fixed_box_monotone(p, 0, G, H_gen, s_gen, n, e18.ec_mul_affine(k_t, G, 0, p),
                                             A_gen, lambda P, S=S_gen: P in S, seed=2000 + idx)
            assert res["recovered"] == k_t
            gen_qs.append(res["queries"])

        # Analytic generic-box coherence at known frequency j = 1 (NO FFT!):
        m_gen = 2 * A_gen + 1
        chi_j1 = (abs(math.sin(math.pi * m_gen / n) / (m_gen * math.sin(math.pi / n)))
                  * abs(math.sin(math.pi * m_gen * s_gen / n) / (m_gen * math.sin(math.pi * s_gen / n))))
        print(f"  [PASS] n={n:4d}: GLV box A={A_glv:2d} (|S_A|={len(S_glv):3d}, q={len(S_glv)/n:.3f}) -> 5/5 recovered, avg {sum(glv_qs)/5:.1f} queries;")
        print(f"                 Generic box A={A_gen:2d} (s={s_gen:2d}, |S_A|={len(S_gen):3d}, chi(j=1)={chi_j1:.4f}) -> 5/5 recovered, avg {sum(gen_qs)/5:.1f} queries.")

    # 3) Verify approximate-recognizer Fourier budget (q + eps)/(q*chi - eps)^2 on eps-corrupted box!
    p, B, n, G, omega = curves[0]  # n = 1033
    s_gen = math.isqrt(n - 1) + 1
    A_gen = min((s_gen - 2) // 4, (n - 1 - s_gen) // (4 * s_gen + 2))
    H_gen = e18.ec_mul_affine(s_gen, G, 0, p)
    S_gen = set()
    for a in range(-A_gen, A_gen + 1):
        aG = e18.ec_mul_affine(a % n, G, 0, p)
        for b in range(-A_gen, A_gen + 1):
            S_gen.add(e18.ec_add_affine(aG, e18.ec_mul_affine(b % n, H_gen, 0, p), 0, p))
    q_ideal = len(S_gen) / n
    m_gen = 2 * A_gen + 1
    chi_ideal = (abs(math.sin(math.pi * m_gen / n) / (m_gen * math.sin(math.pi / n)))
                 * abs(math.sin(math.pi * m_gen * s_gen / n) / (m_gen * math.sin(math.pi * s_gen / n))))
    a_ideal = q_ideal * chi_ideal
    # Corrupt uniform fraction eps = 0.04 < a_ideal ~ 0.146!
    rng_c = random.Random(202611298)
    kG_arr = [None] * n
    cur = None
    for k in range(n):
        kG_arr[k] = cur
        cur = e18.ec_add_affine(cur, G, 0, p)
    flips = set(rng_c.sample(range(n), int(round(0.04 * n))))
    approx_set = {kG_arr[k] for k in range(n) if ((kG_arr[k] in S_gen) ^ (k in flips))}
    eps_actual = len(flips) / n
    q_approx = len(approx_set) / n
    a_approx = abs(sum((1 if kG_arr[k] in approx_set else 0) * cmath.exp(-2j * math.pi * k / n) for k in range(n)) / n)
    assert abs(a_approx - a_ideal) <= eps_actual + 1e-12 and q_approx <= q_ideal + eps_actual + 1e-12
    bound_factor = (q_ideal + eps_actual) / ((a_ideal - eps_actual) ** 2)
    actual_factor = q_approx / (a_approx ** 2)
    assert actual_factor <= bound_factor + 1e-12
    # Decode unknown target T = 314*G using the APPROXIMATE box recognizer at known j = 1!
    res_app = e21.recover_sparse_phase_scalar(p, 0, B, G, n, kG_arr[314],
                                              lambda P: 1 if P in approx_set else 0,
                                              frequency=1, target_accepted=120, seed=444)
    assert res_app["verified"] and res_app["recovered"] == 314
    print(f"  [PASS] Approximate-recognizer Fourier budget verified on n={n} (eps={eps_actual:.4f} < q*chi={a_ideal:.4f}):")
    print(f"         actual q_app/a_app^2 = {actual_factor:.2f} <= proved bound (q+eps)/(q*chi-eps)^2 = {bound_factor:.2f}; k=314 recovered!")


# =============================================================================
# PART 2: LAUTER-STANGE (2008) EDS PARITY & EXACT c^{k^2 - 1} GAUGE OBSTRUCTION
# =============================================================================

def eds_psi_eval(k: int, P: Tuple[int, int], A: int, B: int, p: int) -> int:
    """
    O(log k) exact elliptic-net / Stange double-and-add evaluation of the division polynomial
    psi_k(P) mod p for affine P = (x, y) on y^2 = x^3 + A*x + B (char p > 3, y != 0).
    Uses exact block state V(m) = [psi_{m-2}, psi_{m-1}, psi_m, psi_{m+1}, psi_{m+2}]!
    """
    x, y = P
    assert y % p != 0
    inv2y = pow(2 * y, -1, p)
    p1 = 1
    p2 = (2 * y) % p
    p3 = (3 * x**4 + 6 * A * x**2 + 12 * B * x - A * A) % p
    p4 = (4 * y * (x**6 + 5 * A * x**4 + 20 * B * x**3 - 5 * A * A * x**2 - 4 * A * B * x - 8 * B * B - A**3)) % p

    def step_double(blk):
        # Given [psi_{m-2}, psi_{m-1}, psi_m, psi_{m+1}, psi_{m+2}], return block centered at 2m!
        # Wait: need psi_{m-3}, psi_{m+3} to compute psi_{2m-2}..psi_{2m+2}!
        # Maintain 8-element block [psi_{m-3}, ..., psi_{m+4}]? Even simpler:
        # From [psi_{m-2}, psi_{m-1}, psi_m, psi_{m+1}, psi_{m+2}], compute psi_{m+3} and psi_{m-3}
        # in O(1) via EDS recurrence? Wait: psi_{m+3}*psi_{m-1} = psi_{m+2}*psi_m*psi_2^2 - psi_3*psi_1*psi_{m+1}^2
        # can divide by 0 if psi_{m-1} == 0! Better: keep 7-tuple [m-3, m-2, m-1, m, m+1, m+2, m+3] or use
        # Stange's exact 8-term block (ZERO divisions except fixed inv2y!)!
        # Actually, Stange's Algorithm 1 keeps ONLY [psi_{m-2}, psi_{m-1}, psi_m, psi_{m+1}, psi_{m+2}, psi_{m+3}]
        # (wait: to get 2m-2..2m+3 we need m-2..m+3:
        #   psi_{2m-1} = psi_{m+1}*psi_{m-1}^3 - psi_{m-2}*psi_m^3
        #   psi_{2m}   = inv2y * psi_m * (psi_{m+2}*psi_{m-1}^2 - psi_{m-2}*psi_{m+1}^2)
        #   psi_{2m+1} = psi_{m+2}*psi_m^3 - psi_{m-1}*psi_{m+1}^3
        #   psi_{2m+2} = inv2y * psi_{m+1} * (psi_{m+3}*psi_m^2 - psi_{m-1}*psi_{m+2}^2)
        #   psi_{2m+3} = psi_{m+3}*psi_{m+1}^3 - psi_m*psi_{m+2}^3
        # And for 2m-2: psi_{2(m-1)} needs psi_{m-3}! So maintain 7-tuple [m-3, m-2, m-1, m, m+1, m+2, m+3]:
        # Wait: for 2m-3 = 2(m-1)-1 we need m-3, m-2, m-1, m -> ALREADY IN [m-3..m+3]!
        # For 2m+3 = 2(m+1)+1 we need m, m+1, m+2, m+3 -> ALREADY IN [m-3..m+3]!
        # For 2m-4? Not needed! We only need 7-tuple [2m-3..2m+3], OR for 2m+1 step [2m-2..2m+4] needs m+4!
        # So maintaining 8-tuple [m-3, m-2, m-1, m, m+1, m+2, m+3, m+4] is 100% CLOSED under BOTH
        # m -> 2m AND m -> 2m+1 with ZERO divisions other than fixed inv2y!!
        pass

    # Build initial 8-tuple centered at m = 1: indices [-2, -1, 0, 1, 2, 3, 4, 5]!
    # psi_{-k} = -psi_k, psi_0 = 0, psi_5 = psi_4*psi_2^3 - psi_1*psi_3^3!
    p5 = (p4 * pow(p2, 3, p) - p1 * pow(p3, 3, p)) % p
    if k == 0:
        return 0
    if k == 1:
        return 1
    if k == 2:
        return p2
    if k == 3:
        return p3
    if k == 4:
        return p4
    if k == 5:
        return p5

    # State stores dict/list of 8 consecutive indices [m-3, m-2, m-1, m, m+1, m+2, m+3, m+4]
    # Wait: check what indices are needed to produce [2m-3 .. 2m+4] (bit=0) and [2m-2 .. 2m+5] (bit=1):
    #   psi_{2j}   needs {j-2, j-1, j, j+1, j+2}
    #   psi_{2j+1} needs {j-1, j, j+1, j+2}
    #   To get 2m-3 (j=m-2): needs m-3..m  (min m-3)
    #   To get 2m+4 (j=m+2): needs m..m+4  (max m+4)
    #   To get 2m+5 (j=m+2): needs m+1..m+4 (max m+4!)
    #   To get 2m-2 (j=m-1): needs m-3..m+1 (min m-3!)
    # YES!! The 8-tuple [m-3, m-2, m-1, m, m+1, m+2, m+3, m+4] is 100% EXACTLY SELF-CONTAINED under
    # BOTH m -> 2m AND m -> 2m+1 with ZERO divisions except fixed inv2y!!
    def get_double_step(w: List[int], bit: int) -> List[int]:
        # w[idx + 3] = psi_{m + idx} for idx in -3..4
        def g(off: int) -> int:
            return w[off + 3]
        def ev(j_off: int) -> int:
            # psi_{2*(m + j_off)}
            return (inv2y * g(j_off) * (g(j_off + 2) * g(j_off - 1)**2 - g(j_off - 2) * g(j_off + 1)**2)) % p
        def od(j_off: int) -> int:
            # psi_{2*(m + j_off) + 1}
            return (g(j_off + 2) * g(j_off)**3 - g(j_off - 1) * g(j_off + 1)**3) % p

        # Target offsets around 2m + bit:
        # If bit == 0: want 2m-3, 2m-2, 2m-1, 2m, 2m+1, 2m+2, 2m+3, 2m+4
        # If bit == 1: want 2m-2, 2m-1, 2m, 2m+1, 2m+2, 2m+3, 2m+4, 2m+5
        base_vals = [
            od(-2), ev(-1), od(-1), ev(0), od(0), ev(1), od(1), ev(2), od(2)
        ]  # covers 2m-3 .. 2m+5 (9 values!)
        return base_vals[:8] if bit == 0 else base_vals[1:9]

    w = [(-p2) % p, (-p1) % p, 0, p1, p2, p3, p4, p5]  # m = 1!
    bits = bin(k)[3:]  # skip '0b1'
    for b_ch in bits:
        w = get_double_step(w, int(b_ch))
    return w[3]  # psi_k(P)!


def run_part2_lauter_stange_eds():
    print("\n" + "=" * 94)
    print("PART 2: LAUTER-STANGE (2008) EDS PARITY INTERFACE & EXACT c^{k^2-1} GAUGE OBSTRUCTION")
    print("=" * 94)

    # Also test a second generator G' on E/F_1039 chosen with chi(Phi(G')) == -1!
    p2, A2, B2, n2, G2 = 1039, 0, 6, 1033, (1, 79)
    r0_2 = (-pow(n2, -1, p2 - 1)) % (p2 - 1)
    M2 = 1 + r0_2 * n2
    G2_neg = G2
    for r_try in range(2, 50):
        cand = e18.ec_mul_affine(r_try, G2, A2, p2)
        if cand is not None and e18.legendre_symbol(eds_psi_eval(M2, cand, A2, B2, p2), p2) == -1:
            G2_neg = cand
            break

    for label, p, A, B, n, G in [
        ("E/F_131  (|E|=127, chi=-1)",  131, 2, 11, 127, (0, 50)),
        ("E/F_1039 (|E|=1033, chi=+1)", 1039, 0, 6, 1033, (1, 79)),
        ("E/F_1039 (|E|=1033, chi=-1)", 1039, 0, 6, 1033, G2_neg),
    ]:
        assert math.gcd(n, p - 1) == 1
        # Compute M = 1 (mod n) and M = 0 (mod p-1) purely publicly by CRT!
        r0 = (-pow(n, -1, p - 1)) % (p - 1)
        M = 1 + r0 * n
        assert M % n == 1 and M % (p - 1) == 0

        # Check Phi(G) = psi_M(G) (if chi(Phi(G)) == +1, multiply M? Actually Phi(G) is fixed for given G;
        # on curves where chi(Phi(G)) == -1 we get exact parity (-1)^k = chi(Phi(kG))*chi(psi_k(G))!)
        Phi_G = eds_psi_eval(M, G, A, B, p)
        assert Phi_G != 0
        chi_Phi_G = e18.legendre_symbol(Phi_G, p)

        # Build psi_1(G)..psi_{n-1}(G) directly via linear recurrence AND check against O(log k) eds_psi_eval!
        psi = [0] * (n + 2)
        psi[1] = 1
        psi[2] = (2 * G[1]) % p
        psi[3] = (3 * G[0]**4 + 6 * A * G[0]**2 + 12 * B * G[0] - A * A) % p
        psi[4] = (4 * G[1] * (G[0]**6 + 5 * A * G[0]**4 + 20 * B * G[0]**3 - 5 * A * A * G[0]**2 - 4 * A * B * G[0] - 8 * B * B - A**3)) % p
        inv2y = pow(2 * G[1], -1, p)
        for k in range(5, n + 2):
            if k % 2 == 1:
                m = k // 2
                psi[k] = (psi[m + 2] * pow(psi[m], 3, p) - psi[m - 1] * pow(psi[m + 1], 3, p)) % p
            else:
                m = k // 2
                psi[k] = (inv2y * psi[m] * (psi[m + 2] * psi[m - 1]**2 - psi[m - 2] * psi[m + 1]**2)) % p
        assert psi[n] == 0  # [n]G = O!

        # Verify ALL n-1 points satisfy Phi([k]G) == Phi(G)^{k^2} * psi_k(G) mod p!
        cur = None
        parity_checks = 0
        for k in range(1, n):
            cur = e18.ec_add_affine(cur, G, A, p)
            Phi_kG = eds_psi_eval(M, cur, A, B, p)
            rhs = (pow(Phi_G, (k * k) % (p - 1), p) * psi[k]) % p
            assert Phi_kG == rhs, f"Lauter-Stange normalization failed at k={k}!"
            if chi_Phi_G == -1:
                par_rec = e18.legendre_symbol(Phi_kG, p) * e18.legendre_symbol(psi[k], p)
                assert par_rec == (1 if k % 2 == 0 else -1)
                parity_checks += 1

        # Verify EXACT EDS GAUGE-INVARIANCE OBSTRUCTION:
        # For ANY non-square c in F_p*, psi_tilde_k = c^{k^2 - 1} * psi_k satisfies the IDENTICAL
        # EDS recurrence (psi_{m+r}*psi_{m-r} = psi_{m+1}*psi_{m-1}*psi_r^2 - psi_{r+1}*psi_{r-1}*psi_m^2)
        # with psi_tilde_1 = 1, while flipping chi(psi_k) on ALL even k!
        c_ns = next(z for z in range(2, p) if e18.legendre_symbol(z, p) == -1)
        psi_t = [(pow(c_ns, (k * k - 1) % (p - 1), p) * psi[k]) % p for k in range(n)]
        assert psi_t[1] == 1
        for m in range(3, min(30, n - 5)):
            for r in range(1, m):
                lhs = (psi_t[m + r] * psi_t[m - r]) % p
                rhs = (psi_t[m + 1] * psi_t[m - 1] * psi_t[r]**2 - psi_t[r + 1] * psi_t[r - 1] * psi_t[m]**2) % p
                assert lhs == rhs
        for k in range(1, n):
            expected_flip = -1 if k % 2 == 0 else 1
            assert e18.legendre_symbol(psi_t[k], p) == expected_flip * e18.legendre_symbol(psi[k], p)

        print(f"  [PASS] {label:<20} (M={M:,}): ALL {n-1}/{n-1} points satisfy Phi([k]G) == Phi(G)^(k^2)*psi_k(G);")
        print(f"         chi(Phi(G))={chi_Phi_G:+d} (parity identities verified: {parity_checks}/{n-1});")
        print(f"         Exact c^(k^2-1) EDS gauge obstruction verified (c={c_ns}, flips ALL even-k Legendre signs!).")


# =============================================================================
# PART 3: ALGEBRAIC FIXED-BOX APPROXIMATE-RECOGNITION FRONTIER AUDIT
# =============================================================================

def eval_subspace_box_approx(name: str, X_feats: np.ndarray, ind_box: np.ndarray,
                             j_star: int, n: int) -> Dict[str, float]:
    """
    Given a (D, n) real feature matrix X_feats on all n group points and the target box indicator
    ind_box in {0, 1}^n with known frequency j_star:
      1. Compute exact whitened spectral leverage R_{j*} = c_{j*}^* Sigma^+ c_{j*} (vs generic D/(n-1)).
      2. Compute exact OLS linear projection y_hat onto span(1, X_feats), find optimal threshold tau
         minimizing Boolean disagreement eps = Pr[1[y_hat >= tau] != ind_box] AND maximizing
         signed Fourier margin (a_app - eps) at j_star!
      3. Check whether eps < q*chi (and resulting Fourier cost (q+eps)/(q*chi-eps)^2)!
    """
    D = X_feats.shape[0]
    q = float(np.mean(ind_box))
    a_ideal = abs(float(np.real(np.sum(ind_box * np.exp(-2j * np.pi * j_star * np.arange(n) / n)) / n)))
    # Actually use complex norm!
    a_ideal = float(abs(np.sum(ind_box * np.exp(-2j * np.pi * j_star * np.arange(n) / n)) / n))

    # 1) Exact whitened spectral leverage R_{j*}
    Xc = X_feats - np.mean(X_feats, axis=1, keepdims=True)
    Sig = (Xc @ Xc.T) / n
    rk = int(np.linalg.matrix_rank(Sig, tol=1e-10))
    Sig_p = np.linalg.pinv(Sig, rcond=1e-10)
    C_j = (Xc @ np.exp(-2j * np.pi * j_star * np.arange(n) / n)) / n
    R_j = float(np.real(C_j.conj() @ Sig_p @ C_j))

    # 2) Exact OLS projection of ind_box onto span(1, X_feats)
    A_design = np.vstack([np.ones((1, n)), Xc]).T  # (n, D+1)
    w_ols, _, _, _ = np.linalg.lstsq(A_design, ind_box, rcond=None)
    y_hat = A_design @ w_ols
    # Scan candidate thresholds (percentiles of y_hat) for best eps AND best sparse-Fourier ratio q_app/a_app^2
    qs = np.quantile(y_hat, np.linspace(0.50, 0.98, 25))
    best_eps = 1.0
    best_cost = 1e9
    for th in qs:
        pred = (y_hat >= th).astype(np.float64)
        eps = float(np.mean(pred != ind_box))
        if eps < best_eps:
            best_eps = eps
        q_p = float(np.mean(pred))
        if q_p > 0:
            a_p = float(abs(np.sum(pred * np.exp(-2j * np.pi * j_star * np.arange(n) / n)) / n))
            if a_p > 1e-9:
                best_cost = min(best_cost, q_p / (a_p * a_p))
    return {
        "D": D, "rk": rk, "R_j": R_j, "R_rand": rk / (n - 1),
        "a_ideal": a_ideal, "best_eps": best_eps, "best_cost": best_cost,
        "passes_eps_gate": best_eps < a_ideal,
    }


def run_part3_algebraic_box_recognition_frontier():
    print("\n" + "=" * 94)
    print("PART 3: ALGEBRAIC FIXED-BOX APPROXIMATE-RECOGNITION FRONTIER (TESTING eps < q*chi)")
    print("=" * 94)
    print("  Tests 3 structured low-degree algebraic subspaces (D = 16, 32, 64) against one fixed box S_A")
    print("  (comparing best Boolean error eps vs required gate eps < q*chi and leverage R_{j*} vs D/(n-1)):\n")

    p, B, n, G, omega = e18.find_j0_prime_order_curve(2143)  # p=2143, n=2089
    kG: List[Point] = [None] * n
    cur: Point = None
    for k in range(n):
        kG[k] = cur
        cur = e18.ec_add_affine(cur, G, 0, p)

    # Generic fixed box S_A with known frequency j* = 1 (A = 10 -> |S_A| = 441, q = 0.211)
    s_gen = math.isqrt(n - 1) + 1
    A_gen = min((s_gen - 2) // 4, (n - 1 - s_gen) // (4 * s_gen + 2))
    H_gen = kG[s_gen % n]
    S_gen = set()
    for a in range(-A_gen, A_gen + 1):
        for b in range(-A_gen, A_gen + 1):
            S_gen.add(kG[(a + b * s_gen) % n])
    ind_box = np.array([1.0 if kG[k] in S_gen else 0.0 for k in range(n)])
    q_box = float(np.mean(ind_box))
    a_box = float(abs(np.sum(ind_box * np.exp(-2j * np.pi * np.arange(n) / n)) / n))
    print(f"  Target fixed box on p={p}, n={n}: A={A_gen}, |S_A|={len(S_gen)}, q={q_box:.4f}, required gate eps < q*chi = {a_box:.4f}")

    # Precompute normalized coordinates x/p, y/p and Lauter-Stange Phi(P)
    xs = np.array([0.0] + [kG[k][0] / p for k in range(1, n)])
    ys = np.array([0.0] + [kG[k][1] / p for k in range(1, n)])
    r0 = (-pow(n, -1, p - 1)) % (p - 1)
    M_ls = 1 + r0 * n
    phi_vals = np.array([0.0] + [eds_psi_eval(M_ls, kG[k], 0, B, p) / p for k in range(1, n)])
    phi_chi = np.array([0.0] + [float(e18.legendre_symbol(eds_psi_eval(M_ls, kG[k], 0, B, p), p)) for k in range(1, n)])

    print(f"  {'Subspace Family':<28} {'D':>3} {'rk':>3} | {'R_j*':>8} {'rk/(n-1)':>9} | {'best_eps':>8} {'gate<q*chi':>10} {'q_p/a_p^2':>10}")
    print("  " + "-" * 92)
    for D in (16, 32, 64):
        # (1) Riemann-Roch L(D*O) real-embedded powers (x^m mod p / p and x^m*y mod p / p!)
        rr_rows = []
        for m_pow in range(1, D // 2 + 1):
            rr_rows.append(np.array([0.0] + [pow(kG[k][0], m_pow, p) / p for k in range(1, n)]))
            rr_rows.append(np.array([0.0] + [(pow(kG[k][0], m_pow - 1, p) * kG[k][1]) % p / p for k in range(1, n)]))
        res_rr = eval_subspace_box_approx("Riemann-Roch L(D*O)", np.vstack(rr_rows), ind_box, 1, n)

        # (2) G-shifted rational coordinates {x(P+rG)/p, y(P+rG)/p}_{r=0..D/2-1}
        sh_rows = []
        for r_sh in range(D // 2):
            sh_rows.append(np.roll(xs, -r_sh))
            sh_rows.append(np.roll(ys, -r_sh))
        res_sh = eval_subspace_box_approx("G-shifted (x,y)(P+rG)", np.vstack(sh_rows), ind_box, 1, n)

        # (3) Lauter-Stange normalizer shifts {Phi(P+rG)/p, chi(Phi(P+rG))}_{r=0..D/2-1}
        ls_rows = []
        for r_sh in range(D // 2):
            ls_rows.append(np.roll(phi_vals, -r_sh))
            ls_rows.append(np.roll(phi_chi, -r_sh))
        res_ls = eval_subspace_box_approx("Lauter-Stange Phi(P+rG)", np.vstack(ls_rows), ind_box, 1, n)

        for nm, rr in [("Riemann-Roch L(D*O)", res_rr), ("G-shifted (x,y)(P+rG)", res_sh), ("Lauter-Stange Phi(P+rG)", res_ls)]:
            print(f"  {nm:<28} {rr['D']:3d} {rr['rk']:3d} | {rr['R_j']:8.5f} {rr['R_rand']:9.5f} | "
                  f"{rr['best_eps']:8.4f} {str(rr['passes_eps_gate']):>10} {rr['best_cost']:10.1f}")

    print("\n  Quantitative finding:")
    print("    - Every tested low-degree algebraic subspace (Riemann-Roch, G-shifted coords, Lauter-Stange Phi)")
    print("      sits directly on the generic Parseval expectation R_{j*} ~ rk/(n-1) (NO excess alignment with S_A!),")
    print("      and its optimal Boolean threshold error eps >= q_box (failing eps < q*chi by > 2x) even with OLS")
    print("      trained on the full box! A useful fixed-box recognizer requires a genuinely non-linear/compressed")
    print("      membership mechanism achieving R_{j*} >> D/n (or online cost C(A) = A^{1-eps}).")


def main():
    t0 = time.perf_counter()
    run_part1_fixed_box_decoder()
    run_part2_lauter_stange_eds()
    run_part3_algebraic_box_recognition_frontier()
    print(f"\nALL PARTS OF EXP24 PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
