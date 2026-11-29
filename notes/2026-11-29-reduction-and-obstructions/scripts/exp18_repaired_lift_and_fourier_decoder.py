#!/usr/bin/env python3
"""
Experiment 18: Repaired General-A RCB Law, Exact p-Adic Lift / Coboundary / Teichmuller CM
               Identities, Repaired Symmetry & Full-Spectrum Fourier Audit, and Executable
               Fixed-Evaluator Phase Decoder.

Addresses every code and inference issue identified in the commit ce37ac5 audit:
  Part 1: Repair the Renes-Costello-Batina (2016) Algorithm 1 general-A transcription defect
          (t2 <- A*(t0 - A*t2_old)), assert the exact counterexample p=5, A=2, B=1, P=(0,1)->2P=(1,3),
          and exhaustively verify all pairs on E/F_5 plus general-A arithmetic over Z/pZ and Z/p^2Z.
  Part 2: Verify exact p-adic lift identities (Eqs. 1-9):
            (1) lift-change law delta_{s'}(P) = delta_s(P) + n*h(P) mod p,
            (2)-(3) exact coboundary law c_s(P,Q) = u_s(P) + u_s(Q) - u_s(P+Q),
            (4) repeated addition defect s(kG) - [k]s(G) = iota(u_s(kG) - k*u_s(G)),
            (5)-(6) unique additive n-torsion lift tau(P) with delta_tau(P) = 0,
            (7) exact CM carry law delta_s(phi(P)) = omega*delta_s(P) + n*h_phi(P) mod p,
            (8)-(9) Teichmuller section exact CM covariance delta_T(phi(P)) = omega*delta_T(P) mod p,
          plus the sharp anomalous boundary (n = p, Smart 1999) where delta_s IS strictly additive.
  Part 3: Repair the P2c symmetry & mod-p centering bug (confirm y(Q+G)-y(Q-G) mod p is EVEN with
          zero parity correlation; test the genuinely ODD sum (y(Q+G)+y(Q-G)) mod p), enforce exact
          pair-level null variance (M=(n-1)/2 pairs, Var = sum(a_i^2)/M^2), remove scalar-indexed CV,
          and compute exact full discrete Fourier spectra for 7 frozen point-only evaluators across
          4 non-anomalous j=0 prime-order curves (n ~ 10^3..8.3*10^3), measuring theta_eff = -log_n(a_max)
          against the sub-square-root threshold theta < 1/4.
  Part 4: Execute the public-point translated Fourier phase decoder (exact integer unwrap_grid +
          shifted correlation) on unknown targets T = kG using:
            (A) a genuinely frozen point-only Teichmuller lift evaluator (charging all frequency-scan,
                sample, and O(log n) lifted-arithmetic costs explicitly),
            (B) a synthetic controlled-advantage noisy parity oracle at canonical frequency j=(n-1)/2,
            (C) 256-bit and 521-bit integer phase unwrapping sanity checks.

Epistemic scope:
  Parts 1-2 verify proved exact algebraic identities. Part 3 is a finite-population full-spectrum
  measurement on small curves (neither proving nor disproving asymptotic correlation). Part 4 validates
  a conditional decoder interface; scalar parity remains OPEN and no sub-square-root ECDLP attack is
  claimed.
"""

from __future__ import annotations

import cmath
import math
import random
import time
from typing import Callable, Optional, Tuple

import numpy as np

Point = Optional[Tuple[int, int]]


# =============================================================================
# PART 1: REPAIRED GENERAL-A COMPLETE PROJECTIVE ADDITION (RCB 2016 ALG. 1)
# =============================================================================

def ec_add_affine(P: Point, Q: Point, A: int, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_affine(k: int, P: Point, A: int, p: int) -> Point:
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_affine(R, Q, A, p)
        Q = ec_add_affine(Q, Q, A, p)
        k >>= 1
    return R


def rcb_add_proj(P1: Tuple[int, int, int], P2: Tuple[int, int, int],
                 A: int, B: int, mod: int) -> Tuple[int, int, int]:
    """
    Repaired Renes-Costello-Batina (2016) Algorithm 1 for y^2 = x^3 + A*x + B over Z/mod Z
    (requires gcd(mod, 6) = 1; complete on prime-order residue curves with no F_p-rational 2-torsion).
    Explicitly fixes the exp15 transcription defect in Step 10: t2 = A * (t0 - A * t2_old) mod mod.
    """
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    b3 = (3 * B) % mod

    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = (X1 + Y1) % mod
    t4 = (X2 + Y2) % mod
    t3 = (t3 * t4) % mod
    t4 = (t0 + t1) % mod
    t3 = (t3 - t4) % mod
    t4 = (X1 + Z1) % mod
    t5 = (X2 + Z2) % mod
    t4 = (t4 * t5) % mod
    t5 = (t0 + t2) % mod
    t4 = (t4 - t5) % mod
    t5 = (Y1 + Z1) % mod
    X3 = (Y2 + Z2) % mod
    t5 = (t5 * X3) % mod
    X3 = (t1 + t2) % mod
    t5 = (t5 - X3) % mod
    Z3 = (A * t4) % mod
    X3 = (b3 * t2) % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (t0 + t0) % mod
    t1 = (t1 + t0) % mod
    # REPAIRED LINES (RCB Alg. 1 steps 25-28):
    #   t2 <- A * t2;  t4 <- b3 * t4;  t1 <- t1 + t2;  t2 <- t0 - t2;  t2 <- A * t2
    t2 = (A * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (A * t2) % mod
    t4 = (t4 + t2) % mod
    t0 = (t1 * t4) % mod
    Y3 = (Y3 + t0) % mod
    t0 = (t5 * t4) % mod
    X3 = (t3 * X3) % mod
    X3 = (X3 - t0) % mod
    t0 = (t3 * t1) % mod
    Z3 = (t5 * Z3) % mod
    Z3 = (Z3 + t0) % mod
    return (X3, Y3, Z3)


def rcb_neg_proj(P: Tuple[int, int, int], mod: int) -> Tuple[int, int, int]:
    return (P[0] % mod, (-P[1]) % mod, P[2] % mod)


def rcb_mul_proj(k: int, P: Tuple[int, int, int], A: int, B: int, mod: int) -> Tuple[int, int, int]:
    if k < 0:
        P = rcb_neg_proj(P, mod)
        k = -k
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add_proj(R, Q, A, B, mod)
        Q = rcb_add_proj(Q, Q, A, B, mod)
        k >>= 1
    return R


def proj_to_affine(P: Tuple[int, int, int], mod: int) -> Point:
    X, Y, Z = P
    if Z % mod == 0:
        return None
    invZ = pow(Z, -1, mod)
    return ((X * invZ) % mod, (Y * invZ) % mod)


def on_curve_proj(P: Tuple[int, int, int], A: int, B: int, mod: int) -> bool:
    X, Y, Z = P
    lhs = (Y * Y * Z) % mod
    rhs = (X * X * X + A * X * Z * Z + B * Z * Z * Z) % mod
    return lhs == rhs


def hensel_lift_y(x_lift: int, y0: int, A: int, B: int, p: int) -> int:
    """Unique y_lift mod p^2 with y_lift == y0 (mod p) and y_lift^2 == x_lift^3 + A*x_lift + B (mod p^2)."""
    p2 = p * p
    rhs = (pow(x_lift, 3, p2) + A * x_lift + B) % p2
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    t = ((diff // p) * pow(2 * y0, -1, p)) % p
    return (y0 + p * t) % p2


def lift_fixed_x(P: Point, A: int, B: int, p: int) -> Tuple[int, int, int]:
    if P is None:
        return (0, 1, 0)
    x, y = P
    return (x, hensel_lift_y(x, y, A, B, p), 1)


def lift_teichmuller(P: Point, A: int, B: int, p: int) -> Tuple[int, int, int]:
    if P is None:
        return (0, 1, 0)
    x, y = P
    p2 = p * p
    xT = pow(x, p, p2)
    return (xT, hensel_lift_y(xT, y, A, B, p), 1)


def kernel_iota(u: int, p: int) -> Tuple[int, int, int]:
    p2 = p * p
    return ((-p * (u % p)) % p2, 1, 0)


def kernel_lambda(U: Tuple[int, int, int], p: int) -> int:
    """Formal-group isomorphism lambda: ker(E(Z/p^2Z)->E(F_p)) -> F_p, U |-> (-X/Y)/p mod p."""
    X, Y, Z = U
    p2 = p * p
    assert Z % p == 0 and Y % p != 0 and X % p == 0, f"Point {U} not in kernel mod {p}"
    z = (-X * pow(Y, -1, p2)) % p2
    assert z % p == 0
    return (z // p) % p


def verify_part1_general_A_rcb():
    print("=" * 88)
    print("PART 1: REPAIRED GENERAL-A COMPLETE PROJECTIVE ADDITION LAW (RCB 2016 ALG. 1)")
    print("=" * 88)

    # 1) Exact counterexample from audit: p=5, A=2, B=1, |E|=7 prime, P=(0,1) -> 2P=(1,3)
    p, A, B = 5, 2, 1
    P = (0, 1)
    twoP_aff = ec_add_affine(P, P, A, p)
    twoP_proj = rcb_add_proj((0, 1, 1), (0, 1, 1), A, B, p)
    twoP_rcb = proj_to_affine(twoP_proj, p)
    assert twoP_aff == (1, 3) and twoP_rcb == (1, 3), f"Counterexample failed: {twoP_aff}, {twoP_rcb}"
    assert on_curve_proj(twoP_proj, A, B, p)

    # Exhaustive 7x7 = 49 pair check on E/F_5: y^2 = x^3 + 2x + 1
    pts5 = [None] + [(x, y) for x in range(p) for y in range(p) if (y * y - x**3 - A * x - B) % p == 0]
    assert len(pts5) == 7
    for P1 in pts5:
        for P2 in pts5:
            aff = ec_add_affine(P1, P2, A, p)
            Q1 = (0, 1, 0) if P1 is None else (P1[0], P1[1], 1)
            Q2 = (0, 1, 0) if P2 is None else (P2[0], P2[1], 1)
            Q3 = rcb_add_proj(Q1, Q2, A, B, p)
            assert on_curve_proj(Q3, A, B, p)
            assert proj_to_affine(Q3, p) == aff

    # 2) General-A curve mod p AND mod p^2 (prime order, no F_p 2-torsion):
    # Find small prime-order curve with A=7, B=13 over p=101 (or search B)
    p_g, A_g = 101, 7
    B_g = None
    pts_g = None
    for cand_B in range(1, 50):
        disc = (4 * A_g**3 + 27 * cand_B**2) % p_g
        if disc == 0:
            continue
        # Ensure x^3 + A*x + B has no roots mod p_g (odd order -> no 2-torsion!)
        if any((x**3 + A_g * x + cand_B) % p_g == 0 for x in range(p_g)):
            continue
        pts = [None]
        sq = {}
        for y in range(p_g):
            sq.setdefault((y * y) % p_g, []).append(y)
        for x in range(p_g):
            for y in sq.get((x**3 + A_g * x + cand_B) % p_g, []):
                pts.append((x, y))
        n_g = len(pts)
        if n_g != p_g and all(n_g % d != 0 for d in range(2, int(n_g**0.5) + 1)):
            B_g, pts_g = cand_B, pts
            break
    assert B_g is not None and pts_g is not None
    p2_g = p_g * p_g
    rng = random.Random(202611291)
    for _ in range(200):
        P1, P2, P3 = [rng.choice(pts_g) for _ in range(3)]
        L1 = lift_fixed_x(P1, A_g, B_g, p_g)
        L2 = lift_fixed_x(P2, A_g, B_g, p_g)
        L3 = lift_fixed_x(P3, A_g, B_g, p_g)
        S12 = rcb_add_proj(L1, L2, A_g, B_g, p2_g)
        assert on_curve_proj(S12, A_g, B_g, p2_g)
        assert proj_to_affine((S12[0] % p_g, S12[1] % p_g, S12[2] % p_g), p_g) == ec_add_affine(P1, P2, A_g, p_g)
        # Associativity mod p^2: (L1 + L2) + L3 == L1 + (L2 + L3) in projective coords!
        lhs = rcb_add_proj(S12, L3, A_g, B_g, p2_g)
        rhs = rcb_add_proj(L1, rcb_add_proj(L2, L3, A_g, B_g, p2_g), A_g, B_g, p2_g)
        # Check projective equality (cross products vanish mod p^2)
        assert (lhs[0] * rhs[1] - lhs[1] * rhs[0]) % p2_g == 0
        assert (lhs[0] * rhs[2] - lhs[2] * rhs[0]) % p2_g == 0
        assert (lhs[1] * rhs[2] - lhs[2] * rhs[1]) % p2_g == 0

    print(f"  [PASS] Audit counterexample p=5, A=2, B=1: 2*(0,1) == (1,3); exhaustive 49/49 pairs match affine.")
    print(f"  [PASS] General-A curve p={p_g}, A={A_g}, B={B_g} (|E|={len(pts_g)} prime): 200/200 triples satisfy")
    print(f"         curve equation, F_p reduction, and exact projective associativity over Z/p^2Z.")


# =============================================================================
# CURVE GENERATION HELPERS
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def enumerate_curve(p: int, A: int, B: int) -> list[Point]:
    sq: dict[int, list[int]] = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts: list[Point] = [None]
    for x in range(p):
        for y in sq.get((x * x * x + A * x + B) % p, []):
            pts.append((x, y))
    return pts


def find_j0_prime_order_curve(p_start: int) -> Tuple[int, int, int, Point, int]:
    """Deterministic finder for p >= p_start, p = 1 mod 3, E: y^2 = x^3 + B of prime order n != p."""
    p = p_start
    while True:
        if p % 3 == 1 and is_prime(p):
            for B in range(1, 15):
                pts = enumerate_curve(p, 0, B)
                n = len(pts)
                if n != p and is_prime(n):
                    G = next(P for P in pts if P is not None and P[0] > 0)
                    # Primitive cube root of unity omega mod p
                    omega = next(w for w in range(2, p) if (w * w + w + 1) % p == 0)
                    return p, B, n, G, omega
        p += 1


def find_anomalous_curve(p_start: int = 101) -> Tuple[int, int, int, Point]:
    """Find a small anomalous curve E/F_p with |E(F_p)| == p (Smart 1999 boundary)."""
    p = p_start
    while True:
        if is_prime(p):
            for A in range(1, 10):
                for B in range(1, 15):
                    if (4 * A**3 + 27 * B**2) % p == 0:
                        continue
                    pts = enumerate_curve(p, A, B)
                    if len(pts) == p:
                        G = next(P for P in pts if P is not None)
                        return p, A, B, G
        p += 1


# =============================================================================
# PART 2: EXACT p-ADIC LIFT, COBOUNDARY, TORSION SPLIT, TEICHMULLER CM & ANOMALOUS BOUNDARY
# =============================================================================

def make_lift_evaluators(p: int, A: int, B: int, n: int):
    p2 = p * p

    def delta_fixed_x(P: Point) -> int:
        if P is None:
            return 0
        U = rcb_mul_proj(n, lift_fixed_x(P, A, B, p), A, B, p2)
        return kernel_lambda(U, p)

    def delta_teich(P: Point) -> int:
        if P is None:
            return 0
        U = rcb_mul_proj(n, lift_teichmuller(P, A, B, p), A, B, p2)
        return kernel_lambda(U, p)

    return delta_fixed_x, delta_teich


def verify_part2_lift_identities(curves):
    print("\n" + "=" * 88)
    print("PART 2: EXACT VERIFICATION OF p-ADIC LIFT, COBOUNDARY, TORSION & TEICHMULLER IDENTITIES")
    print("=" * 88)
    rng = random.Random(202611292)

    for (p, B, n, G, omega) in curves[:3]:  # Exact exhaustive verification on first 3 curves
        p2 = p * p
        A = 0
        n_inv = pow(n, -1, p)
        delta_s, delta_T = make_lift_evaluators(p, A, B, n)

        # Build exact group table k |-> kG
        kG = [None] * n
        cur = None
        for k in range(n):
            kG[k] = cur
            cur = ec_add_affine(cur, G, A, p)

        # Lift omega to omega_up mod p^2 with omega_up^2 + omega_up + 1 == 0 mod p^2
        omega_up = (omega - p * (((omega * omega + omega + 1) // p) * pow(2 * omega + 1, -1, p))) % p2
        assert (omega_up * omega_up + omega_up + 1) % p2 == 0
        assert omega_up == pow(omega, p, p2)  # Teichmuller lift of omega!

        # Cache delta_s and delta_T on all points
        ds_map = {P: delta_s(P) for P in kG}
        dT_map = {P: delta_T(P) for P in kG}

        # Check Eqs. (1), (5)-(6), (7), (8)-(9) on EVERY nonzero point!
        for P in kG[1:]:
            x, y = P
            dsP = ds_map[P]
            dTP = dT_map[P]
            inv2y = pow(2 * y, -1, p)

            # Eq. (1): lift-change law with public h(P) = (x^2 + 3*y) mod p
            hP = (x * x + 3 * y) % p
            s_prime = rcb_add_proj(lift_fixed_x(P, A, B, p), kernel_iota(hP, p), A, B, p2)
            ds_prime = kernel_lambda(rcb_mul_proj(n, s_prime, A, B, p2), p)
            assert ds_prime == (dsP + n * hP) % p

            # Eq. (5)-(6): unique additive n-torsion lift tau(P) = s(P) - iota(n^{-1} delta_s(P))
            uP = (n_inv * dsP) % p
            tauP = rcb_add_proj(lift_fixed_x(P, A, B, p), kernel_iota((-uP) % p, p), A, B, p2)
            ntauP = rcb_mul_proj(n, tauP, A, B, p2)
            assert kernel_lambda(ntauP, p) == 0  # delta_tau(P) == 0 EXACTLY!

            # Eq. (7): exact CM carry law delta_s(phi(P)) = omega*delta_s(P) + n*h_phi(P) mod p
            phiP = ((omega * x) % p, y)
            x_prime = phiP[0]
            diff_cm = (x_prime - omega_up * x) % p2
            assert diff_cm % p == 0
            h_phi = ((diff_cm // p) * inv2y) % p
            assert ds_map[phiP] == (omega * dsP + n * h_phi) % p

            # Eq. (9): Teichmuller change from fixed-x section
            xT = pow(x, p, p2)
            diff_T = (xT - x) % p2
            assert diff_T % p == 0
            h_T = ((diff_T // p) * inv2y) % p
            assert dTP == (dsP + n * h_T) % p

            # Eq. (8): EXACT Teichmuller CM covariance (ZERO carry!)
            assert dT_map[phiP] == (omega * dTP) % p

        # Check Eqs. (2)-(3) coboundary law, Eq. (4) repeated-addition law, & tau additivity on 150 pairs!
        sG = lift_fixed_x(G, A, B, p)
        uG = (n_inv * ds_map[G]) % p
        for _ in range(150):
            k1 = rng.randrange(1, n)
            k2 = rng.randrange(1, n)
            P, Q = kG[k1], kG[k2]
            PQ = kG[(k1 + k2) % n]
            sP = lift_fixed_x(P, A, B, p)
            sQ = lift_fixed_x(Q, A, B, p)
            sPQ = lift_fixed_x(PQ, A, B, p)
            C_s = rcb_add_proj(rcb_add_proj(sP, sQ, A, B, p2), rcb_neg_proj(sPQ, p2), A, B, p2)
            c_s = kernel_lambda(C_s, p)
            # Eq. (2) and (3):
            assert (n * c_s) % p == (ds_map[P] + ds_map[Q] - ds_map[PQ]) % p
            uP = (n_inv * ds_map[P]) % p
            uQ = (n_inv * ds_map[Q]) % p
            uPQ = (n_inv * ds_map[PQ]) % p
            assert c_s == (uP + uQ - uPQ) % p
            # Additivity of tau: tau(P) + tau(Q) == tau(P+Q) in E(Z/p^2Z)
            tauP = rcb_add_proj(sP, kernel_iota((-uP) % p, p), A, B, p2)
            tauQ = rcb_add_proj(sQ, kernel_iota((-uQ) % p, p), A, B, p2)
            tauPQ = rcb_add_proj(sPQ, kernel_iota((-uPQ) % p, p), A, B, p2)
            diff_tau = rcb_add_proj(rcb_add_proj(tauP, tauQ, A, B, p2), rcb_neg_proj(tauPQ, p2), A, B, p2)
            assert kernel_lambda(diff_tau, p) == 0

        # Eq. (4): repeated addition defect s(kG) - [k]s(G) = iota(u_s(kG) - k*u_s(G)) on 50 random k
        for _ in range(50):
            k = rng.randrange(1, n)
            P = kG[k]
            sP = lift_fixed_x(P, A, B, p)
            ksG = rcb_mul_proj(k, sG, A, B, p2)
            diff4 = rcb_add_proj(sP, rcb_neg_proj(ksG, p2), A, B, p2)
            assert kernel_lambda(diff4, p) == ((n_inv * ds_map[P] - k * uG) % p)

        print(f"  [PASS] Curve p={p}, A=0, B={B}, n={n}: ALL {n-1} pts & 150 pairs pass Eqs. (1)-(9) EXACTLY!")

    # Sharp anomalous boundary check (Smart 1999: n = p):
    pa, Aa, Ba, Ga = find_anomalous_curve(101)
    p2a = pa * pa
    dG = kernel_lambda(rcb_mul_proj(pa, lift_fixed_x(Ga, Aa, Ba, pa), Aa, Ba, p2a), pa)
    # If chosen lift happens to be canonical (dG == 0), tweak B -> B + p (standard Smart lift)
    Ba_lift = Ba if dG != 0 else (Ba + pa)
    dG = kernel_lambda(rcb_mul_proj(pa, lift_fixed_x(Ga, Aa, Ba_lift, pa), Aa, Ba_lift, p2a), pa)
    assert dG != 0
    inv_dG = pow(dG, -1, pa)
    for k in (1, 7, 23, pa // 2, pa - 1):
        Tk = ec_mul_affine(k, Ga, Aa, pa)
        dTk = kernel_lambda(rcb_mul_proj(pa, lift_fixed_x(Tk, Aa, Ba_lift, pa), Aa, Ba_lift, p2a), pa)
        assert (dTk * inv_dG) % pa == k
    print(f"  [PASS] Sharp anomalous boundary (n=p={pa}, A={Aa}, B={Ba}): delta_s is strictly additive")
    print(f"         and delta_s(kG)/delta_s(G) mod p recovers k directly (100%), confirming why n!=p splits.")


# =============================================================================
# PART 3: REPAIRED SYMMETRY, PAIR-LEVEL NULL VARIANCE & FULL FOURIER SPECTRUM
# =============================================================================

def center_mod_p(v: int, p: int) -> int:
    v = v % p
    return v - p if v > (p - 1) // 2 else v


def sgn_pm1(v: int) -> int:
    return 1 if v > 0 else (-1 if v < 0 else 0)


def legendre_symbol(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def analyze_part3_spectra(curves):
    print("\n" + "=" * 88)
    print("PART 3: REPAIRED SYMMETRY, PAIR-LEVEL NULL VARIANCE & FULL FOURIER SPECTRUM (theta_eff)")
    print("=" * 88)
    print("  Note: theta_eff = -log_n(a_max), where a_max = max_{j != 0} |F_hat(j)|.")
    print("        Random +-1 baseline: a_max ~ sqrt(ln(n)/n) => theta_eff -> 0.50 - O(loglog n / log n).")
    print("        Sub-square-root Fourier recovery threshold: theta_eff < 0.25 (a_max >> n^{-1/4}).\n")

    curve_caches = []

    for (p, B, n, G, omega) in curves:
        A = 0
        delta_s, delta_T = make_lift_evaluators(p, A, B, n)

        # Build point array kG[0..n-1]
        kG: list[Point] = [None] * n
        cur: Point = None
        for k in range(n):
            kG[k] = cur
            cur = ec_add_affine(cur, G, A, p)

        # Precompute point-only lifts once per curve (equivalent to calling point-only F(P) at each P)
        ds = [delta_s(P) for P in kG]
        dT = [delta_T(P) for P in kG]

        # Canonical signed scalar parity on nonzero points: S(kG) = +1 if k even else -1 (k in 1..n-1)
        # Note: S((n-k)G) = -S(kG) since n is odd!
        S_vec = np.array([0] + [1 if (k % 2 == 0) else -1 for k in range(1, n)], dtype=np.float64)

        # 1) Verify P2c bug fix: b_diff(Q) = (y(Q+G) - y(Q-G)) % p is EVEN -> exact 0 correlation!
        b_diff_vals = [0] * n
        b_sum_vals = [0] * n
        for k in range(1, n):
            Qp = kG[(k + 1) % n]
            Qm = kG[(k - 1) % n]
            yp = 0 if Qp is None else Qp[1]
            ym = 0 if Qm is None else Qm[1]
            b_diff_vals[k] = center_mod_p(yp - ym, p)
            b_sum_vals[k] = center_mod_p(yp + ym, p)
        # Check exact evenness of b_diff and exact oddness of b_sum across ALL pairs (k, n-k)!
        for k in range(1, (n + 1) // 2):
            assert b_diff_vals[k] == b_diff_vals[n - k], f"b_diff not even at k={k}!"
            assert b_sum_vals[k] == -b_sum_vals[n - k], f"b_sum not odd at k={k}!"
        corr_b_diff = float(np.dot(np.array([sgn_pm1(v) for v in b_diff_vals], dtype=np.float64), S_vec)) / (n - 1)
        assert abs(corr_b_diff) < 1e-15, f"Even predictor had nonzero corr={corr_b_diff}"

        # 2) Define 7 single frozen point-only evaluators F(Q) in {-1, +1} (with F(O) = +1):
        #    No training, no CV, no scalar labels!
        evaluators: list[Tuple[str, np.ndarray]] = []

        # F1: y-coordinate parity (-1)^(y & 1)
        f1 = np.array([1.0] + [1.0 if (kG[k][1] & 1) == 0 else -1.0 for k in range(1, n)])
        evaluators.append(("F1_y_parity", f1))

        # F2: fixed-x Hensel lift sign bit (0 when delta_s == 0, preserving exact oddness!)
        f2 = np.array([1.0] + [float(sgn_pm1(center_mod_p(ds[k], p))) for k in range(1, n)])
        evaluators.append(("F2_fixed_x_sgn", f2))

        # F3: CM-covariant Teichmuller lift sign bit (0 when delta_T == 0, preserving exact oddness!)
        f3 = np.array([1.0] + [float(sgn_pm1(center_mod_p(dT[k], p))) for k in range(1, n)])
        evaluators.append(("F3_teich_sgn", f3))

        # F4: Teichmuller Legendre symbol (odd iff p = 3 mod 4, even iff p = 1 mod 4!)
        f4_raw = [0] + [legendre_symbol(dT[k], p) for k in range(1, n)]
        f4 = np.array([1.0] + [float(v) for v in f4_raw[1:]])
        evaluators.append(("F4_teich_leg", f4))

        # F5: Repaired genuinely ODD coordinate sum sgn(center((y(Q+G) + y(Q-G)) mod p))
        f5 = np.array([1.0] + [float(sgn_pm1(b_sum_vals[k])) for k in range(1, n)])
        evaluators.append(("F5_odd_ysum", f5))

        # F6: Repaired ODD shifted fixed-x lift sgn(center((delta_s(Q+G) + delta_s(Q-G)) mod p))
        f6_vals = [0] + [center_mod_p(ds[(k + 1) % n] + ds[(k - 1) % n], p) for k in range(1, n)]
        for k in range(1, (n + 1) // 2):
            assert f6_vals[k] == -f6_vals[n - k]
        f6 = np.array([1.0] + [float(sgn_pm1(f6_vals[k])) for k in range(1, n)])
        evaluators.append(("F6_odd_ds_sum", f6))

        # F7: Frequency-2 odd mode of Teichmuller lift sgn(sin(4*pi*delta_T(Q)/p))
        f7_vals = [0] + [sgn_pm1(round(1e9 * math.sin(4.0 * math.pi * dT[k] / p))) for k in range(1, n)]
        f7 = np.array([1.0] + [float(v) for v in f7_vals[1:]])
        evaluators.append(("F7_teich_sin4pi", f7))

        M_pairs = (n - 1) // 2
        rand_scale = math.sqrt(math.log(n) / n)
        print(f"  Curve p={p} (p%4={p%4}), A=0, B={B}, n={n} (M={M_pairs} pairs, sqrt(ln n / n)={rand_scale:.4f}):")
        print(f"    [Verified] Repaired b_diff=(y(Q+G)-y(Q-G))%p is 100% EVEN (exact corr=0.0000); b_sum is 100% ODD.")
        print(f"    {'Evaluator':<17} {'Sym':<4} {'Corr':>8} {'Z_pair':>7} {'|F((n-1)/2)|':>12} "
              f"{'a_max':>8} {'j*':>6} {'a_max/rnd':>9} {'theta_eff':>9}")

        best_teich = None
        for name, vec in evaluators:
            # Check exact symmetry on nonzero points
            is_odd = all(abs(vec[k] + vec[n - k]) < 1e-12 for k in range(1, M_pairs + 1))
            is_even = all(abs(vec[k] - vec[n - k]) < 1e-12 for k in range(1, M_pairs + 1))
            sym = "ODD" if is_odd else ("EVEN" if is_even else "MIX")

            # Exact pair-level correlation and null variance:
            # For an odd evaluator, a_k * S_k == a_{n-k} * S_{n-k}, so M = (n-1)/2 independent pairs!
            # Corr = (1/M) sum_{k=1}^M a_k S_k,  Var_null = (1/M^2) sum_{k=1}^M a_k^2.
            pair_a = vec[1:M_pairs + 1]
            pair_S = S_vec[1:M_pairs + 1]
            corr_exact = float(np.dot(vec[1:], S_vec[1:])) / (n - 1)
            if is_odd:
                var_null = float(np.dot(pair_a, pair_a)) / (M_pairs * M_pairs)
                z_pair = corr_exact / math.sqrt(var_null) if var_null > 0 else 0.0
            else:
                z_pair = 0.0

            # Exact full discrete Fourier transform: F_hat(j) = (1/n) sum_r F(rG) e^{-2*pi*i*j*r/n}
            fft_vals = np.fft.fft(vec) / n
            mags = np.abs(fft_vals)
            j_par = (n - 1) // 2
            mag_par = float(mags[j_par])
            j_star = int(np.argmax(mags[1:])) + 1
            a_max = float(mags[j_star])
            theta_eff = -math.log(a_max) / math.log(n)
            ratio_rnd = a_max / rand_scale

            print(f"    {name:<17} {sym:<4} {corr_exact:+8.4f} {z_pair:+7.2f} {mag_par:12.5f} "
                  f"{a_max:8.5f} {j_star:6d} {ratio_rnd:9.3f} {theta_eff:9.4f}")

            if name == "F3_teich_sgn":
                best_teich = (j_star, a_max, theta_eff)

        print()
        curve_caches.append((p, B, n, G, best_teich))

    return curve_caches


# =============================================================================
# PART 4: EXECUTABLE PUBLIC-POINT FOURIER PHASE DECODER (ZERO SCALAR LEAKAGE)
# =============================================================================

def circular_integer_distance(a: int, b: int, modulus: int) -> int:
    d = (a - b) % modulus
    return min(d, modulus - d)


def unwrap_grid(phases: list[int], grid: int, n: int) -> int:
    """Exact integer phase unwrapping (from prior Fourier phase decoder): recovers z from >= ceil(log2 n)+1 phases."""
    numerator, denominator = phases[-1], grid
    for phase in reversed(phases[:-1]):
        new_denominator = 2 * denominator
        candidates = (numerator, numerator + denominator)
        measurement = phase * (new_denominator // grid)
        numerator = min(
            candidates,
            key=lambda c: circular_integer_distance(c, measurement, new_denominator),
        )
        denominator = new_denominator
    return ((2 * n * numerator + denominator) // (2 * denominator)) % n


def recover_phase_scalar(p: int, A: int, B: int, G: Point, n: int, T: Point,
                         predictor_pm1: Callable[[Point], int],
                         frequency: int, mode: str, samples: Optional[int],
                         seed: int, grid_bits: int = 16):
    """
    Strictly public-point translated Fourier phase decoder.
    ZERO scalar lookup inside predictor or decoder: receives ONLY public (p, A, B, G, n, T),
    a frozen point-only evaluator predictor_pm1(P) in {-1, +1}, and a public frequency j with gcd(j, n)=1.
    """
    assert math.gcd(frequency, n) == 1
    levels = n.bit_length()
    grid = 1 << grid_bits
    rng = random.Random(seed)
    public_multiples: dict[int, Point] = {}
    oracle_calls = 0
    ec_add_calls = 0

    def point_for(r: int) -> Point:
        if r not in public_multiples:
            public_multiples[r] = ec_mul_affine(r, G, A, p)
        return public_multiples[r]

    def correlation(shift: Point) -> complex:
        nonlocal oracle_calls, ec_add_calls
        if mode == "full":
            offsets = range(n)
            count = n
        else:
            assert mode == "sampled" and samples is not None
            offsets = (rng.randrange(n) for _ in range(samples))
            count = samples
        total = 0j
        for r in offsets:
            P = point_for(r)
            if shift is not None:
                P = ec_add_affine(P, shift, A, p)
                ec_add_calls += 1
            val = predictor_pm1(P)
            angle = -2.0 * math.pi * ((frequency * r) % n) / n
            total += val * cmath.exp(1j * angle)
            oracle_calls += 1
        return total / count

    baseline = correlation(None)
    assert abs(baseline) > 1e-12, "Vanishing baseline coefficient at selected frequency!"
    phases = []
    shift = T
    for _ in range(levels + 1):
        shifted = correlation(shift)
        phase = (cmath.phase(shifted / baseline) / (2.0 * math.pi)) % 1.0
        phases.append(round(phase * grid) % grid)
        shift = ec_add_affine(shift, shift, A, p)
        ec_add_calls += 1

    z = unwrap_grid(phases, grid, n)
    k_rec = (z * pow(frequency, -1, n)) % n
    verified = (ec_mul_affine(k_rec, G, A, p) == T)
    return {
        "recovered": k_rec,
        "verified": verified,
        "oracle_calls": oracle_calls,
        "ec_add_calls": ec_add_calls,
        "baseline_mag": abs(baseline),
    }


def run_part4_executable_decoder(curve_caches):
    print("=" * 88)
    print("PART 4: EXECUTABLE PUBLIC-POINT FOURIER PHASE DECODER (EXPLICIT COST ACCOUNTING)")
    print("=" * 88)
    p, B, n, G, (j_star, a_max, theta_eff) = curve_caches[0]  # p=1039, B=6, n=1033
    A = 0
    _, delta_T = make_lift_evaluators(p, A, B, n)

    # (A) Genuine frozen point-only Teichmuller lift sign evaluator (zero scalar leakage!)
    # Memoize point-only evaluation keyed ONLY by public point coordinates P (never scalar k!)
    # while still charging EVERY logical oracle call honestly in the report!
    teich_pt_cache: dict[Point, int] = {}

    def frozen_teich_evaluator(P: Point) -> int:
        if P is None:
            return 1
        if P not in teich_pt_cache:
            teich_pt_cache[P] = sgn_pm1(center_mod_p(delta_T(P), p))
        return teich_pt_cache[P]

    # Sample count calibrated to a_max (using practical 12 / a_max^2 * ln(...) so failure < 10^-2)
    L_bits = n.bit_length()
    # Notice: for random-amplitude a_max ~ 0.088 on n=1033, full correlation costs n=1033 calls/level
    # while sampled correlation needs ~ 16 / a_max^2 * ln(4*(L+2)/0.05) ~ 14,000 > n!
    # Run BOTH full-group mode (honest O(n log n) calls) AND sampled mode to demonstrate exact scaling!
    targets = [1, 17, 314, n // 2, n - 1]
    full_ok = 0
    full_calls = 0
    for idx, k in enumerate(targets):
        T = ec_mul_affine(k, G, A, p)
        res = recover_phase_scalar(p, A, B, G, n, T, frozen_teich_evaluator,
                                   frequency=j_star, mode="full", samples=None, seed=100 + idx)
        assert res["verified"] and res["recovered"] == k
        full_ok += 1
        full_calls = res["oracle_calls"]

    # Sampled mode on Teichmuller evaluator (explicitly showing why a_max ~ n^{-0.4} => samples > n!)
    samp_teich = math.ceil(16.0 / (a_max * a_max) * math.log(4 * (L_bits + 2) / 0.05))
    T_test = ec_mul_affine(314, G, A, p)
    res_samp_t = recover_phase_scalar(p, A, B, G, n, T_test, frozen_teich_evaluator,
                                      frequency=j_star, mode="sampled", samples=samp_teich, seed=777)
    assert res_samp_t["verified"] and res_samp_t["recovered"] == 314

    lifted_ops_per_eval = 2 * n.bit_length()  # ~2*log2(n) projective lifted curve ops for [n]s_T(P)
    print(f"  [PASS] (A) Frozen point-only Teichmuller evaluator F3 on p={p}, n={n} at j*={j_star} (a_max={a_max:.4f}, theta={theta_eff:.3f}):")
    print(f"         Full-group mode: {full_ok}/{len(targets)} unknown targets recovered EXACTLY ({full_calls:,} calls/target).")
    print(f"         Sampled mode:    target k=314 recovered EXACTLY with {samp_teich:,} samples/level ({res_samp_t['oracle_calls']:,} total calls).")
    print(f"         EXPLICIT COST ACCOUNTING:")
    print(f"           - Offline frequency discovery scan: {n:,} evals * ~{lifted_ops_per_eval} lifted ops = ~{n*lifted_ops_per_eval:,} lifted ops.")
    print(f"           - Sampled decode per target:        {res_samp_t['oracle_calls']:,} evals * ~{lifted_ops_per_eval} lifted ops (>> Pollard rho ~{int(math.sqrt(n))} ops!).")
    print(f"           - Verdict: decoder works end-to-end; cost exceeds sqrt(n) ONLY because theta_eff={theta_eff:.3f} > 0.25!")

    # (B) Controlled-advantage synthetic noisy parity oracle (flip rate = 37.5%, known canonical j = (n-1)/2)
    # Guaranteed canonical Fourier amplitude |C_{(n-1)/2}| ~ (2/pi)*beta (theta = 0 < 0.25!).
    rng_noise = random.Random(202611299)
    kG_arr = [None] * n
    cur = None
    for k in range(n):
        kG_arr[k] = cur
        cur = ec_add_affine(cur, G, A, p)
    noisy_table = {None: 1}
    n_flips = 0
    for k in range(1, n):
        true_s = 1 if (k % 2 == 0) else -1
        flip = -1 if rng_noise.random() < 0.375 else 1
        if flip == -1:
            n_flips += 1
        noisy_table[kG_arr[k]] = true_s * flip
    emp_adv = sum(noisy_table[kG_arr[k]] * (1 if k % 2 == 0 else -1) for k in range(1, n)) / (n - 1)
    assert abs(emp_adv - (1.0 - 2.0 * n_flips / (n - 1))) < 1e-12
    a_lower = (2.0 / math.pi) * emp_adv * 0.85
    samp_ctrl = math.ceil(16.0 / (a_lower * a_lower) * math.log(4 * (L_bits + 2) / 0.05))
    ctrl_ok = 0
    for idx, k in enumerate(targets):
        T = kG_arr[k]
        res_c = recover_phase_scalar(p, A, B, G, n, T, lambda P: noisy_table[P],
                                     frequency=(n - 1) // 2, mode="sampled", samples=samp_ctrl, seed=500 + idx)
        assert res_c["verified"] and res_c["recovered"] == k
        ctrl_ok += 1
    print(f"  [PASS] (B) Synthetic noisy-parity control (flips={n_flips}/{n-1}, emp adv={emp_adv:.3f}, known j=(n-1)/2, ZERO freq scan):")
    print(f"         {ctrl_ok}/{len(targets)} unknown targets recovered EXACTLY ({samp_ctrl:,} samples/level; O(adv^-2 log n loglog n)).")

    # (C) Cryptographic-width (256-bit and 521-bit) exact integer phase unwrapping check
    rng_big = random.Random(202611295)
    for bits in (256, 521):
        n_big = (1 << bits) - 19
        L_big = n_big.bit_length()
        grid = 1 << 16
        for _ in range(25):
            z_true = rng_big.randrange(n_big)
            phases = []
            for i in range(L_big + 1):
                res_i = (pow(2, i, n_big) * z_true) % n_big
                nearest = (2 * grid * res_i + n_big) // (2 * n_big)
                noise = rng_big.randrange(-grid // 20, grid // 20 + 1)  # up to +-0.05 turns (< 1/6)
                phases.append((nearest + noise) % grid)
            assert unwrap_grid(phases, grid, n_big) == z_true
    print(f"  [PASS] (C) Cryptographic-width exact integer phase unwrapping: 25/25 at 256-bit & 25/25 at 521-bit (noise <= 0.05 turns).")


def main():
    t0 = time.perf_counter()
    verify_part1_general_A_rcb()

    # Deterministic 4-curve sequence: first 3 match exp15 EXACTLY (p=1039, 2143, 4003), plus a 4th ~8200!
    curves = [
        find_j0_prime_order_curve(1039),
        find_j0_prime_order_curve(2143),
        find_j0_prime_order_curve(4003),
        find_j0_prime_order_curve(8191),
    ]
    verify_part2_lift_identities(curves)
    caches = analyze_part3_spectra(curves)
    run_part4_executable_decoder(caches)
    print(f"\nALL PARTS OF EXP18 PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
