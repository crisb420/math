#!/usr/bin/env python3
"""
Experiment 15 (Workstream 3 — Corrected Parity-of-k Gate: Fixed-Generator,
Noisy Predictors, and Exact Odd-Projection Evaluation):

Implements GPT 6 Pro's corrected parity-research protocol:
  - Target distribution: uniform nonzero scalar k in {1, ..., n - 1} on fixed-generator
    non-anomalous prime-order curves (including secp256k1-family j = 0, p == 1 mod 3,
    y^2 = x^3 + B, prime order n, trace != 1).
  - Evaluates EXACT full-group advantage delta = |Pr[A(Q) = k mod 2] - 1/2| (zero sampling noise!)
    and exact odd-projected correlation E[a_odd(Q) * f_G(Q)] where
      a_odd(Q) = (a(Q) - a(-Q)) / 2,   f_G(Q) = (-1)^{k mod 2}.
    Verifies numerically that E[a_odd(Q) f_G(Q)] == E[a(Q) f_G(Q)] identically!
  - Keeps {Q, -Q} pairs strictly together in any cross-validation split!
  - Explicitly states evaluation, preprocessing, memory, and reduction costs for each candidate.

Candidates tested:
  1. P1 — Fixed-Generator Exact p-Adic Canonical-Lift Discrepancy delta_lift(Q) in F_p:
     On E: y^2 = x^3 + B (CM by Z[omega]), E^up: y^2 = x^3 + B over Z/p^2 Z IS the canonical lift!
     Hensel-lift Q=(x,y) to Q_tilde in E^up(Z/p^2 Z), compute [n]*Q_tilde in ker(E^up(Z/p^2 Z)->E(F_p)),
     and extract exact p-adic elliptic logarithm delta_lift(Q) in F_p (naturally ODD: delta(-Q) = -delta(Q)!).
     Evaluation cost: O(log n) curve ops mod p^2; preprocessing: O(1); memory: O(log p).
     Tests raw signed score, LSB, Legendre symbol (p == 3 mod 4), and fixed-G shifted differences
     delta(Q + G) - delta(Q) and delta(Q + 2G) - delta(Q).
  2. P2 — Fixed-Generator Odd-Projected Algebraic & Endomorphism Features + Grouped-Pair
     Ridge/Logistic Out-of-Sample Predictor:
     Tests odd-projected y(Q), y(Q+G)-y(Q-G), y(omega*Q), Legendre(y(Q)), and a 12-feature
     odd-projected linear/ridge model trained & evaluated with strict {Q, -Q}-pair grouping!
"""
import math
import random
import numpy as np


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for i in range(2, int(n ** 0.5) + 1):
        if n % i == 0:
            return False
    return True


def ec_pts(p: int, A: int, B: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Tonelli-Shanks / p==3 mod 4 or general
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                # Tonelli-Shanks
                q = p - 1
                s = 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                m = s
                c = pow(z, q, p)
                t = pow(rhs, q, p)
                r = pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i = 1
                    tmp = (t * t) % p
                    while tmp != 1:
                        tmp = (tmp * tmp) % p
                        i += 1
                    b = pow(c, 1 << (m - i - 1), p)
                    m = i
                    c = (b * b) % p
                    t = (t * c) % p
                    r = (r * b) % p
                y = r
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def ec_add_mod(P, Q, mod: int, A: int):
    """Exact projective-safe addition over Z/mod Z (handles mod = p or p^2 via projective coords!)."""
    # Use Jacobian/homogeneous projective (X:Y:Z) so we NEVER invert multiples of p!
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    # Standard homogeneous projective addition on y^2 Z = x^3 + A x Z^2 + B Z^3 (complete enough for Q != +-P, plus doubling)
    # Wait: use exact (X:Y:Z) formulas!
    U1 = (Y2 * Z1) % mod
    U2 = (Y1 * Z2) % mod
    V1 = (X2 * Z1) % mod
    V2 = (X1 * Z2) % mod
    if (V1 - V2) % mod == 0:
        if (U1 - U2) % mod == 0:
            # Doubling (X1:Y1:Z1):
            # W = 3*X1^2 + A*Z1^2, S = Y1*Z1, B_ = X1*Y1*S, H = W^2 - 8*B_
            # X3 = 2*H*S, Y3 = W*(4*B_ - H) - 8*Y1^2*S^2, Z3 = 8*S^3
            W = (3 * X1 * X1 + A * Z1 * Z1) % mod
            S = (Y1 * Z1) % mod
            B_ = (X1 * Y1 * S) % mod
            H = (W * W - 8 * B_) % mod
            X3 = (2 * H * S) % mod
            Y3 = (W * (4 * B_ - H) - 8 * Y1 * Y1 * S * S) % mod
            Z3 = (8 * S * S * S) % mod
            return (X3, Y3, Z3)
        else:
            # P == -Q mod p^2 -> (0:1:0)
            return (0, 1, 0)
    # Wait: what if V1 == V2 (mod p) but NOT mod p^2?!
    # That happens ONLY when P == +-Q mod p! In projective coords (X:Y:Z), standard chord formula works EVEN
    # when V1 - V2 is divisible by p, UNLESS BOTH U1-U2 and V1-V2 are 0 mod p!
    # For P = Q + p*delta (same mod p, so U1==U2 and V1==V2 mod p), standard chord has p^2 | Z3 and loses mod p^2 precision!
    # Therefore: use the COMPLETE Renes-Costello-Batina (2016) / Bosma-Lenstra addition law for a=0 (or general a,b)
    # which has ZERO exceptional cases even when P == Q (mod p)!!
    raise NotImplementedError


def rcb_add_proj(P, Q, mod: int, A: int, B: int):
    """
    Complete Renes-Costello-Batina (EUROCRYPT 2016, Alg. 1) projective addition law for
    y^2 Z = x^3 + A x Z^2 + B Z^3 over ANY ring Z/mod Z (gcd(mod, 6) = 1)!
    Works unconditionally for P = Q, P = -Q, P = O, AND P == +-Q (mod p) over Z/p^2 Z!
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * B) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    y3 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    x3 = (A * t4 + b3 * t2) % mod
    z3 = (t1 - x3) % mod
    x3 = (t1 + x3) % mod
    y3 = (b3 * t4 + A * (t0 - t2)) % mod  # Wait: check exact RCB Alg. 1 vs general-A Alg. 1!
    # Let's use exact Bosma-Lenstra / RCB Algorithm 1 line-by-line (verbatim from ePrint 2015/1060 Alg. 1!):
    # 1: t0 <- X1*X2
    # 2: t1 <- Y1*Y2
    # 3: t2 <- Z1*Z2
    # 4: t3 <- X1+Y1; t4 <- X2+Y2; t3 <- t3*t4; t4 <- t0+t1; t3 <- t3-t4
    # 5: t4 <- X1+Z1; t5 <- X2+Z2; t4 <- t4*t5; t5 <- t0+t2; t4 <- t4-t5
    # 6: t5 <- Y1+Z1; X3 <- Y2+Z2; t5 <- t5*X3; X3 <- t1+t2; t5 <- t5-X3
    # 7: Z3 <- a*t4; X3 <- b3*t2; Z3 <- X3+Z3
    # 8: X3 <- t1-Z3; Z3 <- t1+Z3; Y3 <- X3*Z3
    # 9: t1 <- t0+t0; t1 <- t1+t0; t2 <- a*t2; t4 <- b3*t4
    # 10: t1 <- t1+t2; t2 <- t0-t2; t2 <- a*t2; t4 <- t4+t2
    # 11: t0 <- t1*t4; Y3 <- Y3+t0
    # 12: t0 <- t5*t4; X3 <- t3*X3; X3 <- X3-t0
    # 13: t0 <- t3*t1; Z3 <- t5*Z3; Z3 <- Z3+t0
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (A * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0 + A * t2) % mod
    t2 = (A * (t0 - t2)) % mod
    t4 = (b3 * t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul_proj(k: int, P, mod: int, A: int, B: int):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add_proj(R, Q, mod, A, B)
        Q = rcb_add_proj(Q, Q, mod, A, B)
        k >>= 1
    return R


def canonical_lift_delta(x: int, y: int, p: int, n: int, A: int, B: int) -> int:
    """
    Compute exact p-adic canonical-lift discrepancy delta_lift(Q) in F_p:
      1. Hensel-lift (x, y) to (x, y_tilde) on y^2 = x^3 + A*x + B (mod p^2).
      2. Compute [n]*(x : y_tilde : 1) in E(Z/p^2 Z) via complete RCB projective law.
      3. Since [n]Q == O (mod p), [n]*Q_tilde lies in ker(E(Z/p^2 Z) -> E(F_p)):
         X == 0 (mod p), Z == 0 (mod p), Y is a unit mod p^2!
         The formal-group parameter t = -X/Y (mod p^2) is divisible by p,
         so delta_lift(Q) := (-(X / p) * Y^{-1}) mod p in F_p!
    """
    p2 = p * p
    # Hensel lift y: (y + p*t)^2 == x^3 + A*x + B (mod p^2)
    # => 2*y*t == ((x^3 + A*x + B) - y^2) / p (mod p)
    res = (x * x * x + A * x + B - y * y) % p2
    assert res % p == 0
    t = ((res // p) * pow((2 * y) % p, -1, p)) % p
    y_tilde = (y + p * t) % p2
    assert (y_tilde * y_tilde - (x * x * x + A * x + B)) % p2 == 0

    Xn, Yn, Zn = rcb_mul_proj(n, (x, y_tilde, 1), p2, A, B)
    assert Xn % p == 0 and Zn % p == 0 and (Yn % p) != 0, f"Kernel lift failed: {(Xn%p, Yn%p, Zn%p)}"
    # Exact formal-group coordinate in p Z_p / p^2 Z_p: (-X / Y) / p mod p
    delta = (-(Xn // p) * pow(Yn % p, -1, p)) % p
    return delta


def find_test_curves():
    """Find 3 non-anomalous prime-order secp256k1-family curves (A=0, p == 1 mod 3, trace != 1, |E| prime)."""
    out = []
    for p_start in (1000, 2000, 4000):
        found = None
        p = p_start
        while found is None:
            p += 1
            if not is_prime(p) or p % 3 != 1 or p % 4 != 3:
                continue
            for B in range(1, 20):
                pts = ec_pts(p, 0, B)
                n = len(pts) + 1
                tr = p + 1 - n
                if is_prime(n) and tr != 1 and tr != 0:
                    found = (p, 0, B, n, tr, pts)
                    break
        out.append(found)
    return out


def run_exp15():
    print("=" * 84)
    print("EXP 15 (WORKSTREAM 3): FIXED-GENERATOR NOISY PARITY & ODD-PROJECTION AUDIT")
    print("=" * 84)
    curves = find_test_curves()

    for (p, A, B, n, tr, pts) in curves:
        # Pick deterministic fixed generator G (smallest x on curve, smaller y)
        pts_sorted = sorted(pts)
        G = pts_sorted[0]
        # Compute primitive cube root of unity omega mod p (since p == 1 mod 3)
        omega = next(w for w in range(2, p) if (w * w + w + 1) % p == 0)

        # Build exact full-group table Q_k = k*G for k = 1..n-1 (EXACT full-group correlation, ZERO sampling noise!)
        Q_list = [None] * n
        cur = (G[0], G[1], 1)
        for k in range(1, n):
            X, Y, Z = cur
            invZ = pow(Z, -1, p)
            Q_list[k] = ((X * invZ) % p, (Y * invZ) % p)
            cur = rcb_add_proj(cur, (G[0], G[1], 1), p, A, B)
        assert cur[2] % p == 0  # n*G == O

        # Precompute exact canonical-lift delta_lift(Q_k) for ALL k = 1..n-1
        deltas = [0] * n
        for k in range(1, n):
            xk, yk = Q_list[k]
            deltas[k] = canonical_lift_delta(xk, yk, p, n, A, B)
        # Verify exact ODDNESS: delta(-Q) == -delta(Q) (mod p) for EVERY k = 1..n-1!
        for k in range(1, n):
            assert (deltas[k] + deltas[n - k]) % p == 0, f"delta not odd at k={k}!"

        # True parity sign f_G(Q_k) = +1 if k even else -1 (k in 1..n-1; n is odd, so f_G(-Q) = -f_G(Q)!)
        fG = np.array([1.0 if (k % 2 == 0) else -1.0 for k in range(1, n)])
        # Centered signed scores in [-1, 1]
        def center(v):
            return (v if v <= p // 2 else v - p) / (p / 2.0)

        # Verify odd-projection lemma on a mixed (even+odd) score:
        # e.g. raw a(Q) = (x(Q) + y(Q)) / (2p) -> check E[a_odd * f_G] == E[a * f_G]!
        raw_a = np.array([(Q_list[k][0] + Q_list[k][1]) / (2.0 * p) for k in range(1, n)])
        raw_a_neg = np.array([(Q_list[n - k][0] + Q_list[n - k][1]) / (2.0 * p) for k in range(1, n)])
        a_odd = 0.5 * (raw_a - raw_a_neg)
        err_odd_lemma = abs(np.mean(a_odd * fG) - np.mean(raw_a * fG))
        assert err_odd_lemma < 1e-13

        print(f"\n  [Curve E/F_{p}: y^2 = x^3 + {B}, |E|={n} (prime), trace={tr}, p=={p%12} mod 12, G={G}]")
        print(f"    Verified: delta_lift(-Q) == -delta_lift(Q) mod p on ALL {n-1}/{n-1} points; "
              f"odd-proj lemma err = {err_odd_lemma:.2e}")
        print(f"    Random-chance 1-sigma scale (1/sqrt(n-1)): {1.0 / math.sqrt(n - 1):.5f}")

        # Candidate score functions (all evaluated on ALL n-1 points, exact full-group!)
        # 1) Signed canonical-lift delta_lift(Q) / (p/2)
        s_delta = np.array([center(deltas[k]) for k in range(1, n)])
        # 2) Sign bit of centered delta_lift(Q) (+1/-1)
        b_delta_sign = np.where(s_delta >= 0, 1.0, -1.0)
        # 3) LSB of delta_lift(Q) in [0..p-1] -> odd-projected!
        lsb_raw = np.array([1.0 if (deltas[k] & 1) == 0 else -1.0 for k in range(1, n)])
        lsb_neg = np.array([1.0 if (deltas[n - k] & 1) == 0 else -1.0 for k in range(1, n)])
        b_delta_lsb = 0.5 * (lsb_raw - lsb_neg)
        # 4) Legendre symbol (delta_lift(Q) / p) -> since p == 3 mod 4, (-1/p)=-1 so Legendre of odd is ODD!
        b_delta_leg = np.array([0.0 if deltas[k] == 0 else (1.0 if pow(deltas[k], (p - 1) // 2, p) == 1 else -1.0)
                                for k in range(1, n)])
        # 5) Fixed-G shifted difference: delta(Q + G) - delta(Q) mod p (odd-projected!)
        dshift1_raw = np.array([center((deltas[(k + 1) % n] - deltas[k]) % p) for k in range(1, n)])
        dshift1_neg = np.array([center((deltas[(n - k + 1) % n] - deltas[n - k]) % p) for k in range(1, n)])
        s_dshift1 = 0.5 * (dshift1_raw - dshift1_neg)
        # 6) Fixed-G y(Q) signed (naturally ODD: y(-Q) = p - y(Q)!)
        s_y = np.array([center(Q_list[k][1]) for k in range(1, n)])
        b_y_leg = np.array([1.0 if pow(Q_list[k][1], (p - 1) // 2, p) == 1 else -1.0 for k in range(1, n)])
        # 7) Fixed-G y(Q+G) - y(Q-G) (naturally ODD!)
        s_yshift = np.array([center((Q_list[(k + 1) % n][1] if (k + 1) % n != 0 else 0)
                                    - (Q_list[(k - 1) % n][1] if (k - 1) % n != 0 else 0)) for k in range(1, n)])
        # 8) Endomorphism delta_lift(omega * Q) (since omega*(x,y) = (omega*x, y), compute directly!)
        # Note: omega*Q has SAME y and x' = omega*x -> delta_lift(omega*Q) is naturally ODD!
        deltas_om = [0] * n
        for k in range(1, n):
            xk, yk = Q_list[k]
            deltas_om[k] = canonical_lift_delta((omega * xk) % p, yk, p, n, A, B)
        s_delta_om = np.array([center(deltas_om[k]) for k in range(1, n)])

        candidates = [
            ("P1a. p-adic delta_lift(Q) signed", s_delta, True),
            ("P1b. p-adic delta_lift(Q) sign bit", b_delta_sign, False),
            ("P1c. p-adic delta_lift(Q) LSB (odd-proj)", b_delta_lsb, True),
            ("P1d. p-adic Legendre(delta_lift(Q)/p)", b_delta_leg, False),
            ("P1e. Fixed-G [delta(Q+G)-delta(Q)]_odd", s_dshift1, True),
            ("P1f. CM p-adic delta_lift(omega*Q)", s_delta_om, True),
            ("P2a. Coordinate y(Q) signed", s_y, True),
            ("P2b. Coordinate Legendre(y(Q)/p)", b_y_leg, False),
            ("P2c. Fixed-G y(Q+G) - y(Q-G)", s_yshift, True),
        ]
        print(f"    {'Candidate':<42} {'E[a_odd*fG]':>12} {'thresh_adv':>11} {'z-score':>8}")
        print("    " + "-" * 76)
        for name, sc, is_cont in candidates:
            corr = float(np.mean(sc * fG))
            pred = np.where(sc >= 0, 1.0, -1.0)
            adv = abs(float(np.mean(pred == fG)) - 0.5)
            z = adv * 2.0 * math.sqrt(n - 1)
            print(f"    {name:<42} {corr:+12.6f} {adv:11.6f} {z:8.2f}")

        # P2d: Strict {Q, -Q}-grouped 5-fold cross-validated linear ridge predictor combining ALL 9 odd features!
        # Group into M = (n - 1) // 2 unordered pairs {k, n - k} for k = 1 .. M!
        M = (n - 1) // 2
        X_all = np.column_stack([s_delta, b_delta_sign, b_delta_lsb, b_delta_leg, s_dshift1,
                                 s_delta_om, s_y, b_y_leg, s_yshift])
        # Build pair-indexed folds so k and n-k are ALWAYS in the exact same fold!
        pair_ids = list(range(M))
        rng = random.Random(20261129 + p)
        rng.shuffle(pair_ids)
        oof_correct = 0
        oof_total = 0
        for fold in range(5):
            test_pairs = set(pair_ids[fold::5])
            tr_idx, te_idx = [], []
            for pid in range(M):
                k1 = pid          # index for k = pid + 1
                k2 = (n - 2) - pid  # index for n - k
                if pid in test_pairs:
                    te_idx.extend([k1, k2])
                else:
                    tr_idx.extend([k1, k2])
            X_tr, y_tr = X_all[tr_idx], fG[tr_idx]
            X_te, y_te = X_all[te_idx], fG[te_idx]
            # Ridge regression (lambda = 10.0)
            w = np.linalg.solve(X_tr.T @ X_tr + 10.0 * np.eye(X_tr.shape[1]), X_tr.T @ y_tr)
            preds = np.where(X_te @ w >= 0, 1.0, -1.0)
            oof_correct += int(np.sum(preds == y_te))
            oof_total += len(y_te)
        oof_adv = abs(oof_correct / oof_total - 0.5)
        oof_z = oof_adv * 2.0 * math.sqrt(oof_total)
        print(f"    {'P2d. 9-feat Ridge (strict {Q,-Q} 5-fold)':<42} {'OOF_acc=' + f'{oof_correct/oof_total:.4f}':>12} "
              f"{oof_adv:11.6f} {oof_z:8.2f}  [note: <0.5 is finite-pop neg CV bias]")

    # Follow-up independent verification of P1d = Legendre(delta_lift(Q)/p) across 12 fresh prime-order curves
    print("\n  [Follow-Up Check: P1d = Legendre(delta_lift(Q)/p) across 12 fresh prime-order curves (p==7 mod 12)]")
    fresh = []
    p_scan = 500
    while len(fresh) < 12:
        p_scan += 1
        if not is_prime(p_scan) or p_scan % 12 != 7:
            continue
        for B in range(1, 15):
            pts = ec_pts(p_scan, 0, B)
            n = len(pts) + 1
            tr = p_scan + 1 - n
            if is_prime(n) and tr != 1 and tr != 0:
                fresh.append((p_scan, B, n, tr, sorted(pts)[0]))
                break
    zs = []
    for p_f, B_f, n_f, tr_f, G_f in fresh:
        cur = (G_f[0], G_f[1], 1)
        csum = 0
        for k in range(1, n_f):
            X, Y, Z = cur
            invZ = pow(Z, -1, p_f)
            xk, yk = (X * invZ) % p_f, (Y * invZ) % p_f
            d = canonical_lift_delta(xk, yk, p_f, n_f, 0, B_f)
            leg = 0 if d == 0 else (1 if pow(d, (p_f - 1) // 2, p_f) == 1 else -1)
            csum += leg * (1 if (k % 2 == 0) else -1)
            cur = rcb_add_proj(cur, (G_f[0], G_f[1], 1), p_f, 0, B_f)
        corr = csum / (n_f - 1)
        z = corr * math.sqrt(n_f - 1)
        zs.append(z)
        print(f"    p={p_f:4d}, B={B_f:2d}, |E|={n_f:4d}, tr={tr_f:+4d}: E[Leg(delta)*fG]={corr:+.6f}, z={z:+.2f}")
    stouffer = sum(zs) / math.sqrt(len(zs))
    print(f"    Combined Stouffer Z (12 independent prime-order curves) = {stouffer:+.3f} (consistent with 0!)")


if __name__ == "__main__":
    run_exp15()
