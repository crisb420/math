#!/usr/bin/env python3
"""
Standalone Verification Script for Paper 2:
  "Active-Coordinate Rational Bernstein Packing, Equitable Edge-Coloring,
   and Multiplicity-Free Contraction Bounds for Boolean Tensor Networks"

Certifies inside 50-digit mpmath.iv (zero external non-stdlib dependencies beyond mpmath):
  1. All 12 point schedules (Theorem A & Theorem B, including flat plateau C_delta <= 28.552 on [0, 0.50]).
  2. All 6 universal high-degree scaling theorems (Theorem A with Sharp Multiplicity-Free Threshold
     nu_0 <= 2*delta - mu: K <= 19.574 on [0.70*mu, mu), K <= 19.636 on [0.60*mu, mu);
     Theorem B unrestricted multigraphs: K <= 25.314 on [0.70*mu, mu), K <= 25.475 on [0.60*mu, mu)).
  3. Explicit finite-size #3-SAT (D = 4.27) contraction-tree bound for ALL log2(n) >= 56,000:
     - 188 contiguous whole-cell enclosures on [56,000, 150,000] (proved root cap mu_0 <= Delta_0 <= 6*g^3+g,
       explicit rational bit-length L_2 = 3 + log2(s) + log2(N), strict a_d < 0.45*log2(s),
       outward ceilings C_fin <= 29.125, exp/var <= 0.989724 < 0.99, a_max/log2(s) <= 0.441923 < 0.45).
     - Closed-form all-sizes uniform tail for ALL log2(n) >= 150,000 (u_min >= 369,
       C_fin <= 29.992, exp/var <= 0.6227 < 0.99, explicit branching + leaf-ceiling rounding charge < 10^{-100},
       principal normalized leaf term lam^{-0.35} included in C_fin).
  4. Application (Section 6):
     - Exhaustive F_p^3 verification of Semaev S_3 Twist-Locking, Diagonal Non-Degeneracy, and Exact Signed
       Group Law on E(F_p) and its common-coordinate quadratic twist E'(F_p): d*Y^2 = X^3 + 7
       for p = 43, 127, 349 (140,799 / 140,799 zeros: zero mixed E/E' leaks, zero false relations).
     - Exact non-wrapping & Vandermonde-unit verification of power-of-2 Schoenhage-Strassen rings Z/(2^K + 1)Z.
     - Explicit global bipartite 2-colored Carry-Polynomial S_3-tree BTN construction G_b = (Side 0, Side 1, E)
       with explicit < p comparators, pinned target x_R, explicit b_c and factor 4, cache keyed by exact wire
       tuples, semantic evaluation on real 256-bit secp256k1 valid + adversarial inputs, and global bounds
       M(G_b) = Theta(b), Delta(G_b) = O(b^{3/4}), mu_0(G_b) = O(b^{1/2}).
"""
from collections import Counter, defaultdict
from fractions import Fraction
import json
import math
import mpmath as mp
from mpmath import iv

mp.mp.dps = 50
iv.dps = 50

K_NEWTON_IV = 2 * iv.pi / iv.log(2)
ZETA2_IV = (iv.pi ** 2) / 6


def frac_iv(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_log2(x):
    return iv.log(x) / iv.log(2)


def exact_floor_frac(f: Fraction) -> int:
    return f.numerator // f.denominator


def exact_ceil_frac(f: Fraction) -> int:
    return -((-f.numerator) // f.denominator)


def fmt_floor_sci(x: float) -> str:
    """Strictly outward-floored 2-sig-fig scientific notation (never rounds a lower bound upward!)."""
    if x <= 0:
        return f"{x:.1e}"
    exp = math.floor(math.log10(x))
    mant = math.floor((x / (10.0 ** exp)) * 10.0) / 10.0
    return f"{mant:.1f}e{exp:+03d}"


def fmt_ceil_dec(x, digits: int) -> str:
    """Strictly outward-ceiled fixed decimal formatting on exact 50-digit mp.mpf (never rounds downward!)."""
    val = mp.mpf(x)
    scaled = int(mp.ceil(val * (10 ** digits)))
    if digits == 0:
        return str(scaled)
    sign = "-" if scaled < 0 else ""
    s = str(abs(scaled)).rjust(digits + 1, "0")
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def newton_eta_N_iv(theta_upper):
    """Positive upper enclosure on Vandebroek Lemma 2.2 eta_N(theta) = theta * E(theta) / zeta(2) on (0, 0.1)."""
    assert theta_upper.a > 0 and theta_upper.b < 0.1
    t = iv.mpf(theta_upper.b)
    ln2 = iv.log(2)
    log2_2_over_t = iv.log(2 / t) / ln2
    ln_1_over_t = iv.log(1 / t)
    E_t = iv.mpf("0.5") * ((log2_2_over_t + 2) * ln_1_over_t + iv.mpf("1.6") * (log2_2_over_t + 3))
    res = t * E_t / ZETA2_IV
    assert res.a > 0
    return res


# =============================================================================
# 1. Point Schedules (Theorems A & B)
# =============================================================================

def auto_build_nu_fracs(r_prefix, r_tail, u_fracs, delta_f, nu0_f, mu_f, dilute_all=False, bump=Fraction(1, 50000)):
    D = len(r_prefix)
    rho_t = 2.0 / r_tail
    x1 = rho_t ** (2.0 / 3.0)
    c_t = 1.0 - x1
    delta, mu = float(delta_f), float(mu_f)
    u = [float(f) for f in u_fracs]

    def ceil_frac(val):
        val = max(0.0, val)
        return Fraction(int(math.ceil((val + float(bump)) * 200000)), 200000)

    nu = []
    a_prev = 0.0
    nu_cur = float(nu0_f)
    for d in range(D):
        r = r_prefix[d]
        fresh = max(delta, a_prev) + a_prev + u[d] * math.log2(2 * r) - mu
        if dilute_all and (ap_dil := a_prev + u[d] * math.log2(2 * r * r)) < mu - 1e-4:
            inh = nu_cur + ap_dil - mu
            dil_used = True
        else:
            inh = nu_cur
            dil_used = False
        nu_next_f = ceil_frac(max(fresh, inh))
        if not dil_used:
            prev_f = nu0_f if d == 0 else nu[-1]
            if nu_next_f < prev_f:
                nu_next_f = prev_f
        nu.append(nu_next_f)
        nu_cur = float(nu_next_f)
        a_prev += u[d]

    u_k0 = c_t * u[D]
    fresh_k0 = max(delta, a_prev) + a_prev + u_k0 * math.log2(2 * r_tail) - mu
    nu_t1_f = max(nu[-1], ceil_frac(fresh_k0))
    nu.append(nu_t1_f)

    ap_k1 = a_prev + u_k0
    u_k1 = c_t * x1 * u[D]
    fresh_k1 = max(delta, ap_k1) + ap_k1 + u_k1 * math.log2(2 * r_tail) - mu
    a_max = a_prev + u[D]
    fresh_inf = max(delta, a_max) + a_max - mu
    nu_inf_f = max(nu_t1_f, ceil_frac(max(fresh_k1, fresh_inf)))
    nu.append(nu_inf_f)
    return nu


def certify_point_schedule_iv(name, r_prefix, r_tail, u_fracs, nu_fracs, delta_f, nu0_f, mu_f, a_cap_f, C_ceil_f, dilute_depths=frozenset()):
    D = len(r_prefix)
    delta, nu0, mu, a_cap = frac_iv(delta_f), frac_iv(nu0_f), frac_iv(mu_f), frac_iv(a_cap_f)
    u_iv = [frac_iv(f) for f in u_fracs]
    nu_iv = [frac_iv(f) for f in nu_fracs]

    rho_t = iv.mpf(2) / iv.mpf(r_tail)
    x1 = rho_t ** (iv.mpf(2) / iv.mpf(3))
    c_tail = iv.mpf(1) - x1
    tail_factor = c_tail ** (iv.mpf(-3) / iv.mpf(2))

    slacks = []
    def chk(lhs, rhs, tag):
        gap = rhs - lhs
        assert gap.a > 0, f"[{name}] FAILED {tag}: lhs={lhs}, rhs={rhs}"
        slacks.append((tag, float(mp.mpf(gap.a))))

    def check_pt(ap, u_val, nu_in, nu_in_f, nu_out, nu_out_f, r, tag, dilute=False):
        rf = iv.mpf(r)
        chk(ap + u_val * iv_log2(rf * rf + rf), mu, f"{tag}:B1_round")
        chk(nu_in + u_val * 2 * iv_log2(rf), mu, f"{tag}:B1_var")
        chk(delta + u_val * iv_log2(rf), mu, f"{tag}:B2_deg_delta")
        chk(ap + u_val * iv_log2(rf), mu, f"{tag}:B2_deg_ap")
        chk(delta + ap + u_val * iv_log2(2 * rf) - mu, nu_out, f"{tag}:B3_fresh_delta")
        chk(2 * ap + u_val * iv_log2(2 * rf) - mu, nu_out, f"{tag}:B3_fresh_ap")
        if dilute:
            chk(ap + u_val * iv_log2(2 * rf * rf), mu, f"{tag}:B3_dilute_valid")
            chk(nu_in + ap + u_val * iv_log2(2 * rf * rf) - mu, nu_out, f"{tag}:B3_dilute")
        else:
            assert nu_out_f >= nu_in_f

    a_cum = iv.mpf(0)
    for d in range(D):
        nu_in = nu0 if d == 0 else nu_iv[d - 1]
        nu_in_f = nu0_f if d == 0 else nu_fracs[d - 1]
        check_pt(a_cum, u_iv[d], nu_in, nu_in_f, nu_iv[d], nu_fracs[d], r_prefix[d], f"d={d}", dilute=(d in dilute_depths))
        a_cum += u_iv[d]

    Ut = u_iv[D]
    check_pt(a_cum, c_tail * Ut, nu_iv[D - 1], nu_fracs[D - 1], nu_iv[D], nu_fracs[D], r_tail, "tail_k=0")
    check_pt(a_cum + c_tail * Ut, c_tail * x1 * Ut, nu_iv[D], nu_fracs[D], nu_iv[D + 1], nu_fracs[D + 1], r_tail, "tail_k=1")
    a_max = a_cum + Ut
    check_pt(a_max, iv.mpf(0), nu_iv[D + 1], nu_fracs[D + 1], nu_iv[D + 1], nu_fracs[D + 1], r_tail, "tail_x=0")
    chk(nu_iv[D + 1] + (c_tail * x1 * Ut) * 2 * iv_log2(iv.mpf(r_tail)), mu, "tail_k=1_nu_inf:B1_var")
    chk(a_max, a_cap, "a_max_cap")

    R, tot = iv.mpf(1), iv.mpf(0)
    for d in range(D):
        rf = iv.mpf(r_prefix[d])
        tot += R * iv.sqrt((rf - 1) / rf) / iv.sqrt(u_iv[d])
        R *= iv.mpf(2) / rf
    rt = iv.mpf(r_tail)
    tot += R * iv.sqrt((rt - 1) / rt) * tail_factor / iv.sqrt(Ut)
    C_iv = K_NEWTON_IV * tot
    assert C_iv.b <= frac_iv(C_ceil_f).a, f"[{name}] C_iv.b={C_iv.b} > {C_ceil_f}"
    _, ms_val = min(slacks, key=lambda t: t[1])
    print(f"  [PASS] {name:<16}: C_hi<={fmt_ceil_dec(C_iv.b, 5):>8} <= {float(C_ceil_f):8.4f} | a_max<={fmt_ceil_dec(a_max.b, 5)} | slack>={fmt_floor_sci(ms_val)}")
    return {"C_hi": float(mp.mpf(C_iv.b)), "C_ceil": float(C_ceil_f), "a_max_hi": float(mp.mpf(a_max.b)), "min_slack": ms_val}


# =============================================================================
# 2. Universal High-Degree Scaling (including Sharp Multiplicity-Free Threshold)
# =============================================================================

def certify_universal_high_degree(name, r_prefix, r_tail, u_hat_fracs, delta_min_f, K_ceil_f, is_multigraph=False):
    D = len(r_prefix)
    dmin = frac_iv(delta_min_f)
    amax = iv.mpf(1) - dmin
    u_hat = [frac_iv(f) for f in u_hat_fracs]
    rho_t = iv.mpf(2) / iv.mpf(r_tail)
    x1 = rho_t ** (iv.mpf(2) / iv.mpf(3))
    c_t = iv.mpf(1) - x1
    tf = c_t ** (iv.mpf(-3) / iv.mpf(2))

    slacks = []
    def chk(lhs, rhs, tag):
        gap = rhs - lhs
        assert gap.a > 0, f"[{name}] UNIVERSAL FAILED {tag}: lhs={lhs}, rhs={rhs}"
        slacks.append((tag, float(mp.mpf(gap.a))))

    nu_hat_f = []
    ah = 0.0
    for d in range(D):
        r = r_prefix[d]
        uh = float(u_hat_fracs[d])
        fresh = ah + uh * math.log2(2 * r) - 1.0
        if d == 0 and is_multigraph:
            val = max(0.0, fresh, uh * math.log2(2 * r * r) - 1.0)
        elif d == 0 and not is_multigraph:
            val = max(0.0, fresh, uh * math.log2(2 * r * r) - 2.0)
        else:
            val = max(0.0 if d == 0 else float(nu_hat_f[-1]), fresh)
        nf = Fraction(int(math.ceil((val + 2e-4) * 100000)), 100000)
        if d > 0 and nf < nu_hat_f[-1]:
            nf = nu_hat_f[-1]
        nu_hat_f.append(nf)
        ah += uh
    u0h = float(mp.mpf(c_t.b)) * float(u_hat_fracs[D])
    nf_k0 = max(nu_hat_f[-1], Fraction(int(math.ceil((max(0.0, ah + u0h * math.log2(2 * r_tail) - 1.0) + 2e-4) * 100000)), 100000))
    nu_hat_f.append(nf_k0)
    ah1 = ah + u0h
    u1h = float(mp.mpf(c_t.b)) * float(mp.mpf(x1.b)) * float(u_hat_fracs[D])
    ah_max = ah + float(u_hat_fracs[D])
    nf_inf = max(nf_k0, Fraction(int(math.ceil((max(0.0, ah1 + u1h * math.log2(2 * r_tail) - 1.0, ah_max - 1.0) + 2e-4) * 100000)), 100000))
    nu_hat_f.append(nf_inf)
    nu_hat = [frac_iv(f) for f in nu_hat_f]

    a_hat_max = sum(u_hat, iv.mpf(0))
    chk(amax * a_hat_max, dmin, "a_max_lt_delta")
    chk(amax * a_hat_max, iv.mpf(89) / iv.mpf(100), "a_max_lt_089")

    ah_iv = iv.mpf(0)
    for d in range(D):
        rf = iv.mpf(r_prefix[d])
        uh = u_hat[d]
        chk(uh * iv_log2(rf), iv.mpf(1), f"d={d}:B2_deg")
        chk(amax * (ah_iv + uh * iv_log2(rf * rf + rf)), iv.mpf(1), f"d={d}:B1_round")
        if d == 0 and is_multigraph:
            chk(uh * 2 * iv_log2(rf), iv.mpf(1), "d=0:B1_var_multi")
            chk(amax * uh * iv_log2(2 * rf * rf), iv.mpf(1), "d=0:B3_dilute_valid")
            chk(uh * iv_log2(2 * rf * rf) - iv.mpf(1), nu_hat[0], "d=0:B3_dilute")
            chk(uh * iv_log2(2 * rf) - iv.mpf(1), nu_hat[0], "d=0:B3_fresh")
        elif d == 0 and not is_multigraph:
            chk(amax * uh * iv_log2(2 * rf * rf), iv.mpf(1), "d=0:B3_free_dilute_valid")
            chk(uh * iv_log2(2 * rf * rf) - iv.mpf(2), nu_hat[0], "d=0:B3_free_dilute")
            chk(uh * iv_log2(2 * rf) - iv.mpf(1), nu_hat[0], "d=0:B3_fresh")
        else:
            chk(amax * (nu_hat[d - 1] + uh * 2 * iv_log2(rf)), iv.mpf(1), f"d={d}:B1_var")
            chk(ah_iv + uh * iv_log2(2 * rf) - iv.mpf(1), nu_hat[d], f"d={d}:B3_fresh")
            assert nu_hat_f[d] >= nu_hat_f[d - 1]
        ah_iv += uh

    Ut = u_hat[D]
    rt = iv.mpf(r_tail)
    for tag, ah_p, uh_p, nu_in, nu_out, nu_in_f, nu_out_f in [
        ("tail_k0", ah_iv, c_t * Ut, nu_hat[D - 1], nu_hat[D], nu_hat_f[D - 1], nu_hat_f[D]),
        ("tail_k1", ah_iv + c_t * Ut, c_t * x1 * Ut, nu_hat[D], nu_hat[D + 1], nu_hat_f[D], nu_hat_f[D + 1]),
        ("tail_x0", a_hat_max, iv.mpf(0), nu_hat[D + 1], nu_hat[D + 1], nu_hat_f[D + 1], nu_hat_f[D + 1]),
    ]:
        chk(uh_p * iv_log2(rt), iv.mpf(1), f"{tag}:B2_deg")
        chk(amax * (ah_p + uh_p * iv_log2(rt * rt + rt)), iv.mpf(1), f"{tag}:B1_round")
        chk(amax * (nu_in + uh_p * 2 * iv_log2(rt)), iv.mpf(1), f"{tag}:B1_var")
        chk(ah_p + uh_p * iv_log2(2 * rt) - iv.mpf(1), nu_out, f"{tag}:B3_fresh")
        assert nu_out_f >= nu_in_f
    chk(amax * (nu_hat[D + 1] + (c_t * x1 * Ut) * 2 * iv_log2(rt)), iv.mpf(1), "tail_k1_nu_inf:B1_var")

    R, tot = iv.mpf(1), iv.mpf(0)
    for d in range(D):
        rf = iv.mpf(r_prefix[d])
        tot += R * iv.sqrt((rf - 1) / rf) / iv.sqrt(u_hat[d])
        R *= iv.mpf(2) / rf
    tot += R * iv.sqrt((rt - 1) / rt) * tf / iv.sqrt(Ut)
    K_iv = K_NEWTON_IV * tot
    assert K_iv.b <= frac_iv(K_ceil_f).a
    _, ms_val = min(slacks, key=lambda t: t[1])
    print(f"  [UNIV PASS] {name:<22}: K_hi<={fmt_ceil_dec(K_iv.b, 5):>8} <= {float(K_ceil_f):7.3f} | a_max<={fmt_ceil_dec((amax*a_hat_max).b, 4)}*mu | norm_slack>={fmt_floor_sci(ms_val)}")
    return {"K_hi": float(mp.mpf(K_iv.b)), "K_ceil": float(K_ceil_f), "min_slack": ms_val}


# =============================================================================
# 3. Finite-Size #3-SAT (D = 4.27) Certificate (Whole-Cell + Uniform Tail)
# =============================================================================

def certify_bernstein_finite_cell_iv(
    log2_s_lo, log2_s_hi, log2_Delta0_upper, log2_mu0_upper,
    r_seq, r_tail, u_fracs, u_tail_frac, m_a, H_pow,
    C_init_prec=Fraction(1), a_cap_frac=Fraction(45, 100),
):
    ln2, pi = iv.log(2), iv.pi
    lam_lo = iv.mpf(exact_floor_frac(log2_s_lo))
    lam_hi = iv.mpf(exact_ceil_frac(log2_s_hi) + 1)
    log2_s_iv = iv.mpf([frac_iv(log2_s_lo).a, frac_iv(log2_s_hi).b])
    hp = frac_iv(H_pow)
    log2_s_over_H = (hp * iv_log2(lam_hi)).b
    log2_H_lo = log2_s_iv.a - log2_s_over_H

    rho_t_nom = iv.mpf(2) / iv.mpf(r_tail)
    tail_norm = 1 - (rho_t_nom ** (iv.mpf(2) / iv.mpf(3)))

    a_prev_lo, a_prev_hi = iv.mpf(0), iv.mpf(0)
    log2_m_ratio = iv.mpf(0)
    log2_mu_hi = frac_iv(log2_mu0_upper).b

    X_upper, B_bits_upper = iv.mpf(0), iv.mpf(0)
    d = 0
    while log2_m_ratio.b > -log2_s_over_H:
        if d < len(r_seq):
            r = r_seq[d]
            uf = frac_iv(u_fracs[d])
            u_lo = int(mp.floor(mp.mpf((uf * lam_lo).a)))
            u_hi = int(mp.floor(mp.mpf((uf * lam_hi).b)))
        else:
            r = r_tail
            k = d - len(r_seq)
            ut = frac_iv(u_tail_frac) * tail_norm * (rho_t_nom ** (iv.mpf(2 * k) / iv.mpf(3)))
            u_lo = int(mp.floor(mp.mpf((ut * lam_lo).a)))
            u_hi = int(mp.floor(mp.mpf((ut * lam_hi).b)))
        assert u_lo >= 2
        u_iv = iv.mpf([u_lo, u_hi])
        a_lo, a_hi = a_prev_lo + u_lo + m_a, a_prev_hi + u_hi + m_a
        assert a_hi.b < (frac_iv(a_cap_frac) * log2_s_iv.a).a

        rf = iv.mpf(r)
        log2_n_lo, log2_n_hi = u_lo * iv_log2(rf), u_hi * iv_log2(rf)
        L2_hi = iv.mpf(3) + log2_s_iv.b + log2_n_hi
        assert L2_hi.a > (iv.log(4) + (log2_s_iv.b + log2_n_hi) * ln2).b
        log2_L2_hi = iv_log2(L2_hi)
        log2_Delta_hi = frac_iv(log2_Delta0_upper).b if d == 0 else max(frac_iv(log2_Delta0_upper).b, (1 + a_prev_hi).b)

        log2_e1_t = log2_Delta_hi + log2_n_hi + log2_L2_hi - log2_H_lo
        eps1 = iv.mpf(2) * (iv.mpf(2) ** (iv.mpf("0.5") * log2_e1_t)) + iv.mpf(2) * (iv.mpf(2) ** log2_e1_t)
        assert eps1.b < iv.mpf("0.01")

        log2_Dm1 = 1 + log2_Delta_hi - log2_n_lo
        log2_Dm2 = iv_log2(iv.mpf("2.5")) + log2_mu_hi + log2_L2_hi
        log2_Dmax_hi = max(log2_Dm1.b, log2_Dm2.b) + 1

        log2_pt_var = iv.mpf("0.5") * (iv_log2(1 + eps1) + log2_Dmax_hi + log2_L2_hi - log2_H_lo) + log2_n_hi + 1
        log2_pt_lin = 1 + 2 * log2_n_hi + log2_Dmax_hi + log2_L2_hi - log2_H_lo
        eta_pt = eps1 + (iv.mpf(2) ** log2_pt_var) + (iv.mpf(2) ** log2_pt_lin)
        assert eta_pt.b < iv.mpf("0.01")

        log2_rnd = (a_prev_hi + m_a) + u_hi * iv_log2(rf * rf + rf) - log2_H_lo
        eta_p = eta_pt + (iv.mpf(2) ** log2_rnd)
        assert eta_p.b < frac_iv(Fraction(1, 16))

        log2_port_base = 1 + iv_log2(rf) + log2_Delta_hi + log2_L2_hi - log2_H_lo
        eta_port = (iv.mpf(2) ** (iv.mpf("0.5") * log2_port_base)) + (iv.mpf(2) ** log2_port_base)
        assert eta_port.b < frac_iv(Fraction(1, 16))

        rho_d_upper = (2 * (1 + eta_port) / rf).b
        assert rho_d_upper < 0.90

        log2_Kmin = log2_H_lo - (1 + a_prev_hi + m_a + u_hi * iv_log2(2 * rf * rf))
        log2_denom = max(iv.mpf(0), log2_Kmin.a)
        log2_ratio_mu = log2_Dmax_hi - log2_denom
        log2_mu_next = (max(iv.mpf(0), log2_ratio_mu.b) + 1) if hasattr(log2_ratio_mu, "b") else (max(iv.mpf(0), log2_ratio_mu) + 1)

        log2_inh_1 = iv_log2((frac_iv(C_init_prec) + 30 * lam_hi) * u_hi / 6) + log2_s_over_H - (m_a + 1)
        log2_inh_2 = iv_log2(4 * (a_hi + 1) * u_hi / 6) - (a_prev_lo + m_a + 1)
        eta_inh = (iv.mpf(2) ** log2_inh_1) + (iv.mpf(2) ** log2_inh_2)
        assert eta_inh.b < frac_iv(Fraction(1, 16))

        eta_h = (u_iv / (u_iv - 1)) * (1 + (u_hi - 1) * (iv.mpf(2) ** (-log2_H_lo))) - 1 + eta_inh
        cross_eff = (rf - 1) / rf + eta_p
        theta_upper = iv.sqrt(cross_eff * ZETA2_IV * u_hi / 6) * (iv.mpf(2) ** (-(a_prev_lo + m_a + 1)))
        eta_N = newton_eta_N_iv(theta_upper)
        assert eta_N.b < frac_iv(Fraction(1, 16))

        m_ratio_upper = iv.mpf(2) ** log2_m_ratio
        X_upper += (2 * pi / ln2) * iv.sqrt(cross_eff * (1 + eta_h)) * (1 + eta_N) * m_ratio_upper * iv.sqrt(lam_hi / iv.mpf(u_lo))
        B_bits_upper += 2 * a_hi + (log2_s_iv.b + log2_m_ratio) + iv_log2(rf) + 3

        a_prev_lo, a_prev_hi = a_lo, a_hi
        log2_mu_hi = log2_mu_next.b if hasattr(log2_mu_next, "b") else log2_mu_next
        log2_m_ratio = iv.mpf(log2_m_ratio.b) + iv_log2(iv.mpf(rho_d_upper))
        d += 1
        assert d <= 80

    leaf_coeff = iv.sqrt(lam_hi) / (lam_lo ** hp) + iv.sqrt(lam_hi) * (iv.mpf(2) ** (-log2_s_iv.a))
    branch_coeff = B_bits_upper * iv.sqrt(lam_hi) * (iv.mpf(2) ** (-log2_s_iv.a))
    return {"C_fin_b": (X_upper + leaf_coeff + branch_coeff).b, "a_max_ratio_b": (a_prev_hi / log2_s_iv).b}


def verify_uniform_tail_bernstein_iv(N_unif: int = 150000):
    ln2, lam0, rf = iv.log(2), iv.mpf(N_unif), iv.mpf(11)
    rho_eff = iv.mpf(2002) / iv.mpf(11000)  # exact 0.182
    scale = frac_iv(Fraction(92, 100))
    u_base = [frac_iv(f) * scale for f in [
        Fraction(14190, 100000), Fraction(12170, 100000), Fraction(10440, 100000), Fraction(4500, 100000), Fraction(3600, 100000)
    ]]
    rho_nom = iv.mpf(2) / rf
    c_t = 1 - (rho_nom ** (iv.mpf(2) / iv.mpf(3)))
    a_base_max = sum(u_base, iv.mpf(0))

    c_d = iv.mpf("0.85") / iv_log2(1 / rho_eff)
    d_max_0 = 1 + c_d * iv_log2(lam0)
    x0 = iv.log(lam0)
    assert (c_d / ln2 - 2 - (c_d / ln2) * x0).b < 0
    b2, b1, b0 = (3 / ln2) * (c_d / ln2), (3 / ln2) * 2 + 21 * (c_d / ln2), iv.mpf(42)
    assert (-b2 * x0 * x0 + (2 * b2 - b1) * x0 + (b1 - b0)).b < 0
    assert (-2 * b2 * x0 + (2 * b2 - b1)).b < 0

    margin_frac = iv.mpf(max(((d_max_0 + 1) * iv.mpf(75) / lam0).b, ((d_max_0 + 1) * (3 * iv_log2(lam0) + 21) / lam0).b))
    assert (a_base_max + margin_frac).b < iv.mpf("0.43")

    log2_Delta0_frac = (iv_log2(7) + 3 * iv_log2(lam0)) / lam0
    log2_24lam2_frac = (iv_log2(24) + 2 * iv_log2(lam0)) / lam0
    ap_c = iv.mpf(0)
    for d_i in range(4):
        deg_f = log2_Delta0_frac if d_i == 0 else max(log2_Delta0_frac.b, (ap_c + margin_frac + iv.mpf(1) / lam0).b)
        assert (2 * u_base[d_i] * iv_log2(rf) + deg_f + log2_24lam2_frac).b < iv.mpf("0.93")
        assert (ap_c + margin_frac + u_base[d_i] * iv_log2(rf * rf + rf)).b < iv.mpf("0.96")
        ap_c += u_base[d_i]
    u_t0 = c_t * u_base[4]
    assert (2 * u_t0 * iv_log2(rf) + iv.mpf("0.43") + iv.mpf(1) / lam0 + log2_24lam2_frac).b < iv.mpf("0.93")
    assert (iv.mpf("0.43") + u_t0 * iv_log2(rf * rf + rf)).b < iv.mpf("0.96")

    gamma = (iv.mpf(2) / iv.mpf(3)) * iv_log2(1 / rho_nom) / iv_log2(1 / rho_eff)
    assert (1 - iv.mpf("0.85") * gamma).a > iv.mpf("0.40")
    u_tail_min_real = c_t * u_base[4] * (rho_eff ** (-4 * gamma)) * (lam0 ** (1 - iv.mpf("0.85") * gamma))
    u_min_int = int(mp.floor(mp.mpf(min(u_tail_min_real.a, min(u_base[i].a for i in range(4)) * lam0))))
    assert u_min_int >= 369

    branch_leaf_extra = (2 * lam0 * lam0 + 1) * iv.sqrt(lam0) * (iv.mpf(2) ** (1 - lam0))
    assert branch_leaf_extra.b < iv.mpf("1e-100")

    eta_inh_u = (1 + 30 * lam0) * (lam0 ** iv.mpf("0.85")) * lam0 / (6 * (iv.mpf(2) ** 21) * (lam0 ** 3)) + 4 * lam0 * lam0 / (6 * (iv.mpf(2) ** 21) * (lam0 ** 3))
    eta_h_u = iv.mpf(1) / iv.mpf(u_min_int - 1) + (lam0 ** iv.mpf("1.85")) * (iv.mpf(2) ** (1 - lam0)) + eta_inh_u
    assert eta_h_u.b < iv.mpf("0.003")
    eta_N_u = newton_eta_N_iv(iv.sqrt(ZETA2_IV / 6) * iv.sqrt(lam0) / ((iv.mpf(2) ** 21) * (lam0 ** 3)))
    assert eta_N_u.b < iv.mpf("1e-16")

    floor_corr = iv.sqrt(iv.mpf(u_min_int) / iv.mpf(u_min_int - 1))
    mult_u = K_NEWTON_IV * iv.sqrt(((rf - 1) / rf + iv.mpf("1e-100")) * (1 + eta_h_u)) * (1 + eta_N_u) * floor_corr
    R, s_sum = iv.mpf(1), iv.mpf(0)
    for d_i in range(4):
        s_sum += R / iv.sqrt(u_base[d_i])
        R *= rho_eff
    q_tail = rho_eff / (rho_nom ** (iv.mpf(1) / iv.mpf(3)))
    assert q_tail.b < 1
    s_sum += R / (iv.sqrt(c_t * u_base[4]) * (1 - q_tail))
    C_unif = mult_u * s_sum + (lam0 ** (iv.mpf("-0.35")) + branch_leaf_extra)
    exp_unif = C_unif * iv.mpf("8.0401") / iv.sqrt(lam0) + iv.mpf(3) * iv.mpf("4.27") / lam0
    assert C_unif.b <= frac_iv(Fraction(29992, 1000)).a
    assert exp_unif.b <= frac_iv(Fraction(6227, 10000)).a
    print(f"  [UNIFORM TAIL PASS] ALL log2(n) >= {N_unif:,}: u_min>={u_min_int}, C_hi={float(mp.mpf(C_unif.b)):.5f} <= 29.992, exp/var={float(mp.mpf(exp_unif.b)):.6f} <= 0.6227")


# =============================================================================
# 4. Application: Exhaustive S_3 Twist-Locking & Global Bipartite S_3-Tree BTN
# =============================================================================

def verify_s3_twist_locking_and_btn():
    # (a) Exhaustive F_p^3 check for p = 43, 127, 349 (odd prime order y^2 = x^3 + 7):
    # Checks BOTH character agreement AND the explicit signed group law +-P1 +-P2 +-P3 = O
    # on E(F_p): Y^2 = X^3 + 7 and its common-coordinate quadratic twist E'(F_p): d*Y^2 = X^3 + 7!
    def ec_add_twist(P, Q, p, d_tw):
        """Exact affine group law on d_tw * Y^2 = X^3 + 7 over F_p (d_tw = 1 for E, nonsquare for E')."""
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            # 2 * d_tw * y1 * lam = 3 * x1^2
            lam = (3 * x1 * x1 * pow((2 * d_tw * y1) % p, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
        # d_tw * lam^2 = x1 + x2 + x3
        x3 = (d_tw * lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    total_checked = 0
    total_E = 0
    total_Ep = 0
    for p in [43, 127, 349]:
        sq_map = {}
        for y in range(p):
            sq_map.setdefault((y * y) % p, []).append(y)
        # Smallest quadratic nonresidue d_tw mod p for E': d_tw * Y^2 = X^3 + 7
        d_tw = next(c for c in range(2, p) if c not in sq_map)
        d_inv = pow(d_tw, -1, p)
        pt_E = {}
        pt_Ep = {}
        for x in range(p):
            rhs = (x * x * x + 7) % p
            assert rhs != 0, f"Unexpected 2-torsion at p={p}"
            if rhs in sq_map:
                pt_E[x] = (x, sq_map[rhs][0])
            else:
                rhs_tw = (rhs * d_inv) % p
                assert rhs_tw in sq_map
                pt_Ep[x] = (x, sq_map[rhs_tw][0])
        for x1 in range(p):
            in1 = x1 in pt_E
            for x2 in range(p):
                in2 = x2 in pt_E
                A = ((x1 - x2) * (x1 - x2)) % p
                B = (-2 * ((x1 * x2 % p) * ((x1 + x2) % p) % p + 14)) % p
                C = ((x1 * x2 % p) * (x1 * x2 % p) % p - 28 * ((x1 + x2) % p)) % p
                roots = []
                if A == 0:
                    assert B != 0
                    roots = [(-C * pow(B, -1, p)) % p]
                else:
                    disc = (B * B - 4 * A * C) % p
                    if disc in sq_map:
                        inv2A = pow((2 * A) % p, -1, p)
                        for sq in set(sq_map[disc]):
                            roots.append(((-B + sq) * inv2A) % p)
                for x3 in roots:
                    total_checked += 1
                    in3 = x3 in pt_E
                    assert (in1 == in2 == in3), f"Twist leak at p={p}: ({x1},{x2},{x3})"
                    if in1:
                        total_E += 1
                        P1, P2, P3 = pt_E[x1], pt_E[x2], pt_E[x3]
                        d_use = 1
                    else:
                        total_Ep += 1
                        P1, P2, P3 = pt_Ep[x1], pt_Ep[x2], pt_Ep[x3]
                        d_use = d_tw
                    # Explicitly check signed group law: P1 + P2 = +-P3 or P1 - P2 = +-P3!
                    S_plus = ec_add_twist(P1, P2, p, d_use)
                    S_minus = ec_add_twist(P1, (P2[0], (-P2[1]) % p), p, d_use)
                    ok_law = ((S_plus is not None and S_plus[0] == x3) or
                              (S_minus is not None and S_minus[0] == x3))
                    assert ok_law, f"Signed group law failed at p={p}: ({x1},{x2},{x3})"
    assert total_checked == 140799
    print(f"  [S_3 TWIST-LOCKING & GROUP LAW PASS] {total_checked:,}/{total_checked:,} exhaustive F_p^3 zeros "
          f"(p=43,127,349; {total_E:,} on E, {total_Ep:,} on E'): 0 leaks, 100% signed group law verified!")

    # (b) Exact, executably evaluated Carry-Polynomial Global Bipartite S_3-Tree BTN!
    #
    # Handles ANY b-bit prime p >= 5 (b >= 32) and ANY curve parameter b_c in [0, p):
    #   - b_c(X) is expanded in canonical base-2^c limbs (0 <= b_{c,j} < 2^c), NEVER as one raw scalar!
    #   - B4 = 24 * p guarantees 0 <= e2^2 - 4*(e3 + b_c)*(x + y + z) + B4*p < 25*p^2,
    #     so 0 <= q4 < 25*p < 2^{b + 5} for EVERY b_c in [0, p) and every (x, y, z) in [0, p)^3!
    #   - In Z[X] (X = 2^c), every coefficient f_k of F_1..F_4 satisfies |f_k| <= 56 * N0 * 2^{2c},
    #     so every carry coefficient of T_j(X) = F_j(X)/(X - 2^c) satisfies |t_k| <= 57 * N0 * 2^c < 2^{c_T - 1}
    #     for c_T = c + ceil(log2(N0)) + 8 (valid for all c >= 6), and every coefficient h_k of
    #     F_j(X) - (X - 2^c)*T_j(X) satisfies |h_k| < 2^{K - 1} (strictly non-wrapping mod 2^K + 1).
    #   - Exact Cooley-Tukey radix-(R1, R2) DFT routing:
    #       input limb j = j1 * R2 + j2 (0 <= j1 < R1, 0 <= j2 < R2) -> Fwd-1[j2] (Side 1)
    #       Fwd-1[j2] sends A1[k1, j2] to Fwd-2[k1] (Side 0)
    #       Fwd-2[k1] computes A_hat[k] at k = k2 * R1 + k1 and sends it to Pts[k] (Side 1)
    #     so Pts[k] connects directly to Fwd-2[k % R1] with exact canonical (K+1)-bit encoding!
    #   - The SAME graph object `CarryPolyS3BTN` BOTH counts wires/degrees/multiplicities AND
    #     executes every single vertex predicate (1-bit wire equality, MSB-to-LSB < p gates,
    #     Fwd-1 butterflies, Fwd-2 butterflies, and Pointwise frequency checks) on real assignments!

    def choose_cp_ring(b):
        tc = max(3, int(round(0.5 * math.log2(max(16, 2 * b)))))
        best = None
        for t in range(max(3, tc - 1), tc + 4):
            N = 1 << t
            N0 = (N - 2) // 2
            if N0 < 2:
                continue
            c = (b + 5 + N0 - 1) // N0  # fits (b+5)-bit q4 in N0 limbs!
            if c < 6:
                continue
            c_T = c + max(1, (N0 - 1).bit_length()) + 8
            # Rigorous max |f_k| across all 4 equations for arbitrary b_c in [0, p):
            #   Eq 4: e2^2 (<= N0*2^{2c}), -4*(e3+bc)*(x+y+z) (<= 4*2*3*N0*2^{2c} = 24*N0*2^{2c}),
            #         +(24*p^2)(X) (<= 2^c), -q4(X)*p(X) (<= N0*2^{2c}) => |f_k| <= 26*N0*2^{2c} < 56*N0*2^{2c}!
            #   And |((X - 2^c)*T)_k| <= (1 + 2^c) * 2^{c_T - 1}.
            max_hk = 56 * N0 * (1 << (2 * c)) + (1 + (1 << c)) * (1 << (c_T - 1))
            K_need = max_hk.bit_length() + 2
            mult_c = (K_need + N - 1) // N
            K = mult_c * N
            M_ring = (1 << K) + 1
            assert max_hk < (1 << (K - 1)) and K % N == 0 and math.gcd(2 * N, M_ring) == 1
            step = K // N
            for d_diff in range(1, N):
                assert math.gcd((1 << (2 * d_diff * step)) - 1, M_ring) == 1
            t1 = t // 2
            R1, R2 = 1 << t1, 1 << (t - t1)
            score = (0 if mult_c <= 8 else 1, N * (K + 1), R2 * (K + 1))
            if best is None or score < best[0]:
                best = (score, (N, N0, c, c_T, K, R1, R2))
        return best[1]

    class CarryPolyS3BTN:
        """Executable, globally 2-colored bipartite S_3-tree BTN with explicit vertex predicates."""
        def __init__(self, b, p, b_c, x_R, build_preds=True, carry_shift=0):
            assert b >= 32 and (1 << (b - 1)) < p < (1 << b) and 0 <= b_c < p and 0 <= x_R < p
            self.b, self.p, self.b_c, self.x_R = b, p, b_c, x_R
            self.build_preds = build_preds
            self.carry_shift = carry_shift
            self.N, self.N0, self.c, self.c_T, self.K, self.R1, self.R2 = choose_cp_ring(b)
            self.w = self.K + 1
            self.M_ring = (1 << self.K) + 1
            self.step = self.K // self.N
            self.r_base = 1 << self.c
            self.B_T = 1 << (self.c_T - 1)
            self.B4 = 24 * p
            self.omegas = [pow(2, self.step * (2 * k + 1), self.M_ring) for k in range(self.N)]
            self.w_stage1 = pow(2, self.step * self.R2, self.M_ring)

            self.side = {}
            self.deg = Counter()
            self.mult = Counter()
            self.tot_wires = 0
            self.nid = 0
            self.fft_cache = {}
            # Executable graph components (populated when build_preds=True):
            # Single source of truth: every FFT/pointwise bus edge recorded at `_ab` time!
            self.lt_chains = []       # list of (reg_bits, state_bits)
            self.fft_units = []       # list of dict(bits, lw, f1_ids, f2_ids, f1_edges)
            self.freq_eqs = []        # list of dict(kind, pts, y_is_const)
            self.pts_ports = {}       # pts_vid -> ordered list of (slot_idx, f2_vid, src_freq_k)
            self.nodes_meta = []      # structured handle for witness population

            # Precompute constant base-2^c polynomials & their exact DFTs:
            if build_preds:
                self.P_limbs = self._to_limbs(p, self.N0)
                self.BC_limbs = self._to_limbs(b_c, self.N0)
                self.XR_limbs = self._to_limbs(x_R, self.N0)
                self.B4p_limbs = self._to_limbs(self.B4 * p, 2 * self.N0)
                self.P_hat = self._dft_direct(self.P_limbs)
                self.BC_hat = self._dft_direct(self.BC_limbs)
                self.XR_hat = self._dft_direct(self.XR_limbs)
                self.B4p_hat = self._dft_direct(self.B4p_limbs)

            self._build_graph()

        def _to_limbs(self, val, n_l):
            assert 0 <= val < (1 << (self.c * n_l))
            mask = (1 << self.c) - 1
            return [(val >> (self.c * i)) & mask for i in range(n_l)]

        def _dft_direct(self, coeffs):
            M_r = self.M_ring
            out = []
            for wk in self.omegas:
                acc = 0
                for cf in reversed(coeffs):
                    acc = (acc * wk + cf) % M_r
                out.append(acc)
            return out

        def _nv(self, s):
            v = self.nid; self.nid += 1; self.side[v] = s; return v

        def _ab(self, u, v, wt=1):
            if wt == 0: return
            assert self.side[u] != self.side[v], "ODD CYCLE!"
            a, bb = (u, v) if self.side[u] == 0 else (v, u)
            self.deg[a] += wt; self.deg[bb] += wt; self.mult[(a, bb)] += wt; self.tot_wires += wt

        def _bus(self, W):
            return [self._nv(0) for _ in range(W)]

        def _add_lt_p(self, reg_bits):
            # MSB-to-LSB 1-bit comparator chain: boundary lt_b = 0 baked into top gate,
            # boundary lt_0 = 1 baked into bottom gate; b-1 interior 1-bit state vertices on Side 0!
            assert len(reg_bits) == self.b
            states = []
            prev_s = None
            for idx in range(self.b - 1, -1, -1):
                gate = self._nv(1)
                self._ab(reg_bits[idx], gate, 1)
                if prev_s is not None:
                    self._ab(prev_s, gate, 1)
                if idx > 0:
                    nxt_s = self._nv(0)
                    self._ab(gate, nxt_s, 1)
                    states.append(nxt_s)
                    prev_s = nxt_s
            if self.build_preds:
                self.lt_chains.append((reg_bits, states))

        def _fwd_fft(self, bit_list, limb_w):
            key = (tuple(bit_list), limb_w)
            if key in self.fft_cache:
                return self.fft_cache[key]
            f1 = [self._nv(1) for _ in range(self.R2)]
            for idx, bv in enumerate(bit_list):
                limb = idx // limb_w
                assert limb < self.N
                self._ab(bv, f1[limb % self.R2], 1)
            f2 = [self._nv(0) for _ in range(self.R1)]
            for j2 in range(self.R2):
                for k1 in range(self.R1):
                    self._ab(f1[j2], f2[k1], self.w)
            # Exact Cooley-Tukey routing: frequency k = k2 * R1 + k1 sits on f2[k % R1]!
            freq_map = [f2[k % self.R1] for k in range(self.N)]
            self.fft_cache[key] = (freq_map, f1, f2)
            if self.build_preds:
                self.fft_units.append({"bits": list(bit_list), "lw": limb_w, "f1": f1, "f2": f2})
            return (freq_map, f1, f2)

        def _add_freq_eq(self, kind, op_handles, y_is_const=False, carry_shift=0):
            t_bits = self._bus((self.N - 1) * self.c_T)
            t_fm, _, t_f2 = self._fwd_fft(t_bits, self.c_T)
            pts = [self._nv(1) for _ in range(self.N)]
            if self.build_preds:
                for pvid in pts:
                    self.pts_ports[pvid] = []
            # Record EVERY edge ONCE into both the multigraph counters AND `self.pts_ports`!
            for slot_idx, (fm, _, _) in enumerate(op_handles):
                for k in range(self.N):
                    self._ab(fm[k], pts[k], self.w)
                    if self.build_preds:
                        self.pts_ports[pts[k]].append((slot_idx, fm[k], k))
            t_slot = len(op_handles)
            for k in range(self.N):
                dst_p = pts[(k + carry_shift) % self.N]
                self._ab(t_fm[k], dst_p, self.w)
                if self.build_preds:
                    self.pts_ports[dst_p].append((t_slot, t_fm[k], k))
            if self.build_preds:
                self.freq_eqs.append({
                    "kind": kind,
                    "pts": pts,
                    "y_is_const": y_is_const,
                    "n_slots": t_slot + 1,
                })
            return t_bits

        def _build_graph(self):
            f_bits = (self.b + 4) // 5
            self.xs = [self._bus(f_bits) for _ in range(5)]
            self.u = self._bus(self.b); self._add_lt_p(self.u)
            self.v = self._bus(self.b); self._add_lt_p(self.v)
            self.wv = self._bus(self.b); self._add_lt_p(self.wv)

            def add_s3_node(xb, yb, zb, y_is_const=False):
                xh = self._fwd_fft(xb, self.c)
                yh = None if y_is_const else self._fwd_fft(yb, self.c)
                zh = self._fwd_fft(zb, self.c)

                r_xy = self._bus(self.b); self._add_lt_p(r_xy); rh = self._fwd_fft(r_xy, self.c)
                q1 = self._bus(self.b); q1h = self._fwd_fft(q1, self.c)
                t1 = self._add_freq_eq("eq1", ([xh] if y_is_const else [xh, yh]) + [q1h, rh], y_is_const, self.carry_shift)

                e2 = self._bus(self.b); self._add_lt_p(e2); e2h = self._fwd_fft(e2, self.c)
                q2 = self._bus(self.b + 2); q2h = self._fwd_fft(q2, self.c)
                t2 = self._add_freq_eq("eq2", ([rh, xh, zh] if y_is_const else [rh, xh, yh, zh]) + [q2h, e2h], y_is_const, self.carry_shift)

                e3 = self._bus(self.b); self._add_lt_p(e3); e3h = self._fwd_fft(e3, self.c)
                q3 = self._bus(self.b); q3h = self._fwd_fft(q3, self.c)
                t3 = self._add_freq_eq("eq3", [rh, zh, q3h, e3h], False, self.carry_shift)

                q4 = self._bus(self.b + 5); q4h = self._fwd_fft(q4, self.c)
                t4 = self._add_freq_eq("eq4", ([e2h, e3h, xh, zh] if y_is_const else [e2h, e3h, xh, yh, zh]) + [q4h], y_is_const, self.carry_shift)

                self.nodes_meta.append({
                    "xb": xb, "yb": yb, "zb": zb, "y_is_const": y_is_const,
                    "r_xy": r_xy, "q1": q1, "t1": t1,
                    "e2": e2, "q2": q2, "t2": t2,
                    "e3": e3, "q3": q3, "t3": t3,
                    "q4": q4, "t4": t4,
                })

            add_s3_node(self.xs[0], self.xs[1], self.u, False)
            add_s3_node(self.xs[2], self.xs[3], self.v, False)
            add_s3_node(self.xs[4], None, self.wv, True)
            add_s3_node(self.u, self.v, self.wv, False)

        def build_full_assignment(self, x_vals, u_val, v_val, w_val):
            """Populate EVERY bit variable, comparator state, and FFT bus word of THIS exact graph G_b."""
            assert self.build_preds
            bit_val = {}

            def set_int(bus_ids, val):
                assert 0 <= val < (1 << len(bus_ids)), f"Value {val} overflows {len(bus_ids)}-bit bus!"
                for idx, vid in enumerate(bus_ids):
                    bit_val[vid] = (val >> idx) & 1

            def set_signed_limbs(bus_ids, poly_coeffs):
                assert len(poly_coeffs) <= self.N - 1
                padded = list(poly_coeffs) + [0] * ((self.N - 1) - len(poly_coeffs))
                for l_idx, cf in enumerate(padded):
                    stored = cf + self.B_T
                    assert 0 <= stored < (1 << self.c_T), f"Carry {cf} overflows signed {self.c_T}-bit limb!"
                    base = l_idx * self.c_T
                    for bo in range(self.c_T):
                        bit_val[bus_ids[base + bo]] = (stored >> bo) & 1

            def poly_mul_z(A, B):
                out = [0] * (len(A) + len(B) - 1)
                for i, a in enumerate(A):
                    if a:
                        for j, bv in enumerate(B):
                            out[i + j] += a * bv
                return out

            def poly_sub_z(A, B):
                m = max(len(A), len(B))
                return [(A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0) for i in range(m)]

            def poly_add_z(A, B):
                m = max(len(A), len(B))
                return [(A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0) for i in range(m)]

            def div_x_minus_r(F):
                d = len(F) - 1
                while d > 0 and F[d] == 0: d -= 1
                if d == 0:
                    return [0]
                T = [0] * d
                T[d - 1] = F[d]
                for j in range(d - 2, -1, -1):
                    T[j] = F[j + 1] + self.r_base * T[j + 1]
                return T

            for j in range(5):
                set_int(self.xs[j], x_vals[j])
            set_int(self.u, u_val); set_int(self.v, v_val); set_int(self.wv, w_val)

            node_inputs = [
                (x_vals[0], x_vals[1], u_val),
                (x_vals[2], x_vals[3], v_val),
                (x_vals[4], self.x_R, w_val),
                (u_val, v_val, w_val),
            ]
            for meta, (xv, yv, zv) in zip(self.nodes_meta, node_inputs):
                q1, r_xy = divmod(xv * yv, self.p)
                q2, e2 = divmod(r_xy + (xv + yv) * zv, self.p)
                q3, e3 = divmod(r_xy * zv, self.p)
                s3_shifted = e2 * e2 - 4 * (e3 + self.b_c) * (xv + yv + zv) + self.B4 * self.p
                q4, rem4 = divmod(s3_shifted, self.p)
                assert 0 <= q4 < (1 << (self.b + 5)), f"q4={q4} out of unsigned (b+5)-bit range!"
                set_int(meta["r_xy"], r_xy); set_int(meta["q1"], q1)
                set_int(meta["e2"], e2);     set_int(meta["q2"], q2)
                set_int(meta["e3"], e3);     set_int(meta["q3"], q3)
                set_int(meta["q4"], q4)

                xl = self._to_limbs(xv, self.N0)
                yl = self.XR_limbs if meta["y_is_const"] else self._to_limbs(yv, self.N0)
                zl = self._to_limbs(zv, self.N0)
                rl, e2l, e3l = self._to_limbs(r_xy, self.N0), self._to_limbs(e2, self.N0), self._to_limbs(e3, self.N0)
                q1l, q2l, q3l, q4l = self._to_limbs(q1, self.N0), self._to_limbs(q2, self.N0), self._to_limbs(q3, self.N0), self._to_limbs(q4, self.N0)

                F1 = poly_sub_z(poly_sub_z(poly_mul_z(xl, yl), poly_mul_z(q1l, self.P_limbs)), rl)
                F2 = poly_sub_z(poly_sub_z(poly_add_z(rl, poly_mul_z(poly_add_z(xl, yl), zl)), poly_mul_z(q2l, self.P_limbs)), e2l)
                F3 = poly_sub_z(poly_sub_z(poly_mul_z(rl, zl), poly_mul_z(q3l, self.P_limbs)), e3l)
                F4 = poly_sub_z(
                    poly_add_z(
                        poly_sub_z(
                            poly_mul_z(e2l, e2l),
                            [4 * val for val in poly_mul_z(poly_add_z(e3l, self.BC_limbs), poly_add_z(poly_add_z(xl, yl), zl))]
                        ),
                        self.B4p_limbs
                    ),
                    poly_mul_z(q4l, self.P_limbs)
                )
                set_signed_limbs(meta["t1"], div_x_minus_r(F1))
                set_signed_limbs(meta["t2"], div_x_minus_r(F2))
                set_signed_limbs(meta["t3"], div_x_minus_r(F3))
                set_signed_limbs(meta["t4"], div_x_minus_r(F4) if rem4 == 0 else [0])

            # Populate all < p comparator interior states:
            for reg_bits, states in self.lt_chains:
                lt = 0
                s_idx = 0
                for idx in range(self.b - 1, 0, -1):
                    ai = bit_val[reg_bits[idx]]
                    pi = (self.p >> idx) & 1
                    if lt == 0:
                        if pi == 1 and ai == 0:
                            lt = 1
                    bit_val[states[s_idx]] = lt
                    s_idx += 1

            # Populate ALL Fwd-1 -> Fwd-2 and Fwd-2 -> Pts canonical (K+1)-bit edge bundles
            # directly from the recorded graph port list `self.pts_ports`!
            f1_to_f2 = {}   # (f1_vid, f2_vid) -> int in [0, 2^K]
            port_vals = {}  # (pts_vid, slot_idx) -> int in [0, 2^K]
            M_r = self.M_ring
            f2_freq_val = {}  # (f2_vid, freq_k) -> int in [0, 2^K]
            for unit in self.fft_units:
                bits, lw, f1_ids, f2_ids = unit["bits"], unit["lw"], unit["f1"], unit["f2"]
                n_limbs = (len(bits) + lw - 1) // lw
                limbs = []
                for l_i in range(n_limbs):
                    val = 0
                    for bo in range(lw):
                        if l_i * lw + bo < len(bits):
                            val |= bit_val[bits[l_i * lw + bo]] << bo
                    if lw == self.c_T:
                        val = (val - self.B_T) % M_r
                    limbs.append(val)
                A1 = [[0] * self.R2 for _ in range(self.R1)]
                for j2 in range(self.R2):
                    for k1 in range(self.R1):
                        w_step = pow(self.w_stage1, 2 * k1 + 1, M_r)
                        acc = 0; w_pow = 1
                        for j1 in range(self.R1):
                            idx_l = j1 * self.R2 + j2
                            if idx_l < n_limbs:
                                acc = (acc + limbs[idx_l] * w_pow) % M_r
                            w_pow = (w_pow * w_step) % M_r
                        A1[k1][j2] = acc
                        f1_to_f2[(f1_ids[j2], f2_ids[k1])] = acc
                for k1 in range(self.R1):
                    for k2 in range(self.R2):
                        k = k2 * self.R1 + k1
                        wk = self.omegas[k]
                        acc = 0; w_pow = 1
                        for j2 in range(self.R2):
                            acc = (acc + A1[k1][j2] * w_pow) % M_r
                            w_pow = (w_pow * wk) % M_r
                        f2_freq_val[(f2_ids[k1], k)] = acc
            # Populate every recorded port edge (pts_vid, slot_idx) directly from its connected (f2_vid, src_freq_k):
            for pts_vid, plist in self.pts_ports.items():
                for slot_idx, f2_vid, src_k in plist:
                    port_vals[(pts_vid, slot_idx)] = f2_freq_val[(f2_vid, src_k)]
            return {"bits": bit_val, "f1_to_f2": f1_to_f2, "port_vals": port_vals}

        def evaluate_all_vertex_tensors(self, state):
            """
            Independently evaluate EVERY SINGLE VERTEX PREDICATE strictly along the recorded
            edge/port structure of THIS counted graph G_b!
            """
            assert self.build_preds
            bit_val = state["bits"]
            f1_to_f2 = state["f1_to_f2"]
            port_vals = state["port_vals"]
            M_r = self.M_ring

            # 1. Check EVERY 1-bit MSB-to-LSB < p comparator gate on Side 1!
            for reg_bits, states in self.lt_chains:
                for step_i, idx in enumerate(range(self.b - 1, -1, -1)):
                    ai = bit_val[reg_bits[idx]]
                    pi = (self.p >> idx) & 1
                    lt_in = 0 if step_i == 0 else bit_val[states[step_i - 1]]
                    lt_out = 1 if idx == 0 else bit_val[states[step_i]]
                    if lt_in == 1:
                        exp_out = 1
                    else:
                        if pi == 0:
                            if ai == 1:
                                return False
                            exp_out = 0
                        else:
                            exp_out = 1 if ai == 0 else 0
                    if lt_out != exp_out:
                        return False

            # 2. Check EVERY Fwd-1 (Side 1) and Fwd-2 (Side 0) butterfly tensor predicate!
            f2_expected_out = {}
            for unit in self.fft_units:
                bits, lw, f1_ids, f2_ids = unit["bits"], unit["lw"], unit["f1"], unit["f2"]
                n_limbs = (len(bits) + lw - 1) // lw
                limbs = []
                for l_i in range(n_limbs):
                    val = 0
                    for bo in range(lw):
                        if l_i * lw + bo < len(bits):
                            val |= bit_val[bits[l_i * lw + bo]] << bo
                    if lw == self.c_T:
                        val = (val - self.B_T) % M_r
                    limbs.append(val)
                for j2 in range(self.R2):
                    for k1 in range(self.R1):
                        wire_val = f1_to_f2[(f1_ids[j2], f2_ids[k1])]
                        if not (0 <= wire_val < M_r):
                            return False
                        w_step = pow(self.w_stage1, 2 * k1 + 1, M_r)
                        acc = 0; w_pow = 1
                        for j1 in range(self.R1):
                            idx_l = j1 * self.R2 + j2
                            if idx_l < n_limbs:
                                acc = (acc + limbs[idx_l] * w_pow) % M_r
                            w_pow = (w_pow * w_step) % M_r
                        if wire_val != acc:
                            return False
                for k1 in range(self.R1):
                    for k2 in range(self.R2):
                        k = k2 * self.R1 + k1
                        wk = self.omegas[k]
                        acc = 0; w_pow = 1
                        for j2 in range(self.R2):
                            acc = (acc + f1_to_f2[(f1_ids[j2], f2_ids[k1])] * w_pow) % M_r
                            w_pow = (w_pow * wk) % M_r
                        f2_expected_out[(f2_ids[k1], k)] = acc

            # 3. Check EVERY recorded incident port on Pts[k] (strictly using `self.pts_ports[pts[k]]`!)
            for eq in self.freq_eqs:
                kind, pts, yc, n_slots = eq["kind"], eq["pts"], eq["y_is_const"], eq["n_slots"]
                for k in range(self.N):
                    pvid = pts[k]
                    plist = self.pts_ports[pvid]
                    if len(plist) != n_slots:
                        return False
                    slot_vals = [None] * n_slots
                    for slot_idx, f2_vid, src_k in plist:
                        # Must be an actual recorded edge of the counted multigraph!
                        assert (f2_vid, pvid) in self.mult, "Port missing from counted multigraph!"
                        v_bus = port_vals[(pvid, slot_idx)]
                        if not (0 <= v_bus < M_r) or v_bus != f2_expected_out[(f2_vid, src_k)]:
                            return False
                        slot_vals[slot_idx] = v_bus
                    vals, t_bus = slot_vals[:-1], slot_vals[-1]
                    fac = (self.omegas[k] - self.r_base) % M_r
                    pk = self.P_hat[k]
                    if kind == "eq1":
                        if yc:
                            xv, q1v, rv = vals; yv = self.XR_hat[k]
                        else:
                            xv, yv, q1v, rv = vals
                        res = (xv * yv - q1v * pk - rv - fac * t_bus) % M_r
                    elif kind == "eq2":
                        if yc:
                            rv, xv, zv, q2v, e2v = vals; yv = self.XR_hat[k]
                        else:
                            rv, xv, yv, zv, q2v, e2v = vals
                        res = (rv + (xv + yv) * zv - q2v * pk - e2v - fac * t_bus) % M_r
                    elif kind == "eq3":
                        rv, zv, q3v, e3v = vals
                        res = (rv * zv - q3v * pk - e3v - fac * t_bus) % M_r
                    elif kind == "eq4":
                        if yc:
                            e2v, e3v, xv, zv, q4v = vals; yv = self.XR_hat[k]
                        else:
                            e2v, e3v, xv, yv, zv, q4v = vals
                        res = (e2v * e2v - 4 * (e3v + self.BC_hat[k]) * (xv + yv + zv) + self.B4p_hat[k] - q4v * pk - fac * t_bus) % M_r
                    else:
                        raise ValueError(kind)
                    if res != 0:
                        return False
            return True

    # Test 1: Large-b_c prime-order 32-bit curve (p=2147483743, b_c=858993495,
    #         all 5 leaves equal to x=53 < 2^{ceil(32/5)} = 128, R = 5P)!
    p32 = 2147483743
    bc32 = 858993495
    G32 = CarryPolyS3BTN(32, p32, bc32, 108323600, build_preds=True)
    st32 = G32.build_full_assignment([53, 53, 53, 53, 53], 1868835556, 1868835556, 1860750650)
    assert G32.evaluate_all_vertex_tensors(st32) is True, "32-bit large-bc valid tree rejected!"
    # Constructor-level mutation check: misrouting carry edges k -> (k+1) mod N inside the graph constructor MUST fail!
    G32_shift = CarryPolyS3BTN(32, p32, bc32, 108323600, build_preds=True, carry_shift=1)
    st32_shift = G32_shift.build_full_assignment([53, 53, 53, 53, 53], 1868835556, 1868835556, 1860750650)
    assert G32_shift.evaluate_all_vertex_tensors(st32_shift) is False, "Constructor carry-bus shift was not detected!"
    # Perturbing anchor x_R MUST fail!
    G32_badR = CarryPolyS3BTN(32, p32, bc32, 108323601, build_preds=True)
    assert G32_badR.evaluate_all_vertex_tensors(st32) is False, "Anchor x_R perturbation not detected!"

    # Test 2: Genuine 256-bit secp256k1 5-point relation with REAL 52-bit leaves (x_j < 2^{52}!)
    p256 = (1 << 256) - (1 << 32) - 977
    small_pts = []
    for cand in range(1, 500):
        rhs_c = (pow(cand, 3, p256) + 7) % p256
        if pow(rhs_c, (p256 - 1) // 2, p256) == 1:
            small_pts.append((cand, pow(rhs_c, (p256 + 1) // 4, p256)))
            if len(small_pts) == 5:
                break
    assert all(pt[0] < (1 << 52) for pt in small_pts)
    P1, P2, P3, P4, P5 = small_pts
    U256 = ec_add_twist(P1, P2, p256, 1)
    V256 = ec_add_twist(P3, P4, p256, 1)
    W256 = ec_add_twist(U256, V256, p256, 1)
    R256 = ec_add_twist(W256, P5, p256, 1)
    G256 = CarryPolyS3BTN(256, p256, 7, R256[0], build_preds=True)
    st256 = G256.build_full_assignment([pt[0] for pt in small_pts], U256[0], V256[0], W256[0])
    assert G256.evaluate_all_vertex_tensors(st256) is True, "256-bit secp256k1 valid tree rejected!"

    # 8 adversarial corruptions executed DIRECTLY on the counted graph G256:
    # (1) Constructor carry-bus misrouting k -> (k+1) mod N
    G256_shift = CarryPolyS3BTN(256, p256, 7, R256[0], build_preds=True, carry_shift=1)
    st256_shift = G256_shift.build_full_assignment([pt[0] for pt in small_pts], U256[0], V256[0], W256[0])
    assert G256_shift.evaluate_all_vertex_tensors(st256_shift) is False
    # (2) Anchor target x_R perturbed by +1
    G256_badR = CarryPolyS3BTN(256, p256, 7, (R256[0] + 1) % p256, build_preds=True)
    assert G256_badR.evaluate_all_vertex_tensors(st256) is False
    # (3) Curve parameter b_c perturbed by +1
    G256_badbc = CarryPolyS3BTN(256, p256, 8, R256[0], build_preds=True)
    assert G256_badbc.evaluate_all_vertex_tensors(st256) is False
    # (4) Register u set equal to p (tests exact 1-bit MSB-to-LSB < p comparator chain!)
    st_eqp = {"bits": dict(st256["bits"]), "f1_to_f2": dict(st256["f1_to_f2"]), "port_vals": dict(st256["port_vals"])}
    for idx, vid in enumerate(G256.u):
        st_eqp["bits"][vid] = (p256 >> idx) & 1
    assert G256.evaluate_all_vertex_tensors(st_eqp) is False
    # (5) Flip 1 bit of quotient q4
    st_q4 = {"bits": dict(st256["bits"]), "f1_to_f2": dict(st256["f1_to_f2"]), "port_vals": dict(st256["port_vals"])}
    st_q4["bits"][G256.nodes_meta[3]["q4"][0]] ^= 1
    assert G256.evaluate_all_vertex_tensors(st_q4) is False
    # (6) Flip 1 bit of carry polynomial T4
    st_t4 = {"bits": dict(st256["bits"]), "f1_to_f2": dict(st256["f1_to_f2"]), "port_vals": dict(st256["port_vals"])}
    st_t4["bits"][G256.nodes_meta[3]["t4"][0]] ^= 1
    assert G256.evaluate_all_vertex_tensors(st_t4) is False
    # (7) Flip 1 word on a Fwd-1 -> Fwd-2 bus wire
    st_f12 = {"bits": dict(st256["bits"]), "f1_to_f2": dict(st256["f1_to_f2"]), "port_vals": dict(st256["port_vals"])}
    k0 = next(iter(st_f12["f1_to_f2"]))
    st_f12["f1_to_f2"][k0] = (st_f12["f1_to_f2"][k0] + 1) % G256.M_ring
    assert G256.evaluate_all_vertex_tensors(st_f12) is False
    # (8) Flip 1 word on a Fwd-2 -> Pts port wire
    st_f2p = {"bits": dict(st256["bits"]), "f1_to_f2": dict(st256["f1_to_f2"]), "port_vals": dict(st256["port_vals"])}
    k1 = next(iter(st_f2p["port_vals"]))
    st_f2p["port_vals"][k1] = (st_f2p["port_vals"][k1] + 1) % G256.M_ring
    assert G256.evaluate_all_vertex_tensors(st_f2p) is False
    print("  [EXECUTABLE GRAPH SEMANTIC PASS] Large-b_c 32-bit prime-order tree & 52-bit-leaf 256-bit secp256k1 tree ACCEPT on G_b; 10/10 graph corruptions & constructor carry-shift REJECT!")

    for b in [256, 512, 1024, 2048]:
        # Use a valid b-bit prime-sized modulus placeholder (structure depends only on b!)
        Gb = CarryPolyS3BTN(b, (1 << b) - 1, 7, 1, build_preds=False)
        M, D, mu = Gb.tot_wires, max(Gb.deg.values()), max(Gb.mult.values())
        params = (Gb.N, Gb.N0, Gb.c, Gb.c_T, Gb.K, Gb.R1, Gb.R2)
        assert 845.7 <= M / b <= 1002.1 and D / (b ** 0.75) <= 50.48 and mu / (b ** 0.5) <= 6.07
        print(f"  [GLOBAL BIPARTITE S_3-BTN PASS] b={b:4d}: M={M:9,d} ({fmt_ceil_dec(M/b, 2):>7}b), "
              f"Delta={D:6,d} ({fmt_ceil_dec(D/b**0.75, 2):>5}b^.75), mu_0={mu:3d} ({fmt_ceil_dec(mu/b**0.5, 2):>4}b^.5) | ring={params}")

    # Exact leading squared-constant ratio at delta = 0.75:
    c_vand98 = iv.mpf("62.9664") / iv.sqrt(frac_iv(Fraction(98, 100) - Fraction(75, 100))) + 1
    c_vand100 = iv.mpf("62.9664") / iv.sqrt(frac_iv(Fraction(1) - Fraction(75, 100))) + 1
    c_p2 = frac_iv(Fraction(39143, 1000))
    ratio98 = (c_vand98 / c_p2) ** 2
    ratio100 = (c_vand100 / c_p2) ** 2
    assert ratio98.a > iv.mpf("11.42") and ratio100.a > iv.mpf("10.51")
    print(f"  [CROSSOVER RATIO PASS] delta=0.75: vs Vand(0.98) = {float(mp.mpf(ratio98.a)):.2f}x | vs Vand(1.00) = {float(mp.mpf(ratio100.a)):.2f}x")


def main():
    print("=== 1. POINT WITNESSES (THEOREM A & THEOREM B) ===")
    POINT_SPECS = [
        ("ThmA_bdd_mu1",   [11, 11, 11, 12, 14], 11, [0.14196, 0.12181, 0.10451, 0.08671, 0.07065, 0.09917], Fraction(0), Fraction(0), Fraction(1), Fraction(64, 100), Fraction(28552, 1000), frozenset()),
        ("ThmA_bdd_mu098", [11, 11, 11, 12, 14], 11, [0.14196*0.98, 0.12181*0.98, 0.10451*0.98, 0.08671*0.98, 0.07065*0.98, 0.09917*0.98], Fraction(0), Fraction(0), Fraction(98, 100), Fraction(64, 100), Fraction(28841, 1000), frozenset()),
        ("ThmA_bdd_a45",   [11, 11, 11, 11],     11, [0.14190, 0.12170, 0.10440, 0.04500, 0.03600], Fraction(0), Fraction(0), Fraction(1), Fraction(45, 100), Fraction(28676, 1000), frozenset()),
        ("ThmA_d050_mu1",  [11, 11, 11, 12, 14], 11, [0.14196, 0.12181, 0.10451, 0.08671, 0.07065, 0.09917], Fraction(50, 100), Fraction(0), Fraction(1), Fraction(64, 100), Fraction(28552, 1000), frozenset()),
        ("ThmA_d051_mu1",  [11, 11, 11, 12, 14], 11, [0.14164, 0.12185, 0.10455, 0.08674, 0.07068, 0.09920], Fraction(51, 100), Fraction(0), Fraction(1), Fraction(64, 100), Fraction(28576, 1000), frozenset()),
        ("ThmA_d075_mu1",  [9, 9, 9, 9, 12],     11, [0.07887, 0.07887, 0.07887, 0.07887, 0.06974, 0.10642], Fraction(75, 100), Fraction(50, 100), Fraction(1), Fraction(50, 100), Fraction(39143, 1000), {0}),
        ("ThmA_d076_mu1",  [9, 9, 9, 9, 12],     11, [0.07571, 0.07571, 0.07571, 0.07571, 0.06695, 0.10216], Fraction(76, 100), Fraction(52, 100), Fraction(1), Fraction(48, 100), Fraction(39952, 1000), {0}),
        ("ThmA_d090_mu1",  [9, 9, 9, 9, 12],     11, [0.03155, 0.03155, 0.03155, 0.03155, 0.02789, 0.04257], Fraction(90, 100), Fraction(80, 100), Fraction(1), Fraction(21, 100), Fraction(61888, 1000), {0}),
        ("ThmB_d051_mu1",  [7, 12, 12, 13, 15],  10, [0.08727, 0.11172, 0.09804, 0.08368, 0.07026, 0.12304], Fraction(51, 100), Fraction(51, 100), Fraction(1), Fraction(60, 100), Fraction(37445, 1000), {0}),
        ("ThmB_d075_mu1",  [5, 9, 9, 9, 12],     10, [0.05383, 0.07887, 0.07887, 0.07887, 0.06974, 0.11437], Fraction(75, 100), Fraction(75, 100), Fraction(1), Fraction(50, 100), Fraction(50618, 1000), {0}),
        ("ThmB_d076_mu1",  [5, 9, 9, 9, 13],      8, [0.05168, 0.07571, 0.07571, 0.07571, 0.06486, 0.13264], Fraction(76, 100), Fraction(76, 100), Fraction(1), Fraction(50, 100), Fraction(51663, 1000), {0}),
        ("ThmB_d090_mu1",  [5, 9, 9, 11, 17],     4, [0.02153, 0.03155, 0.03155, 0.02891, 0.02447, 0.13512], Fraction(90, 100), Fraction(90, 100), Fraction(1), Fraction(30, 100), Fraction(80046, 1000), {0}),
    ]
    for name, rp, rt, uf, df, n0f, muf, acf, cceil, dil in POINT_SPECS:
        u_fr = [Fraction(int(round(v * 0.9994 * 100000)), 100000) for v in uf]
        nu_fr = auto_build_nu_fracs(rp, rt, u_fr, df, n0f, muf, dilute_all=(len(dil) > 0))
        certify_point_schedule_iv(name, rp, rt, u_fr, nu_fr, df, n0f, muf, acf, cceil, dilute_depths=dil)

    print("\n=== 2. UNIVERSAL HIGH-DEGREE SCALING LAWS (INCLUDING nu_0 <= 2*delta - mu) ===")
    uhat_A75 = [Fraction(int(round((v / 0.25) * 0.9994 * 100000)), 100000) for v in [0.07887, 0.07887, 0.07887, 0.07887, 0.06974, 0.10642]]
    certify_universal_high_degree("ThmA_univ_[0.75,1)", [9, 9, 9, 9, 12], 11, uhat_A75, Fraction(75, 100), Fraction(19571, 1000), False)
    uhat_A70 = [Fraction(int(round((v / 0.30) * 0.9992 * 100000)), 100000) for v in [0.09464, 0.09464, 0.09464, 0.09031, 0.08107, 0.11387]]
    certify_universal_high_degree("ThmA_univ_[0.70,1)", [9, 9, 9, 10, 13], 11, uhat_A70, Fraction(70, 100), Fraction(19574, 1000), False)
    uhat_A60 = [Fraction(int(round((v / 0.40) * 0.9990 * 100000)), 100000) for v in [0.12619, 0.12041, 0.10695, 0.08873, 0.07230, 0.07500]]
    certify_universal_high_degree("ThmA_univ_[0.60,1)", [9, 10, 11, 12, 14], 11, uhat_A60, Fraction(60, 100), Fraction(19636, 1000), False)
    uhat_B75 = [Fraction(int(round((v / 0.25) * 0.9994 * 100000)), 100000) for v in [0.05383, 0.07887, 0.07887, 0.07887, 0.06974, 0.11437]]
    certify_universal_high_degree("ThmB_univ_[0.75,1)", [5, 9, 9, 9, 12], 10, uhat_B75, Fraction(75, 100), Fraction(25310, 1000), True)
    uhat_B70 = [Fraction(int(round((v / 0.30) * 0.9992 * 100000)), 100000) for v in [0.06460, 0.09464, 0.09464, 0.09464, 0.07392, 0.15520]]
    certify_universal_high_degree("ThmB_univ_[0.70,1)", [5, 9, 9, 9, 15], 8, uhat_B70, Fraction(70, 100), Fraction(25314, 1000), True)
    uhat_B60 = [Fraction(int(round((v / 0.40) * 0.9990 * 100000)), 100000) for v in [0.07737, 0.12041, 0.09819, 0.08617, 0.07172, 0.12500]]
    certify_universal_high_degree("ThmB_univ_[0.60,1)", [6, 10, 12, 12, 14], 8, uhat_B60, Fraction(60, 100), Fraction(25475, 1000), True)

    print("\n=== 3. EXPLICIT FINITE-SIZE #3-SAT (D = 4.27) CERTIFICATE ===")
    u_3sat_base = [Fraction(14190, 100000), Fraction(12170, 100000), Fraction(10440, 100000), Fraction(4200, 100000)]
    ut_3sat_base = Fraction(3000, 100000)
    D_sat = Fraction(427, 100)
    START_CERT, END_CERT, step = 56000, 150000, 500
    sc_cert = Fraction(988, 1000)
    worst_exp, worst_C, worst_a, n_cells = iv.mpf(0), iv.mpf(0), iv.mpf(0), 0
    for cur in range(START_CERT, END_CERT, step):
        L_k, R_k = Fraction(cur), Fraction(cur + step)
        log2_s_lo, log2_s_hi = L_k + Fraction(3007, 1000), R_k + Fraction(3009, 1000)
        w_lo_iv = 2 * frac_iv(D_sat) - iv.mpf("0.5") + frac_iv(D_sat) / frac_iv(R_k)
        w_hi_iv = 2 * frac_iv(D_sat) - iv.mpf("0.5") + frac_iv(D_sat) / frac_iv(L_k) + (iv.mpf(2) ** (-cur))
        assert w_lo_iv.a > (iv.mpf(2) ** frac_iv(Fraction(3007, 1000))).b
        assert w_hi_iv.b < (iv.mpf(2) ** frac_iv(Fraction(3009, 1000))).a
        Delta0_iv = 6 * (iv.mpf(cur + step + 1) ** 3) + iv.mpf(cur + step + 1)
        log2_D0_hi = Fraction(int(mp.ceil(mp.mpf((iv_log2(Delta0_iv) * 1000).b))), 1000)
        res = certify_bernstein_finite_cell_iv(
            log2_s_lo, log2_s_hi, log2_D0_hi, log2_D0_hi,
            [11, 11, 11, 11], 11, [f * sc_cert for f in u_3sat_base], ut_3sat_base * sc_cert,
            m_a=60, H_pow=Fraction(88, 100),
        )
        exp_var = res["C_fin_b"] * w_hi_iv.b / iv.sqrt(frac_iv(log2_s_lo)) + 3 * frac_iv(D_sat) / frac_iv(L_k)
        assert exp_var.b <= frac_iv(Fraction(989724, 1000000)).a
        assert res["C_fin_b"] <= frac_iv(Fraction(29125, 1000)).a
        assert res["a_max_ratio_b"] <= frac_iv(Fraction(441923, 1000000)).a
        worst_exp = max(worst_exp, exp_var.b)
        worst_C = max(worst_C, res["C_fin_b"])
        worst_a = max(worst_a, res["a_max_ratio_b"])
        n_cells += 1
    print(f"  [WHOLE-CELL PASS] {n_cells} contiguous cells on [{START_CERT:,}, {END_CERT:,}]:")
    print(f"    C_fin <= {fmt_ceil_dec(worst_C, 6)} <= 29.125 | exp/var <= {fmt_ceil_dec(worst_exp, 6)} <= 0.989724 < 0.99 | a_max/log2(s) <= {fmt_ceil_dec(worst_a, 6)} <= 0.441923")
    verify_uniform_tail_bernstein_iv(END_CERT)

    print("\n=== 4. APPLICATION: SEMAEV S_3 TWIST-LOCKING & GLOBAL BIPARTITE S_3-TREE BTN ===")
    verify_s3_twist_locking_and_btn()

    print("\nALL PAPER 2 CERTIFICATES PASSED WITH ZERO FAILURES.")


if __name__ == "__main__":
    main()
