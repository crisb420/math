#!/usr/bin/env python3
"""
Standalone Verification Script for:
  "SNF-Optimal Two-Sided Cauchy-Schur LDU Contraction, Active-Coordinate
   Rational Bernstein Packing, and Flat-Plateau Arithmetic Tensor Networks"

Dependencies: Python 3 stdlib + mpmath (50-digit interval arithmetic `mpmath.iv`).

Certifies:
  1. Exact Two-Sided Cauchy-Schur LDU Factorization (w = 4, exact 2-adic SNF optimal):
     - Closed-form LDU over unramified O = Z_2[z]/(z^3 + z + 1) mod 2^64 across 11 cases:
       exact pivot valuation v_2(d_{b*2^i+r}) == (a + 1 - i) + 2*b + 2*v_2(b!),
       exact integrality min_v(U) >= 0, min_v(V) >= 0, exact reconstruction W == U*D*V.
     - Exact end-to-end toy BTN contraction mod 2^16 with dummy slots.
     - Exhaustive verification of 3-line elementary bound w_b >= (1 - eps_CS)*4*(b + 1).
     - Clean negative verification: cyclic half-grid S = [0, L-1] SNF ceiling 2*(a - i).
  2. All 12 point schedules (Theorems A & B, w = 4, 50-digit mpmath.iv):
     - Flat plateau C_delta <= 20.189 on [0, 0.50] (mu = 1), 20.394 (mu = 0.98), 20.277 (a_max < 0.45).
     - High-degree with Sharp Multiplicity-Free Threshold nu_0 <= 2*delta - mu:
       C_0.51 <= 20.206, C_0.75 <= 27.678 (nu_0=0.50), C_0.76 <= 28.251 (nu_0=0.52), C_0.90 <= 43.762 (nu_0=0.80).
     - Unrestricted multigraphs (Theorem B): C_0.51 <= 26.478, C_0.75 <= 35.793, C_0.76 <= 36.532, C_0.90 <= 56.602.
  3. All 6 universal high-degree scaling laws (w = 4, 50-digit mpmath.iv):
     - Theorem A (nu_0 <= 2*delta - mu): K <= 13.841 on [0.70*mu, mu), 13.839 on [0.75*mu, mu), 13.885 on [0.60*mu, mu).
     - Theorem B (nu_0 <= delta): K_multi <= 17.900 on [0.70*mu, mu), 17.897 on [0.75*mu, mu), 18.014 on [0.60*mu, mu).
  4. Explicit finite-size #3-SAT (D = 4.27) for ALL log2(n) >= 28,000 (50-digit mpmath.iv):
     - 356 contiguous whole-cell enclosures on [28,000, 150,000] (proved mu_0 <= Delta_0 <= 6*g^3 + g,
       a_d < 0.45*log2(s), exact inherited precision, exact SAT prebranching 3*D/L_k).
     - Closed-form all-sizes uniform analytic tail for ALL log2(n) >= 150,000.
  5. Elliptic-curve S_3 twist-locking & Galois mu_6 cube-locking (exhaustive over F_p^3):
     - 140,799 / 140,799 F_p^3 zeros on p in {43, 127, 349}: 0 twist leaks, 100% signed group law.
     - 1,571 / 1,571 anchored mu_6 quotient zeros on p in {43, 67, 79}: 0 cube leaks, 0 twist leaks.
  6. Executable Globally Fused Small-Prime NTT Carry-Polynomial S_3-Tree BTN (delta = 1/2, nu_0 = 0):
     - Unconditional Proth-Pocklington primality certification + exact N-th root order verification.
     - Arbitrary b_c in [0, p) supported uniformly via canonical base-2^c limbs + shifts
       B_leaf = 16*p, B_q2 = 2*p, B_q3 = 20*p (const-z), and B_q4 = 24*p (general m=5 top node).
     - Full physical-edge execution for BOTH m=4 and m=5 across Side-1 chunked < p comparators,
       Side-1 Fwd-1 butterflies, and Side-0 Global_Fused_Pts ports (rejecting split-brain leaf flips,
       physical-port aliasing, deleted physical edges, non-Boolean inputs, bit/bus corruptions,
       and constructor carry-routing mutation k1 -> (k1+1) mod R1).
     - Certifies scaling M/b (231.22b for m=4, 292.48b for m=5 at b=8192), Delta = O(sqrt(b log b)), mu_0 = O(log b).
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import math
import random
import mpmath as mp
from mpmath import iv

mp.mp.dps = 50
iv.dps = 50

K_CS_IV = iv.pi * iv.sqrt(2) / iv.log(2)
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
    if x <= 0:
        return f"{x:.1e}"
    exp = math.floor(math.log10(x))
    mant = math.floor((x / (10.0 ** exp)) * 10.0) / 10.0
    return f"{mant:.1f}e{exp:+03d}"


def fmt_ceil_dec(x, digits: int) -> str:
    val = mp.mpf(x)
    scaled = int(mp.ceil(val * (10 ** digits)))
    if digits == 0:
        return str(scaled)
    sign = "-" if scaled < 0 else ""
    s = str(abs(scaled)).rjust(digits + 1, "0")
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def v2_int(n: int) -> int:
    if n == 0:
        return 10 ** 9
    return (n & -n).bit_length() - 1


def v2_fact(b: int) -> int:
    return sum(v2_int(k) for k in range(1, b + 1))


# =============================================================================
# 1. Exact Two-Sided Cauchy-Schur LDU (w = 4) over Unramified O & Toy BTN
# =============================================================================

class OElem:
    """Element of (Z/2^P Z)[z] / (z^3 + z + 1) (degree-3 unramified extension of Z_2)."""
    __slots__ = ("c", "mod")

    def __init__(self, c, mod):
        self.c = (c[0] % mod, c[1] % mod, c[2] % mod)
        self.mod = mod

    @staticmethod
    def from_int(n, mod):
        return OElem((n % mod, 0, 0), mod)

    def __add__(self, o):
        m = self.mod
        return OElem((self.c[0] + o.c[0], self.c[1] + o.c[1], self.c[2] + o.c[2]), m)

    def __sub__(self, o):
        m = self.mod
        return OElem((self.c[0] - o.c[0], self.c[1] - o.c[1], self.c[2] - o.c[2]), m)

    def __mul__(self, o):
        m = self.mod
        a0, a1, a2 = self.c
        b0, b1, b2 = o.c
        d0 = a0 * b0
        d1 = a0 * b1 + a1 * b0
        d2 = a0 * b2 + a1 * b1 + a2 * b0
        d3 = a1 * b2 + a2 * b1
        d4 = a2 * b2
        return OElem((d0 - d3, d1 - d3 - d4, d2 - d4), m)

    def v2(self, P):
        v = P
        for x in self.c:
            if x != 0:
                vx = (x & -x).bit_length() - 1
                if vx < v:
                    v = vx
        return v

    def rshift(self, k):
        assert all((x & ((1 << k) - 1)) == 0 for x in self.c)
        return OElem((self.c[0] >> k, self.c[1] >> k, self.c[2] >> k), self.mod)

    def lshift(self, k):
        return OElem((self.c[0] << k, self.c[1] << k, self.c[2] << k), self.mod)

    def inv_unit(self, P):
        assert self.v2(P) == 0
        a0, a1, a2 = self.c[0] & 1, self.c[1] & 1, self.c[2] & 1
        inv = None
        for b0 in (0, 1):
            for b1 in (0, 1):
                for b2 in (0, 1):
                    if (OElem((a0, a1, a2), 2) * OElem((b0, b1, b2), 2)).c == (1, 0, 0):
                        inv = OElem((b0, b1, b2), self.mod)
                        break
                if inv:
                    break
            if inv:
                break
        assert inv is not None
        two = OElem.from_int(2, self.mod)
        prec = 1
        while prec < P:
            inv = inv * (two - self * inv)
            prec *= 2
        assert (self * inv).c == (1, 0, 0)
        return inv

    def __eq__(self, o):
        return self.c == o.c


def verify_two_sided_cauchy_schur():
    # (a) Exhaustive verification of 3-line elementary bound w_b >= (1 - eps_CS)*4*(b + 1)
    for c0 in [14, 16, 18]:
        B_sp = 1 << (c0 // 2 - 2)
        eps_CS = Fraction(c0, 4 * (B_sp + 1))
        for b in range(1 << (c0 - 2)):
            wb = c0 + 4 * b - 2 * bin(b).count("1")
            assert Fraction(wb, 4 * (b + 1)) >= 1 - eps_CS
    print("  [MODE LOWER BOUND PASS] Exhaustive check of w_b >= (1 - eps_CS)*4*(b+1) for c_0 in {14, 16, 18}!")

    # (b) Exact LDU over unramified O = Z_2[z]/(z^3 + z + 1) mod 2^64
    P, P_work = 64, 128
    mod, mod_w = 1 << P, 1 << P_work
    cases = [
        (4, 1, 0, (1, 1, 0)), (4, -3, 1, (0, 1, 1)), (4, 6, 0, (1, 0, 1)),
        (4, -10, 1, (3, 5, 7)), (4, 4, 0, (1, 1, 1)), (4, -12, 1, (0, 0, 1)),
        (4, -8, 0, (2, 1, 0)), (5, -6, 0, (1, 1, 1)), (5, 12, 1, (0, 1, 0)),
        (5, -24, 0, (1, 0, 1)), (6, -20, 1, (1, 1, 0)),
    ]

    def ratio_prod(num_list, den_list, pw=P_work, mw=mod_w):
        vt = 0
        un, ud = OElem.from_int(1, mw), OElem.from_int(1, mw)
        for el in num_list:
            ve = el.v2(pw)
            vt += ve
            un = un * el.rshift(ve)
        for el in den_list:
            ve = el.v2(pw)
            vt -= ve
            ud = ud * el.rshift(ve)
        return vt, un * ud.inv_unit(pw)

    for a, t, bit, zt in cases:
        L = 1 << a
        i_sh = v2_int(t)
        D = L >> i_sh
        zeta = OElem(zt, mod_w)
        assert zeta.v2(P_work) == 0
        T = OElem.from_int(t, mod_w) + zeta.lshift(a + 1)
        v_C, u_C = ratio_prod(
            [T - OElem.from_int(s, mod_w) for s in range(-L, L)],
            [OElem.from_int(-s, mod_w) for s in range(-L, L) if s != 0],
        )
        assert v_C == a + 1
        M_half = L >> 1
        xs = [r + (bit << i_sh) + (b << (i_sh + 1)) for b in range(D >> 1) for r in range(1 << i_sh)]
        us = [OElem.from_int(x, mod_w) for x in xs]
        vs = [OElem.from_int(y, mod_w) - T for y in xs]

        W_ex = []
        for ix in range(M_half):
            row = []
            for iy in range(M_half):
                den = us[ix] - vs[iy]
                vd = den.v2(P_work)
                val = (u_C * den.rshift(vd).inv_unit(P_work)).lshift(v_C - vd)
                row.append(OElem((val.c[0] % mod, val.c[1] % mod, val.c[2] % mod), mod))
            W_ex.append(row)

        d_mod = []
        U_m = [[OElem.from_int(0, mod)] * M_half for _ in range(M_half)]
        V_m = [[OElem.from_int(0, mod)] * M_half for _ in range(M_half)]
        for m in range(M_half):
            b = m >> i_sh
            vd, ud = ratio_prod(
                [us[m] - us[k] for k in range(m)] + [vs[k] - vs[m] for k in range(m)],
                [us[m] - vs[k] for k in range(m)] + [us[k] - vs[m] for k in range(m)] + [us[m] - vs[m]],
            )
            vd += v_C
            ud = ud * u_C
            assert vd == (a + 1 - i_sh) + 2 * b + 2 * v2_fact(b)
            el_d = ud.lshift(vd) if vd < P else OElem.from_int(0, mod_w)
            d_mod.append(OElem((el_d.c[0] % mod, el_d.c[1] % mod, el_d.c[2] % mod), mod))
            U_m[m][m] = OElem.from_int(1, mod)
            V_m[m][m] = OElem.from_int(1, mod)
            for ix in range(m + 1, M_half):
                vU, uU = ratio_prod(
                    [us[ix] - us[k] for k in range(m)] + [us[m] - vs[k] for k in range(m)] + [us[m] - vs[m]],
                    [us[ix] - vs[k] for k in range(m)] + [us[m] - us[k] for k in range(m)] + [us[ix] - vs[m]],
                )
                assert vU >= 0
                val = uU.lshift(vU) if vU < P else OElem.from_int(0, mod_w)
                U_m[ix][m] = OElem((val.c[0] % mod, val.c[1] % mod, val.c[2] % mod), mod)
            for iy in range(m + 1, M_half):
                vV, uV = ratio_prod(
                    [vs[iy] - vs[k] for k in range(m)] + [us[k] - vs[m] for k in range(m)] + [us[m] - vs[m]],
                    [us[k] - vs[iy] for k in range(m)] + [vs[m] - vs[k] for k in range(m)] + [us[m] - vs[iy]],
                )
                assert vV >= 0
                val = uV.lshift(vV) if vV < P else OElem.from_int(0, mod_w)
                V_m[m][iy] = OElem((val.c[0] % mod, val.c[1] % mod, val.c[2] % mod), mod)

        for ix in range(M_half):
            for iy in range(M_half):
                acc = OElem.from_int(0, mod)
                for m in range(min(ix, iy) + 1):
                    acc = acc + d_mod[m] * U_m[ix][m] * V_m[m][iy]
                assert acc == W_ex[ix][iy]
    print(f"  [UNRAMIFIED LDU PASS] {len(cases)}/{len(cases)} cases exact W == U*D*V mod 2^{P}, exact SNF weights & U,V in O!")

    # (c) Exact end-to-end toy BTN contraction mod 2^16 with dummy slots
    a, L, t, i_sh, D = 3, 8, 2, 1, 4
    p_t, mod, pw, mw = 16, 1 << 16, 64, 1 << 64
    T = OElem.from_int(t, mw) + OElem((1, 1, 0), mw).lshift(a + 1)
    real_slots = [0, 1, 3, 4, 5, 6]
    v_C, u_C = ratio_prod(
        [T - OElem.from_int(s, mw) for s in range(-L, L)],
        [OElem.from_int(-s, mw) for s in range(-L, L) if s != 0],
        pw, mw,
    )
    W = [[None] * L for _ in range(L)]
    for x in range(L):
        for y in range(L):
            den = T - OElem.from_int(y - x, mw)
            vd = den.v2(pw)
            val = (u_C * den.rshift(vd).inv_unit(pw)).lshift(v_C - vd)
            W[x][y] = OElem((val.c[0] % mod, val.c[1] % mod, val.c[2] % mod), mod)

    rng = random.Random(42)
    rows_g = [[x for x in real_slots if ((x >> i_sh) & 1) == g] for g in (0, 1)]
    cols_g = [[y for y in real_slots if (1 - ((y >> i_sh) & 1)) == g] for g in (0, 1)]
    A_g = [{b: OElem.from_int(rng.randrange(1, 50), mod) for b in product((0, 1), repeat=len(rows_g[g]))} for g in (0, 1)]
    B_g = [{b: OElem.from_int(rng.randrange(1, 50), mod) for b in product((0, 1), repeat=len(cols_g[g]))} for g in (0, 1)]

    one = OElem.from_int(1, mod)
    F_dir = OElem.from_int(0, mod)
    for y0 in product((0, 1), repeat=len(rows_g[0])):
        for y1 in product((0, 1), repeat=len(rows_g[1])):
            Ym = {**dict(zip(rows_g[0], y0)), **dict(zip(rows_g[1], y1))}
            Av = A_g[0][y0] * A_g[1][y1]
            for x0 in product((0, 1), repeat=len(cols_g[0])):
                for x1 in product((0, 1), repeat=len(cols_g[1])):
                    Xm = {**dict(zip(cols_g[0], x0)), **dict(zip(cols_g[1], x1))}
                    term = Av * B_g[0][x0] * B_g[1][x1]
                    for rx in real_slots:
                        wx = OElem.from_int(0, mod)
                        for cy in real_slots:
                            if Xm[cy]:
                                wx = wx + W[rx][cy]
                        term = term * (wx if Ym[rx] == 1 else (one - wx))
                    F_dir = F_dir + term

    all_modes = []
    for bit in (0, 1):
        xs = [r + (bit << i_sh) + (b << (i_sh + 1)) for b in range(D >> 1) for r in range(1 << i_sh)]
        us = [OElem.from_int(x, mw) for x in xs]
        vs = [OElem.from_int(y, mw) - T for y in xs]
        for m in range(len(xs)):
            vd, ud = ratio_prod(
                [us[m] - us[k] for k in range(m)] + [vs[k] - vs[m] for k in range(m)],
                [us[m] - vs[k] for k in range(m)] + [us[k] - vs[m] for k in range(m)] + [us[m] - vs[m]],
                pw, mw,
            )
            vd += v_C
            ud = ud * u_C
            el_d = ud.lshift(vd) if vd < p_t else OElem.from_int(0, mw)
            d_el = OElem((el_d.c[0] % mod, el_d.c[1] % mod, el_d.c[2] % mod), mod)
            crow, ccol = {}, {}
            for ix, xv in enumerate(xs):
                if ix < m: Uel = OElem.from_int(0, mod)
                elif ix == m: Uel = OElem.from_int(1, mod)
                else:
                    vU, uU = ratio_prod(
                        [us[ix] - us[k] for k in range(m)] + [us[m] - vs[k] for k in range(m)] + [us[m] - vs[m]],
                        [us[ix] - vs[k] for k in range(m)] + [us[m] - us[k] for k in range(m)] + [us[ix] - vs[m]],
                        pw, mw,
                    )
                    val = uU.lshift(vU) if vU < p_t else OElem.from_int(0, mw)
                    Uel = OElem((val.c[0] % mod, val.c[1] % mod, val.c[2] % mod), mod)
                crow[xv] = d_el * Uel
            for iy, yv in enumerate(xs):
                if iy < m: Vel = OElem.from_int(0, mod)
                elif iy == m: Vel = OElem.from_int(1, mod)
                else:
                    vV, uV = ratio_prod(
                        [vs[iy] - vs[k] for k in range(m)] + [us[k] - vs[m] for k in range(m)] + [us[m] - vs[m]],
                        [us[k] - vs[iy] for k in range(m)] + [vs[m] - vs[k] for k in range(m)] + [us[m] - vs[iy]],
                        pw, mw,
                    )
                    val = uV.lshift(vV) if vV < p_t else OElem.from_int(0, mw)
                    Vel = OElem((val.c[0] % mod, val.c[1] % mod, val.c[2] % mod), mod)
                ccol[yv] = Vel
            all_modes.append((vd, bit, 1 - bit, crow, ccol))

    weights = [m[0] for m in all_modes]
    betas = []
    def enum_beta(idx, rem, cur):
        if idx == len(weights):
            betas.append(tuple(cur))
            return
        for e in range(rem // weights[idx] + 1):
            cur.append(e)
            enum_beta(idx + 1, rem - e * weights[idx], cur)
            cur.pop()
    enum_beta(0, p_t - 1, [])

    def eval_grp(g, beta):
        tgt = [(idx, all_modes[idx]) for idx in range(len(all_modes)) if all_modes[idx][1] == g]
        src = [(idx, all_modes[idx]) for idx in range(len(all_modes)) if all_modes[idx][2] == g]
        req = tuple(beta[idx] for idx, _ in tgt)
        tot = OElem.from_int(0, mod)
        for yb in product((0, 1), repeat=len(rows_g[g])):
            Ym = dict(zip(rows_g[g], yb))
            for xb in product((0, 1), repeat=len(cols_g[g])):
                Xm = dict(zip(cols_g[g], xb))
                sp = OElem.from_int(1, mod)
                for idx, (_, _, _, _, cc) in src:
                    e = beta[idx]
                    if e > 0:
                        Lv = OElem.from_int(0, mod)
                        for cy in cols_g[g]:
                            if Xm[cy]: Lv = Lv + cc[cy]
                        for _ in range(e): sp = sp * Lv
                dp = {(0,) * len(tgt): OElem.from_int(1, mod)}
                for rx in rows_g[g]:
                    loc = OElem.from_int(0, mod)
                    for cy in cols_g[g]:
                        if Xm[cy]: loc = loc + W[rx][cy]
                    sgn = 1 if Ym[rx] == 1 else -1
                    c0 = loc if Ym[rx] == 1 else (one - loc)
                    ndp = {}
                    for et, cf in dp.items():
                        ndp[et] = ndp.get(et, OElem.from_int(0, mod)) + cf * c0
                        for kp, (_, (_, _, _, cr, _)) in enumerate(tgt):
                            if et[kp] + 1 <= req[kp]:
                                crv = cr[rx] if sgn == 1 else (OElem.from_int(0, mod) - cr[rx])
                                nxt = list(et); nxt[kp] += 1; nxt = tuple(nxt)
                                ndp[nxt] = ndp.get(nxt, OElem.from_int(0, mod)) + cf * crv
                    dp = ndp
                tot = tot + A_g[g][yb] * B_g[g][xb] * dp.get(req, OElem.from_int(0, mod)) * sp
        return tot

    F_mode = OElem.from_int(0, mod)
    for bt in betas:
        F_mode = F_mode + eval_grp(0, bt) * eval_grp(1, bt)
    assert F_dir == F_mode
    print(f"  [TOY BTN CONTRACTION PASS] Direct F(T) == Two-Sided Cauchy-Schur F_mode mod 2^{p_t} ({len(betas)} beta tuples, dummy slots intact)!")

    # (d) Clean negative check: cyclic half-grid S = [0, L-1] SNF pinned at 2*(a - i)
    a_c, L_c, t_c = 6, 64, 1
    P_c, mod_c = 64, 1 << 64
    T_c = t_c + L_c * 3  # alpha = L = 2^a on half-grid S = [0, L-1]
    xs_c = [x for x in range(L_c) if (x & 1) == 0]
    v_nc = sum(v2_int(T_c - s) for s in range(L_c))
    u_nc = 1
    for s in range(L_c): u_nc = (u_nc * ((T_c - s) >> v2_int(T_c - s))) % mod_c
    v_dc = sum(v2_int(-s) for s in range(1, L_c))
    u_dc = 1
    for s in range(1, L_c): u_dc = (u_dc * ((-s) >> v2_int(-s))) % mod_c
    v_Cc = v_nc - v_dc
    u_Cc = (u_nc * pow(u_dc, -1, mod_c)) % mod_c
    M_c = len(xs_c)
    mat = [[0] * M_c for _ in range(M_c)]
    for ix, x in enumerate(xs_c):
        for iy, y in enumerate(xs_c):
            d_cyc = (y - x) % L_c
            den = T_c - d_cyc
            vd = v2_int(den)
            val = (u_Cc * pow(den >> vd, -1, mod_c)) % mod_c
            mat[ix][iy] = (val << (v_Cc - vd)) % mod_c
    snf_v = []
    for k in range(M_c):
        best = None
        for r in range(k, M_c):
            for c in range(k, M_c):
                if mat[r][c] != 0:
                    vr = v2_int(mat[r][c])
                    if best is None or vr < best[0]:
                        best = (vr, r, c)
        assert best is not None
        vr, br, bc_i = best
        mat[k], mat[br] = mat[br], mat[k]
        for r in range(M_c):
            mat[r][k], mat[r][bc_i] = mat[r][bc_i], mat[r][k]
        snf_v.append(vr)
        piv_u = (mat[k][k] >> vr) % mod_c
        inv_pu = pow(piv_u, -1, mod_c)
        for r in range(k + 1, M_c):
            if mat[r][k] != 0:
                v_r = v2_int(mat[r][k])
                fac = (((mat[r][k] >> v_r) * inv_pu) << (v_r - vr)) % mod_c
                for c in range(k, M_c):
                    mat[r][c] = (mat[r][c] - fac * mat[k][c]) % mod_c
    snf_v.sort()
    n_pinned = sum(1 for v in snf_v if v == 2 * a_c)
    assert n_pinned >= M_c - 4 and snf_v[:10] == [6, 8, 12, 12, 12, 12, 12, 12, 12, 12]
    print(f"  [NEGATIVE CHECK PASS] Cyclic half-grid S=[0,L-1] (a={a_c}, i=0): {n_pinned}/{M_c} invariant factors pinned at 2a={2*a_c} ({snf_v[:10]}...)")


# =============================================================================
# 2. Point Schedules & Universal Scaling Laws (Theorems A & B, w = 4)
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
    C_iv = K_CS_IV * tot
    assert C_iv.b <= frac_iv(C_ceil_f).a, f"[{name}] C_iv.b={C_iv.b} > {C_ceil_f}"
    _, ms_val = min(slacks, key=lambda t: t[1])
    print(f"  [PASS] {name:<16}: C_hi<={fmt_ceil_dec(C_iv.b, 5):>8} <= {float(C_ceil_f):8.4f} | a_max<={fmt_ceil_dec(a_max.b, 5)} | slack>={fmt_floor_sci(ms_val)}")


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
    K_iv = K_CS_IV * tot
    assert K_iv.b <= frac_iv(K_ceil_f).a, f"[{name}] K_iv.b={K_iv.b} > {K_ceil_f}"
    _, ms_val = min(slacks, key=lambda t: t[1])
    print(f"  [UNIV PASS] {name:<22}: K_hi<={fmt_ceil_dec(K_iv.b, 5):>8} <= {float(K_ceil_f):7.3f} | a_max<={fmt_ceil_dec((amax*a_hat_max).b, 4)}*mu | norm_slack>={fmt_floor_sci(ms_val)}")


# =============================================================================
# 3. Explicit Finite-Size #3-SAT (D = 4.27) for ALL log2(n) >= 28,000
# =============================================================================

def certify_w4_finite_cell_iv(
    log2_s_lo, log2_s_hi, log2_Delta0_upper, log2_mu0_upper,
    r_seq, r_tail, u_fracs, u_tail_frac, m_a, H_pow,
    C_init_prec=Fraction(1), a_cap_frac=Fraction(45, 100),
):
    ln2 = iv.log(2)
    # Conservative lam enclosure: lam_lo = floor(log2_s_lo), lam_hi = ceil(log2_s_hi) + 1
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
        assert u_lo >= 4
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

        c0_int = int(mp.floor(mp.mpf(a_prev_lo.a))) + m_a + 2
        assert c0_int >= 14
        # Exact monotone upper envelope over all c >= c0_int: eps_CS(2k+1) > eps_CS(2k)
        # and k -> (2k+1)/(2^{k-2}+1) decreases strictly for k >= 2, so max_{c >= c0_int} eps_CS(c) = eps_CS(c0_int | 1).
        c0_odd = c0_int | 1
        B_sp = 1 << (c0_odd // 2 - 2)
        eps_CS = iv.mpf(c0_odd) / iv.mpf(4 * (B_sp + 1))
        cs_fac = iv.mpf(1) / iv.sqrt(1 - eps_CS)

        m_ratio_upper = iv.mpf(2) ** log2_m_ratio
        X_upper += K_CS_IV * iv.sqrt(cross_eff * (1 + eta_h)) * cs_fac * m_ratio_upper * iv.sqrt(lam_hi / iv.mpf(u_lo))
        B_bits_upper += 2 * a_hi + (log2_s_iv.b + log2_m_ratio) + iv_log2(rf) + 3

        a_prev_lo, a_prev_hi = a_lo, a_hi
        log2_mu_hi = log2_mu_next.b if hasattr(log2_mu_next, "b") else log2_mu_next
        log2_m_ratio = iv.mpf(log2_m_ratio.b) + iv_log2(iv.mpf(rho_d_upper))
        d += 1
        assert d <= 80

    leaf_coeff = iv.sqrt(lam_hi) / (lam_lo ** hp) + iv.sqrt(lam_hi) * (iv.mpf(2) ** (-log2_s_iv.a))
    branch_coeff = B_bits_upper * iv.sqrt(lam_hi) * (iv.mpf(2) ** (-log2_s_iv.a))
    return {"C_fin_b": (X_upper + leaf_coeff + branch_coeff).b, "a_max_ratio_b": (a_prev_hi / log2_s_iv).b}


def verify_uniform_tail_w4_iv(N_unif: int = 150000):
    ln2, lam0, rf = iv.log(2), iv.mpf(N_unif), iv.mpf(11)
    rho_eff = iv.mpf(2002) / iv.mpf(11000)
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

    # Explicitly assert the uniform-tail packing/port error envelopes Q, J, eta_p, eta_port < 10^-500!
    Q_u = (iv.mpf(2) ** (1 - iv.mpf("0.07") * lam0)) * (lam0 ** iv.mpf("0.85"))
    J_u = (iv.mpf(2) ** (1 - iv.mpf("0.04") * lam0)) * (lam0 ** iv.mpf("0.85"))
    eps1_u = 2 * iv.sqrt(Q_u) + 2 * Q_u
    eta_p_u = eps1_u + 2 * iv.sqrt((1 + eps1_u) * Q_u) + 2 * Q_u + J_u
    eta_port_u = iv.sqrt(Q_u) + Q_u
    assert eta_p_u.b < iv.mpf("1e-500") and eta_port_u.b < iv.mpf("1e-500")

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

    c0_min = 77
    assert c0_min % 2 == 1
    eps_CS_u = iv.mpf(c0_min) / iv.mpf(4 * ((1 << (c0_min // 2 - 2)) + 1))
    cs_fac_u = iv.mpf(1) / iv.sqrt(1 - eps_CS_u)
    assert eps_CS_u.b < iv.mpf("1e-9")

    floor_corr = iv.sqrt(iv.mpf(u_min_int) / iv.mpf(u_min_int - 1))
    mult_u = K_CS_IV * iv.sqrt(((rf - 1) / rf + eta_p_u) * (1 + eta_h_u)) * cs_fac_u * floor_corr
    R, s_sum = iv.mpf(1), iv.mpf(0)
    for d_i in range(4):
        s_sum += R / iv.sqrt(u_base[d_i])
        R *= rho_eff
    q_tail = rho_eff / (rho_nom ** (iv.mpf(1) / iv.mpf(3)))
    assert q_tail.b < 1
    s_sum += R / (iv.sqrt(c_t * u_base[4]) * (1 - q_tail))
    C_unif = mult_u * s_sum + (lam0 ** (iv.mpf("-0.35")) + branch_leaf_extra)
    exp_unif = C_unif * iv.mpf("8.0401") / iv.sqrt(lam0) + iv.mpf(3) * iv.mpf("4.27") / lam0
    assert C_unif.b <= frac_iv(Fraction(21212, 1000)).a
    assert exp_unif.b <= frac_iv(Fraction(4405, 10000)).a
    print(f"  [UNIFORM TAIL PASS] ALL log2(n) >= {N_unif:,}: u_min>={u_min_int}, eta_p,eta_port<1e-500, C_hi={fmt_ceil_dec(C_unif.b, 5)} <= 21.212, exp/var={fmt_ceil_dec(exp_unif.b, 6)} <= 0.4405")


# =============================================================================
# 4. Semaev S_3 Twist-Locking & Galois mu_6 Cube-Locking (Exhaustive F_p^3)
# =============================================================================

def ec_add_twist(P, Q, p, d_tw=1):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * d_tw * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (d_tw * lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def verify_s3_twist_and_mu6_locking():
    # (a) Exhaustive S_3 twist-locking & signed group law on p in {43, 127, 349}
    total_checked, total_E, total_Ep = 0, 0, 0
    for p in [43, 127, 349]:
        sq_map = {}
        for y in range(p):
            sq_map.setdefault((y * y) % p, []).append(y)
        d_tw = next(c for c in range(2, p) if c not in sq_map)
        d_inv = pow(d_tw, -1, p)
        pt_E, pt_Ep = {}, {}
        for x in range(p):
            rhs = (x * x * x + 7) % p
            assert rhs != 0
            if rhs in sq_map: pt_E[x] = (x, sq_map[rhs][0])
            else: pt_Ep[x] = (x, sq_map[(rhs * d_inv) % p][0])
        for x1 in range(p):
            in1 = x1 in pt_E
            for x2 in range(p):
                in2 = x2 in pt_E
                A = ((x1 - x2) * (x1 - x2)) % p
                B = (-2 * ((x1 * x2 % p) * ((x1 + x2) % p) % p + 14)) % p
                C = ((x1 * x2 % p) * (x1 * x2 % p) % p - 28 * ((x1 + x2) % p)) % p
                if A == 0:
                    roots = [(-C * pow(B, -1, p)) % p]
                else:
                    disc = (B * B - 4 * A * C) % p
                    roots = []
                    if disc in sq_map:
                        inv2A = pow((2 * A) % p, -1, p)
                        for sq in set(sq_map[disc]):
                            roots.append(((-B + sq) * inv2A) % p)
                for x3 in roots:
                    total_checked += 1
                    assert in1 == in2 == (x3 in pt_E)
                    P1, P2, d_use = (pt_E[x1], pt_E[x2], 1) if in1 else (pt_Ep[x1], pt_Ep[x2], d_tw)
                    if in1: total_E += 1
                    else: total_Ep += 1
                    Sp = ec_add_twist(P1, P2, p, d_use)
                    Sm = ec_add_twist(P1, (P2[0], (-P2[1]) % p), p, d_use)
                    assert (Sp is not None and Sp[0] == x3) or (Sm is not None and Sm[0] == x3)
    assert total_checked == 140799
    print(f"  [S_3 TWIST-LOCKING PASS] {total_checked:,}/{total_checked:,} exhaustive F_p^3 zeros ({total_E:,} E, {total_Ep:,} E'): 0 leaks, 100% signed group law!")

    # (b) Exhaustive Galois mu_6 cube-locking on p in {43, 67, 79} (p = 1 mod 3, gcd(6, #E) = 1)
    # Evaluates S_tilde_3(t1, t2, t3) = prod_{a,b=0}^2 S_3(x1, w^a x2, w^b x3) over F_p[t1,t2,t3]
    # directly via cube roots in F_{p^3} = F_p[u]/(u^3 - g)!
    mu6_anch_tot = 0
    for p in [43, 67, 79]:
        # Find primitive 3rd root of unity w in F_p and non-cube g in F_p
        w = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        cubes = set(pow(x, 3, p) for x in range(p))
        quads = set(pow(y, 2, p) for y in range(p))
        g = next(x for x in range(2, p) if x not in cubes)
        # Check gcd(6, #E) == 1
        n_E = 1 + sum(1 if (x**3 + 7) % p == 0 else (2 if (x**3 + 7) % p in quads else 0) for x in range(p))
        assert math.gcd(6, n_E) == 1
        # Map every t in F_p to (coset_idx, c) with t = c^3 * g^{coset_idx} mod p!
        cube_root = {pow(x, 3, p): x for x in range(p)}
        g_inv = pow(g, -1, p)
        g2_inv = pow(g * g, -1, p)
        # Represent x_i = alpha_i * u^{k_i} in F_p[u]/(u^3 - g), compute exact norm in F_p!
        # Even simpler & 100% direct: for anchored t3 = x3^3 (x3 in F_p, t3 + 7 in quads \ {0}),
        # S_tilde_3(t1, t2, t3) == 0 mod p iff there exist cube roots x1, x2 in F_{p^3} of t1, t2
        # with S_3(x1, x2, x3) == 0!
        # Compute in F_p[u]/(u^3 - g): elements are triples (c0, c1, c2).
        def mul3(A, B):
            a0, a1, a2 = A; b0, b1, b2 = B
            return (
                (a0*b0 + g*(a1*b2 + a2*b1)) % p,
                (a0*b1 + a1*b0 + g*(a2*b2)) % p,
                (a0*b2 + a1*b1 + a2*b0) % p,
            )
        def add3(A, B): return ((A[0]+B[0])%p, (A[1]+B[1])%p, (A[2]+B[2])%p)
        def sub3(A, B): return ((A[0]-B[0])%p, (A[1]-B[1])%p, (A[2]-B[2])%p)
        def sc3(k, A): return ((k*A[0])%p, (k*A[1])%p, (k*A[2])%p)
        def rep3(t):
            if t in cube_root: return (cube_root[t], 0, 0)
            if (t * g_inv) % p in cube_root: return (0, cube_root[(t * g_inv) % p], 0)
            return (0, 0, cube_root[(t * g2_inv) % p])

        reps = [rep3(t) for t in range(p)]
        # Precompute w^a * rep for a in {0, 1, 2}
        reps_w = [[sc3(pow(w, a, p), reps[t]) for a in range(3)] for t in range(p)]
        anch_cnt = 0
        for t3 in range(p):
            if t3 not in cubes or (t3 + 7) % p not in quads or (t3 + 7) % p == 0:
                continue
            for t1 in range(p):
                x1_e = reps[t1]
                for t2 in range(p):
                    hit = False
                    for a in range(3):
                        x2_e = reps_w[t2][a]
                        for b in range(3):
                            x3_e = reps_w[t3][b]
                            e1 = add3(add3(x1_e, x2_e), x3_e)
                            e2 = add3(add3(mul3(x1_e, x2_e), mul3(x2_e, x3_e)), mul3(x3_e, x1_e))
                            e3 = mul3(mul3(x1_e, x2_e), x3_e)
                            e3b = ((e3[0] + 7) % p, e3[1], e3[2])
                            val = sub3(mul3(e2, e2), sc3(4, mul3(e3b, e1)))
                            if val == (0, 0, 0):
                                hit = True
                                break
                        if hit:
                            break
                    if hit:
                        anch_cnt += 1
                        assert t1 in cubes and t2 in cubes, f"Cube leak at p={p}: ({t1},{t2},{t3})"
                        assert (t1 + 7) % p in quads and (t2 + 7) % p in quads and (t1 + 7) % p != 0 and (t2 + 7) % p != 0
        mu6_anch_tot += anch_cnt
    assert mu6_anch_tot == 1571
    print(f"  [GALOIS mu_6 CUBE-LOCKING PASS] {mu6_anch_tot:,}/{mu6_anch_tot:,} exhaustive anchored zeros (p=43,67,79): 0 cube leaks, 0 twist leaks!")


# =============================================================================
# 5. Executable Globally Fused Small-Prime NTT S_3-Tree BTN (delta=1/2, nu0=0)
# =============================================================================

def _is_trial_prime(p: int) -> bool:
    if p < 2: return False
    if p in (2, 3): return True
    if p % 2 == 0 or p % 3 == 0: return False
    d = 5
    while d * d <= p:
        if p % d == 0 or p % (d + 2) == 0:
            return False
        d += 6
    return True


def pocklington_verify_prime(q: int, F: int, primes_F) -> bool:
    """
    Unconditional deterministic Pocklington primality verifier (zero heuristics, arbitrary bit length):
    Given F | (q - 1) with F^2 > q and trial-verified prime divisors `primes_F` of F (whose product of
    prime powers dividing F equals F), if for every p in primes_F there exists a_p in [2, q - 1] with
      a_p^(q - 1) == 1 (mod q)  and  gcd(a_p^((q - 1) / p) - 1, q) == 1,
    then every prime factor r | q satisfies F | (r - 1), hence r > F > sqrt(q), proving q is prime!
    """
    primes_tuple = tuple(primes_F)
    if q < 2 or F < 2 or not primes_tuple or (q - 1) % F != 0 or F * F <= q:
        return False
    # Verify F is composed exclusively of the trial-verified primes in primes_tuple
    rem = F
    for p in primes_tuple:
        if not _is_trial_prime(p) or rem % p != 0:
            return False
        while rem % p == 0:
            rem //= p
    if rem != 1:
        return False
    for p in primes_tuple:
        witness_ok = False
        for a in range(2, q):
            if pow(a, q - 1, q) != 1:
                return False  # Fermat witness proves q composite!
            g = math.gcd(pow(a, (q - 1) // p, q) - 1, q)
            if 1 < g < q:
                return False  # Explicit nontrivial divisor proves q composite!
            if g == 1:
                witness_ok = True
                break
        if not witness_ok:
            return False
    return True


def find_ntt_prime(N: int, min_q: int):
    """
    Deterministically find a Proth-Pocklington certified prime q = m * (2^e * N) + 1 > min_q
    (with F = 2^e * N > sqrt(q), so primality is proved unconditionally in O(log^3 q) bit ops
    with zero factoring!) together with an exact primitive N-th root of unity omega in F_q^*.
    """
    assert N >= 2 and min_q >= 2
    pf = []
    tmp, d = N, 2
    while d * d <= tmp:
        if tmp % d == 0:
            pf.append(d)
            while tmp % d == 0: tmp //= d
        d += 1
    if tmp > 1: pf.append(tmp)
    # Choose F = 2^e * N so F^2 > 2 * min_q (guaranteeing F > sqrt(q) across the dyadic range (min_q, 2*min_q)!)
    F = N * 2
    while F * F <= 2 * min_q:
        F <<= 1
    primes_F = tuple(sorted(set(pf) | {2}))
    m = max(1, min_q // F)
    while True:
        q = m * F + 1
        if q <= min_q:
            m += 1
            continue
        if F * F <= q:
            F <<= 1
            m = max(1, q // F)
            continue
        if pocklington_verify_prime(q, F, primes_F):
            g = 2
            while g < q:
                w = pow(g, (q - 1) // N, q)
                if pow(w, N, q) == 1 and w != 1 and all(pow(w, N // f, q) != 1 for f in pf):
                    return q, w, F, primes_F
                g += 1
        m += 1


def choose_smooth_factorization(N_min: int):
    best = None
    max_n = int(N_min * 1.15) + 16
    a = 1
    while a <= max_n:
        b = a
        while b <= max_n:
            c = b
            while c <= max_n:
                if c >= N_min:
                    rt = int(math.isqrt(c))
                    divs, tmp = [1], c
                    for p in (2, 3, 5):
                        e = 0
                        while tmp % p == 0: tmp //= p; e += 1
                        if e: divs = [dv * (p ** k) for dv in divs for k in range(e + 1)]
                    r1 = min(divs, key=lambda dv: abs(dv - rt))
                    r2 = c // r1
                    if r1 > r2: r1, r2 = r2, r1
                    if r1 < 2:
                        c *= 5
                        continue
                    score = (c, r2 - r1)
                    if best is None or score < best[0]:
                        best = (score, (c, r1, r2))
                c *= 5
            b *= 3
        a *= 2
    return best[1]


def choose_ntt_ring_exact(prod_bits: int, max_op_bits: int, B4_mult: int = 32):
    best = None
    lb = max(8.0, math.log2(max(16, prod_bits)))
    cands = sorted(set(max(6, min(max(6, max_op_bits // 4), int(round(alpha * lb)))) for alpha in (1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 16.0, 20.0)))
    for c in cands:
        N_op = (max_op_bits + 5 + c - 1) // c
        N_prod = (prod_bits + 5 + c - 1) // c
        if N_prod < 3: continue
        N, R1, R2 = choose_smooth_factorization(N_prod + 2)
        c_T = c + max(1, N_op.bit_length()) + 8
        H_max = B4_mult * (N_op + 1) * (1 << (2 * c)) + (1 + (1 << c)) * (1 << (c_T - 1))
        q_bits = (2 * H_max + 1).bit_length()
        score = (N * (q_bits + 1), R2 * (q_bits + 1))
        if best is None or score < best[0]:
            best = (score, (N, N_op, N_prod, c, c_T, H_max, R1, R2))
    N, N_op, N_prod, c, c_T, H_max, R1, R2 = best[1]
    q, omega, F_cert, primes_F = find_ntt_prime(N, 2 * H_max)
    assert q > 2 * H_max and (q - 1) % N == 0 and pocklington_verify_prime(q, F_cert, primes_F) and pow(omega, N, q) == 1
    return {"N": N, "N_op": N_op, "N_prod": N_prod, "c": c, "c_T": c_T, "H_max": H_max, "q": q, "q_bits": q.bit_length(), "omega": omega, "R1": R1, "R2": R2}


class GlobalFusedNTTS3BTN:
    """
    Physical-edge Globally Fused Small-Prime NTT Carry-Polynomial S_3-Tree BTN (m = 4 and m = 5).
    Handles ANY prime p >= 5 (b >= 32) and ANY curve constant b_c in [0, p) uniformly!
    Achieves global bipartite 2-coloring, Delta = O(sqrt(b log b)) (delta = 1/2), mu_0 = O(log b) (nu_0 = 0).
    """
    def __init__(self, b: int, m_leaves: int = 4, p: int = None, bc: int = 7, xR: int = None, carry_shift: int = 0):
        assert m_leaves in (4, 5)
        self.b = b
        self.m_leaves = m_leaves
        self.p = p
        self.bc = bc
        self.xR = xR
        self.carry_shift = carry_shift
        self.b_leaf = max(4, (b // 4) - 1) if m_leaves == 4 else ((b + 4) // 5)

        self.ringF = choose_ntt_ring_exact(2 * b + 8, b + 6)
        self.ringL = choose_ntt_ring_exact(4 * self.b_leaf + 6, 4 * self.b_leaf + 4)

        self.side = {}
        self.deg = Counter()
        self.mult = Counter()
        self.tot_wires = 0
        self.nid = 0
        self.f1_cache = {}
        self.f1_sent = {}
        self.f1_in_bits = {}   # physical Side-1 fv -> list of (limb_idx, bit_off, bv_id)
        self.f1_meta = {}      # physical Side-1 fv -> (tag, name, j2, lw)
        self.global_pts = {}
        self.pts_ports = {}    # (tag, dst_k1) -> {(name, j2): (fv_id, src_k1)}
        self.reg_bits = {}
        self.lt_chains = []
        self._build_graph()

    def _nv(self, s: int) -> int:
        v = self.nid; self.nid += 1; self.side[v] = s; return v

    def _ab(self, u: int, v: int, wt: int = 1):
        if wt == 0: return
        assert self.side[u] != self.side[v], "ODD CYCLE!"
        a, bb = (u, v) if self.side[u] == 0 else (v, u)
        self.deg[a] += wt; self.deg[bb] += wt; self.mult[(a, bb)] += wt; self.tot_wires += wt

    def _bus(self, name: str, W: int):
        bits = [self._nv(0) for _ in range(W)]
        self.reg_bits[name] = bits
        return bits

    def _add_lt_p_chunked(self, name: str, reg: list, chunk_w: int):
        # MSB-to-LSB chunked < p comparator chain (degree chunk_w + 2 = O(log b))
        chunks = []
        n = len(reg)
        idx = n
        states = []
        gates = []
        while idx > 0:
            lo = max(0, idx - chunk_w)
            blk = reg[lo:idx]
            g = self._nv(1)
            gates.append(g)
            for bv in blk: self._ab(bv, g, 1)
            if states:
                self._ab(states[-1], g, 1)
            if lo > 0:
                ns = self._nv(0)
                self._ab(g, ns, 1)
                states.append(ns)
            chunks.append((lo, idx, blk))
            idx = lo
        self.lt_chains.append((name, reg, chunks, states, gates))

    def _get_global_pts(self, tag: str, ring: dict):
        if tag not in self.global_pts:
            self.global_pts[tag] = [self._nv(0) for _ in range(ring["R1"])]
            for k1 in range(ring["R1"]):
                self.pts_ports[(tag, k1)] = {}
        return self.global_pts[tag]

    def _connect_to_global_pts(self, name: str, bits: list, lw: int, ring: dict, tag: str):
        key = (tuple(bits), lw, tag)
        if key not in self.f1_cache:
            R2 = ring["R2"]
            f1 = [self._nv(1) for _ in range(R2)]
            for j2, fv in enumerate(f1):
                self.f1_in_bits[fv] = []
                self.f1_meta[fv] = (tag, name, j2, lw)
            for idx, bv in enumerate(bits):
                limb_idx = idx // lw
                bo = idx % lw
                j2 = limb_idx % R2
                fv = f1[j2]
                self._ab(bv, fv, 1)
                self.f1_in_bits[fv].append((limb_idx, bo, bv))
            self.f1_cache[key] = f1
        f1 = self.f1_cache[key]
        if (tag, key) not in self.f1_sent:
            pts = self._get_global_pts(tag, ring)
            qb, R1 = ring["q_bits"], ring["R1"]
            for j2, fv in enumerate(f1):
                for k1 in range(R1):
                    dst_k1 = (k1 + self.carry_shift) % R1 if name.startswith("T_") else k1
                    self._ab(fv, pts[dst_k1], qb)
                    self.pts_ports[(tag, dst_k1)][(name, j2)] = (fv, k1)
            self.f1_sent[(tag, key)] = True

    def _add_eq(self, eq_name: str, tag: str, ring: dict, ops: list):
        t_name = f"T_{eq_name}"
        t_bits = self._bus(t_name, (ring["N"] - 1) * ring["c_T"])
        for op_name, bits, lw in ops:
            self._connect_to_global_pts(op_name, bits, lw, ring, tag)
        self._connect_to_global_pts(t_name, t_bits, ring["c_T"], ring, tag)

    def _build_leaf(self, idx: int, xa_n: str, xa: list, xb_n: str, xb: list, z_n: str, z: list):
        # Arbitrary-b_c-safe leaf decomposition:
        #   pab = xa*xb, Aab = (xa - xb)^2, Dab = 2*(xa + xb)*pab, Eab = pab^2  (ALL >= 0, independent of b_c!)
        #   s_ab = xa + xb  (only b_leaf + 1 bits!)
        #   Main ring F: z2 = z^2 mod p;
        #     Aab*z2 - (Dab + 4*bc)*z + Eab - 4*bc*s_ab + 16*p^2 - ql*p = 0  (0 <= ql < 20*p for EVERY b_c in [0, p)!)
        rL, rF = self.ringL, self.ringF
        pab_n = f"p{idx}"; pab = self._bus(pab_n, 2 * self.b_leaf)
        Aab_n = f"A{idx}"; Aab = self._bus(Aab_n, 2 * self.b_leaf + 1)
        sab_n = f"s{idx}"; sab = self._bus(sab_n, self.b_leaf + 1)
        Dab_n = f"D{idx}"; Dab = self._bus(Dab_n, 3 * self.b_leaf + 2)
        Eab_n = f"E{idx}"; Eab = self._bus(Eab_n, 4 * self.b_leaf)

        self._add_eq(f"L{idx}_sab", "L", rL, [(xa_n, xa, rL["c"]), (xb_n, xb, rL["c"]), (sab_n, sab, rL["c"])])
        self._add_eq(f"L{idx}_pab", "L", rL, [(xa_n, xa, rL["c"]), (xb_n, xb, rL["c"]), (pab_n, pab, rL["c"])])
        self._add_eq(f"L{idx}_Aab", "L", rL, [(xa_n, xa, rL["c"]), (xb_n, xb, rL["c"]), (Aab_n, Aab, rL["c"])])
        self._add_eq(f"L{idx}_Dab", "L", rL, [(sab_n, sab, rL["c"]), (pab_n, pab, rL["c"]), (Dab_n, Dab, rL["c"])])
        self._add_eq(f"L{idx}_Eab", "L", rL, [(pab_n, pab, rL["c"]), (Eab_n, Eab, rL["c"])])

        z2_n = f"z2_{idx}"; z2 = self._bus(z2_n, self.b); self._add_lt_p_chunked(z2_n, z2, rF["c"])
        qz2_n = f"qz2_{idx}"; qz2 = self._bus(qz2_n, self.b)
        self._add_eq(f"L{idx}_z2", "F", rF, [(z_n, z, rF["c"]), (qz2_n, qz2, rF["c"]), (z2_n, z2, rF["c"])])

        ql_n = f"ql_{idx}"; ql = self._bus(ql_n, self.b + 5)
        self._add_eq(f"L{idx}_S3", "F", rF, [
            (Aab_n, Aab, rF["c"]), (z2_n, z2, rF["c"]),
            (Dab_n, Dab, rF["c"]), (z_n, z, rF["c"]),
            (Eab_n, Eab, rF["c"]), (sab_n, sab, rF["c"]), (ql_n, ql, rF["c"]),
        ])

    def _build_s3_const_z(self, tag_id: str, un: str, ub: list, vn: str, vb: list):
        rF = self.ringF
        r_n = f"r_{tag_id}"; r = self._bus(r_n, self.b); self._add_lt_p_chunked(r_n, r, rF["c"])
        q1_n = f"q1_{tag_id}"; q1 = self._bus(q1_n, self.b)
        self._add_eq(f"{tag_id}_r", "F", rF, [(un, ub, rF["c"]), (vn, vb, rF["c"]), (q1_n, q1, rF["c"]), (r_n, r, rF["c"])])

        ws_n = f"ws_{tag_id}"; ws = self._bus(ws_n, self.b); self._add_lt_p_chunked(ws_n, ws, rF["c"])
        q2_n = f"q2_{tag_id}"; q2 = self._bus(q2_n, self.b + 2)
        self._add_eq(f"{tag_id}_ws", "F", rF, [(r_n, r, rF["c"]), (un, ub, rF["c"]), (vn, vb, rF["c"]), (q2_n, q2, rF["c"]), (ws_n, ws, rF["c"])])

        q3_n = f"q3_{tag_id}"; q3 = self._bus(q3_n, self.b + 5)
        self._add_eq(f"{tag_id}_S3", "F", rF, [(ws_n, ws, rF["c"]), (r_n, r, rF["c"]), (un, ub, rF["c"]), (vn, vb, rF["c"]), (q3_n, q3, rF["c"])])

    def _build_s3_general(self, tag_id: str, xn: str, xb: list, yn: str, yb: list, zn: str, zb: list):
        rF = self.ringF
        rxy_n = f"rxy_{tag_id}"; rxy = self._bus(rxy_n, self.b); self._add_lt_p_chunked(rxy_n, rxy, rF["c"])
        q1_n = f"q1_{tag_id}"; q1 = self._bus(q1_n, self.b)
        self._add_eq(f"{tag_id}_rxy", "F", rF, [(xn, xb, rF["c"]), (yn, yb, rF["c"]), (q1_n, q1, rF["c"]), (rxy_n, rxy, rF["c"])])

        e2_n = f"e2_{tag_id}"; e2 = self._bus(e2_n, self.b); self._add_lt_p_chunked(e2_n, e2, rF["c"])
        q2_n = f"q2_{tag_id}"; q2 = self._bus(q2_n, self.b + 2)
        self._add_eq(f"{tag_id}_e2", "F", rF, [(rxy_n, rxy, rF["c"]), (xn, xb, rF["c"]), (yn, yb, rF["c"]), (zn, zb, rF["c"]), (q2_n, q2, rF["c"]), (e2_n, e2, rF["c"])])

        e3_n = f"e3_{tag_id}"; e3 = self._bus(e3_n, self.b); self._add_lt_p_chunked(e3_n, e3, rF["c"])
        q3_n = f"q3_{tag_id}"; q3 = self._bus(q3_n, self.b)
        self._add_eq(f"{tag_id}_e3", "F", rF, [(rxy_n, rxy, rF["c"]), (zn, zb, rF["c"]), (q3_n, q3, rF["c"]), (e3_n, e3, rF["c"])])

        q4_n = f"q4_{tag_id}"; q4 = self._bus(q4_n, self.b + 5)
        self._add_eq(f"{tag_id}_S3", "F", rF, [(e2_n, e2, rF["c"]), (e3_n, e3, rF["c"]), (xn, xb, rF["c"]), (yn, yb, rF["c"]), (zn, zb, rF["c"]), (q4_n, q4, rF["c"])])

    def _build_graph(self):
        rF = self.ringF
        xs = [self._bus(f"x{i+1}", self.b_leaf) for i in range(self.m_leaves)]
        u = self._bus("u", self.b); self._add_lt_p_chunked("u", u, rF["c"])
        v = self._bus("v", self.b); self._add_lt_p_chunked("v", v, rF["c"])
        self._build_leaf(1, "x1", xs[0], "x2", xs[1], "u", u)
        self._build_leaf(2, "x3", xs[2], "x4", xs[3], "v", v)
        if self.m_leaves == 4:
            self._build_s3_const_z("top4", "u", u, "v", v)
        else:
            w = self._bus("w", self.b); self._add_lt_p_chunked("w", w, rF["c"])
            self._build_s3_const_z("anc5", "x5", xs[4], "w", w)
            self._build_s3_general("top5", "u", u, "v", v, "w", w)

    @staticmethod
    def to_limbs(val: int, c: int, n_limbs: int):
        out = []; x = val; mask = (1 << c) - 1
        for _ in range(n_limbs):
            out.append(x & mask); x >>= c
        assert x == 0, f"Overflow for val={val}"
        return out

    @staticmethod
    def poly_mul(A, B):
        out = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            if a:
                for j, b in enumerate(B):
                    out[i + j] += a * b
        return out

    @staticmethod
    def poly_add(A, B, scale_b=1):
        n = max(len(A), len(B))
        out = [0] * n
        for i in range(len(A)): out[i] += A[i]
        for i in range(len(B)): out[i] += scale_b * B[i]
        return out

    @staticmethod
    def carry_poly(H, c: int, N: int, c_T: int):
        # Strictly enforce deg(H) <= N - 1 (every coefficient at index >= N MUST be identically zero)!
        assert all(H[k] == 0 for k in range(N, len(H))), f"Nonzero degree >= N={N} coefficient in carry_poly!"
        base = 1 << c; T = [0] * (N - 1); prev = 0
        for k in range(N - 1):
            hk = H[k] if k < len(H) else 0
            num = prev - hk
            assert num % base == 0
            tk = num // base
            assert -(1 << (c_T - 1)) <= tk < (1 << (c_T - 1))
            T[k] = tk; prev = tk
        assert prev == (H[N - 1] if len(H) > N - 1 else 0)
        return T

    def _compute_fv_output_from_phys_bits(self, fv: int, ring: dict, bit_val: dict, src_k1: int):
        """Evaluate Side-1 Fwd-1 vertex `fv` STRICTLY from its physically wired incoming bit edges `(bv, fv)`!"""
        tag, name, j2, lw = self.f1_meta[fv]
        R1, R2, q, w = ring["R1"], ring["R2"], ring["q"], ring["omega"]
        B_T = 1 << (ring["c_T"] - 1)
        # Verify f1_in_bits[fv] matches the EXACT canonical bit-to-limb wiring of reg_bits[name]
        # (no omitted bits, no duplicate (limb_idx, bit_off) collisions, exact multiplicity 1 per bit edge)!
        expected_in = [
            (idx // lw, idx % lw, bv)
            for idx, bv in enumerate(self.reg_bits[name])
            if (idx // lw) % R2 == j2
        ]
        if self.f1_in_bits.get(fv) != expected_in:
            return None
        limbs_j1 = {}
        for limb_idx, bo, bv in expected_in:
            if self.mult.get((bv, fv), 0) != 1:
                return None
            b_v = bit_val.get(bv)
            if type(b_v) is not int or b_v not in (0, 1):
                return None
            j1 = limb_idx // R2
            limbs_j1[j1] = limbs_j1.get(j1, 0) | (b_v << bo)
        if name.startswith("T_"):
            n_t_limbs = ring["N"] - 1
            for limb_idx in range(j2, n_t_limbs, R2):
                j1 = limb_idx // R2
                limbs_j1[j1] = (limbs_j1.get(j1, 0) - B_T) % q
        w_r2 = pow(w, R2, q)
        step = pow(w_r2, src_k1, q)
        s = 0
        for j1, val in limbs_j1.items():
            s = (s + (val % q) * pow(step, j1, q)) % q
        return s

    def build_witness(self, x_leaves: list, u: int, v: int, w: int = None):
        """Build exact Boolean + physical-bus witness for EITHER m_leaves == 4 OR m_leaves == 5!"""
        assert len(x_leaves) == self.m_leaves
        assert all(0 <= xj < (1 << self.b_leaf) for xj in x_leaves)
        p, bc, xR = self.p, self.bc, self.xR
        assert 0 <= bc < p and 0 <= u < p and 0 <= v < p and 0 <= xR < p
        vals = {f"x{i+1}": x_leaves[i] for i in range(self.m_leaves)}
        vals.update({"u": u, "v": v})
        B_leaf, B_q2, B_q3, B_q4 = 16 * p, 2 * p, 20 * p, 24 * p
        for idx, (xa, xb, z) in [(1, (x_leaves[0], x_leaves[1], u)), (2, (x_leaves[2], x_leaves[3], v))]:
            sab = xa + xb; pab = xa * xb; Aab = (xa - xb) ** 2
            Dab = 2 * sab * pab; Eab = pab * pab
            z2 = (z * z) % p; qz2 = (z * z - z2) // p
            num = Aab * z2 - (Dab + 4 * bc) * z + Eab - 4 * bc * sab + B_leaf * p
            assert num % p == 0 and num >= 0
            ql = num // p
            assert 0 <= ql < (1 << (self.b + 5))
            vals.update({f"s{idx}": sab, f"p{idx}": pab, f"A{idx}": Aab, f"D{idx}": Dab, f"E{idx}": Eab,
                         f"z2_{idx}": z2, f"qz2_{idx}": qz2, f"ql_{idx}": ql})
        c2 = (xR * xR) % p
        if self.m_leaves == 4:
            r = (u * v) % p; q1 = (u * v - r) // p
            num2 = r - xR * (u + v) + B_q2 * p
            ws = num2 % p; q2 = (num2 - ws) // p
            num3 = ws * ws - 4 * c2 * r - 4 * bc * (u + v + xR) + B_q3 * p
            assert num3 % p == 0 and num3 >= 0 and q2 >= 0
            q3 = num3 // p
            assert 0 <= q2 < (1 << (self.b + 2)) and 0 <= q3 < (1 << (self.b + 5))
            vals.update({"r_top4": r, "q1_top4": q1, "ws_top4": ws, "q2_top4": q2, "q3_top4": q3})
        else:
            assert w is not None and 0 <= w < p
            vals["w"] = w
            x5 = x_leaves[4]
            # Anchor node anc5: S_3(x5, w, xR) == 0 via 3-equation constant-z reduction
            ra = (x5 * w) % p; q1a = (x5 * w - ra) // p
            num2a = ra - xR * (x5 + w) + B_q2 * p
            wsa = num2a % p; q2a = (num2a - wsa) // p
            num3a = wsa * wsa - 4 * c2 * ra - 4 * bc * (x5 + w + xR) + B_q3 * p
            assert num3a % p == 0 and num3a >= 0 and q2a >= 0
            q3a = num3a // p
            assert 0 <= q2a < (1 << (self.b + 2)) and 0 <= q3a < (1 << (self.b + 5))
            vals.update({"r_anc5": ra, "q1_anc5": q1a, "ws_anc5": wsa, "q2_anc5": q2a, "q3_anc5": q3a})
            # General top node top5: S_3(u, v, w) == 0 via 4-equation symmetric reduction (B_q4 = 24*p!)
            rxy = (u * v) % p; q1g = (u * v - rxy) // p
            num2g = rxy + (u + v) * w
            e2 = num2g % p; q2g = (num2g - e2) // p
            e3 = (rxy * w) % p; q3g = (rxy * w - e3) // p
            num4g = e2 * e2 - 4 * (e3 + bc) * (u + v + w) + B_q4 * p
            assert num4g % p == 0 and num4g >= 0 and q2g >= 0
            q4g = num4g // p
            assert 0 <= q2g < (1 << (self.b + 2)) and 0 <= q4g < (1 << (self.b + 5))
            vals.update({"rxy_top5": rxy, "q1_top5": q1g, "e2_top5": e2, "q2_top5": q2g,
                         "e3_top5": e3, "q3_top5": q3g, "q4_top5": q4g})

        pmul, padd = self.poly_mul, self.poly_add
        rL, rF = self.ringL, self.ringF
        RL = {k: self.to_limbs(val, rL["c"], rL["N_op"]) for k, val in vals.items() if val.bit_length() <= rL["N_op"] * rL["c"]}
        RF = {k: self.to_limbs(val, rF["c"], rF["N_op"]) for k, val in vals.items()}
        RF["__p"] = self.to_limbs(p, rF["c"], rF["N_op"])
        RF["__xR"] = self.to_limbs(xR, rF["c"], rF["N_op"])
        RF["__c2"] = self.to_limbs(c2, rF["c"], rF["N_op"])
        RF["__bc"] = self.to_limbs(bc, rF["c"], rF["N_op"])
        RF["__Bleaf"] = self.to_limbs(B_leaf, rF["c"], rF["N_op"])
        RF["__Bq2"] = self.to_limbs(B_q2, rF["c"], rF["N_op"])
        RF["__Bq3"] = self.to_limbs(B_q3, rF["c"], rF["N_op"])
        RF["__Bq4"] = self.to_limbs(B_q4, rF["c"], rF["N_op"])

        carries = {}
        for idx, (xa_n, xb_n, z_n) in [(1, ("x1", "x2", "u")), (2, ("x3", "x4", "v"))]:
            carries[("L", f"T_L{idx}_sab")] = self.carry_poly(padd(padd(RL[xa_n], RL[xb_n], 1), RL[f"s{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("L", f"T_L{idx}_pab")] = self.carry_poly(padd(pmul(RL[xa_n], RL[xb_n]), RL[f"p{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            dx = padd(RL[xa_n], RL[xb_n], -1)
            carries[("L", f"T_L{idx}_Aab")] = self.carry_poly(padd(pmul(dx, dx), RL[f"A{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("L", f"T_L{idx}_Dab")] = self.carry_poly(padd([2 * x for x in pmul(RL[f"s{idx}"], RL[f"p{idx}"])], RL[f"D{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("L", f"T_L{idx}_Eab")] = self.carry_poly(padd(pmul(RL[f"p{idx}"], RL[f"p{idx}"]), RL[f"E{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("F", f"T_L{idx}_z2")] = self.carry_poly(padd(padd(pmul(RF[z_n], RF[z_n]), pmul(RF[f"qz2_{idx}"], RF["__p"]), -1), RF[f"z2_{idx}"], -1), rF["c"], rF["N"], rF["c_T"])
            Dp4bc = padd(RF[f"D{idx}"], RF["__bc"], 4)
            H_s3 = padd(
                padd(
                    padd(
                        padd(pmul(RF[f"A{idx}"], RF[f"z2_{idx}"]), pmul(Dp4bc, RF[z_n]), -1),
                        RF[f"E{idx}"], 1
                    ),
                    pmul(RF["__bc"], RF[f"s{idx}"]), -4
                ),
                pmul(padd(RF["__Bleaf"], RF[f"ql_{idx}"], -1), RF["__p"]), 1
            )
            carries[("F", f"T_L{idx}_S3")] = self.carry_poly(H_s3, rF["c"], rF["N"], rF["c_T"])

        def _fill_const_z_carries(tag_id, un, vn):
            carries[("F", f"T_{tag_id}_r")] = self.carry_poly(padd(padd(pmul(RF[un], RF[vn]), pmul(RF[f"q1_{tag_id}"], RF["__p"]), -1), RF[f"r_{tag_id}"], -1), rF["c"], rF["N"], rF["c_T"])
            s_uv = padd(RF[un], RF[vn], 1)
            carries[("F", f"T_{tag_id}_ws")] = self.carry_poly(padd(padd(padd(RF[f"r_{tag_id}"], pmul(RF["__xR"], s_uv), -1), pmul(padd(RF["__Bq2"], RF[f"q2_{tag_id}"], -1), RF["__p"]), 1), RF[f"ws_{tag_id}"], -1), rF["c"], rF["N"], rF["c_T"])
            sum_x = padd(s_uv, RF["__xR"], 1)
            H_top = padd(
                padd(
                    padd(pmul(RF[f"ws_{tag_id}"], RF[f"ws_{tag_id}"]), pmul(RF["__c2"], RF[f"r_{tag_id}"]), -4),
                    pmul(RF["__bc"], sum_x), -4
                ),
                pmul(padd(RF["__Bq3"], RF[f"q3_{tag_id}"], -1), RF["__p"]), 1
            )
            carries[("F", f"T_{tag_id}_S3")] = self.carry_poly(H_top, rF["c"], rF["N"], rF["c_T"])

        if self.m_leaves == 4:
            _fill_const_z_carries("top4", "u", "v")
        else:
            _fill_const_z_carries("anc5", "x5", "w")
            carries[("F", "T_top5_rxy")] = self.carry_poly(padd(padd(pmul(RF["u"], RF["v"]), pmul(RF["q1_top5"], RF["__p"]), -1), RF["rxy_top5"], -1), rF["c"], rF["N"], rF["c_T"])
            s_uv = padd(RF["u"], RF["v"], 1)
            carries[("F", "T_top5_e2")] = self.carry_poly(padd(padd(padd(RF["rxy_top5"], pmul(s_uv, RF["w"]), 1), pmul(RF["q2_top5"], RF["__p"]), -1), RF["e2_top5"], -1), rF["c"], rF["N"], rF["c_T"])
            carries[("F", "T_top5_e3")] = self.carry_poly(padd(padd(pmul(RF["rxy_top5"], RF["w"]), pmul(RF["q3_top5"], RF["__p"]), -1), RF["e3_top5"], -1), rF["c"], rF["N"], rF["c_T"])
            e3_p_bc = padd(RF["e3_top5"], RF["__bc"], 1)
            s_uvw = padd(s_uv, RF["w"], 1)
            H_g = padd(
                padd(pmul(RF["e2_top5"], RF["e2_top5"]), pmul(e3_p_bc, s_uvw), -4),
                pmul(padd(RF["__Bq4"], RF["q4_top5"], -1), RF["__p"]), 1
            )
            carries[("F", "T_top5_S3")] = self.carry_poly(H_g, rF["c"], rF["N"], rF["c_T"])

        bit_val = {}
        for name, bits in self.reg_bits.items():
            if name.startswith("T_"):
                tag = "L" if name.startswith("T_L") and not (name.endswith("_z2") or name.endswith("_S3")) else "F"
                ring = rL if tag == "L" else rF
                B_T = 1 << (ring["c_T"] - 1)
                for l_i, tk in enumerate(carries[(tag, name)]):
                    enc = tk + B_T
                    for bo in range(ring["c_T"]):
                        bit_val[bits[l_i * ring["c_T"] + bo]] = (enc >> bo) & 1
            else:
                v_int = vals[name]
                for bo, bv in enumerate(bits):
                    bit_val[bv] = (v_int >> bo) & 1
        for _, reg, chunks, states, _ in self.lt_chains:
            lt_in = 0
            for ci, (lo, hi, blk) in enumerate(chunks):
                a_blk = sum(bit_val[bv] << j for j, bv in enumerate(blk))
                p_blk = (p >> lo) & ((1 << (hi - lo)) - 1)
                lt_out = 1 if (lt_in == 1 or a_blk < p_blk) else 0
                if ci < len(states):
                    bit_val[states[ci]] = lt_out
                lt_in = lt_out

        # Populate physical-edge bus dict keyed STRICTLY by physical directed edge `(fv_id, pts_id)`!
        f1_bus = {}
        for tag, ring in [("L", rL), ("F", rF)]:
            for dst_k1 in range(ring["R1"]):
                pts_v = self.global_pts[tag][dst_k1]
                for (name, j2), (fv, src_k1) in self.pts_ports[(tag, dst_k1)].items():
                    f1_bus[(fv, pts_v)] = self._compute_fv_output_from_phys_bits(fv, ring, bit_val, src_k1)
        return {"bits": bit_val, "f1_bus": f1_bus}

    def evaluate_all_vertex_tensors(self, state, check_fwd1: bool = True, check_pts: bool = True):
        """
        Independently evaluates EVERY physical vertex tensor on its physical incident edges:
          1. Side-1 chunked < p comparators (checking Boolean bits + edge presence in self.mult),
          2. Side-1 Fwd-1 vertices (reading physical incoming bit edges -> checking physical bus edges `(fv, pts_v)`),
          3. Side-0 Global_Fused_Pts vertices (checking port injectivity + bundle widths -> reading ONLY `(fv, pts_v)`).
        Supports BOTH m_leaves == 4 AND m_leaves == 5 completely!
        """
        bit_val = state["bits"]
        f1_bus = state["f1_bus"]
        p, bc, xR = self.p, self.bc, self.xR
        c2 = (xR * xR) % p
        B_leaf, B_q2, B_q3, B_q4 = 16 * p, 2 * p, 20 * p, 24 * p

        # 0. Strict Boolean domain check on every bit register vertex!
        for bits in self.reg_bits.values():
            for bv in bits:
                b_v = bit_val.get(bv)
                if type(b_v) is not int or b_v not in (0, 1):
                    return False

        # 1. Verify EVERY Side-1 chunked MSB-to-LSB < p comparator gate on its physical edges!
        for _, reg, chunks, states, gates in self.lt_chains:
            for sv in states:
                s_v = bit_val.get(sv)
                if type(s_v) is not int or s_v not in (0, 1):
                    return False
            lt_in = 0
            for ci, (lo, hi, blk) in enumerate(chunks):
                g = gates[ci]
                for bv in blk:
                    if self.mult.get((bv, g), 0) < 1:
                        return False
                if ci > 0 and self.mult.get((states[ci - 1], g), 0) < 1:
                    return False
                if ci < len(states) and self.mult.get((states[ci], g), 0) < 1:
                    return False
                a_blk = sum(bit_val[bv] << j for j, bv in enumerate(blk))
                p_blk = (p >> lo) & ((1 << (hi - lo)) - 1)
                if lt_in == 0 and a_blk > p_blk:
                    return False
                exp_out = 1 if (lt_in == 1 or a_blk < p_blk) else 0
                if ci < len(states):
                    if bit_val[states[ci]] != exp_out:
                        return False
                else:
                    if exp_out != 1:
                        return False
                lt_in = exp_out

        # 2. Structural & Side-1 Fwd-1 physical-edge checks across BOTH rings!
        rL, rF = self.ringL, self.ringF
        for tag, ring in [("L", rL), ("F", rF)]:
            R1, q, qb = ring["R1"], ring["q"], ring["q_bits"]
            pts_list = self.global_pts[tag]
            # Distinct physical destination vertices on Side 0!
            if len(pts_list) != R1 or len(set(pts_list)) != R1 or any(self.side.get(pv) != 0 for pv in pts_list):
                return False
            for dst_k1 in range(R1):
                pts_v = pts_list[dst_k1]
                ports = self.pts_ports[(tag, dst_k1)]
                seen_fvs = set()
                for (name, j2), (fv, src_k1) in ports.items():
                    # Physical port injectivity: two logical inputs CANNOT alias one physical source vertex!
                    if fv in seen_fvs:
                        return False
                    seen_fvs.add(fv)
                    # Physical source identity, Side-1 check & EXACT wire-bundle multiplicity check!
                    if fv not in self.f1_meta or self.side.get(fv) != 1:
                        return False
                    m_tag, m_name, m_j2, _ = self.f1_meta[fv]
                    if (m_tag, m_name, m_j2) != (tag, name, j2):
                        return False
                    if self.mult.get((pts_v, fv), 0) != qb:
                        return False
                    bus_v = f1_bus.get((fv, pts_v))
                    if type(bus_v) is not int or not (0 <= bus_v < q):
                        return False
                    if check_fwd1:
                        exp_v = self._compute_fv_output_from_phys_bits(fv, ring, bit_val, src_k1)
                        if exp_v is None or bus_v != exp_v:
                            return False

        if not check_pts:
            return True

        # 3. Side-0 Global_Fused_Pts[k1] evaluation reading STRICTLY from physical bus edges `(fv, pts_v)`!
        def eval_routed_from_phys_bus(tag, ring, name):
            N, R1, R2, q, w = ring["N"], ring["R1"], ring["R2"], ring["q"], ring["omega"]
            A_hat = [0] * N
            for k1 in range(R1):
                pts_v = self.global_pts[tag][k1]
                for k2 in range(R2):
                    k = k2 * R1 + k1
                    s = 0; step = pow(w, k, q); pw = 1
                    for j2 in range(R2):
                        fv, _ = self.pts_ports[(tag, k1)][(name, j2)]
                        val = f1_bus[(fv, pts_v)]
                        s = (s + val * pw) % q
                        pw = (pw * step) % q
                    A_hat[k] = s
            return A_hat

        def eval_const(ring, val_int):
            limbs = self.to_limbs(val_int, ring["c"], ring["N_op"])
            N, q, w = ring["N"], ring["q"], ring["omega"]
            out = []
            wk = 1
            for k in range(N):
                s = 0; pw = 1
                for lv in limbs:
                    s = (s + lv * pw) % q
                    pw = (pw * wk) % q
                out.append(s)
                wk = (wk * w) % q
            return out

        hats = {}
        def H(tag, ring, name):
            if (tag, name) not in hats:
                hats[(tag, name)] = eval_routed_from_phys_bus(tag, ring, name)
            return hats[(tag, name)]

        pF, xRF, c2F, bcF = eval_const(rF, p), eval_const(rF, xR), eval_const(rF, c2), eval_const(rF, bc)
        BleafF, Bq2F, Bq3F, Bq4F = eval_const(rF, B_leaf), eval_const(rF, B_q2), eval_const(rF, B_q3), eval_const(rF, B_q4)

        def check_eq(tag, ring, fn, t_name):
            Th = H(tag, ring, t_name)
            N, q, w, base = ring["N"], ring["q"], ring["omega"], (1 << ring["c"]) % ring["q"]
            wk = 1
            for k in range(N):
                if (fn(k) % q) != (((wk - base) * Th[k]) % q):
                    return False
                wk = (wk * w) % q
            return True

        for idx, (xa_n, xb_n, z_n) in [(1, ("x1", "x2", "u")), (2, ("x3", "x4", "v"))]:
            xaL, xbL, sL, pL, AL, DL, EL = [H("L", rL, s) for s in (xa_n, xb_n, f"s{idx}", f"p{idx}", f"A{idx}", f"D{idx}", f"E{idx}")]
            if not check_eq("L", rL, lambda k: xaL[k] + xbL[k] - sL[k], f"T_L{idx}_sab"): return False
            if not check_eq("L", rL, lambda k: xaL[k] * xbL[k] - pL[k], f"T_L{idx}_pab"): return False
            if not check_eq("L", rL, lambda k: (xaL[k] - xbL[k]) ** 2 - AL[k], f"T_L{idx}_Aab"): return False
            if not check_eq("L", rL, lambda k: 2 * sL[k] * pL[k] - DL[k], f"T_L{idx}_Dab"): return False
            if not check_eq("L", rL, lambda k: pL[k] * pL[k] - EL[k], f"T_L{idx}_Eab"): return False

            zF, z2F, qz2F = [H("F", rF, s) for s in (z_n, f"z2_{idx}", f"qz2_{idx}")]
            AF, DF, EF, sF, qlF = [H("F", rF, s) for s in (f"A{idx}", f"D{idx}", f"E{idx}", f"s{idx}", f"ql_{idx}")]
            if not check_eq("F", rF, lambda k: zF[k] * zF[k] - qz2F[k] * pF[k] - z2F[k], f"T_L{idx}_z2"): return False
            if not check_eq("F", rF, lambda k: AF[k]*z2F[k] - (DF[k] + 4*bcF[k])*zF[k] + EF[k] - 4*bcF[k]*sF[k] + (BleafF[k] - qlF[k])*pF[k], f"T_L{idx}_S3"): return False

        def _check_const_z(tag_id, un, vn):
            uF, vF = H("F", rF, un), H("F", rF, vn)
            rH, q1F, wsF, q2F, q3F = [H("F", rF, s) for s in (f"r_{tag_id}", f"q1_{tag_id}", f"ws_{tag_id}", f"q2_{tag_id}", f"q3_{tag_id}")]
            if not check_eq("F", rF, lambda k: uF[k]*vF[k] - q1F[k]*pF[k] - rH[k], f"T_{tag_id}_r"): return False
            if not check_eq("F", rF, lambda k: rH[k] - xRF[k]*(uF[k]+vF[k]) + (Bq2F[k]-q2F[k])*pF[k] - wsF[k], f"T_{tag_id}_ws"): return False
            if not check_eq("F", rF, lambda k: wsF[k]*wsF[k] - 4*c2F[k]*rH[k] - 4*bcF[k]*(uF[k]+vF[k]+xRF[k]) + (Bq3F[k]-q3F[k])*pF[k], f"T_{tag_id}_S3"): return False
            return True

        if self.m_leaves == 4:
            return _check_const_z("top4", "u", "v")
        else:
            if not _check_const_z("anc5", "x5", "w"): return False
            uF, vF, wF = H("F", rF, "u"), H("F", rF, "v"), H("F", rF, "w")
            rxyF, q1g, e2F, q2g, e3F, q3g, q4g = [H("F", rF, s) for s in ("rxy_top5", "q1_top5", "e2_top5", "q2_top5", "e3_top5", "q3_top5", "q4_top5")]
            if not check_eq("F", rF, lambda k: uF[k]*vF[k] - q1g[k]*pF[k] - rxyF[k], "T_top5_rxy"): return False
            if not check_eq("F", rF, lambda k: rxyF[k] + (uF[k]+vF[k])*wF[k] - q2g[k]*pF[k] - e2F[k], "T_top5_e2"): return False
            if not check_eq("F", rF, lambda k: rxyF[k]*wF[k] - q3g[k]*pF[k] - e3F[k], "T_top5_e3"): return False
            if not check_eq("F", rF, lambda k: e2F[k]*e2F[k] - 4*(e3F[k]+bcF[k])*(uF[k]+vF[k]+wF[k]) + (Bq4F[k]-q4g[k])*pF[k], "T_top5_S3"): return False
            return True


def verify_global_fused_ntt_btn():
    # 0. Proth-Pocklington primality certification check against 12-base strong pseudoprime & iterator exhaustion!
    Q_pseudo = 318665857834031151167461  # 399165290221 * 798330580441
    assert pocklington_verify_prime(Q_pseudo, 18, [2, 3]) is False
    assert pocklington_verify_prime(9, 8, iter([2])) is False  # one-shot iterator cannot bypass witness loop!
    q_17, w_17, F_17, pf_17 = find_ntt_prime(4, 16)
    assert q_17 == 17 and pocklington_verify_prime(q_17, F_17, pf_17) and pow(w_17, 4, 17) == 1 and pow(w_17, 2, 17) != 1
    q_p9, w_p9, F_p9, pf_p9 = find_ntt_prime(9, Q_pseudo - 3)
    assert q_p9 != Q_pseudo and pocklington_verify_prime(q_p9, F_p9, pf_p9) and pow(w_p9, 9, q_p9) == 1 and pow(w_p9, 3, q_p9) != 1

    # Helper to recompute honest physical f1_bus for a modified register
    def _recompute_reg_bus(G, st, reg_n):
        for tag, ring in [("L", G.ringL), ("F", G.ringF)]:
            if (reg_n, 0) in G.pts_ports[(tag, 0)]:
                for dk1 in range(ring["R1"]):
                    pts_v = G.global_pts[tag][dk1]
                    for j2 in range(ring["R2"]):
                        fv, sk1 = G.pts_ports[(tag, dk1)][(reg_n, j2)]
                        st["f1_bus"][(fv, pts_v)] = G._compute_fv_output_from_phys_bits(fv, ring, st["bits"], sk1)

    n_adv_total = 0
    n_adv_rej = 0
    def check_reject(cond: bool):
        nonlocal n_adv_total, n_adv_rej
        n_adv_total += 1
        assert cond is False
        n_adv_rej += 1

    # Test 1: Arbitrary large-b_c 32-bit prime-order curve (p = 2147483743, b_c = 858993495, m=4 4P AND m=5 5P!)
    p32, bc32 = 2147483743, 858993495
    y53 = pow((pow(53, 3, p32) + bc32) % p32, (p32 + 1) // 4, p32)
    P32 = (53, y53)
    assert (y53 * y53 - (53**3 + bc32)) % p32 == 0
    U32 = ec_add_twist(P32, P32, p32, 1)  # 2P (diagonal doubling!)
    R32_4 = ec_add_twist(U32, U32, p32, 1)  # 4P!
    R32_5 = ec_add_twist(R32_4, P32, p32, 1)  # 5P!

    G32_4 = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_4 = G32_4.build_witness([53, 53, 53, 53], U32[0], U32[0])
    assert G32_4.evaluate_all_vertex_tensors(st32_4) is True

    # Adversarial checks on 32-bit m=4:
    # (a) Split-brain leaf flip (53 -> 52 with frozen f1_bus)
    st32_split = {"bits": dict(st32_4["bits"]), "f1_bus": dict(st32_4["f1_bus"])}
    st32_split["bits"][G32_4.reg_bits["x1"][0]] ^= 1
    assert G32_4.evaluate_all_vertex_tensors(st32_split, check_fwd1=False, check_pts=True) is True
    check_reject(G32_4.evaluate_all_vertex_tensors(st32_split, check_fwd1=True, check_pts=False))
    check_reject(G32_4.evaluate_all_vertex_tensors(st32_split))
    # (b) Physical-port aliasing attack (point ('x1', 0) to ('x1', 1)'s physical fv on pts[('L', 0)])
    G32_alias = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_alias = G32_alias.build_witness([53, 53, 53, 53], U32[0], U32[0])
    G32_alias.pts_ports[("L", 0)][("x1", 0)] = G32_alias.pts_ports[("L", 0)][("x1", 1)]
    check_reject(G32_alias.evaluate_all_vertex_tensors(st32_alias))
    # (c) Deleted physical bit-to-forward edge attack
    G32_del = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_del = G32_del.build_witness([53, 53, 53, 53], U32[0], U32[0])
    fv0 = G32_del.pts_ports[("L", 0)][("x1", 0)][0]
    del G32_del.mult[(G32_del.reg_bits["x1"][0], fv0)]
    check_reject(G32_del.evaluate_all_vertex_tensors(st32_del))
    # (d) Non-Boolean register value injection (bit_val = 5 instead of 1)
    st32_nonbool = {"bits": dict(st32_4["bits"]), "f1_bus": dict(st32_4["f1_bus"])}
    st32_nonbool["bits"][G32_4.reg_bits["x1"][0]] = 5
    check_reject(G32_4.evaluate_all_vertex_tensors(st32_nonbool))
    # (e) Bit-offset collision in f1_in_bits ((0, 1, bv) -> (0, 0, bv) with bv=1: 55 + 53 = 106 false witness!)
    G32_bitcol = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_bitcol = G32_bitcol.build_witness([53, 53, 53, 53], U32[0], U32[0])
    fv_x1_0 = G32_bitcol.pts_ports[("L", 0)][("x1", 0)][0]
    bv_x1_1 = G32_bitcol.reg_bits["x1"][1]
    G32_bitcol.f1_in_bits[fv_x1_0] = [(0, 0, bv) if (li, bo, bv) == (0, 1, bv_x1_1) else (li, bo, bv) for (li, bo, bv) in G32_bitcol.f1_in_bits[fv_x1_0]]
    st32_bitcol["bits"][bv_x1_1] = 1
    check_reject(G32_bitcol.evaluate_all_vertex_tensors(st32_bitcol))
    # (f) Omitted bit record in f1_in_bits
    G32_omit = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_omit = G32_omit.build_witness([53, 53, 53, 53], U32[0], U32[0])
    fv_o = G32_omit.pts_ports[("L", 0)][("x1", 0)][0]
    G32_omit.f1_in_bits[fv_o] = G32_omit.f1_in_bits[fv_o][1:]
    check_reject(G32_omit.evaluate_all_vertex_tensors(st32_omit))
    # (g) Merged global_pts destination IDs & widened bus multiplicity (qb -> qb + 1)
    G32_mrg = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_mrg = G32_mrg.build_witness([53, 53, 53, 53], U32[0], U32[0])
    G32_mrg.global_pts["L"][1] = G32_mrg.global_pts["L"][0]
    check_reject(G32_mrg.evaluate_all_vertex_tensors(st32_mrg))
    G32_wid = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0])
    st32_wid = G32_wid.build_witness([53, 53, 53, 53], U32[0], U32[0])
    fv_w = G32_wid.pts_ports[("L", 0)][("x1", 0)][0]
    G32_wid.mult[(G32_wid.global_pts["L"][0], fv_w)] += 1
    check_reject(G32_wid.evaluate_all_vertex_tensors(st32_wid))
    # (h) Constructor carry-routing shift on 32-bit m=4
    G32_4sh = GlobalFusedNTTS3BTN(32, m_leaves=4, p=p32, bc=bc32, xR=R32_4[0], carry_shift=1)
    check_reject(G32_4sh.evaluate_all_vertex_tensors(G32_4sh.build_witness([53, 53, 53, 53], U32[0], U32[0])))

    # Test 2: Executable 5-leaf (m=5) 32-bit fixtures — BOTH 5P diagonal AND extreme b_c = p - 2 negative-residual stress!
    G32_5 = GlobalFusedNTTS3BTN(32, m_leaves=5, p=p32, bc=bc32, xR=R32_5[0])
    st32_5 = G32_5.build_witness([53, 53, 53, 53, 53], U32[0], U32[0], R32_4[0])
    assert G32_5.evaluate_all_vertex_tensors(st32_5) is True
    G32_5sh = GlobalFusedNTTS3BTN(32, m_leaves=5, p=p32, bc=bc32, xR=R32_5[0], carry_shift=1)
    check_reject(G32_5sh.evaluate_all_vertex_tensors(G32_5sh.build_witness([53, 53, 53, 53, 53], U32[0], U32[0], R32_4[0])))

    bc_ext = p32 - 2
    ext_xs = [5, 103, 92, 101, 55]
    ext_pts = [(x, pow((pow(x, 3, p32) + bc_ext) % p32, (p32 + 1) // 4, p32)) for x in ext_xs]
    for x, y in ext_pts:
        assert (y * y - (x**3 + bc_ext)) % p32 == 0
    U_ext = ec_add_twist(ext_pts[0], ext_pts[1], p32, 1)
    V_ext = ec_add_twist(ext_pts[2], ext_pts[3], p32, 1)
    W_ext = ec_add_twist(U_ext, V_ext, p32, 1)
    R_ext = ec_add_twist(W_ext, ext_pts[4], p32, 1)
    G32_5ext = GlobalFusedNTTS3BTN(32, m_leaves=5, p=p32, bc=bc_ext, xR=R_ext[0])
    st32_5ext = G32_5ext.build_witness(ext_xs, U_ext[0], V_ext[0], W_ext[0])
    assert G32_5ext.evaluate_all_vertex_tensors(st32_5ext) is True

    # Test 3: Genuine 256-bit secp256k1 4-point AND 5-point relations!
    p256 = (1 << 256) - (1 << 32) - 977
    pts = []
    xt = 1
    while len(pts) < 5:
        rhs = (pow(xt, 3, p256) + 7) % p256
        if pow(rhs, (p256 - 1) // 2, p256) == 1:
            pts.append((xt, pow(rhs, (p256 + 1) // 4, p256)))
        xt += 1
    U256 = ec_add_twist(pts[0], pts[1], p256, 1)
    V256 = ec_add_twist(pts[2], pts[3], p256, 1)
    W256 = ec_add_twist(U256, V256, p256, 1)
    R256_5 = ec_add_twist(W256, pts[4], p256, 1)

    G256_4 = GlobalFusedNTTS3BTN(256, m_leaves=4, p=p256, bc=7, xR=W256[0])
    st256_4 = G256_4.build_witness([pts[0][0], pts[1][0], pts[2][0], pts[3][0]], U256[0], V256[0])
    assert G256_4.evaluate_all_vertex_tensors(st256_4) is True

    G256_5 = GlobalFusedNTTS3BTN(256, m_leaves=5, p=p256, bc=7, xR=R256_5[0])
    st256_5 = G256_5.build_witness([pts[i][0] for i in range(5)], U256[0], V256[0], W256[0])
    assert G256_5.evaluate_all_vertex_tensors(st256_5) is True

    # Adversarial corruptions on 256-bit m=4 and m=5!
    G256_4sh = GlobalFusedNTTS3BTN(256, m_leaves=4, p=p256, bc=7, xR=W256[0], carry_shift=1)
    check_reject(G256_4sh.evaluate_all_vertex_tensors(G256_4sh.build_witness([pts[0][0], pts[1][0], pts[2][0], pts[3][0]], U256[0], V256[0])))
    G256_5sh = GlobalFusedNTTS3BTN(256, m_leaves=5, p=p256, bc=7, xR=R256_5[0], carry_shift=1)
    check_reject(G256_5sh.evaluate_all_vertex_tensors(G256_5sh.build_witness([pts[i][0] for i in range(5)], U256[0], V256[0], W256[0])))
    check_reject(GlobalFusedNTTS3BTN(256, m_leaves=4, p=p256, bc=7, xR=(W256[0] + 1) % p256).evaluate_all_vertex_tensors(st256_4))
    check_reject(GlobalFusedNTTS3BTN(256, m_leaves=4, p=p256, bc=8, xR=W256[0]).evaluate_all_vertex_tensors(st256_4))
    st_eqp = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
    for bi, vid in enumerate(G256_4.reg_bits["u"]):
        st_eqp["bits"][vid] = (p256 >> bi) & 1
    check_reject(G256_4.evaluate_all_vertex_tensors(st_eqp))
    for reg_n in ("x1", "r_top4", "ws_top4", "q3_top4", "T_top4_S3"):
        st_c = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
        st_c["bits"][G256_4.reg_bits[reg_n][0]] ^= 1
        check_reject(G256_4.evaluate_all_vertex_tensors(st_c))
        st_c2 = {"bits": dict(st_c["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
        _recompute_reg_bus(G256_4, st_c2, reg_n)
        assert G256_4.evaluate_all_vertex_tensors(st_c2, check_fwd1=True, check_pts=False) is True
        check_reject(G256_4.evaluate_all_vertex_tensors(st_c2, check_fwd1=False, check_pts=True))
        check_reject(G256_4.evaluate_all_vertex_tensors(st_c2))
    for reg_n in ("x5", "e2_top5", "e3_top5", "q4_top5", "T_top5_S3"):
        st_c = {"bits": dict(st256_5["bits"]), "f1_bus": dict(st256_5["f1_bus"])}
        st_c["bits"][G256_5.reg_bits[reg_n][0]] ^= 1
        check_reject(G256_5.evaluate_all_vertex_tensors(st_c))
        st_c2 = {"bits": dict(st_c["bits"]), "f1_bus": dict(st256_5["f1_bus"])}
        _recompute_reg_bus(G256_5, st_c2, reg_n)
        assert G256_5.evaluate_all_vertex_tensors(st_c2, check_fwd1=True, check_pts=False) is True
        check_reject(G256_5.evaluate_all_vertex_tensors(st_c2, check_fwd1=False, check_pts=True))
        check_reject(G256_5.evaluate_all_vertex_tensors(st_c2))
    # Direct physical bus wire corruption on (fv, pts_v)
    st_bus = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
    fv_u, _ = G256_4.pts_ports[("F", 0)][("u", 0)]
    pts_u = G256_4.global_pts["F"][0]
    st_bus["f1_bus"][(fv_u, pts_u)] = (st_bus["f1_bus"][(fv_u, pts_u)] + 1) % G256_4.ringF["q"]
    check_reject(G256_4.evaluate_all_vertex_tensors(st_bus, check_fwd1=True, check_pts=False))
    check_reject(G256_4.evaluate_all_vertex_tensors(st_bus, check_fwd1=False, check_pts=True))
    check_reject(G256_4.evaluate_all_vertex_tensors(st_bus))
    print(f"  [EXECUTABLE NTT BTN PASS] Proth-Pocklington primality + m=4,5 fixtures (32-bit 4P/5P/bc=p-2 & 256-bit secp256k1) ACCEPT; {n_adv_rej}/{n_adv_total} adversarial corruptions REJECT!")

    # Scaling table (m=4 and m=5, flat plateau delta = 1/2, nu_0 = 0, C_0.50 <= 20.189) with EXACT rational ratios & asserted Table 3 ceilings!
    C_plat = frac_iv(Fraction(20189, 1000))
    TABLE3_ASSERT = {
        (4, 256):  (77246,   13440, 120, Fraction(5938, 10) * 10**6),
        (4, 1024): (264549,  27776, 173, Fraction(4353, 10) * 10**6),
        (4, 4096): (971233,  56196, 223, Fraction(3667, 10) * 10**6),
        (4, 8192): (1894095, 98280, 351, Fraction(3487, 10) * 10**6),
        (5, 1024): (339111,  40672, 124, Fraction(4967, 10) * 10**6),
        (5, 8192): (2395915, 143910, 351, Fraction(3874, 10) * 10**6),
    }
    for m_l, budget in [(4, Fraction(1, 4)), (5, Fraction(3, 10))]:
        for b in [256, 1024, 4096, 8192]:
            Gb = GlobalFusedNTTS3BTN(b, m_leaves=m_l)
            M, D, mu0 = Gb.tot_wires, max(Gb.deg.values()), max(Gb.mult.values())
            xover = ((C_plat * iv.mpf(M) / iv.mpf(b)) / frac_iv(budget)) ** 2
            lb_int = b.bit_length() - 1
            assert (1 << lb_int) == b
            mu_rat = frac_iv(Fraction(mu0, lb_int))
            mb_rat = frac_iv(Fraction(M, b))
            d_rat = iv.mpf(D) / iv.sqrt(iv.mpf(b))
            if (m_l, b) in TABLE3_ASSERT:
                exp_M, exp_D, exp_mu0, exp_xover = TABLE3_ASSERT[(m_l, b)]
                assert (M, D, mu0) == (exp_M, exp_D, exp_mu0)
                assert xover.b <= frac_iv(exp_xover).a
            xover_e8_ceil = fmt_ceil_dec((xover / iv.mpf("1e8")).b, 3)
            print(f"  [FLAT-PLATEAU NTT BTN m={m_l}] b={b:4d}: M={M:9,d} ({fmt_ceil_dec(mb_rat.b, 2):>6}b) | "
                  f"Delta={D:6,d} ({fmt_ceil_dec(d_rat.b, 1):>6}b^.5) | mu_0={mu0:3d} ({fmt_ceil_dec(mu_rat.b, 1):>4}logb) | "
                  f"log2(b)_model<={xover_e8_ceil}e8")


def main():
    print("=== 1. EXACT TWO-SIDED CAUCHY-SCHUR LDU (w = 4, EXACT 2-ADIC SNF OPTIMAL) ===")
    verify_two_sided_cauchy_schur()

    print("\n=== 2. POINT SCHEDULES (THEOREMS A & B, w = 4) ===")
    POINT_SPECS = [
        ("ThmA_bdd_mu1",   [11, 11, 11, 12, 14], 11, [0.14196, 0.12181, 0.10451, 0.08671, 0.07065, 0.09917], Fraction(0), Fraction(0), Fraction(1), Fraction(64, 100), Fraction(20189, 1000), frozenset()),
        ("ThmA_bdd_mu098", [11, 11, 11, 12, 14], 11, [0.14196*0.98, 0.12181*0.98, 0.10451*0.98, 0.08671*0.98, 0.07065*0.98, 0.09917*0.98], Fraction(0), Fraction(0), Fraction(98, 100), Fraction(64, 100), Fraction(20394, 1000), frozenset()),
        ("ThmA_bdd_a45",   [11, 11, 11, 11],     11, [0.14190, 0.12170, 0.10440, 0.04500, 0.03600], Fraction(0), Fraction(0), Fraction(1), Fraction(45, 100), Fraction(20277, 1000), frozenset()),
        ("ThmA_d050_mu1",  [11, 11, 11, 12, 14], 11, [0.14196, 0.12181, 0.10451, 0.08671, 0.07065, 0.09917], Fraction(50, 100), Fraction(0), Fraction(1), Fraction(64, 100), Fraction(20189, 1000), frozenset()),
        ("ThmA_d051_mu1",  [11, 11, 11, 12, 14], 11, [0.14164, 0.12185, 0.10455, 0.08674, 0.07068, 0.09920], Fraction(51, 100), Fraction(0), Fraction(1), Fraction(64, 100), Fraction(20206, 1000), frozenset()),
        ("ThmA_d075_mu1",  [9, 9, 9, 9, 12],     11, [0.07887, 0.07887, 0.07887, 0.07887, 0.06974, 0.10642], Fraction(75, 100), Fraction(50, 100), Fraction(1), Fraction(50, 100), Fraction(27678, 1000), {0}),
        ("ThmA_d076_mu1",  [9, 9, 9, 9, 12],     11, [0.07571, 0.07571, 0.07571, 0.07571, 0.06695, 0.10216], Fraction(76, 100), Fraction(52, 100), Fraction(1), Fraction(48, 100), Fraction(28251, 1000), {0}),
        ("ThmA_d090_mu1",  [9, 9, 9, 9, 12],     11, [0.03155, 0.03155, 0.03155, 0.03155, 0.02789, 0.04257], Fraction(90, 100), Fraction(80, 100), Fraction(1), Fraction(21, 100), Fraction(43762, 1000), {0}),
        ("ThmB_d051_mu1",  [7, 12, 12, 13, 15],  10, [0.08727, 0.11172, 0.09804, 0.08368, 0.07026, 0.12304], Fraction(51, 100), Fraction(51, 100), Fraction(1), Fraction(60, 100), Fraction(26478, 1000), {0}),
        ("ThmB_d075_mu1",  [5, 9, 9, 9, 12],     10, [0.05383, 0.07887, 0.07887, 0.07887, 0.06974, 0.11437], Fraction(75, 100), Fraction(75, 100), Fraction(1), Fraction(50, 100), Fraction(35793, 1000), {0}),
        ("ThmB_d076_mu1",  [5, 9, 9, 9, 13],      8, [0.05168, 0.07571, 0.07571, 0.07571, 0.06486, 0.13264], Fraction(76, 100), Fraction(76, 100), Fraction(1), Fraction(50, 100), Fraction(36532, 1000), {0}),
        ("ThmB_d090_mu1",  [5, 9, 9, 11, 17],     4, [0.02153, 0.03155, 0.03155, 0.02891, 0.02447, 0.13512], Fraction(90, 100), Fraction(90, 100), Fraction(1), Fraction(30, 100), Fraction(56602, 1000), {0}),
    ]
    for name, rp, rt, uf, df, n0f, muf, acf, cceil, dil in POINT_SPECS:
        u_fr = [Fraction(int(round(v * 0.9994 * 100000)), 100000) for v in uf]
        nu_fr = auto_build_nu_fracs(rp, rt, u_fr, df, n0f, muf, dilute_all=(len(dil) > 0))
        certify_point_schedule_iv(name, rp, rt, u_fr, nu_fr, df, n0f, muf, acf, cceil, dilute_depths=dil)

    print("\n=== 3. UNIVERSAL HIGH-DEGREE SCALING LAWS (w = 4) ===")
    uhat_A75 = [Fraction(int(round((v / 0.25) * 0.9994 * 100000)), 100000) for v in [0.07887, 0.07887, 0.07887, 0.07887, 0.06974, 0.10642]]
    certify_universal_high_degree("ThmA_univ_[0.75,1)", [9, 9, 9, 9, 12], 11, uhat_A75, Fraction(75, 100), Fraction(13839, 1000), False)
    uhat_A70 = [Fraction(int(round((v / 0.30) * 0.9992 * 100000)), 100000) for v in [0.09464, 0.09464, 0.09464, 0.09031, 0.08107, 0.11387]]
    certify_universal_high_degree("ThmA_univ_[0.70,1)", [9, 9, 9, 10, 13], 11, uhat_A70, Fraction(70, 100), Fraction(13841, 1000), False)
    uhat_A60 = [Fraction(int(round((v / 0.40) * 0.9990 * 100000)), 100000) for v in [0.12619, 0.12041, 0.10695, 0.08873, 0.07230, 0.07500]]
    certify_universal_high_degree("ThmA_univ_[0.60,1)", [9, 10, 11, 12, 14], 11, uhat_A60, Fraction(60, 100), Fraction(13885, 1000), False)
    uhat_B75 = [Fraction(int(round((v / 0.25) * 0.9994 * 100000)), 100000) for v in [0.05383, 0.07887, 0.07887, 0.07887, 0.06974, 0.11437]]
    certify_universal_high_degree("ThmB_univ_[0.75,1)", [5, 9, 9, 9, 12], 10, uhat_B75, Fraction(75, 100), Fraction(17897, 1000), True)
    uhat_B70 = [Fraction(int(round((v / 0.30) * 0.9992 * 100000)), 100000) for v in [0.06460, 0.09464, 0.09464, 0.09464, 0.07392, 0.15520]]
    certify_universal_high_degree("ThmB_univ_[0.70,1)", [5, 9, 9, 9, 15], 8, uhat_B70, Fraction(70, 100), Fraction(17900, 1000), True)
    uhat_B60 = [Fraction(int(round((v / 0.40) * 0.9990 * 100000)), 100000) for v in [0.07737, 0.12041, 0.09819, 0.08617, 0.07172, 0.12500]]
    certify_universal_high_degree("ThmB_univ_[0.60,1)", [6, 10, 12, 12, 14], 8, uhat_B60, Fraction(60, 100), Fraction(18014, 1000), True)

    print("\n=== 4. EXPLICIT FINITE-SIZE #3-SAT (D = 4.27) FOR ALL log2(n) >= 28,000 ===")
    u_3sat_base = [Fraction(14190, 100000), Fraction(12170, 100000), Fraction(10440, 100000), Fraction(4200, 100000)]
    ut_3sat_base = Fraction(3000, 100000)
    D_sat = Fraction(427, 100)
    sc_cert = Fraction(985, 1000)
    cells = []
    cur = 28000
    while cur < 150000:
        w = 100 if cur < 36000 else (250 if cur < 60000 else 500)
        nxt = min(150000, cur + w)
        cells.append((cur, nxt))
        cur = nxt

    worst_exp, worst_C, worst_a = iv.mpf(0), iv.mpf(0), iv.mpf(0)
    for L_lo, L_hi in cells:
        L_k, R_k = Fraction(L_lo), Fraction(L_hi)
        w_lo_iv = 2 * frac_iv(D_sat) - iv.mpf("0.5") + frac_iv(D_sat) / frac_iv(R_k)
        w_hi_iv = 2 * frac_iv(D_sat) - iv.mpf("0.5") + frac_iv(D_sat) / frac_iv(L_k) + (iv.mpf(2) ** (-L_lo))
        off_lo = Fraction(int(math.floor(float(mp.mpf(iv_log2(w_lo_iv).a)) * 100000)), 100000)
        off_hi = Fraction(int(math.ceil(float(mp.mpf(iv_log2(w_hi_iv).b)) * 100000)), 100000)
        assert iv_log2(w_lo_iv).a >= frac_iv(off_lo).b and iv_log2(w_hi_iv).b <= frac_iv(off_hi).a
        log2_s_lo, log2_s_hi = L_k + off_lo, R_k + off_hi
        Delta0_iv = 6 * (iv.mpf(L_hi + 1) ** 3) + iv.mpf(L_hi + 1)
        log2_D0_hi = Fraction(int(mp.ceil(mp.mpf((iv_log2(Delta0_iv) * 1000).b))), 1000)
        res = certify_w4_finite_cell_iv(
            log2_s_lo, log2_s_hi, log2_D0_hi, log2_D0_hi,
            [11, 11, 11, 11], 11, [f * sc_cert for f in u_3sat_base], ut_3sat_base * sc_cert,
            m_a=52, H_pow=Fraction(86, 100),
        )
        exp_var = res["C_fin_b"] * w_hi_iv.b / iv.sqrt(frac_iv(log2_s_lo)) + 3 * frac_iv(D_sat) / frac_iv(L_k)
        assert exp_var.b <= frac_iv(Fraction(987138, 1000000)).a
        assert res["C_fin_b"] <= frac_iv(Fraction(20996, 1000)).a
        assert res["a_max_ratio_b"] <= frac_iv(Fraction(442953, 1000000)).a
        worst_exp = max(worst_exp, exp_var.b)
        worst_C = max(worst_C, res["C_fin_b"])
        worst_a = max(worst_a, res["a_max_ratio_b"])
    print(f"  [WHOLE-CELL PASS] {len(cells)}/{len(cells)} contiguous cells on [28,000, 150,000]:")
    print(f"    C_fin <= {fmt_ceil_dec(worst_C, 5)} <= 20.996 | exp/var <= {fmt_ceil_dec(worst_exp, 6)} <= 0.987138 < 0.99 | a_max/log2(s) <= {fmt_ceil_dec(worst_a, 6)} <= 0.442953 < 0.45")
    verify_uniform_tail_w4_iv(150000)

    print("\n=== 5. EXHAUSTIVE S_3 TWIST-LOCKING & GALOIS mu_6 CUBE-LOCKING ===")
    verify_s3_twist_and_mu6_locking()

    print("\n=== 6. EXECUTABLE GLOBALLY FUSED SMALL-PRIME NTT S_3-TREE BTN (delta=1/2, nu0=0) ===")
    verify_global_fused_ntt_btn()

    print("\nALL UNIFIED CERTIFICATES PASSED WITH ZERO FAILURES.")


if __name__ == "__main__":
    main()
