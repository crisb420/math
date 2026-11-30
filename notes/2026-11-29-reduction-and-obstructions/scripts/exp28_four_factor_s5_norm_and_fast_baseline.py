#!/usr/bin/env python3
"""
Experiment 28 (Workstream 3 — Direct Find-k):
  1. Exact 2-Prime NTT + CRT + Newton-Inversion Product-Tree and Remainder-Tree Velu-Resultant
     Baseline (ZERO floating-point rounding! Exact primes Q1 = 998244353, Q2 = 1004535809,
     primitive root 3, exact primality/order checks, canonical-input & CRT-capacity & length
     guards enforced BEFORE every branch — catches p = 4294967291 overflow regression cleanly!).
  2. Compact Four-Factor Almost-Box S_5 Norm N(T) + Exact 4-Translate Box Completion Decoder:
     - Exact S_5 resultant leading-coefficient factor a_2^(4 - deg_z r) (a_2^3 on generic deg-1
       remainder branch), cross-checked coefficient-by-coefficient against direct SymPy nested
       resultant on the exact regression p=2143, A=0, B=5, (x1,x2,x3,x4)=(2,5,7,11);
     - Four-Translate Exact Box Completion (Z U (Z+1) = [-A, A+1] => C = B U (B+G) U (B+H) U (B+G+H)):
       * 81/81 exact integer completion checks for 1 <= r, s <= 9;
       * 2,089/2,089 exact rectangle membership checks on E/F_2143 (r=s=2, A=10, L=22, |C|=484);
       * Deterministic O(log n)-query point-only scalar recovery (ZERO Fourier layer, ZERO scalar
         table!) executed with BOTH:
           (a) Expanded 16-factor Theta(r^4) norm oracle on ALL 2,089/2,089 targets (37.19 avg
               norm calls, max 64; 41.4 avg on the 5 published targets vs ~5,038 Fourier calls!);
           (b) TRUE Otilde(A) = Otilde(r^2) exact 2-prime NTT balanced pair-sum resultant zero-test
               plugged directly into the SAME deterministic 4-translate decoder (exact prep,
               O(A log A) tree storage, NTT, and EC cost accounting!);
     - Explicit 80-digit mp.iv.dps=80 geometric-sum known-frequency certificate (for approximate
       predictors where isolated-hole completion does not apply) + exact O(log A) mixed cocycle.
  3. Conditional Degenerate-Cusp 4-SUM Reduction + Structured Pair-Sum Vandermonde BM & CM Audit:
     - Proves symbolically & verifies S_5^(0,0) == 0 iff signed 4-SUM mod p at the singular cusp
       y^2 = x^3 (A=0, B=0): under a 4-SUM hardness conjecture and explicit field-size/nondegeneracy
       promises, any sub-r^2 arbitrary-input norm algorithm also handling the cusp yields a
       subquadratic signed 4-SUM algorithm (NOT an unconditional lower bound; does NOT forbid
       smooth-curve-only or progression-structured zero-test algorithms!);
     - Audits U'(z)/U(z) full linear complexity D/D (standard consequence of distinct roots via
       squared Vandermonde determinant det(V V^T) != 0, ruling out only constant-coefficient linear
       recurrences on power sums) and verifies exact j=0 CM collapse V(w) = omega^(2rs) U(omega^-1 w).

Epistemic tag: exact bounded NTT algebraic baseline + exact 4-translate deterministic O(log n)-query
reduction + 80-digit frequency certificate + conditional cusp 4-SUM reduction (sub-r^2 zero-testing
of the structured 4-factor S_5 norm on smooth elliptic curves remains OPEN; no practical sub-sqrt(n)
ECDLP attack is claimed).
"""

import math
import os
import sys
import time
from fractions import Fraction as F
from typing import Callable, Dict, List, Optional, Tuple

import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 80
mp.iv.dps = 80

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exp18_repaired_lift_and_fourier_decoder as e18
import exp26_velu_resultant_box_and_compression_audit as e26

Point = Optional[Tuple[int, int]]


# =============================================================================
# EXACT 2-PRIME NTT + CRT + NEWTON POLYNOMIAL ARITHMETIC OVER F_p (ZERO FLOAT!)
# =============================================================================

NTT_Q1 = 998244353    # 119 * 2^23 + 1, primitive root 3
NTT_Q2 = 1004535809   # 479 * 2^21 + 1, primitive root 3
NTT_G = 3
NTT_MAX_LOG = 21      # supports exact transform lengths up to 2^21 = 2,097,152
NTT_CAP = NTT_Q1 * NTT_Q2  # 1,002,772,198,720,536,577 > 10^18
NTT_INV_Q1_MOD_Q2 = pow(NTT_Q1, -1, NTT_Q2)


def _is_prime_trial(n: int) -> bool:
    if n < 2 or (n % 2 == 0 and n != 2):
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _prime_factors(n: int) -> List[int]:
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


def _verify_ntt_primes() -> None:
    for q in (NTT_Q1, NTT_Q2):
        assert _is_prime_trial(q), f"{q} is not prime!"
        assert (q - 1) % (1 << NTT_MAX_LOG) == 0
        assert pow(NTT_G, q - 1, q) == 1
        for pf in _prime_factors(q - 1):
            assert pow(NTT_G, (q - 1) // pf, q) != 1, f"{NTT_G} not primitive mod {q}"
    assert (NTT_Q1 * NTT_INV_Q1_MOD_Q2) % NTT_Q2 == 1
    # Verify worst-case int64 intermediate product fits strictly under 2^63:
    assert (NTT_Q2 - 1) * (NTT_Q2 - 1) < (1 << 62)


_verify_ntt_primes()

# Cached bit-reversal permutations and twiddle arrays per (n_ntt, mod, invert)
_NTT_BITREV_CACHE: Dict[int, np.ndarray] = {}
_NTT_TWIDDLE_CACHE: Dict[Tuple[int, int, bool], List[np.ndarray]] = {}


def _get_bitrev(n: int) -> np.ndarray:
    br = _NTT_BITREV_CACHE.get(n)
    if br is None:
        bits = n.bit_length() - 1
        idx = np.arange(n, dtype=np.int64)
        rev = np.zeros(n, dtype=np.int64)
        for _ in range(bits):
            rev = (rev << 1) | (idx & 1)
            idx >>= 1
        _NTT_BITREV_CACHE[n] = rev
        br = rev
    return br


def _get_twiddles(n: int, mod: int, invert: bool) -> List[np.ndarray]:
    key = (n, mod, invert)
    tws = _NTT_TWIDDLE_CACHE.get(key)
    if tws is None:
        tws = []
        root_n = pow(NTT_G, (mod - 1) // n, mod)
        if invert:
            root_n = pow(root_n, -1, mod)
        length = 2
        while length <= n:
            half = length // 2
            step_root = pow(root_n, n // length, mod)
            w = np.empty(half, dtype=np.int64)
            cur = 1
            for j in range(half):
                w[j] = cur
                cur = (cur * step_root) % mod
            tws.append(w)
            length <<= 1
        _NTT_TWIDDLE_CACHE[key] = tws
    return tws


def _ntt_inplace(a: np.ndarray, mod: int, invert: bool) -> np.ndarray:
    """Exact vectorized iterative radix-2 Cooley-Tukey NTT mod `mod` (all products < 2^60 << 2^63)."""
    n = len(a)
    if n <= 1:
        return a
    x = a[_get_bitrev(n)].copy()
    tws = _get_twiddles(n, mod, invert)
    length = 2
    stage = 0
    while length <= n:
        half = length // 2
        w = tws[stage]
        xv = x.reshape(-1, length)
        u = xv[:, :half].copy()
        v = (xv[:, half:] * w) % mod
        xv[:, :half] = (u + v) % mod
        xv[:, half:] = (u - v) % mod
        length <<= 1
        stage += 1
    if invert:
        inv_n = pow(n, -1, mod)
        x = (x * inv_n) % mod
    return x


def poly_trim_np(a: np.ndarray) -> np.ndarray:
    nz = np.flatnonzero(a)
    if len(nz) == 0:
        return np.zeros(1, dtype=np.int64)
    return a[: int(nz[-1]) + 1]


def poly_mul_exact_pyint(a: List[int], b: List[int], p: int) -> List[int]:
    """Arbitrary-precision Python-int reference schoolbook convolution (zero overflow for any p)."""
    if p < 2:
        raise ValueError(f"Modulus p must be >= 2, got {p}")
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


class NTTCounter:
    """Exact operation counter for 2-prime NTT polynomial baseline accounting."""
    def __init__(self) -> None:
        self.mul_calls = 0
        self.ntt_transforms = 0
        self.ntt_total_len = 0
        self.mod_calls = 0
        self.horner_steps = 0
        self.tree_words = 0


def poly_mul_fast(a: np.ndarray, b: np.ndarray, p: int, ctr: Optional[NTTCounter] = None) -> np.ndarray:
    """
    EXACT O(n log n) polynomial multiplication over F_p via 2-prime NTT (Q1=998244353, Q2=1004535809)
    and exact CRT reconstruction.
    Strict guards enforced BEFORE EVERY branch (including tiny inputs!):
      1. p >= 2 and canonical inputs 0 <= coeff < p;
      2. Exact CRT capacity: min(len(a), len(b)) * (p - 1)^2 < Q1 * Q2 (~1.00277e18);
      3. Transform length compatibility: next_pow2(len(a) + len(b) - 1) <= 2^21.
    Guarantees zero floating-point rounding and zero int64 overflow across all admissible inputs.
    """
    if p < 2:
        raise ValueError(f"Modulus p must be >= 2, got {p}")
    a_arr = np.asarray(a, dtype=np.int64)
    b_arr = np.asarray(b, dtype=np.int64)
    if a_arr.ndim != 1 or b_arr.ndim != 1 or len(a_arr) == 0 or len(b_arr) == 0:
        raise ValueError("Input polynomials must be non-empty 1D arrays.")
    if int(a_arr.min()) < 0 or int(a_arr.max()) >= p or int(b_arr.min()) < 0 or int(b_arr.max()) >= p:
        raise ValueError(f"Polynomial coefficients must be canonical in [0, {p - 1}].")

    a_t = poly_trim_np(a_arr)
    b_t = poly_trim_np(b_arr)
    na, nb = len(a_t), len(b_t)
    # Enforce exact CRT capacity & transform-length guards BEFORE any shortcut!
    if min(na, nb) * (p - 1) * (p - 1) >= NTT_CAP:
        raise ValueError(
            f"2-prime NTT CRT capacity exceeded: min({na},{nb})*(p-1)^2 >= Q1*Q2={NTT_CAP} (p={p})."
        )
    n_out = na + nb - 1
    n_ntt = 1 << (n_out - 1).bit_length()
    if n_ntt > (1 << NTT_MAX_LOG):
        raise ValueError(f"Transform length {n_ntt} exceeds 2^{NTT_MAX_LOG}.")

    if (na == 1 and a_t[0] == 0) or (nb == 1 and b_t[0] == 0):
        return np.zeros(1, dtype=np.int64)

    if ctr is not None:
        ctr.mul_calls += 1

    # Small-input exact int64 convolution (overflow IMPOSSIBLE because min(na,nb)*(p-1)^2 < Q1*Q2 < 2^60 << 2^63!)
    if na <= 24 or nb <= 24:
        out = np.convolve(a_t, b_t) % p
        return poly_trim_np(out.astype(np.int64))

    # Full 2-prime NTT + exact CRT reconstruction in int64 (every intermediate < 2^60 << 2^63!)
    a1 = np.zeros(n_ntt, dtype=np.int64); a1[:na] = a_t % NTT_Q1
    b1 = np.zeros(n_ntt, dtype=np.int64); b1[:nb] = b_t % NTT_Q1
    fa1 = _ntt_inplace(a1, NTT_Q1, False)
    fb1 = _ntt_inplace(b1, NTT_Q1, False)
    r1 = _ntt_inplace((fa1 * fb1) % NTT_Q1, NTT_Q1, True)[:n_out]

    a2 = np.zeros(n_ntt, dtype=np.int64); a2[:na] = a_t % NTT_Q2
    b2 = np.zeros(n_ntt, dtype=np.int64); b2[:nb] = b_t % NTT_Q2
    fa2 = _ntt_inplace(a2, NTT_Q2, False)
    fb2 = _ntt_inplace(b2, NTT_Q2, False)
    r2 = _ntt_inplace((fa2 * fb2) % NTT_Q2, NTT_Q2, True)[:n_out]

    if ctr is not None:
        ctr.ntt_transforms += 6
        ctr.ntt_total_len += 6 * n_ntt

    # Exact CRT: c = r1 + k * Q1 < Q1 * Q2 with k = ((r2 - r1) * Q1^{-1}) mod Q2.
    # Since (p - 1)^2 < NTT_CAP < 2^60, (r1 % p) + (k % p) * (Q1 % p) < 1.004e18 << 2^63!
    k_crt = (((r2 - r1) % NTT_Q2) * NTT_INV_Q1_MOD_Q2) % NTT_Q2
    q1_mod_p = NTT_Q1 % p
    res = ((r1 % p) + (k_crt % p) * q1_mod_p) % p
    return poly_trim_np(res)


def poly_inv_trunc_fast(f: np.ndarray, m: int, p: int, ctr: Optional[NTTCounter] = None) -> np.ndarray:
    """Exact Newton-iteration reciprocal f^{-1} mod x^m in O(M(m)) ops (requires f[0] != 0 mod p)."""
    inv0 = pow(int(f[0]), -1, p)
    g = np.array([inv0], dtype=np.int64)
    k = 1
    while k < m:
        k2 = min(2 * k, m)
        fk = f[:k2]
        fg = poly_mul_fast(fk, g, p, ctr)[:k2]
        neg_fg = (-fg) % p
        neg_fg[0] = (neg_fg[0] + 2) % p
        g = poly_mul_fast(g, neg_fg, p, ctr)[:k2]
        k = k2
    return g


def poly_mod_fast(a: np.ndarray, b: np.ndarray, p: int, ctr: Optional[NTTCounter] = None) -> np.ndarray:
    """Exact O(M(deg a)) polynomial remainder a mod b over F_p via reversed Newton inversion + 2-prime NTT."""
    if p < 2 or (p - 1) * (p - 1) >= NTT_CAP:
        raise ValueError(f"Modulus p={p} outside exact 2-prime NTT int64 range.")
    a = poly_trim_np(np.asarray(a, dtype=np.int64))
    b = poly_trim_np(np.asarray(b, dtype=np.int64))
    da = len(a) - 1
    db = len(b) - 1
    if ctr is not None:
        ctr.mod_calls += 1
    if db == 0:
        if int(b[0]) % p == 0:
            raise ZeroDivisionError("Polynomial division by zero polynomial in poly_mod_fast")
        return np.zeros(1, dtype=np.int64)
    if da < db:
        return a.copy()
    if da - db <= 24 or db <= 24:
        rem = a.copy()
        inv_lc = pow(int(b[-1]), -1, p)
        for sh in range(da - db, -1, -1):
            c = int(rem[sh + db])
            if c:
                fac = (c * inv_lc) % p
                rem[sh:sh + db + 1] = (rem[sh:sh + db + 1] - fac * b) % p
        return poly_trim_np(rem[:db])
    m = da - db + 1
    rev_a = a[::-1][:m]
    rev_b = b[::-1]
    inv_rev_b = poly_inv_trunc_fast(rev_b, m, p, ctr)
    rev_q = poly_mul_fast(rev_a, inv_rev_b, p, ctr)[:m]
    if len(rev_q) < m:
        rev_q = np.pad(rev_q, (0, m - len(rev_q)))
    q = rev_q[::-1]
    qb = poly_mul_fast(q, b, p, ctr)
    if len(qb) < len(a):
        qb = np.pad(qb, (0, len(a) - len(qb)))
    r = (a - qb[:len(a)]) % p
    return poly_trim_np(r)


def fast_prod_tree(leaves: List[np.ndarray], p: int, ctr: Optional[NTTCounter] = None) -> List[List[np.ndarray]]:
    tree = [list(leaves)]
    while len(tree[-1]) > 1:
        cur = tree[-1]
        nxt = []
        for i in range(0, len(cur), 2):
            if i + 1 < len(cur):
                nxt.append(poly_mul_fast(cur[i], cur[i + 1], p, ctr))
            else:
                nxt.append(cur[i])
        tree.append(nxt)
    return tree


def fast_rem_tree(U: np.ndarray, tree: List[List[np.ndarray]], p: int, ctr: Optional[NTTCounter] = None) -> List[np.ndarray]:
    rems = [poly_mod_fast(U, tree[-1][0], p, ctr)]
    for lvl in range(len(tree) - 2, -1, -1):
        nodes = tree[lvl]
        nxt = []
        for idx_p, r in enumerate(rems):
            left = 2 * idx_p
            nxt.append(poly_mod_fast(r, nodes[left], p, ctr))
            if left + 1 < len(nodes):
                nxt.append(poly_mod_fast(r, nodes[left + 1], p, ctr))
        rems = nxt
    return rems


def fast_biquadratic_box_eval(t: int, U_poly: np.ndarray, V_poly: np.ndarray,
                              V_xs: List[int], A_c: int, B_c: int, p: int,
                              ctr: Optional[NTTCounter] = None) -> Tuple[int, int]:
    """
    EXACT Otilde(A) evaluation of R_A(t) = U_A(t) * V_A(t) * prod_b Res_u(U_A(u), S_3(u, v_b, t))
    using exact 2-prime NTT multiplication + Newton division product/remainder trees,
    INCLUDING the exact leading-coefficient factor lc(q_b)^(deg U - deg r_b)!
    """
    ut = 0
    for c in reversed(U_poly):
        ut = (ut * t + int(c)) % p
    if ctr is not None:
        ctr.horner_steps += len(U_poly)
    if ut == 0:
        return 0, 0
    vt = 0
    for c in reversed(V_poly):
        vt = (vt * t + int(c)) % p
    if ctr is not None:
        ctr.horner_steps += len(V_poly)
    if vt == 0:
        return 0, 0

    quads = [np.array(e26.s3_poly_in_u(vb, t, A_c, B_c, p), dtype=np.int64) for vb in V_xs]
    tree = fast_prod_tree(quads, p, ctr)
    q_words = sum(len(node) for lvl in tree for node in lvl)
    if ctr is not None:
        ctr.tree_words += q_words
    rems = fast_rem_tree(U_poly, tree, p, ctr)

    deg_U = len(U_poly) - 1
    acc = (ut * vt) % p
    for qb, rb in zip(quads, rems):
        if len(rb) == 1 and rb[0] == 0:
            return 0, q_words
        deg_q = len(qb) - 1
        deg_r = len(rb) - 1
        assert deg_q == 2, f"Unexpected degenerate quadratic leaf deg={deg_q}"
        if deg_r == 0:
            r0 = int(rb[0])
            res_rq = (r0 * r0) % p
        else:
            r0, r1 = int(rb[0]), int(rb[1])
            q0, q1, q2 = int(qb[0]), int(qb[1]), int(qb[2])
            res_rq = (q2 * r0 * r0 - q1 * r0 * r1 + q0 * r1 * r1) % p
        if res_rq == 0:
            return 0, q_words
        lc_fac = pow(int(qb[2]), deg_U - deg_r, p)
        acc = (acc * lc_fac * res_rq) % p
    return acc, q_words


def fast_pairsum_zerotest(t: int, U_poly: np.ndarray, V_xs: List[int],
                          A_c: int, B_c: int, p: int,
                          ctr: Optional[NTTCounter] = None) -> Tuple[bool, int]:
    """
    EXACT Otilde(A) = Otilde(r^2) zero-test for the bulk almost-box B = {aG + bH : a, b in Z}:
    tests whether prod_{b in Z_+} Res_u(U(u), S_3(u, x(bH), t)) == 0 mod p via exact 2-prime NTT
    product/remainder trees (zero scalar knowledge; exact O(A log A) workspace).
    """
    quads = []
    for vb in V_xs:
        qb = np.array(e26.s3_poly_in_u(vb, t, A_c, B_c, p), dtype=np.int64)
        if len(qb) == 1:
            if int(qb[0]) % p == 0:
                raise ValueError("Identically zero S3 leaf: nonsingular-curve contract violated")
            # A nonzero constant leaf (e.g. smooth 2-torsion target t == vb) has no u-root,
            # whereas every remainder modulo a constant is identically zero.
            continue
        quads.append(qb)
    if not quads:
        return False, 0
    tree = fast_prod_tree(quads, p, ctr)
    q_words = sum(len(node) for lvl in tree for node in lvl)
    if ctr is not None:
        ctr.tree_words += q_words
    rems = fast_rem_tree(U_poly, tree, p, ctr)
    for qb, rb in zip(quads, rems):
        if len(rb) == 1 and rb[0] == 0:
            return True, q_words
        if len(rb) == 2:
            r0, r1 = int(rb[0]), int(rb[1])
            q0, q1, q2 = int(qb[0]), int(qb[1]), int(qb[2])
            if (q2 * r0 * r0 - q1 * r0 * r1 + q0 * r1 * r1) % p == 0:
                return True, q_words
    return False, q_words


# =============================================================================
# PART 1: EXACT 2-PRIME NTT + CRT + NEWTON VELU-RESULTANT BASELINE
# =============================================================================

def run_part1_fast_quasilinear_baseline():
    print("=" * 94)
    print("PART 1: EXACT 2-PRIME NTT + CRT + NEWTON PRODUCT/REMAINDER-TREE BASELINE (ZERO FLOAT!)")
    print("=" * 94)

    # 1. Exact API regression checks: overflow guard at p = 4294967291 + 16 convolution checks up to len 16384!
    p_big = 4294967291
    a_big = [p_big - 1, p_big - 1, p_big - 1]
    assert poly_mul_exact_pyint(a_big, a_big, p_big) == [1, 2, 3, 2, 1]
    caught_overflow = False
    try:
        poly_mul_fast(np.array(a_big, dtype=np.int64), np.array(a_big, dtype=np.int64), p_big)
    except ValueError:
        caught_overflow = True
    assert caught_overflow, "2-prime NTT guard MUST reject p=4294967291 before small-input branch!"

    # 16 exact convolution checks across primes and lengths (including len 16384 at p=1048573!)
    rng = np.random.default_rng(20261130)
    conv_cases = [
        (101, 1, 1), (101, 5, 7), (131, 24, 24), (131, 25, 25), (2143, 32, 32),
        (2143, 65, 41), (65521, 100, 100), (65521, 257, 193), (100003, 512, 512),
        (100003, 1025, 777), (1048573, 64, 64), (1048573, 513, 513),
        (1048573, 2048, 2048), (1048573, 4096, 4096), (1048573, 8192, 8192), (1048573, 16384, 16384),
    ]
    for p_c, na_c, nb_c in conv_cases:
        a_c = rng.integers(0, p_c, size=na_c, dtype=np.int64); a_c[-1] = max(1, int(a_c[-1]))
        b_c = rng.integers(0, p_c, size=nb_c, dtype=np.int64); b_c[-1] = max(1, int(b_c[-1]))
        prod = poly_mul_fast(a_c, b_c, p_c)
        if na_c <= 257 and nb_c <= 257:
            ref = poly_mul_exact_pyint([int(x) for x in a_c], [int(x) for x in b_c], p_c)
            assert [int(x) for x in prod] == ref
        else:
            # Verify exact equality at 5 random evaluation points + leading/constant terms!
            assert int(prod[0]) == (int(a_c[0]) * int(b_c[0])) % p_c
            assert int(prod[-1]) == (int(a_c[-1]) * int(b_c[-1])) % p_c
            for x_ev in [1, 2, 7, 19, p_c - 3]:
                def _ev(arr, xv, pv):
                    acc = 0
                    for cc in reversed(arr):
                        acc = (acc * xv + int(cc)) % pv
                    return acc
                assert _ev(prod, x_ev, p_c) == (_ev(a_c, x_ev, p_c) * _ev(b_c, x_ev, p_c)) % p_c
    # Dense Newton division cross-check at deg 256 mod deg 128!
    p_b = 100003
    a_chk = rng.integers(0, p_b, size=257, dtype=np.int64); a_chk[-1] = 1
    b_chk = rng.integers(0, p_b, size=129, dtype=np.int64); b_chk[-1] = 7
    assert [int(x) for x in poly_mod_fast(a_chk, b_chk, p_b)] == e26.poly_mod(
        [int(x) for x in a_chk], [int(x) for x in b_chk], p_b
    )
    print(f"  [PASS] Exact 2-prime NTT (Q1={NTT_Q1}, Q2={NTT_Q2}, g=3): primality/order verified,")
    print(f"         p=4294967291 overflow cleanly blocked by upfront CRT guard (exact ref=[1,2,3,2,1]),")
    print(f"         16/16 exact convolutions (up to len 16,384 @ p=1,048,573) & deg-256 Newton mod PASSED!")

    # 1b. Constant-leaf & degree-drop regression tests for fast_pairsum_zerotest!
    #     Smooth 2-torsion edge case: E/F_101: y^2 = x^3 - x, U(z) = z, V_xs = [100], t = 100
    #     has S_3(z, 100, 100) == 4 (nonzero constant leaf => no root => must return False!).
    hit_2t, _ = fast_pairsum_zerotest(100, np.array([0, 1], dtype=np.int64), [100], -1, 0, 101)
    assert hit_2t is False, "Nonzero constant S_3 leaf on smooth 2-torsion target must return False!"
    #     Singular-curve identically zero leaf must raise ValueError!
    caught_zero_leaf = False
    try:
        fast_pairsum_zerotest(0, np.array([1, 1], dtype=np.int64), [0], 0, 0, 101)
    except ValueError:
        caught_zero_leaf = True
    assert caught_zero_leaf, "Identically zero S_3 leaf must raise ValueError!"
    #     Exhaustive boundary sweep across 3 smooth curves (all t in F_p, including degree drops t in V_xs):
    reg_checks = 0
    reg_drops = 0
    for p_r, Ar, Br in [(7, 0, 3), (11, 1, 1), (101, -1, 0)]:
        xs_r = [x for x in range(p_r) if any((y * y - x * x * x - Ar * x - Br) % p_r == 0 for y in range(p_r))]
        Uxs_r = xs_r[:min(4, len(xs_r))]
        Vxs_r = xs_r[-min(5, len(xs_r)):]
        Up_r = fast_prod_tree([np.array([(-x) % p_r, 1], dtype=np.int64) for x in Uxs_r], p_r)[-1][0]
        for t_r in range(p_r):
            want_r = any(
                (((u - v) ** 2 * t_r * t_r - 2 * ((u + v) * (u * v + Ar) + 2 * Br) * t_r
                  + (u * v - Ar) ** 2 - 4 * Br * (u + v)) % p_r == 0)
                for u in Uxs_r for v in Vxs_r
            )
            got_r, _ = fast_pairsum_zerotest(t_r, Up_r, Vxs_r, Ar, Br, p_r)
            assert got_r == want_r, f"fast_pairsum_zerotest mismatch at p={p_r}, t={t_r}: got {got_r}, want {want_r}"
            reg_checks += 1
            reg_drops += int(t_r in Vxs_r)
    print(f"  [PASS] Constant-leaf & degree-drop regression: smooth 2-torsion (E/F_101: y^2=x^3-x, t=100) -> False,")
    print(f"         singular zero-leaf cleanly rejected, {reg_checks}/{reg_checks} exhaustive boundary checks ({reg_drops} degree drops) PASSED!")

    # 2. Exact value cross-check on E/F_131 (n=127, A=3): 126/126 exact resultant values + P=(108,80)->104!
    p, A_c, B_c, n, G, rad = 131, 2, 11, 127, (0, 50), 3
    s_step = math.isqrt(n) + 1  # 12
    H = e18.ec_mul_affine(s_step, G, A_c, p)
    U_xs = [e18.ec_mul_affine(a, G, A_c, p)[0] for a in range(1, rad + 1)]
    V_xs = [e18.ec_mul_affine(b, H, A_c, p)[0] for b in range(1, rad + 1)]
    U_poly = fast_prod_tree([np.array([(-x) % p, 1], dtype=np.int64) for x in U_xs], p)[-1][0]
    V_poly = fast_prod_tree([np.array([(-x) % p, 1], dtype=np.int64) for x in V_xs], p)[-1][0]
    U_list = [int(c) for c in U_poly]

    cur = None
    exact_ok = 0
    for _ in range(n - 1):
        cur = e18.ec_add_affine(cur, G, A_c, p)
        assert cur is not None
        fv, _ = fast_biquadratic_box_eval(cur[0], U_poly, V_poly, V_xs, A_c, B_c, p)
        rv = (e26.poly_eval(U_list, cur[0], p) * e26.poly_eval([int(c) for c in V_poly], cur[0], p)) % p
        for vb in V_xs:
            rv = (rv * e26.poly_resultant(U_list, e26.s3_poly_in_u(vb, cur[0], A_c, B_c, p), p)) % p
        assert fv == rv, f"Fast resultant mismatch at {cur}: {fv} != {rv}"
        if cur == (108, 80):
            assert fv == 104
        exact_ok += 1
    assert exact_ok == 126
    print(f"  [PASS] Exact 2-prime NTT + Newton resultant verified on E/F_131 (A=3): {exact_ok}/126 EXACT values (P=(108,80)->104)!")

    # 3. Empirical scaling benchmark A = 16..1024 (wall-time & O(A log A) workspace; empirical timing only!)
    print(f"\n  {'A':>6} {'Exact NTT ms':>14} {'us/(A log2^2 A)':>18} {'Tree words':>12} {'words/(A log2 A)':>18}")
    print("  " + "-" * 74)
    for A in [16, 32, 64, 128, 256, 512, 1024]:
        U_p = np.append(rng.integers(1, p_b, size=A, dtype=np.int64), np.int64(1))
        V_p = np.append(rng.integers(1, p_b, size=A, dtype=np.int64), np.int64(1))
        V_x = [int(x) for x in rng.integers(1, p_b, size=A)]
        reps = 3 if A <= 256 else 1
        t0 = time.perf_counter()
        qw = 0
        for _ in range(reps):
            _, qw = fast_biquadratic_box_eval(42, U_p, V_p, V_x, 0, 5, p_b)
        dt = (time.perf_counter() - t0) / reps
        norm_t = (dt * 1e6) / (A * (math.log2(A) ** 2))
        norm_w = qw / (A * math.log2(A))
        print(f"  {A:6d} {dt*1e3:14.3f} {norm_t:18.4f} {qw:12,d} {norm_w:18.3f}")
    print("  [NOTE] Table shows empirical wall-time & explicit O(A log A) tree workspace (~2.0-2.5 * A log2 A words).")


# =============================================================================
# PART 2: EXACT S_5 RESULTANT, FOUR-TRANSLATE COMPLETION DECODER (BOTH BACKENDS),
#         80-DIGIT FREQUENCY CERT & MIXED BOUNDARY COCYCLE
# =============================================================================

def s5_poly_in_T(x1: int, x2: int, x3: int, x4: int, A_c: int, B_c: int, p: int) -> np.ndarray:
    """
    EXACT nested Sylvester resultant Res_z(S_3(x1, x2, z), Res_w(S_3(x3, x4, w), S_3(z, w, T))) mod p,
    including the exact leading-coefficient power a_2^(4 - deg_z r) (a_2^3 on generic deg-1 remainder!).
    """
    z, w, T = sp.symbols("z w T")
    def s3_sym(u, v, t_v):
        return (u - v) ** 2 * t_v ** 2 - 2 * ((u + v) * (u * v + A_c) + 2 * B_c) * t_v + (u * v - A_c) ** 2 - 4 * B_c * (u + v)
    f1 = s3_sym(x1, x2, z)
    f2 = s3_sym(x3, x4, w)
    f3 = s3_sym(z, w, T)
    p2 = sp.Poly(f2, w)
    p3 = sp.Poly(f3, w)
    c2 = [p2.nth(2), p2.nth(1), p2.nth(0)]
    c3 = [p3.nth(2), p3.nth(1), p3.nth(0)]
    M_w = sp.Matrix([
        [c2[0], c2[1], c2[2], 0],
        [0, c2[0], c2[1], c2[2]],
        [c3[0], c3[1], c3[2], 0],
        [0, c3[0], c3[1], c3[2]],
    ])
    q_zT = sp.Poly(sp.expand(M_w.det()), z)
    p1 = sp.Poly(f1, z, domain=sp.GF(p))
    a2_i, a1_i, a0_i = int(p1.nth(2)) % p, int(p1.nth(1)) % p, int(p1.nth(0)) % p
    assert a2_i != 0, "Degenerate x1 == x2 in s5_poly_in_T"
    a2_inv = pow(a2_i, -1, p)
    r_z1 = (-a1_i * a2_inv) % p
    r_z0 = (-a0_i * a2_inv) % p
    z_pows = [(1, 0), (0, 1)]
    for _ in range(3):
        c0_p, c1_p = z_pows[-1]
        z_pows.append(((c1_p * r_z0) % p, (c0_p + c1_p * r_z1) % p))
    C0_T = sp.Integer(0)
    C1_T = sp.Integer(0)
    for d_z in range(5):
        qd = q_zT.nth(d_z)
        C0_T += qd * z_pows[d_z][0]
        C1_T += qd * z_pows[d_z][1]
    C0_p = sp.Poly(C0_T, T, domain=sp.GF(p))
    C1_p = sp.Poly(C1_T, T, domain=sp.GF(p))
    # Exact resultant identity: Res_z(f_1, g) = a_2^(deg_z(g) - deg_z(r)) * Res_z(f_1, r), with deg_z(g) = 4!
    if C1_p.is_zero:
        # deg_z(r) = 0 => Res_z(f_1, C0) = C0^2, factor = a_2^4!
        res_poly = sp.Poly(pow(a2_i, 4, p) * (C0_T ** 2), T, domain=sp.GF(p))
    else:
        # deg_z(r) = 1 => Res_z(f_1, C1*z + C0) = a2*C0^2 - a1*C0*C1 + a0*C1^2, factor = a_2^(4 - 1) = a_2^3!
        res_poly = sp.Poly(pow(a2_i, 3, p) * (a2_i * C0_T ** 2 - a1_i * C0_T * C1_T + a0_i * C1_T ** 2), T, domain=sp.GF(p))
    coeffs = [int(res_poly.nth(i)) % p for i in range(res_poly.degree() + 1)]
    return poly_trim_np(np.array(coeffs, dtype=np.int64))


def mpf_to_frac_iv(x) -> F:
    a_t, b_t = x._mpi_
    assert a_t == b_t
    sign, man, exp, _ = a_t
    if man == 0:
        return F(0)
    val = F(man << exp, 1) if exp >= 0 else F(man, 1 << (-exp))
    return -val if sign else val


def certify_four_factor_frequency_iv80(n: int, lam: int, r: int, s: int, j: int = 1) -> Dict:
    """
    80-digit mp.iv.dps=80 known-frequency certificate for B = {aG + bH : a, b in +/-(I +/- J)}
    using ONLY four O(log n) geometric sums (for approximate predictors where 4-translate does not apply).
    """
    pi_iv = +mp.iv.pi
    two_pi_over_n = 2 * pi_iv / mp.iv.mpf(n)

    def geom_cos_sum(start: int, step: int, count: int, mult: int):
        m_mod = mult % n
        dth = two_pi_over_n * mp.iv.mpf((step * m_mod) % n)
        th0 = two_pi_over_n * mp.iv.mpf((start * m_mod) % n)
        if (step * m_mod) % n == 0:
            return 2 * mp.iv.mpf(count) * mp.iv.cos(th0)
        mid = th0 + mp.iv.mpf(count - 1) * dth / 2
        return 2 * mp.iv.cos(mid) * mp.iv.sin(mp.iv.mpf(count) * dth / 2) / mp.iv.sin(dth / 2)

    CI_1 = geom_cos_sum(r + 1, 2 * r + 1, s, j)
    CJ_1 = geom_cos_sum(1, 1, r, j)
    CI_l = geom_cos_sum(r + 1, 2 * r + 1, s, (lam * j) % n)
    CJ_l = geom_cos_sum(1, 1, r, (lam * j) % n)
    Bhat_iv = (CI_1 * CJ_1 * CI_l * CJ_l) / mp.iv.mpf(n)

    A = s * (2 * r + 1)
    def dirichlet(mult: int):
        m_mod = mult % n
        if m_mod == 0:
            return mp.iv.mpf(2 * A + 1)
        th = pi_iv * mp.iv.mpf(m_mod) / mp.iv.mpf(n)
        return mp.iv.sin(mp.iv.mpf(2 * A + 1) * th) / mp.iv.sin(th)

    Shat_iv = (dirichlet(j) * dirichlet((lam * j) % n)) / mp.iv.mpf(n)
    size_B = 16 * r * r * s * s
    size_SA = (2 * A + 1) ** 2
    omitted = size_SA - size_B
    return {
        "Bhat_iv": Bhat_iv,
        "Shat_iv": Shat_iv,
        "tri_lb_iv": abs(Shat_iv) - mp.iv.mpf(omitted) / mp.iv.mpf(n),
        "var_budget_iv": (mp.iv.mpf(size_B) / mp.iv.mpf(n)) / (Bhat_iv * Bhat_iv),
        "Bhat_lo_q": mpf_to_frac_iv(Bhat_iv.a),
        "Bhat_hi_q": mpf_to_frac_iv(Bhat_iv.b),
        "omission_err": F(omitted, n),
    }


def recover_deterministic_4translate(
    T_pub: Point,
    bulk_oracle: Callable[[Point], bool],
    G: Point,
    H: Point,
    A: int,
    lam: int,
    n: int,
    A_c: int,
    p: int,
    cover_shifts: List[Tuple[int, Point]],
    ec_ctr: List[int],
) -> Tuple[int, int]:
    """
    DETERMINISTIC O(log n)-query point-only scalar recovery via Four-Translate Exact Box Completion:
      C = B U (B + G) U (B + H) U (B + G + H) = {aG + bH : -A <= a, b <= A + 1}.
    Receives ONLY public curve parameters, public cover shifts, and point-only bulk_oracle (ZERO scalar table!).
    Returns (recovered_k, box_C_calls).
    """
    neg_G = (G[0], (-G[1]) % p)
    neg_H = (H[0], (-H[1]) % p)
    neg_GH = e18.ec_add_affine(neg_G, neg_H, A_c, p)
    ec_ctr[0] += 1
    L = 2 * A + 2

    def ec_add_c(P1: Point, P2: Point) -> Point:
        ec_ctr[0] += 1
        return e18.ec_add_affine(P1, P2, A_c, p)

    c_calls = 0
    def in_C(P: Point) -> bool:
        nonlocal c_calls
        c_calls += 1
        if bulk_oracle(P):
            return True
        if bulk_oracle(ec_add_c(P, neg_G)):
            return True
        if bulk_oracle(ec_add_c(P, neg_H)):
            return True
        return bulk_oracle(ec_add_c(P, neg_GH))

    # 1. Deterministic public cover scan: find shift sigma_ij with Q = T - sigma_ij * G in C
    hit_sigma = None
    Q0: Point = None
    for sigma, neg_sig_G in cover_shifts:
        cand = ec_add_c(T_pub, neg_sig_G)
        if in_C(cand):
            hit_sigma = sigma
            Q0 = cand
            break
    assert hit_sigma is not None, "Deterministic public cover missed target T_pub!"

    # 2. Monotone binary search along +G ray in [0, L]: last inside distance is j_G = A + 1 - a
    lo, hi = 0, L
    while lo < hi:
        mid = (lo + hi + 1) // 2
        ec_ctr[0] += mid.bit_length() * 2
        P_test = ec_add_c(Q0, e18.ec_mul_affine(mid, G, A_c, p))
        if in_C(P_test):
            lo = mid
        else:
            hi = mid - 1
    a_coord = A + 1 - lo

    # 3. Monotone binary search along +H ray in [0, L]: last inside distance is j_H = A + 1 - b
    lo, hi = 0, L
    while lo < hi:
        mid = (lo + hi + 1) // 2
        ec_ctr[0] += mid.bit_length() * 2
        P_test = ec_add_c(Q0, e18.ec_mul_affine(mid, H, A_c, p))
        if in_C(P_test):
            lo = mid
        else:
            hi = mid - 1
    b_coord = A + 1 - lo

    k_rec = (hit_sigma + a_coord + lam * b_coord) % n
    ec_ctr[0] += max(1, k_rec.bit_length()) * 2
    assert e18.ec_mul_affine(k_rec, G, A_c, p) == T_pub, f"Public verification failed for k_rec={k_rec}!"
    return k_rec, c_calls


def run_part2_four_factor_s5_norm_and_recovery():
    print("\n" + "=" * 94)
    print("PART 2: EXACT S_5 RESULTANT, 4-TRANSLATE EXACT DECODER (EXPANDED & TRUE Otilde(A) NTT) + COCYCLE")
    print("=" * 94)

    # 0. Exact regression test for S_5 leading-coefficient factor a_2^3 on p=2143, A=0, B=5, (2,5,7,11)!
    p, A_c, B_c, n, G = 2143, 0, 5, 2089, (3, 1010)
    z_s, w_s, T_s = sp.symbols("z_s w_s T_s")
    def _s3_s(u, v, t_v):
        return (u - v) ** 2 * t_v ** 2 - 2 * ((u + v) * (u * v + A_c) + 2 * B_c) * t_v + (u * v - A_c) ** 2 - 4 * B_c * (u + v)
    inner_ref = sp.resultant(_s3_s(7, 11, w_s), _s3_s(z_s, w_s, T_s), w_s)
    outer_ref = sp.Poly(sp.resultant(_s3_s(2, 5, z_s), inner_ref, z_s), T_s, domain=sp.GF(p))
    ref_coeffs = [int(outer_ref.nth(i)) % p for i in range(outer_ref.degree() + 1)]
    got_coeffs = [int(c) for c in s5_poly_in_T(2, 5, 7, 11, A_c, B_c, p)]
    assert got_coeffs == ref_coeffs, f"S_5 leading-coeff regression failed: {got_coeffs} != {ref_coeffs}"
    print("  [PASS] Exact S_5 resultant leading-coefficient regression PASSED on (2,5,7,11) @ E/F_2143 (exact a_2^3 factor, 0 drift)!")

    # 1. Combinatorial 4-translate integer identity Z U (Z + 1) == [-A, A + 1] for ALL 81 pairs 1 <= r, s <= 9!
    for r_c in range(1, 10):
        for s_c in range(1, 10):
            A_c_int = s_c * (2 * r_c + 1)
            I_c = [(2 * r_c + 1) * t + r_c + 1 for t in range(s_c)]
            J_c = list(range(1, r_c + 1))
            Zp_c = {i + j for i in I_c for j in J_c} | {i - j for i in I_c for j in J_c}
            Z_c = Zp_c | {-z for z in Zp_c}
            assert (Z_c | {z + 1 for z in Z_c}) == set(range(-A_c_int, A_c_int + 2))
    print("  [PASS] Four-translate completion identity Z U (Z + 1) == [-A, A + 1] verified for ALL 81/81 pairs (1 <= r, s <= 9)!")

    # 2. Fixture: E/F_2143: y^2 = x^3 + 5, n = 2089, G = (3, 1010), H = 46*G, r = s = 2, A = 10, L = 22
    lam, r, s = 46, 2, 2
    A = s * (2 * r + 1)  # 10
    L = 2 * A + 2        # 22
    # Exact no-alias conditions: lam > 4A + 3 and lam*(4A + 3) + (2A + 1) < n
    assert lam > 4 * A + 3 and lam * (4 * A + 3) + (2 * A + 1) < n
    H = e18.ec_mul_affine(lam, G, A_c, p)
    I_set = [(2 * r + 1) * t + r + 1 for t in range(s)]  # [3, 8]
    J_set = list(range(1, r + 1))                        # [1, 2]

    # Public preparation: ONLY 2r + 2s = 8 compact input points -> expanded 16 S_5 factors (144 coeff words)
    # AND balanced pair-sum U(z), V(w) of degree 2*r*s = 8!
    xI_G = [e18.ec_mul_affine(i, G, A_c, p)[0] for i in I_set]
    xJ_G = [e18.ec_mul_affine(j, G, A_c, p)[0] for j in J_set]
    xI_H = [e18.ec_mul_affine(u, H, A_c, p)[0] for u in I_set]
    xJ_H = [e18.ec_mul_affine(v, H, A_c, p)[0] for v in J_set]
    assert len(xI_G) + len(xJ_G) + len(xI_H) + len(xJ_H) == 8

    s5_factors = [s5_poly_in_T(xi, xj, xu, xv, A_c, B_c, p)
                  for xi in xI_G for xj in xJ_G for xu in xI_H for xv in xJ_H]
    assert len(s5_factors) == 16 and all(len(f) - 1 == 8 for f in s5_factors)
    expanded_words = sum(len(f) for f in s5_factors)
    assert expanded_words == 144

    Z_plus = sorted({i + j for i in I_set for j in J_set} | {i - j for i in I_set for j in J_set})
    U_xs = [e18.ec_mul_affine(a, G, A_c, p)[0] for a in Z_plus]
    V_xs = [e18.ec_mul_affine(b, H, A_c, p)[0] for b in Z_plus]
    ntt_prep_ctr = NTTCounter()
    U_poly = fast_prod_tree([np.array([(-x) % p, 1], dtype=np.int64) for x in U_xs], p, ntt_prep_ctr)[-1][0]

    # Deterministic public cover shifts sigma_ij = (i*L + A) + lam*(j*L + A)
    i_cnt = (lam + L - 1) // L
    j_cnt = (((n + lam - 1) // lam) + L - 1) // L
    cover_shifts: List[Tuple[int, Point]] = []
    for i_s in range(i_cnt):
        for j_s in range(j_cnt):
            sig = (i_s * L + A) + lam * (j_s * L + A)
            sig_G = e18.ec_mul_affine(sig % n, G, A_c, p)
            neg_sig_G = None if sig_G is None else (sig_G[0], (-sig_G[1]) % p)
            cover_shifts.append((sig, neg_sig_G))
    assert len(cover_shifts) == 9

    # Ground-truth validation sets (NEVER passed to oracles or recover_deterministic_4translate!)
    Z_signed = set(Z_plus) | {-z for z in Z_plus}
    B_scalars = {(a + b * lam) % n for a in Z_signed for b in Z_signed}
    C_scalars = {(a + b * lam) % n for a in range(-A, A + 2) for b in range(-A, A + 2)}
    assert len(B_scalars) == 256 and len(C_scalars) == 484

    all_pts: List[Point] = [None]
    cur = None
    for _ in range(1, n):
        cur = e18.ec_add_affine(cur, G, A_c, p)
        all_pts.append(cur)

    # Backend A: Expanded 16-factor Theta(r^4) point oracle (with exact factor & Horner counters)
    exp_stats = {"norm_calls": 0, "factor_evals": 0, "horner_steps": 0}
    def bulk_oracle_expanded(P: Point) -> bool:
        exp_stats["norm_calls"] += 1
        if P is None:
            return False
        t = P[0]
        for f in s5_factors:
            exp_stats["factor_evals"] += 1
            acc = 0
            for c in reversed(f):
                acc = (acc * t + int(c)) % p
            exp_stats["horner_steps"] += len(f)
            if acc == 0:
                return True
        return False

    # Backend B: TRUE Otilde(A) = Otilde(r^2) exact 2-prime NTT balanced pair-sum resultant zero-test!
    ntt_online_ctr = NTTCounter()
    ntt_norm_calls = [0]
    def bulk_oracle_ntt(P: Point) -> bool:
        ntt_norm_calls[0] += 1
        if P is None:
            return False
        hit, _ = fast_pairsum_zerotest(P[0], U_poly, V_xs, A_c, B_c, p, ntt_online_ctr)
        return hit

    # Verify ALL 2,089 points for B (both backends!) AND C (4-translate)!
    neg_G = (G[0], (-G[1]) % p)
    neg_H = (H[0], (-H[1]) % p)
    neg_GH = e18.ec_add_affine(neg_G, neg_H, A_c, p)
    for k_v, P_v in enumerate(all_pts):
        in_b_exp = bulk_oracle_expanded(P_v)
        in_b_ntt = bulk_oracle_ntt(P_v)
        assert in_b_exp == in_b_ntt == (k_v in B_scalars)
        in_c = (
            in_b_exp
            or bulk_oracle_expanded(e18.ec_add_affine(P_v, neg_G, A_c, p))
            or bulk_oracle_expanded(e18.ec_add_affine(P_v, neg_H, A_c, p))
            or bulk_oracle_expanded(e18.ec_add_affine(P_v, neg_GH, A_c, p))
        )
        assert in_c == (k_v in C_scalars)
    print(f"  [PASS] 2,089/2,089 exact membership verified for B (|B|=256, expanded == 2-prime NTT) AND 4-translate C (|C|=484)!")

    # 3A. Deterministic recovery on ALL 2,089/2,089 targets via Backend A (expanded 16-factor oracle)
    exp_stats["norm_calls"] = 0
    exp_stats["factor_evals"] = 0
    exp_stats["horner_steps"] = 0
    ec_ctr_exp = [0]
    max_norm_calls = 0
    pub5_calls: Dict[int, int] = {}
    pub5_ks = [37, 512, 1009, 1555, 2001]
    for k_true in range(n):
        c0 = exp_stats["norm_calls"]
        k_rec, _ = recover_deterministic_4translate(
            all_pts[k_true], bulk_oracle_expanded, G, H, A, lam, n, A_c, p, cover_shifts, ec_ctr_exp
        )
        assert k_rec == k_true
        dc = exp_stats["norm_calls"] - c0
        if dc > max_norm_calls:
            max_norm_calls = dc
        if k_true in pub5_ks:
            pub5_calls[k_true] = dc
    avg_all = exp_stats["norm_calls"] / n
    avg_pub5 = sum(pub5_calls[k] for k in pub5_ks) / len(pub5_ks)
    print(f"  [PASS] Deterministic 4-translate decoder (Backend A — expanded Theta(r^4) oracle): ALL {n}/{n} EXACT recoveries!")
    print(f"         avg {avg_all:.4f} bulk norm calls/target (max {max_norm_calls}); 5 published targets {[pub5_calls[k] for k in pub5_ks]}")
    print(f"         (avg {avg_pub5:.1f} calls vs ~5,038 stochastic Fourier calls = ~{5038.0 / avg_pub5:.1f}x fewer oracle calls!);")
    print(f"         prep: 8 input pts -> 16 deg-8 factors ({expanded_words} words), 9 shifts; total online: {exp_stats['factor_evals']:,d} factor evals, {exp_stats['horner_steps']:,d} Horner, {ec_ctr_exp[0]:,d} EC ops.")

    # 3B. Deterministic recovery via Backend B (TRUE Otilde(A) = Otilde(r^2) exact 2-prime NTT pair-sum oracle!)
    ntt_online_ctr = NTTCounter()
    ntt_norm_calls[0] = 0
    ec_ctr_ntt = [0]
    ntt_test_ks = pub5_ks + [1, 17, 123, 256, 409, 613, 777, 888, 1044, 1200, 1337, 1492, 1666, 1789, 1901, 2088]
    ntt_pub5_calls = []
    for k_true in ntt_test_ks:
        c0 = ntt_norm_calls[0]
        k_rec, _ = recover_deterministic_4translate(
            all_pts[k_true], bulk_oracle_ntt, G, H, A, lam, n, A_c, p, cover_shifts, ec_ctr_ntt
        )
        assert k_rec == k_true
        dc = ntt_norm_calls[0] - c0
        if k_true in pub5_ks:
            ntt_pub5_calls.append(dc)
            assert dc == pub5_calls[k_true]
    print(f"  [PASS] Deterministic 4-translate decoder (Backend B — TRUE Otilde(A) exact 2-prime NTT pair-sum oracle):")
    print(f"         {len(ntt_test_ks)}/{len(ntt_test_ks)} EXACT recoveries (5 published targets identical calls {ntt_pub5_calls}, avg {sum(ntt_pub5_calls)/5:.1f});")
    print(f"         prep: deg-{len(U_poly)-1} U_poly + {len(V_xs)} V_xs ({ntt_prep_ctr.mul_calls} muls); online ({ntt_norm_calls[0]} calls): {ntt_online_ctr.mul_calls:,d} muls, {ntt_online_ctr.mod_calls:,d} mods, {ntt_online_ctr.tree_words:,d} tree words, {ec_ctr_ntt[0]:,d} EC ops!")

    # 4. 80-digit mp.iv known-frequency certificate (for approximate/noisy predictors) + O(log A) mixed cocycle!
    cert = certify_four_factor_frequency_iv80(n, lam, r, s, j=1)
    y_B = np.array([1.0 if k in B_scalars else 0.0 for k in range(n)], dtype=float)
    fft_b1 = abs(np.fft.fft(y_B)[1]) / n
    assert float(cert["Bhat_iv"].a) <= fft_b1 <= float(cert["Bhat_iv"].b) + 1e-14
    print(f"  [PASS] 80-digit mp.iv known-frequency cert (for approximate predictors): Bhat(1)={float(cert['Bhat_iv'].mid):.12f},")
    print(f"         exact interval width={float(cert['Bhat_hi_q']-cert['Bhat_lo_q']):.2e}, var_budget={float(cert['var_budget_iv'].mid):.6f}.")

    # Exact O(log A) mixed boundary cocycle check on E/F_2143 (A=3, M=49)
    A_coc = 3
    M_coc = (2 * A_coc + 1) ** 2
    half_xs = sorted({e18.ec_mul_affine((a + b * lam) % n, G, A_c, p)[0]
                      for a in range(-A_coc, A_coc + 1) for b in range(-A_coc, A_coc + 1)
                      if (a, b) != (0, 0)})
    assert len(half_xs) == (M_coc - 1) // 2

    def f_box_eval(P: Point) -> int:
        acc = 1
        px = P[0]
        for xq in half_xs:
            acc = (acc * (px - xq)) % p
        return acc

    def g_miller(U: Point, V: Point, P: Point) -> Optional[int]:
        if U is None or V is None or P is None:
            return None
        ux, uy = U; vx, vy = V; px, py = P
        if ux == vx and (uy + vy) % p == 0:
            return (px - ux) % p
        if ux == vx:
            slope = (3 * ux * ux + A_c) * pow(2 * uy, -1, p) % p
        else:
            slope = (vy - uy) * pow(vx - ux, -1, p) % p
        W = e18.ec_add_affine(U, V, A_c, p)
        assert W is not None
        num = (py - uy - slope * (px - ux)) % p
        den = (px - W[0]) % p
        return None if den == 0 else (num * pow(den, -1, p)) % p

    C00 = e18.ec_mul_affine((-(A_coc + 1) * (1 + lam)) % n, G, A_c, p)
    C01 = e18.ec_mul_affine((-(A_coc + 1) + A_coc * lam) % n, G, A_c, p)
    C10 = e18.ec_mul_affine((A_coc - (A_coc + 1) * lam) % n, G, A_c, p)
    C11 = e18.ec_mul_affine((A_coc * (1 + lam)) % n, G, A_c, p)
    c_prime = None
    coc_checked = 0
    for k_ev in range(1, n):
        P = all_pts[k_ev]
        PG = e18.ec_add_affine(P, G, A_c, p)
        PH = e18.ec_add_affine(P, H, A_c, p)
        PGH = e18.ec_add_affine(PG, H, A_c, p)
        if any(Q is None for Q in (P, PG, PH, PGH)):
            continue
        v0, vG, vH, vGH = f_box_eval(P), f_box_eval(PG), f_box_eval(PH), f_box_eval(PGH)
        if 0 in (v0, vG, vH, vGH):
            continue
        g_num = g_miller(C00, C11, P)
        g_den = g_miller(C01, C10, P)
        g_gh = g_miller(neg_G, neg_H, P)
        if None in (g_num, g_den, g_gh) or 0 in (g_num, g_den, g_gh):
            continue
        lhs = (vGH * v0 * pow((vG * vH) % p, -1, p)) % p
        rhs = ((g_num * pow(g_den, -1, p)) % p * pow(g_gh, M_coc, p)) % p
        ratio = (lhs * pow(rhs, -1, p)) % p
        if c_prime is None:
            c_prime = ratio
        else:
            assert ratio == c_prime
        coc_checked += 1
    assert coc_checked > 1500
    print(f"  [PASS] O(log A) mixed boundary cocycle verified on {coc_checked}/{coc_checked} generic points (exact c'={c_prime})!")


# =============================================================================
# PART 3: CONDITIONAL DEGENERATE-CUSP 4-SUM REDUCTION & VANDERMONDE BM / CM AUDIT
# =============================================================================

def berlekamp_massey_fp(seq: List[int], p: int) -> int:
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for n_idx in range(len(seq)):
        disc = seq[n_idx]
        for i in range(1, L + 1):
            disc = (disc + C[i] * seq[n_idx - i]) % p
        if disc == 0:
            m += 1
        elif 2 * L <= n_idx:
            T = list(C)
            coef = disc * pow(b, -1, p) % p
            while len(C) < len(B) + m:
                C.append(0)
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % p
            L = n_idx + 1 - L
            B = T
            b = disc
            m = 1
        else:
            coef = disc * pow(b, -1, p) % p
            while len(C) < len(B) + m:
                C.append(0)
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % p
            m += 1
    return L


def run_part3_cusp_4sum_barrier_and_compression_audit():
    print("\n" + "=" * 94)
    print("PART 3: CONDITIONAL CUSP 4-SUM REDUCTION & VANDERMONDE BM / CM COMPRESSION AUDIT")
    print("=" * 94)

    t1, t2, t3 = sp.symbols("t1 t2 t3")
    def s3_00(u, v, w):
        return (u - v) ** 2 * w ** 2 - 2 * u * v * (u + v) * w + u ** 2 * v ** 2
    lhs3 = sp.expand(s3_00(1 / t1 ** 2, 1 / t2 ** 2, 1 / t3 ** 2) * (t1 * t2 * t3) ** 4)
    rhs3 = sp.expand((t3 - t1 - t2) * (t3 - t1 + t2) * (t3 + t1 - t2) * (t3 + t1 + t2))
    assert lhs3 == rhs3

    rng = np.random.default_rng(20261130)
    total_chk = 0
    total_hits = 0
    for p_chk in [101, 2143]:
        for mode in ("random", "planted"):
            cnt = 20 if mode == "random" else 10
            for _ in range(cnt):
                ts = [int(rng.integers(1, p_chk)) for _ in range(4)]
                if len({(t * t) % p_chk for t in ts}) < 4:
                    continue
                if mode == "planted":
                    signs = [int(rng.choice([-1, 1])) for _ in range(4)]
                    tT = sum(sg * tv for sg, tv in zip(signs, ts)) % p_chk
                    if tT == 0:
                        continue
                else:
                    tT = int(rng.integers(1, p_chk))
                xs = [pow((tv * tv) % p_chk, -1, p_chk) for tv in ts + [tT]]
                poly_s5 = s5_poly_in_T(xs[0], xs[1], xs[2], xs[3], 0, 0, p_chk)
                val = 0
                for c in reversed(poly_s5):
                    val = (val * xs[4] + int(c)) % p_chk
                is_4sum = any(
                    (e1 * ts[0] + e2 * ts[1] + e3 * ts[2] + e4 * ts[3] - tT) % p_chk == 0
                    for e1 in (-1, 1) for e2 in (-1, 1) for e3 in (-1, 1) for e4 in (-1, 1)
                )
                assert (val == 0) == is_4sum
                total_chk += 1
                total_hits += int(is_4sum)

    print("  [PROVED — CONDITIONAL CUSP 4-SUM REDUCTION (PRECISE SCOPE)]:")
    print("    Symbolic identity: S_3^(0,0)(t1^-2, t2^-2, t3^-2) * (t1*t2*t3)^4 == prod (t3 +/- t1 +/- t2).")
    print(f"    Verified S_5^(0,0)(t1^-2..t4^-2, tT^-2) == 0 iff signed 4-SUM mod p: {total_chk}/{total_chk} exact ({total_hits} hits)!")
    print("    PRECISE STATEMENT: Any subquadratic arbitrary-input S_5 norm algorithm that also handles the singular cusp")
    print("    y^2=x^3 (A=B=0) under specified field-size/nondegeneracy promises yields a subquadratic signed 4-SUM algorithm.")
    print("    (NOT an unconditional lower bound; does NOT forbid smooth-curve-only or progression-structured zero-testing!)")

    p, A_c, B_c, n, G = 2143, 0, 5, 2089, (3, 1010)
    bm_report = []
    for r_v, s_v in [(2, 2), (3, 3), (4, 4), (5, 5)]:
        I_s = [(2 * r_v + 1) * t + r_v + 1 for t in range(s_v)]
        J_s = list(range(1, r_v + 1))
        Zp = sorted({i + j for i in I_s for j in J_s} | {i - j for i in I_s for j in J_s})
        xs = [e18.ec_mul_affine(a, G, A_c, p)[0] for a in Zp]
        D = len(xs)
        pows = [1] * D
        sums = []
        for _ in range(2 * D + 4):
            sums.append(sum(pows) % p)
            pows = [(pows[i] * xs[i]) % p for i in range(D)]
        L_bm = berlekamp_massey_fp(sums, p)
        assert L_bm == D
        bm_report.append(f"({r_v},{s_v}):{L_bm}/{D}")

    omega = next(w_c for w_c in range(2, p) if pow(w_c, 3, p) == 1)
    psi_G = ((omega * G[0]) % p, G[1])
    lam_cm = next(l for l in range(2, n) if (l * l + l + 1) % n == 0 and e18.ec_mul_affine(l, G, A_c, p) == psi_G)
    Zp_cm = sorted({i + j for i in [3, 8] for j in [1, 2]} | {i - j for i in [3, 8] for j in [1, 2]})
    U_cm = fast_prod_tree([np.array([(-e18.ec_mul_affine(a, G, A_c, p)[0]) % p, 1], dtype=np.int64) for a in Zp_cm], p)[-1][0]
    V_cm = fast_prod_tree([np.array([(-e18.ec_mul_affine((a * lam_cm) % n, G, A_c, p)[0]) % p, 1], dtype=np.int64) for a in Zp_cm], p)[-1][0]
    D_cm = len(Zp_cm)
    for k_c in range(D_cm + 1):
        assert int(V_cm[k_c]) == (pow(omega, D_cm - k_c, p) * int(U_cm[k_c])) % p

    print(f"  [PASS] Power-sum BM complexity (U'/U): {', '.join(bm_report)} (full rank D/D — standard squared-Vandermonde")
    print("         det(V V^T) != 0 consequence for distinct roots; rules out constant-coeff linear recurrences only!).")
    print(f"  [PASS] CM j=0 collapse verified (omega={omega}, lam_cm={lam_cm}): V(w) == omega^{D_cm} * U(omega^-1 w).")


def main():
    t0 = time.perf_counter()
    run_part1_fast_quasilinear_baseline()
    run_part2_four_factor_s5_norm_and_recovery()
    run_part3_cusp_4sum_barrier_and_compression_audit()
    print(f"\nALL PARTS OF EXP28 PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
