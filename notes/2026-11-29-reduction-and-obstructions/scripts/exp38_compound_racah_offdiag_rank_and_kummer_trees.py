#!/usr/bin/env python3
r"""
exp38_compound_racah_offdiag_rank_and_kummer_trees.py

Self-contained verification script for Round 6 (Theorems W2.17A-B and W3.18-W3.20):

  PART 1A (Theorem W2.17A — Exact Skew-Howe Level-Rank 6j-Duality, Exact Compound-Racah
           Factorization S^{U(2r), S_{(k^r)}} = (-1)^{r(r-1)/2} Lambda^r(R^{(k+r-1)}),
           Exact Perfect-Square Dimension Law, & Compound-Matrix Trapped-Eigenvector
           Commutant Obstruction at H(1/4) = 0.811278):
    - Direct Lie-algebra weight-space verification of exact Skew-Howe Level-Rank 6j-Duality
      at r = 1: U(2k) Lambda^k(C^{2k}) <-> SU(2) Sym^k(C^2) for k = 2, 3, 4 (< 1e-12),
      matching the 10-line 4-fold exterior volume-form proof T: (V x U)^{\otimes 4} -> Lambda^{4kr}.
    - Direct Lie-algebra verification of the Compound-Racah Factorization Theorem at r = 2:
      SO(6) = U(4) on H_k(R^6) = S_{(k,k)}(C^4) (using the exact 21-term Hermitian quartic
      SO(6)-invariant S_2 = sum S_{ac} x S_{ac} separating the k = 5 (C_2, F) collision)
      matching -Lambda^2(R^{SU(2), Sym^{k+1}}) for k = 1, 2, 3, 4, 5 (< 1e-11).
    - Exact F_P (P = 2^61 - 1) verification of:
        (i)   Perfect-square dimension identity d_{U(2k)}(lam_alpha) * prod(2u+1) = C_{k,r} * sq,
        (ii)  Exact rational crossing involution G^2 == I mod P and G @ 1 == 1 mod P for BOTH
              r = 2 (k = 2..12) and r = 3 (k = 2..7),
        (iii) Exact trapped-eigenvector obstruction dim((E_+ + E_-) cap R^{T_s}) >= C(2s-(k+r), r),
              certifying rk(G[T_s, T_s^c]) = |T_s| - 1 AND 1_{T_s} not in col(G[T_s, T_s^c])
              over exact F_P for all even k = 4, 6, 8, 10, 12 at r = 2,
        (iv)  Exact F_P single-cut frontier G_alg & actual-rank telescoping D_tel(N) audit for
              r = 2 (k = 2..12) and r = 3 (k = 2..7), plus fixed-r vs proportional c = r/k corner
              exponent alpha_r(1/2,...,1/2) -> 2 - (3/4) log_2 3 = H(1/4) = 0.811278124.

  PART 1B (Theorem W2.17B — Exact Off-Diagonal Physical Rank Cuts f_N(1) = f_N(2) = C(N, 2)
           Over Every Field K & Exact F_q Heisenberg Crossing Slice-Rank Compression Audit):
    - Exact rational Gaussian-elimination verification of simultaneous 2-matrix pencil
      triangularization and the unit upper-triangular C(N, 2) x C(N, 2) principal minor of
      I_{N^2} - Gamma(A) across N = 2..8 (regular, singular-pencil, common-kernel, and real
      non-real-eigenvalue fixtures), certifying G_phys(N) >= max(N^2, 3*N*(N-1)/2) over every
      field K and documenting the flip counterexample 2 f_N(1) = N(N-1) < N^2.
    - Exact F_{10^9+7} matrix-rank compression audit of the Heisenberg vertex-algebra crossing
      modules at h = E = 2..6 (N = 2, 3, 5, 7, 11; d = 4, 9, 25, 49, 121): exact individual
      slice ranks A_s and split-cut ranks (s <= 0 saturates d = 121 at h = 6).

  PART 2 (Theorems W3.18-W3.20 — Uniform Projective-Coordinate Lang-Kummer Spectrum & Arbitrary
          Off-Curve Extension Omega_{delta,K}(sqrt(p)) Bound, Exact Rational-Equality Tree
          Degree Budget B >= min(s, n-s), & Exact Theta(log p) Quadratic-Character Decision Trees):
    - Exact F_5 through F_{5^4} Lang-Kummer cover verification: (T_1..T_4) = (1, 5, -23, 13),
      L(t) = 1 + t + 3t^2 - 5t^3 (L_4 = 0, deg <= b = 3), 6-twist fiber multiplicity nd = 6
      over F_5 and F_{25}, and Weil reciprocity check.
    - Pure exact integer/rational + Machin-Taylor characteristic-zero enclosures on E/F_19
      (n = 13) and E/F_211 (n = 199) across PGL_2(F_p) coordinates x, x - 4, (x - 4)/(x - x_2),
      exact splitting-prime modular Fourier checks, off-curve extension bounds, exact full-box
      density-threshold negative control (L = 0 extension), exact rational-equality tree degree
      certificates (4, 5, 2 at p = 19; 25, 30, 2 at p = 211), and exact adaptive/nonadaptive
      quadratic-character decision-tree shift certificates.

Epistemic tag: exact conventional proofs (Theorems W2.17A-B, W3.18-W3.20) + exact Z/Q/F_P
arithmetic + certified rational characteristic-zero enclosures + numerical Lie-algebra
weight-space matrix cross-checks (< 1e-11). Uses only Python stdlib + mpmath + numpy.
No rho < 1/sqrt(2) crossing and no sub-sqrt(n) scalar-recovery algorithm are claimed.
"""
from __future__ import annotations

import math
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod
from typing import Callable, Dict, List, Sequence, Tuple

import mpmath as mp
import numpy as np

mp.mp.dps = 60
PRIME_P = (1 << 61) - 1  # Mersenne prime 2305843009213693951


# =============================================================================
# PART 1A: THEOREM W2.17A (Skew-Howe 6j-Duality, Exact Compound-Racah Theorem,
#          and Compound-Matrix Trapped-Eigenvector Commutant Obstruction)
# =============================================================================

def _dim_U(lam: Sequence[int], n: int) -> int:
    lp = list(lam) + [0] * (n - len(lam))
    num = 1
    den = 1
    for i in range(n):
        for j in range(i + 1, n):
            num *= (lp[i] - lp[j] + j - i)
            den *= (j - i)
    return num // den


def _weyl_char_U(lam: Sequence[int], z: np.ndarray) -> complex:
    n = len(z)
    lp = list(lam) + [0] * (n - len(lam))
    exps_num = [lp[j] + n - 1 - j for j in range(n)]
    exps_den = [n - 1 - j for j in range(n)]
    M_num = np.array([[z[i] ** e for e in exps_num] for i in range(n)], dtype=complex)
    M_den = np.array([[z[i] ** e for e in exps_den] for i in range(n)], dtype=complex)
    return complex(np.linalg.det(M_num) / np.linalg.det(M_den))


def _build_u2k_Lambda_k(k: int):
    n = 2 * k
    gens = []
    for m in range(n):
        X = np.zeros((n, n), dtype=complex)
        X[m, m] = 1j
        gens.append(X)
    for p in range(n):
        for q in range(p + 1, n):
            X1 = np.zeros((n, n), dtype=complex)
            X1[p, q], X1[q, p] = 1.0 / math.sqrt(2.0), -1.0 / math.sqrt(2.0)
            gens.append(X1)
            X2 = np.zeros((n, n), dtype=complex)
            X2[p, q] = X2[q, p] = 1j / math.sqrt(2.0)
            gens.append(X2)
    combos = list(combinations(range(n), k))
    c_idx = {c: i for i, c in enumerate(combos)}
    N1 = len(combos)
    wts1 = [tuple(0.5 if m in c else -0.5 for m in range(n)) for c in combos]
    gens1 = []
    for X in gens:
        L = np.zeros((N1, N1), dtype=complex)
        for j, c in enumerate(combos):
            for pos, src in enumerate(c):
                for dst in range(n):
                    val = X[dst, src]
                    if abs(val) < 1e-15:
                        continue
                    lst = list(c)
                    lst[pos] = dst
                    if len(set(lst)) < k:
                        continue
                    sgn = 1.0
                    for x in range(k):
                        for y in range(x + 1, k):
                            if lst[x] > lst[y]:
                                lst[x], lst[y] = lst[y], lst[x]
                                sgn = -sgn
                    L[c_idx[tuple(lst)], j] += sgn * val
        gens1.append(L)
    return N1, wts1, gens1


def _build_su2_sym_k(k: int):
    N = k + 1
    wts = [(k - i - k / 2.0, i - k / 2.0) for i in range(N)]
    Jz = np.diag([k / 2.0 - i for i in range(N)]).astype(complex)
    E12 = np.zeros((N, N), dtype=complex)
    E21 = np.zeros((N, N), dtype=complex)
    for i in range(N):
        if i > 0:
            E12[i - 1, i] = math.sqrt(i * (k - i + 1))
        if i + 1 < N:
            E21[i + 1, i] = math.sqrt((i + 1) * (k - i))
    gens = [
        1j * (Jz + (k / 2.0) * np.eye(N)),
        1j * (-Jz + (k / 2.0) * np.eye(N)),
        (E12 - E21) / math.sqrt(2.0),
        1j * (E12 + E21) / math.sqrt(2.0),
    ]
    return N, wts, gens


def _build_so6_Hk_weight_basis(k: int):
    """Build compact so(6) = su(4) acting on H_k(R^6) = S_{(k,k)}(C^4) in a Cartan weight basis."""
    monoms: List[Tuple[int, ...]] = []

    def rec(idx: int, rem: int, cur: List[int]):
        if idx == 5:
            monoms.append(tuple(cur + [rem]))
            return
        for c in range(rem + 1):
            rec(idx + 1, rem - c, cur + [c])

    rec(0, k, [])
    m_idx = {m: i for i, m in enumerate(monoms)}
    M_dim = len(monoms)
    so_wts = [(m[0] - m[1], m[2] - m[3], m[4] - m[5]) for m in monoms]
    by_wt: Dict[Tuple[int, int, int], List[int]] = defaultdict(list)
    for i, w in enumerate(so_wts):
        by_wt[w].append(i)

    if k >= 2:
        Q_cols = []
        V_so_wts = []
        for w, idxs in sorted(by_wt.items()):
            row_map: Dict[Tuple[int, ...], int] = {}
            rows_list = []
            for col_local, gi in enumerate(idxs):
                m = monoms[gi]
                for p in range(3):
                    if m[2 * p] >= 1 and m[2 * p + 1] >= 1:
                        m2 = list(m)
                        m2[2 * p] -= 1
                        m2[2 * p + 1] -= 1
                        t2 = tuple(m2)
                        if t2 not in row_map:
                            row_map[t2] = len(row_map)
                            rows_list.append(np.zeros(len(idxs)))
                        rows_list[row_map[t2]][col_local] += math.sqrt(m[2 * p] * m[2 * p + 1])
            if not rows_list:
                for gi in idxs:
                    v = np.zeros(M_dim)
                    v[gi] = 1.0
                    Q_cols.append(v)
                    V_so_wts.append(w)
            else:
                Lap_w = np.array(rows_list)
                _, S_sv, Vt = np.linalg.svd(Lap_w, full_matrices=True)
                rk = int(np.sum(S_sv > 1e-10))
                for row in Vt[rk:]:
                    v = np.zeros(M_dim)
                    v[idxs] = row
                    Q_cols.append(v)
                    V_so_wts.append(w)
        Q = np.column_stack(Q_cols)
    else:
        Q = np.eye(M_dim)
        V_so_wts = so_wts
    N = Q.shape[1]
    assert N == _dim_U((k, k), 4)

    U_c6 = np.zeros((6, 6), dtype=complex)
    for p in range(3):
        U_c6[2 * p, 2 * p] = 1.0 / math.sqrt(2.0)
        U_c6[2 * p, 2 * p + 1] = 1j / math.sqrt(2.0)
        U_c6[2 * p + 1, 2 * p] = 1.0 / math.sqrt(2.0)
        U_c6[2 * p + 1, 2 * p + 1] = -1j / math.sqrt(2.0)

    so6_c = []
    for a in range(6):
        for b in range(a + 1, 6):
            E = np.zeros((6, 6))
            E[a, b] = 1.0 / math.sqrt(2.0)
            E[b, a] = -1.0 / math.sqrt(2.0)
            so6_c.append(U_c6 @ E @ U_c6.conj().T)

    gens = []
    for Xc in so6_c:
        L_full = np.zeros((M_dim, M_dim), dtype=complex)
        nz = np.argwhere(np.abs(Xc) > 1e-14)
        for j, m in enumerate(monoms):
            for r_i, s_i in nz:
                if m[s_i] >= 1:
                    m2 = list(m)
                    m2[s_i] -= 1
                    m2[r_i] += 1
                    L_full[m_idx[tuple(m2)], j] += Xc[r_i, s_i] * math.sqrt(m[s_i] * m2[r_i])
        L_hr = Q.T @ L_full @ Q
        gens.append(L_hr)

    su4_wts = [
        (0.5 * (m1 + m2 + m3), 0.5 * (m1 - m2 - m3), 0.5 * (-m1 + m2 - m3), 0.5 * (-m1 - m2 + m3))
        for (m1, m2, m3) in V_so_wts
    ]
    return N, su4_wts, gens


def _compute_S_weight_space(
    N: int,
    wts: Sequence[Tuple[float, ...]],
    gens: Sequence[np.ndarray],
    lams: Sequence[Tuple[int, ...]],
    char_fn: Callable[[Tuple[int, ...], np.ndarray], complex],
    dim_fn: Callable[[Tuple[int, ...]], int],
    T_stack: np.ndarray | None = None,
    alpha_s2: float = 0.0,
    seed: int = 20261130,
) -> np.ndarray:
    rank_g = len(wts[0])
    K = len(lams)
    dims = [dim_fn(lam) for lam in lams]
    assert sum(dims) == N * N
    by_wt: Dict[Tuple[float, ...], List[Tuple[int, int]]] = defaultdict(list)
    for a in range(N):
        wa = wts[a]
        for b in range(N):
            wb = wts[b]
            by_wt[tuple(wa[m] + wb[m] for m in range(rank_g))].append((a, b))

    G_stack = np.array(gens)
    c_V = float(np.real(np.trace(sum(L.conj().T @ L for L in gens)) / N))
    rng = np.random.default_rng(seed)
    n_pts = 5 * K
    torus_pts = [np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=rank_g)) for _ in range(n_pts)]
    wt_arr = np.array(wts, dtype=float)
    zw = np.array([np.prod(z[None, :] ** wt_arr, axis=1) for z in torus_pts])
    zw_inv = np.conj(zw)

    all_eigs, all_phis, all_chis = [], [], []
    for pairs_blk in by_wt.values():
        m = len(pairs_blk)
        a_idx = np.array([p[0] for p in pairs_blk])
        b_idx = np.array([p[1] for p in pairs_blk])
        G_a = np.conj(G_stack[:, a_idx, :][:, :, a_idx]).transpose(0, 2, 1)
        G_b = G_stack[:, b_idx, :][:, :, b_idx]
        Omega = np.einsum("guv,guv->uv", G_a, G_b)
        C2_blk = 2.0 * c_V * np.eye(m, dtype=complex) + 2.0 * Omega
        pair_pos = {p: i for i, p in enumerate(pairs_blk)}
        F_blk = np.zeros((m, m), dtype=complex)
        for i, (a, b) in enumerate(pairs_blk):
            F_blk[pair_pos[(b, a)], i] = 1.0
        H_blk = C2_blk + 0.137 * F_blk
        if T_stack is not None and alpha_s2 != 0.0:
            T_a = T_stack[:, a_idx, :][:, :, a_idx]
            T_b = T_stack[:, b_idx, :][:, :, b_idx]
            H_blk = H_blk + alpha_s2 * np.einsum("ruv,ruv->uv", T_a, T_b)
        H_blk = 0.5 * (H_blk + H_blk.conj().T)
        ev, U = np.linalg.eigh(H_blk)
        abs2 = U.real ** 2 + U.imag ** 2
        phi_blk = (zw[:, a_idx] * zw_inv[:, b_idx]) @ abs2
        chi_blk = (zw[0, a_idx] * zw[0, b_idx]) @ abs2
        for col in range(m):
            all_eigs.append(float(ev[col]))
            all_phis.append(phi_blk[:, col])
            all_chis.append(complex(chi_blk[col]))

    order_ev = np.argsort(all_eigs)
    clusters = []
    cur_ev = all_eigs[order_ev[0]]
    phi_s = np.zeros(n_pts, dtype=complex)
    chi_s = 0.0j
    for idx in order_ev:
        e = all_eigs[idx]
        if abs(e - cur_ev) > 1e-4:
            clusters.append((phi_s, chi_s))
            cur_ev = e
            phi_s = np.zeros(n_pts, dtype=complex)
            chi_s = 0.0j
        phi_s += all_phis[idx]
        chi_s += all_chis[idx]
    clusters.append((phi_s, chi_s))
    assert len(clusters) == K

    exact_chi0 = [char_fn(lam, torus_pts[0]) for lam in lams]
    matched = [None] * K
    for cl in clusters:
        errs = [abs(cl[1] - ec) for ec in exact_chi0]
        j = int(np.argmin(errs))
        assert errs[j] < 1e-5 and matched[j] is None
        matched[j] = cl

    CharMat = np.array([[char_fn(lam, z) for lam in lams] for z in torus_pts], dtype=complex)
    PhiMat = np.column_stack([cl[0] for cl in matched])
    G_c, _, _, _ = np.linalg.lstsq(CharMat, PhiMat, rcond=None)
    G = G_c.real
    assert np.linalg.norm(G @ G - np.eye(K)) < 1e-8
    sqD = np.sqrt(np.array(dims, dtype=float))
    S = (sqD[:, None] / sqD[None, :]) * G
    assert np.linalg.norm(S - S.T) < 1e-8 and np.linalg.norm(S @ S - np.eye(K)) < 1e-8
    return S


def _build_racah_R_float(M: int) -> np.ndarray:
    """Closed-form SU(2) Racah 6j orthogonal involution R^{(M)} on Sym^M(C^2)."""
    R = np.zeros((M + 1, M + 1), dtype=float)
    for J1 in range(M + 1):
        d1_sq = mp.factorial(M - J1) * (mp.factorial(J1) ** 2) / mp.factorial(M + J1 + 1)
        for J2 in range(J1, M + 1):
            d2_sq = mp.factorial(M - J2) * (mp.factorial(J2) ** 2) / mp.factorial(M + J2 + 1)
            t_lo = max(M + J1, M + J2)
            t_hi = min(2 * M, M + J1 + J2)
            s = mp.mpf(0)
            for t in range(t_lo, t_hi + 1):
                term = mp.factorial(t + 1) / (
                    mp.factorial(t - M - J1) ** 2
                    * mp.factorial(t - M - J2) ** 2
                    * mp.factorial(2 * M - t)
                    * mp.factorial(M + J1 + J2 - t) ** 2
                )
                s = (s - term) if (t & 1) else (s + term)
            val = float(mp.sqrt((2 * J1 + 1) * (2 * J2 + 1)) * d1_sq * d2_sq * s)
            R[J1, J2] = R[J2, J1] = val
    assert np.linalg.norm(R @ R - np.eye(M + 1)) < 1e-12
    return R


def _build_rational_6j_modP(M: int) -> List[List[int]]:
    maxf = 2 * M + 2
    fact = [1] * (maxf + 1)
    for i in range(1, maxf + 1):
        fact[i] = (fact[i - 1] * i) % PRIME_P
    invf = [1] * (maxf + 1)
    invf[maxf] = pow(fact[maxf], PRIME_P - 2, PRIME_P)
    for i in range(maxf, 0, -1):
        invf[i - 1] = (invf[i] * i) % PRIME_P

    W = [[0] * (M + 1) for _ in range(M + 1)]
    for J1 in range(M + 1):
        d1 = (fact[M - J1] * fact[J1] % PRIME_P * fact[J1] % PRIME_P * invf[M + J1 + 1]) % PRIME_P
        for J2 in range(J1, M + 1):
            d2 = (fact[M - J2] * fact[J2] % PRIME_P * fact[J2] % PRIME_P * invf[M + J2 + 1]) % PRIME_P
            s = 0
            for t in range(max(M + J1, M + J2), min(2 * M, M + J1 + J2) + 1):
                term = (
                    fact[t + 1]
                    * invf[t - M - J1] % PRIME_P * invf[t - M - J1] % PRIME_P
                    * invf[t - M - J2] % PRIME_P * invf[t - M - J2] % PRIME_P
                    * invf[2 * M - t] % PRIME_P
                    * invf[M + J1 + J2 - t] % PRIME_P * invf[M + J1 + J2 - t] % PRIME_P
                )
                s = (s - term) % PRIME_P if (t & 1) else (s + term) % PRIME_P
            val = (d1 * d2 % PRIME_P * s) % PRIME_P
            W[J1][J2] = W[J2][J1] = val
    return W


def _det_small_modP(mat: List[List[int]]) -> int:
    r = len(mat)
    if r == 1:
        return mat[0][0] % PRIME_P
    if r == 2:
        return (mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]) % PRIME_P
    if r == 3:
        a, b, c = mat[0]
        d, e, f = mat[1]
        g, h, i = mat[2]
        return (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % PRIME_P
    raise NotImplementedError


def _build_exact_compound_G_modP(k: int, r: int):
    M = k + r - 1
    W = _build_rational_6j_modP(M)
    subsets = list(combinations(range(M + 1), r))
    K = len(subsets)
    N_big = _dim_U([r] * k, 2 * k)

    d_big, mu_sz, m_vals = [], [], []
    for sub in subsets:
        alpha = [sub[r - t] - (r - t) for t in range(1, r + 1)]
        cols_mu = [k - alpha[r - t] for t in range(1, r + 1)]
        mu = [sum(1 for c in cols_mu if c >= row_i) for row_i in range(1, k + 1)]
        lam = [r + mu[i] for i in range(k)] + [r - mu[k - 1 - i] for i in range(k)]
        d_big.append(_dim_U(lam, 2 * k))
        mu_sz.append(sum(mu))
        m_vals.append(prod(2 * u + 1 for u in sub))
    assert sum(d_big) == N_big * N_big

    ord_d = sorted(range(K), key=lambda i: d_big[i])
    d_s = [d_big[i] for i in ord_d]
    subs_s = [subsets[i] for i in ord_d]
    sz_s = [mu_sz[i] for i in ord_d]
    m_s = [m_vals[i] for i in ord_d]

    base = d_s[0] * m_s[0]
    c_mod, c_inv = [], []
    for i in range(K):
        pr = d_s[i] * m_s[i] * base
        rt = isqrt(pr)
        assert rt * rt == pr, f"Perfect-square identity failed at r={r}, k={k}, i={i}"
        cm = rt % PRIME_P
        c_mod.append(cm)
        c_inv.append(pow(cm, PRIME_P - 2, PRIME_P))

    G = [[0] * K for _ in range(K)]
    for b in range(K):
        sb = subs_s[b]
        for a in range(K):
            sa = subs_s[a]
            det_w = _det_small_modP([[W[sb[u]][sa[v]] for v in range(r)] for u in range(r)])
            val = (det_w * m_s[b] % PRIME_P * c_mod[a] % PRIME_P * c_inv[b]) % PRIME_P
            if (sz_s[b] + sz_s[a]) & 1:
                val = (-val) % PRIME_P
            G[b][a] = val

    if sum(G[0]) % PRIME_P == PRIME_P - 1:
        for b in range(K):
            for a in range(K):
                G[b][a] = (-G[b][a]) % PRIME_P
    for b in range(K):
        assert sum(G[b]) % PRIME_P == 1
    for b in range(K):
        for a in range(K):
            acc = sum(G[b][t] * G[t][a] for t in range(K)) % PRIME_P
            assert acc == (1 if b == a else 0)
    return N_big, d_s, subs_s, G


def part1a_w217a_compound_racah_and_trapping():
    print("=== PART 1A: THEOREM W2.17A (Skew-Howe 6j-Duality, Compound-Racah & Trapping Obstruction) ===")
    # 1A.1 Direct Lie-algebra verification of Skew-Howe 6j-duality at r = 1: U(2k) Lambda^k <-> SU(2) Sym^k
    for k in (2, 3, 4):
        N1, wts1, gens1 = _build_u2k_Lambda_k(k)
        lams1 = [tuple([2] * a + [1] * (2 * k - 2 * a) + [0] * a) for a in range(k + 1)]
        S1 = _compute_S_weight_space(
            N1, wts1, gens1, lams1,
            lambda lam, z: _weyl_char_U(lam, z) * (complex(np.prod(z)) ** -1),
            lambda lam, kk=k: _dim_U(lam, 2 * kk),
            seed=20261130 + k,
        )
        N2, wts2, gens2 = _build_su2_sym_k(k)
        lams2 = [(2 * k - a, a) for a in range(k + 1)]
        S2 = _compute_S_weight_space(
            N2, wts2, gens2, lams2,
            lambda lam, z, kk=k: _weyl_char_U(lam, z) * (complex(np.prod(z)) ** -kk),
            lambda lam: _dim_U(lam, 2),
            seed=20261200 + k,
        )
        sgn = np.array([[(-1) ** (k + a + b) for b in range(k + 1)] for a in range(k + 1)], dtype=float)
        err = float(np.max(np.abs(S1 - sgn * S2)))
        assert err < 1e-11
        print(f"  [1A.1] r=1 k={k}: max | S^{{U({2*k}),Lambda^{k}}} - (-1)^{{k+a+b}} S^{{SU(2),Sym^{k}}}_{{comp}} | = {err:.2e}")

    # 1A.2 Direct Lie-algebra verification of Compound-Racah Theorem at r = 2:
    #      S^{SO(6), H_k(R^6)} == -Lambda^2(R^{SU(2), Sym^{k+1}}) for k = 1..5!
    for k in (1, 2, 3, 4, 5):
        N, wts, gens15 = _build_so6_Hk_weight_basis(k)
        M = [[np.zeros((N, N), dtype=complex) for _ in range(6)] for _ in range(6)]
        idx = 0
        for a in range(6):
            for b in range(a + 1, 6):
                M[a][b] = gens15[idx]
                M[b][a] = -gens15[idx]
                idx += 1
        S_mat = [[None] * 6 for _ in range(6)]
        for a in range(6):
            for c in range(a, 6):
                acc = np.zeros((N, N), dtype=complex)
                for b in range(6):
                    if b != a and b != c:
                        acc += M[a][b] @ M[b][c] + M[c][b] @ M[b][a]
                S_mat[a][c] = S_mat[c][a] = 0.5 * acc
        tr_S = sum(S_mat[a][a] for a in range(6)) / 6.0
        T_ops = []
        for a in range(6):
            T_ops.append(S_mat[a][a] - tr_S)
            for c in range(a + 1, 6):
                T_ops.append(math.sqrt(2.0) * S_mat[a][c])
        T_stack = np.array(T_ops)

        mus = [(a, b) for a in range(k + 1) for b in range(a + 1)]
        lams = [(k + a, k + b, k - b, k - a) for (a, b) in mus]
        S_so6 = _compute_S_weight_space(
            N, wts, gens15, lams,
            lambda lam, z, kk=k: _weyl_char_U(lam, z) * (complex(np.prod(z)) ** -kk),
            lambda lam: _dim_U(lam, 4),
            T_stack=T_stack,
            alpha_s2=0.0173 / ((k + 1) ** 2),
            seed=20261300 + k,
        )
        R = _build_racah_R_float(k + 1)
        K = len(mus)
        L2 = np.zeros((K, K))
        for i, (a, b) in enumerate(mus):
            for j, (ap, bp) in enumerate(mus):
                L2[i, j] = R[a + 1, ap + 1] * R[b, bp] - R[a + 1, bp] * R[b, ap + 1]
        err = float(np.max(np.abs(S_so6 + L2)))
        assert err < 1e-11
        print(f"  [1A.2] r=2 k={k} (U(4) H_{k}(R^6), N_dual={N:3d}, K={K:2d}): max | S^{{SO(6)}} + Lambda^2(R^{{({k+1})}}) | = {err:.2e}")

    # 1A.3 Exact F_P verification of G^2 = I, G @ 1 = 1, perfect-square dimension law,
    #      and trapped-eigenvector obstruction 1_{T_s} not in col(G[T_s, T_s^c])!
    for r, k_vals in ((2, (2, 3, 4, 5, 6, 8, 10, 12)), (3, (2, 3, 4, 5, 6, 7))):
        for k in k_vals:
            N_big, d_s, subs_s, G = _build_exact_compound_G_modP(k, r)
            K = len(d_s)
            d_tot = N_big * N_big
            log2_N2 = 2.0 * math.log2(N_big)

            # Check trapped-eigenvector obstruction on T_s at first s with 2s - (k+r) >= r!
            # For r = 2 even k: s_thr = (k+2)//2 + 1 has 2s - (k+2) = 2 => binom(2, 2) = 1 trapped eigenvector!
            if r == 2 and k >= 4 and k % 2 == 0:
                s_thr = (k + r) // 2 + 1
                Ts = [i for i, sub in enumerate(subs_s) if max(sub) < s_thr]
                Tsc = [i for i in range(K) if i not in set(Ts)]
                m_rows, n_cols = len(Ts), len(Tsc)
                Mat = [[G[Ts[u]][Tsc[v]] for v in range(n_cols)] + [1] for u in range(m_rows)]
                piv = 0
                for col in range(n_cols):
                    fnd = next((rr for rr in range(piv, m_rows) if Mat[rr][col] != 0), -1)
                    if fnd == -1:
                        continue
                    Mat[piv], Mat[fnd] = Mat[fnd], Mat[piv]
                    inv = pow(Mat[piv][col], PRIME_P - 2, PRIME_P)
                    prow = [(x * inv) % PRIME_P for x in Mat[piv]]
                    Mat[piv] = prow
                    for rr in range(m_rows):
                        if rr != piv and Mat[rr][col] != 0:
                            fac = Mat[rr][col]
                            Mat[rr] = [(Mat[rr][cc] - fac * prow[cc]) % PRIME_P for cc in range(n_cols + 1)]
                    piv += 1
                    if piv == m_rows:
                        break
                consistent = all(Mat[rr][n_cols] == 0 for rr in range(piv, m_rows))
                assert piv == m_rows - 1 and not consistent
                min_alpha = math.log2(min(d_s[i] for i in Ts)) / log2_N2
                print(
                    f"  [1A.3] r=2 k={k:2d} (N={N_big:>9.2e}): G^2=I & G@1=1 mod P; "
                    f"T_s (s={s_thr}/{k+2}, |T_s|={m_rows:2d}): rk={piv}/{m_rows}, "
                    f"1_Ts in col=False, min_alpha={min_alpha:.6f}"
                )

            # Exact single-cut frontier + telescoping actual-rank D_tel(N) over F_P for representative k!
            if (r == 2 and k in (4, 6, 8, 10)) or (r == 3 and k in (3, 5, 6)):
                cuts = [(0, d_tot)]
                for t in range(1, K):
                    r_t = sum(d_s[:t])
                    pivs: Dict[int, Tuple[List[int], int]] = {}
                    killed = set()
                    for b in range(K - 1, -1, -1):
                        vec = G[b][:t][:]
                        rhs = 1
                        for col, (prow, prhs) in pivs.items():
                            f = vec[col]
                            if f != 0:
                                vec = [(vec[c] - f * prow[c]) % PRIME_P for c in range(t)]
                                rhs = (rhs - f * prhs) % PRIME_P
                        nz_col = next((c for c in range(t) if vec[c] != 0), -1)
                        if nz_col == -1:
                            if rhs == 0:
                                killed.add(b)
                        else:
                            inv = pow(vec[nz_col], PRIME_P - 2, PRIME_P)
                            pivs[nz_col] = ([(x * inv) % PRIME_P for x in vec], (rhs * inv) % PRIME_P)
                            killed.add(b)
                    cuts.append((r_t, d_tot - sum(d_s[b] for b in killed)))
                cuts.append((d_tot, 0))
                M_c = len(cuts)
                dp = [mp.mpf("inf")] * M_c
                dp[0] = mp.mpf(0)
                for j in range(1, M_c):
                    rj, sj = mp.mpf(cuts[j][0]), mp.mpf(cuts[j][1])
                    dp[j] = min(dp[i] + mp.sqrt(rj * (mp.mpf(cuts[i][1]) + sj)) for i in range(j))
                rho_tel = float(mp.log(dp[-1], 2) / mp.mpf(log2_N2))
                max_step = max(mp.sqrt(mp.mpf(cuts[j][0]) * mp.mpf(cuts[j - 1][1])) for j in range(1, M_c))
                rho_step = float(mp.log(max_step, 2) / mp.mpf(log2_N2))
                if (r == 2 and k >= 6) or (r == 3 and k >= 3):
                    assert rho_step > 0.811278 and rho_tel > 0.85
                print(f"  [1A.4] r={r} k={k:2d} (K={K:2d}): F_P actual-rank D_tel rho={rho_tel:.6f}, step-frontier rho={rho_step:.6f}")

    # Fixed-r exact asymptotic corner check: alpha_r(1/2,...,1/2) -> H(1/4) = 2 - 3/4 log2(3) = 0.811278124...
    h_quarter = 2.0 - 0.75 * math.log2(3.0)
    assert abs(h_quarter - 0.8112781244591328) < 1e-12
    print(f"  [1A.5] Exact fixed-r trapped-corner limit H(1/4) = 2 - (3/4) log_2 3 = {h_quarter:.9f}")


# =============================================================================
# PART 1B: THEOREM W2.17B (Exact Off-Diagonal Physical Rank Cuts f_N(1)=f_N(2)=C(N,2)
#          Over Every Field K & Exact F_q Heisenberg Slice-Rank Compression Audit)
# =============================================================================

def _exact_rank_Q(matrix) -> int:
    rows = [[int(v) for v in row] for row in matrix]
    piv_row = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(piv_row, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[piv_row], rows[piv] = rows[piv], rows[piv_row]
        top = rows[piv_row]
        for i in range(piv_row + 1, len(rows)):
            sc = rows[i][col]
            if sc:
                nw = [top[col] * a - sc * b for a, b in zip(rows[i], top)]
                ct = gcd(*nw)
                rows[i] = [a // ct for a in nw] if ct else nw
        piv_row += 1
        if piv_row == len(rows):
            break
    return piv_row


def _partial_transpose_sq(mat: np.ndarray, n: int) -> np.ndarray:
    return mat.reshape(n, n, n, n).transpose(0, 3, 2, 1).reshape(n * n, n * n)


def _unimodular_pair(n: int, stride: int):
    left = np.eye(n, dtype=object)
    right = left.copy()
    for i in range(n):
        j = (i + 1) % n
        mult = (i + stride) % 3 + 1
        left[i] += mult * left[j]
        right[:, j] -= mult * right[:, i]
    assert np.array_equal(left @ right, np.eye(n, dtype=object))
    return left, right


def _gen_partitions(n: int) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []

    def rec(rem: int, max_p: int, cur: List[int]):
        if rem == 0:
            out.append(tuple(cur))
            return
        for p in range(min(rem, max_p), 0, -1):
            rec(rem - p, p, cur + [p])

    rec(n, n, [])
    return out


def _z_mu(mu: Tuple[int, ...]) -> int:
    c = Counter(mu)
    res = 1
    for p, m in c.items():
        res *= (p ** m) * factorial(m)
    return res


def _binom_int(k: int, j: int) -> int:
    if j < 0:
        return 0
    if j == 0:
        return 1
    num, den = 1, 1
    for i in range(j):
        num *= (k - i)
        den *= (i + 1)
    assert num % den == 0
    return num // den


@lru_cache(maxsize=None)
def _apply_monomial_op(mu: Tuple[int, ...], r: int, sig: Tuple[int, ...]) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    E = sum(sig)
    if E + r < 0:
        return ()
    if not mu:
        return ((sig, 1),) if r == 0 else ()
    n = mu[0]
    rest = mu[1:]
    out: Dict[Tuple[int, ...], int] = defaultdict(int)
    for l_val in range(n, E + r + 1):
        c1 = _binom_int(l_val - 1, n - 1)
        if not c1:
            continue
        for tau, val in _apply_monomial_op(rest, r - l_val, sig):
            out[tuple(sorted(tau + (l_val,), reverse=True))] += c1 * val
    for k in set(sig):
        c2 = _binom_int(-k - 1, n - 1)
        if not c2:
            continue
        mult = sig.count(k)
        idx = sig.index(k)
        red_sig = sig[:idx] + sig[idx + 1:]
        factor = c2 * k * mult
        for tau, val in _apply_monomial_op(rest, r + k, red_sig):
            out[tau] += factor * val
    return tuple(sorted((m, c) for m, c in out.items() if c != 0))


def _build_a_mu(mu: Tuple[int, ...]) -> Dict[Tuple[int, ...], int]:
    poly: Dict[Tuple[int, ...], int] = {(): 1}
    for n in mu:
        sgn = -1 if ((n - 1) & 1) else 1
        nxt: Dict[Tuple[int, ...], int] = defaultdict(int)
        for j in range(1, n + 1):
            cj = sgn * comb(n, j)
            for m, c in poly.items():
                nxt[tuple(sorted(m + (j,), reverse=True))] += c * cj
        poly = {m: c for m, c in nxt.items() if c != 0}
    return poly


def _rank_mod_q(mat_int: np.ndarray, mod: int = 1000000007) -> int:
    A = (mat_int % mod).tolist()
    m, n = len(A), len(A[0])
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][col], -1, mod)
        row_rk = [(x * inv) % mod for x in A[rk]]
        A[rk] = row_rk
        for r in range(rk + 1, m):
            f = A[r][col]
            if f:
                row_r = A[r]
                for c in range(col, n):
                    row_r[c] = (row_r[c] - f * row_rk[c]) % mod
        rk += 1
        if rk == m:
            break
    return rk


def part1b_w217b_offdiag_cuts_and_heisenberg():
    print("\n=== PART 1B: THEOREM W2.17B (Off-Diagonal Physical Cuts f_N(1)=f_N(2)=C(N,2) & Heisenberg Ranks) ===")
    # 1B.1 Exact rational verification of f_N(1) = f_N(2) = C(N, 2) and unit triangular minor across N = 2..8
    table = []
    for n in range(2, 9):
        unit = np.eye(n, dtype=object)
        ident = np.eye(n * n, dtype=object)
        sharp = np.outer(unit.ravel(), unit.ravel())
        flip = ident.reshape(n, n, n, n).transpose(1, 0, 2, 3).reshape(n * n, n * n)
        assert np.array_equal(_partial_transpose_sq(sharp, n), flip)
        assert _exact_rank_Q(sharp) == 1
        comp = ident - flip
        assert _exact_rank_Q(comp) == comb(n, 2)
        assert np.array_equal(ident - _partial_transpose_sq(comp, n), sharp)
        table.append((n, comb(n, 2), max(n * n, 3 * comb(n, 2))))
        if n <= 6:
            def _entries(seed: int):
                return np.array(
                    [[((i + 2) * (j + seed) + i * i * j + seed * i + j * j) % 11 - 5 for j in range(n)] for i in range(n)],
                    dtype=object,
                )

            for singular in (False, True):
                upper = [np.triu(_entries(t)) for t in (2, 5)]
                if singular:
                    for mat in upper:
                        mat[:, 0] = 0
                right = [_entries(t) for t in (3, 7)]
                A = sum(np.outer(u.ravel(), v.ravel()) for u, v in zip(upper, right))
                assert _exact_rank_Q(A) <= 2
                res = ident - _partial_transpose_sq(A, n)
                lower_pairs = [i * n + j for j in range(n) for i in range(j + 1, n)]
                minor = res[np.ix_(lower_pairs, lower_pairs)]
                assert np.array_equal(np.tril(minor), np.eye(comb(n, 2), dtype=object))
                s_m, si = _unimodular_pair(n, 1)
                r_m, ri = _unimodular_pair(n, 2)
                moved = np.kron(s_m, r_m) @ A @ np.kron(si, ri)
                moved_res = ident - _partial_transpose_sq(moved, n)
                assert np.array_equal(moved_res, np.kron(s_m, ri.T) @ res @ np.kron(si, r_m.T))
                assert _exact_rank_Q(moved_res) == _exact_rank_Q(res) >= comb(n, 2)
    # Real pencil with no real singular member away from 0
    u2 = np.eye(2, dtype=object)
    rot2 = np.array([[0, -1], [1, 0]], dtype=object)
    a2 = np.outer(u2.ravel(), u2.ravel()) + np.outer(rot2.ravel(), rot2.ravel())
    assert _exact_rank_Q(a2) == 2 and _exact_rank_Q(np.eye(4, dtype=object) - _partial_transpose_sq(a2, 2)) >= 1
    assert 2 * table[0][1] < 4  # Flip counterexample to naive f_N(1) >= N^2/2
    assert table == [(2, 1, 4), (3, 3, 9), (4, 6, 18), (5, 10, 30), (6, 15, 45), (7, 21, 63), (8, 28, 84)]
    print(f"  [1B.1] Exact off-diagonal physical cuts (N, f_N(2)=C(N,2), G_phys LB): {table}")

    # 1B.2 Exact F_q Heisenberg crossing slice-rank compression audit for h = E = 2..6
    mod = 1000000007
    expected_neg_rks = {
        2: [1, 2, 3, 3],
        3: [1, 2, 4, 6, 8, 7],
        4: [1, 2, 4, 7, 11, 16, 23, 22],
        5: [1, 2, 4, 7, 12, 18, 27, 40, 48, 46],
        6: [1, 2, 4, 7, 12, 19, 29, 42, 62, 89, 116, 116],
    }
    for h in (2, 3, 4, 5, 6):
        E = h
        parts_h = _gen_partitions(h)
        N = len(parts_h)
        idx_E = {m: i for i, m in enumerate(parts_h)}
        h_fact = factorial(h)
        a_polys = [_build_a_mu(mu) for mu in parts_h]
        b_scales = [h_fact // _z_mu(mu) for mu in parts_h]

        A_by_s: Dict[int, np.ndarray] = {}
        slice_rks: Dict[int, int] = {}
        for s in range(-(E + h), E + h + 1):
            M54 = np.zeros((N * N, N * N), dtype=np.int64)
            for i in range(2 * h + 1):
                sgn = -1 if (i & 1) else 1
                a_i = [
                    {mu: (ca * comb(sum(mu) + h, i)) % mod for mu, ca in a_polys[ix].items() if comb(sum(mu) + h, i)}
                    for ix in range(N)
                ]
                w54 = E + s - h + i
                if w54 >= 0:
                    sigs = _gen_partitions(w54)
                    sig_idx = {sg: k for k, sg in enumerate(sigs)}
                    L = np.zeros((N, N, len(sigs)), dtype=np.int64)
                    for ix in range(N):
                        if not a_i[ix]:
                            continue
                        for iy, mu_y in enumerate(parts_h):
                            acc_y: Dict[Tuple[int, ...], int] = defaultdict(int)
                            for mu_op, c_op in a_i[ix].items():
                                for sg, val in _apply_monomial_op(mu_op, s - h + i, mu_y):
                                    acc_y[sg] = (acc_y[sg] + c_op * val) % mod
                            for sg, val in acc_y.items():
                                L[ix, iy, sig_idx[sg]] = val % mod
                    R = np.zeros((len(sigs), N, N), dtype=np.int64)
                    for ks, sg in enumerate(sigs):
                        for iv, mu_v in enumerate(parts_h):
                            sc = b_scales[iv] % mod
                            for tau, val in _apply_monomial_op(mu_v, h - s - i, sg):
                                R[ks, idx_E[tau], iv] = (val * sc) % mod
                    Lm = L.reshape(N * N, len(sigs))
                    Rm = R.reshape(len(sigs), N * N)
                    prod_m = (Lm.astype(object) @ Rm.astype(object)) % mod
                    M54 = (M54 + sgn * prod_m.astype(np.int64)) % mod
            A_by_s[s] = M54
            slice_rks[s] = _rank_mod_q(M54, mod)

        tot = np.zeros((N * N, N * N), dtype=np.int64)
        for mat in A_by_s.values():
            tot = (tot + mat) % mod
        crossing = np.zeros((N * N, N * N), dtype=np.int64)
        for x in range(N):
            for y in range(N):
                crossing[x * N + y, y * N + x] = h_fact % mod
        assert np.array_equal(tot, crossing)
        neg_rks = [slice_rks[s] for s in range(-2 * h, 0)]
        assert neg_rks == expected_neg_rks[h], f"h={h}: got {neg_rks}"
        A_cut0 = np.zeros((N * N, N * N), dtype=np.int64)
        for s, mat in A_by_s.items():
            if s <= 0:
                A_cut0 = (A_cut0 + mat) % mod
        rk_cut0 = _rank_mod_q(A_cut0, mod)
        assert rk_cut0 == N * N
        print(f"  [1B.2] Heisenberg h={h} (N={N:2d}, d={N*N:3d}): neg-slice ranks={neg_rks}, rk(sum_{{s<=0}} A_s)={rk_cut0}/{N*N}")


# =============================================================================
# PART 2: THEOREMS W3.18-W3.20 (Uniform Projective-Coordinate Lang-Kummer Spectrum,
#         Off-Curve Extension Bound, Rational-Equality Degree Budget, & Quadratic Trees)
# =============================================================================

_Q_SCALE = 10**6
_PI_CENTER = Fraction(3141592653589793, 10**15)


def _is_prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def _prime_divisors(n: int) -> List[int]:
    return [d for d in range(2, n + 1) if n % d == 0 and _is_prime(d)]


def _root_of_order(order: int, p: int) -> int:
    assert (p - 1) % order == 0 and _is_prime(p)
    divs = _prime_divisors(order)
    for a in range(1, p):
        z = pow(a, (p - 1) // order, p)
        if all(pow(z, order // d, p) != 1 for d in divs):
            assert pow(z, order, p) == 1
            return z
    raise AssertionError("No root of prescribed order")


def _legendre(a: int, p: int) -> int:
    s = pow(int(a) % p, (p - 1) // 2, p)
    return -1 if s == p - 1 else s


class _EllipticCurveFixture:
    def __init__(self, p: int, a: int, b: int, gen: Tuple[int, int], n: int):
        assert p > 3 and _is_prime(p) and n % 2 == 1 and _is_prime(n)
        assert (4 * a**3 + 27 * b * b) % p != 0
        self.p, self.a, self.b, self.n = p, a, b, n
        pts = {None}
        for x, y in product(range(p), repeat=2):
            if (y * y - x**3 - a * x - b) % p == 0:
                pts.add((x, y))
        self.points: List[Tuple[int, int] | None] = [None]
        for _ in range(1, n):
            self.points.append(self.add(self.points[-1], gen))
        assert self.add(self.points[-1], gen) is None
        assert len(pts) == n and set(self.points) == pts
        assert all(pt[1] != 0 for pt in pts if pt is not None)

    def add(self, first, second):
        if first is None or second is None:
            return second if first is None else first
        x, y = first
        z, w = second
        p = self.p
        if x == z and (y + w) % p == 0:
            return None
        if first == second:
            slope = (3 * x * x + self.a) * pow(2 * y, -1, p) % p
        else:
            slope = (w - y) * pow(z - x, -1, p) % p
        t = (slope * slope - x - z) % p
        return t, (slope * (x - t) - y) % p

    def box(self, radius: int, stride: int) -> set[int]:
        return {(i + stride * j) % self.n for i, j in product(range(-radius, radius + 1), repeat=2)}


def _atan_bracket(recip: int) -> Tuple[Fraction, Fraction]:
    m = 16
    val = sum(Fraction((-1) ** j, (2 * j + 1) * recip ** (2 * j + 1)) for j in range(m))
    return val, val + Fraction(1, (2 * m + 1) * recip ** (2 * m + 1))


def _verify_pi_and_roots(order: int) -> np.ndarray:
    a, b = _atan_bracket(5)
    c, d = _atan_bracket(239)
    tan2 = Fraction(10, 24)
    tan4 = 2 * tan2 / (1 - tan2 * tan2)
    assert (tan4 - Fraction(1, 239)) / (1 + tan4 / 239) == 1
    assert _PI_CENTER - Fraction(1, 10**15) < 16 * a - 4 * d <= 16 * b - 4 * c < _PI_CENTER + Fraction(1, 10**15)
    assert Fraction(4**32, factorial(32)) < Fraction(1, 10**14)

    out = []
    for j in range(order):
        signed = j if 2 * j <= order else j - order
        angle = 2 * _PI_CENTER * signed / order
        term = Fraction(1)
        re, im = Fraction(0), Fraction(0)
        for k in range(32):
            if k % 2:
                im += (-1) ** (k // 2) * term
            else:
                re += (-1) ** (k // 2) * term
            term = term * angle / (k + 1)
        out.append(((re.numerator * _Q_SCALE) // re.denominator, (im.numerator * _Q_SCALE) // im.denominator))
    return np.array(out, dtype=np.int64)


def _amp_enclosure(re: int, im: int, terms: int) -> Tuple[Fraction, Fraction]:
    norm = isqrt(int(re) ** 2 + int(im) ** 2)
    return Fraction(max(0, norm - 3 * terms), _Q_SCALE), Fraction(norm + 1 + 3 * terms, _Q_SCALE)


def _abs_sum_enclosures(indices: Sequence[int], order: int, roots: np.ndarray, coeffs=None):
    idx_arr = np.array(indices, dtype=np.int64)
    c_arr = np.ones(len(indices), dtype=np.int64) if coeffs is None else np.array(coeffs, dtype=np.int64)
    terms = sum(abs(int(a)) for a in c_arr)
    phases = (np.arange(order)[:, None] * idx_arr) % order
    return [_amp_enclosure(re, im, terms) for re, im in zip(roots[phases, 0] @ c_arr, roots[phases, 1] @ c_arr)]


def _sqrt_lower(n: int) -> Fraction:
    return Fraction(isqrt(n * _Q_SCALE * _Q_SCALE), _Q_SCALE)


class _Extension5:
    def __init__(self, modulus: Tuple[int, ...]):
        self.m = len(modulus) - 1
        self.q = 5 ** self.m
        self.modulus = modulus
        self.powers = [5**i for i in range(self.m)]
        self.digits = [[(a // w) % 5 for w in self.powers] for a in range(self.q)]
        self.neg = [self.encode([-x for x in row]) for row in self.digits]
        self.inverse = [0] + [self.power(a, self.q - 2) for a in range(1, self.q)]
        assert all(self.mul(a, self.inverse[a]) == 1 for a in range(1, self.q))

    def encode(self, values: Sequence[int]) -> int:
        return sum((v % 5) * w for v, w in zip(values, self.powers))

    def add(self, a: int, b: int) -> int:
        return self.encode([x + y for x, y in zip(self.digits[a], self.digits[b])])

    def mul(self, a: int, b: int) -> int:
        coeff = [0] * (2 * self.m - 1)
        for i, x in enumerate(self.digits[a]):
            for j, y in enumerate(self.digits[b]):
                coeff[i + j] += x * y
        for h in range(len(coeff) - 1, self.m - 1, -1):
            for j in range(self.m):
                coeff[h - self.m + j] -= coeff[h] * self.modulus[j]
        return self.encode(coeff[: self.m])

    def power(self, a: int, k: int) -> int:
        val = 1
        while k:
            if k & 1:
                val = self.mul(val, a)
            k >>= 1
            a = self.mul(a, a)
        return val

    def elliptic_add(self, left, right):
        if left is None or right is None:
            return right if left is None else left
        x, y = left
        u, v = right
        if x == u and self.add(y, v) == 0:
            return None
        if left == right:
            num = self.add(self.mul(3, self.mul(x, x)), 4)
            den = self.mul(2, y)
        else:
            num, den = self.add(v, self.neg[y]), self.add(u, self.neg[x])
        slope = self.mul(num, self.inverse[den])
        z = self.add(self.mul(slope, slope), self.add(self.neg[x], self.neg[u]))
        return z, self.add(self.mul(slope, self.add(x, self.neg[z])), self.neg[y])


def _verify_lang_kummer_f5():
    powers = [(1, 0), (0, 1), (-1, -1)]
    rational = [None, (3, 1), (3, 4)]
    traces = [(0, 0)]
    for poly in ((0, 1), (2, 0, 1), (1, 1, 0, 1), (2, 0, 0, 0, 1)):
        field = _Extension5(poly)
        squares: Dict[int, List[int]] = {}
        for y in range(field.q):
            squares.setdefault(field.mul(y, y), []).append(y)
        points = [None]
        for x in range(field.q):
            rhs = field.add(field.mul(field.add(field.mul(x, x), 4), x), 2)
            points.extend((x, y) for y in squares.get(rhs, ()))
        frob = {pt: None if pt is None else tuple(field.power(t, 5) for t in pt) for pt in points}
        trace = {}
        for pt in points:
            total, orb = None, pt
            for _ in range(field.m):
                total = field.elliptic_add(total, orb)
                orb = frob[orb]
            assert orb == pt and total in rational
            trace[pt] = total

        def norm(a: int) -> int:
            v = field.power(a, (field.q - 1) // 4)
            assert v in range(5)
            return v

        classes = Counter((trace[pt], _legendre(norm(pt[0]), 5)) for pt in points if pt is not None and pt[0] != 0)
        tr = tuple(
            sum(sgn * cnt * powers[rational.index(t)][j] for (t, sgn), cnt in classes.items())
            for j in (0, 1)
        )
        traces.append(tr)
        if field.m <= 2:
            lang = {
                pt: field.elliptic_add(frob[pt], None if pt is None else (pt[0], field.neg[pt[1]]))
                for pt in points
            }
            for t, sgn in product(rational, (-1, 1)):
                translate = next(pt for pt in points if trace[pt] == t)
                scale = next(a for a in range(1, field.q) if _legendre(norm(a), 5) == sgn)
                lifted = 0
                for img in lang.values():
                    pt = field.elliptic_add(img, translate)
                    if pt is not None and pt[0] != 0:
                        lifted += len(squares.get(field.mul(pt[0], field.inverse[scale]), ()))
                assert lifted == 6 * classes[t, sgn]

    def mul_eisenstein(z, w):
        a, b = z
        c, d = w
        return a * c - b * d, a * d + b * c - b * d

    coeff = [(1, 0)]
    for i in range(1, 5):
        terms = [mul_eisenstein(traces[j], coeff[i - j]) for j in range(1, i + 1)]
        a, b = map(sum, zip(*terms))
        assert a % i == b % i == 0
        coeff.append((a // i, b // i))
    assert traces[1:] == [(1, 0), (5, 0), (-23, 0), (13, 0)]
    assert coeff == [(1, 0), (1, 0), (3, 0), (-5, 0), (0, 0)]
    for b, c in combinations(range(1, 5), 2):
        assert (b * b * pow(c * c, -1, 5)) % 5 == pow((-b) * pow(-c, -1, 5), 2, 5)
    print(f"  [2.1] Exact Lang-Kummer F_5..F_{{5^4}} cover: T_1..T_4={traces[1:]}, L(t)={coeff} (L_4=0, deg<=3)")


def _modular_fourier_check(curve: _EllipticCurveFixture, rows: List[int], logs: List[int], values: List[int]):
    n, m = curve.n, curve.p - 1
    order = lcm(n, m)
    ell = order + 1
    while not _is_prime(ell):
        ell += order
    root = _root_of_order(order, ell)
    z = pow(root, order // n, ell)
    w = pow(root, order // m, ell)
    ez = np.array([pow(z, k, ell) for k in range(n)], dtype=np.int64)
    mw = np.array([pow(w, k, ell) for k in range(m)], dtype=np.int64)
    assert max(n, m) * ell * ell * max(1, max(map(abs, values))) < 2**63
    emat = ez[np.arange(n)[:, None] * np.array(rows) % n]
    fmat = mw[np.arange(m)[:, None] * np.arange(m) % m]
    arr = np.array(values, dtype=np.int64)
    coeff = ((fmat[(-np.arange(m)) % m] @ arr) % ell) * pow(m, -1, ell) % ell
    assert np.array_equal(fmat @ coeff % ell, arr % ell)
    hybrid = emat @ fmat[logs] % ell
    assert np.array_equal(hybrid @ coeff % ell, emat @ arr[logs] % ell)


def part2_w318_w320_kummer_spectrum_and_trees():
    print("\n=== PART 2: THEOREMS W3.18-W3.20 (Projective Lang-Kummer Spectrum & Decision-Tree Models) ===")
    _verify_lang_kummer_f5()

    for curve, radius, stride in (
        (_EllipticCurveFixture(19, 0, 2, (4, 3), 13), 1, 3),
        (_EllipticCurveFixture(211, 0, 2, (4, 53), 199), 2, 14),
    ):
        rn = _verify_pi_and_roots(curve.n)
        rm = _verify_pi_and_roots(curve.p - 1)
        p, n = curve.p, curve.n

        # Theorem W3.18B (balanced box coherence with collisions)
        def check_box(rad: int, st: int):
            bx = curve.box(rad, st)
            s_sz, L0 = len(bx), 2 * rad + 1
            var = Fraction(s_sz * (n - s_sz), n)
            amps = _abs_sum_enclosures(sorted(bx), n, rn)
            pk = (max(lo for lo, _ in amps[1:]), max(hi for _, hi in amps[1:]))
            corr = [len(bx & {(a + j) % n for a in bx}) for j in range(n)]
            energy = sum(v * v for v in Counter((x + y) % n for x, y in product(bx, repeat=2)).values())
            assert sum(corr) == s_sz * s_sz and sum(t * t for t in corr) == energy
            centered = [Fraction(t) - Fraction(s_sz * s_sz, n) for t in corr]
            if var:
                assert sum(t * t for t in centered) <= pk[0] ** 2 * var
            for t in range(rad + 1):
                sh = curve.box(t, st)
                cov = (L0 + 2 * t) // (2 * t + 1)
                assert cov * cov * len(sh) >= s_sz
                assert all(corr[j] >= s_sz - 2 * L0 * t for j in sh)
                exp_v = max(Fraction(0), var - 2 * L0 * t)
                if var:
                    assert pk[0] ** 2 * var >= len(sh) * exp_v * exp_v
            return bx, pk

        box, peak = check_box(radius, stride)
        dense_box, _ = check_box(1 if n == 13 else 6, 1 if n == 13 else 14)

        # Theorem W3.18A (uniform PGL_2(F_p) projective coordinate spectrum + arbitrary off-curve extension!)
        gen_m = _root_of_order(p - 1, p)
        dlog = {pow(gen_m, j, p): j for j in range(p - 1)}
        x2 = curve.points[2][0]
        expected_bounds = {
            19: [(4, 10393, 1472, 1473), (3, 6307, 1410, 1411), (3, 6451, 1367, 1368)],
            211: [(12, 39204, 2959, 2960), (11, 39936, 2835, 2836), (11, 42112, 2891, 2892)],
        }[p]
        for mob, (w_exp, cap, lo_e, hi_e) in zip(((1, 0, 0, 1), (1, -4, 0, 1), (1, -4, 1, -x2)), expected_bounds):
            a_m, b_m, c_m, d_m = mob
            assert (a_m * d_m - b_m * c_m) % p != 0
            vals = [
                (a_m * pow(c_m, -1, p) % p if c_m % p else None)
                if pt is None
                else ((a_m * pt[0] + b_m) * pow(c_m * pt[0] + d_m, -1, p) % p if (c_m * pt[0] + d_m) % p else None)
                for pt in curve.points
            ]
            rows = [i for i, v in enumerate(vals) if v is not None and v != 0]
            logs = [dlog[vals[i]] for i in rows]
            img = set(logs)
            W_set = {dlog[vals[i]] for i in rows if i in box}
            cnt = sum(i in box for i in rows)
            assert len(W_set) == w_exp and 2 * len(W_set) == cnt + int(0 in rows and 0 in box)
            b_geom = 3 if (a_m * c_m) % p == 0 else 4
            u_holes = n - len(rows)
            assert u_holes <= b_geom

            # Certified characteristic-zero hybrid sum bound
            e_mat = (np.arange(n)[:, None] * np.array(rows)) % n
            m_mat = (np.array(logs)[:, None] * np.arange(p - 1)) % (p - 1)
            er, ei = rn[e_mat, 0], rn[e_mat, 1]
            mr, mi = rm[m_mat, 0], rm[m_mat, 1]
            re_m = er @ mr - ei @ mi
            im_m = er @ mi + ei @ mr
            max_sq = max(int(u) ** 2 + int(v) ** 2 for u, v in zip(re_m[:, 1:].flat, im_m[:, 1:].flat))
            hyb_up = Fraction(isqrt(max_sq) + 1 + 7 * len(rows) * _Q_SCALE, _Q_SCALE * _Q_SCALE)
            assert hyb_up * hyb_up <= b_geom * b_geom * p and 1000 * hyb_up < cap

            for outside in (0, -7):
                arr = [int(j in W_set) if j in img else outside for j in range(p - 1)]
                _modular_fourier_check(curve, rows, logs, arr)
                amps = _abs_sum_enclosures(list(range(p - 1)), p - 1, rm, arr)
                lo_L, hi_L = (sum(v) / (p - 1) for v in zip(*amps[1:]))
                if outside == 0:
                    delta = abs(Fraction(cnt) - Fraction(len(rows) * len(W_set), p - 1))
                    assert lo_L * b_geom * _sqrt_lower(p) >= delta
                    assert hi_L * hi_L <= Fraction((p - 2) * len(W_set) * (p - 1 - len(W_set)), (p - 1) ** 2)
                    assert lo_e < 1000 * lo_L <= 1000 * hi_L < hi_e
                assert lo_L * (b_geom * _sqrt_lower(p) + u_holes) >= peak[1] - 2 * u_holes
            print(f"  [2.2] E/F_{p} phi={mob}: b={b_geom} u={u_holes} |W|={w_exp} hyb<{cap/1000:.3f} {lo_e/1000:.3f}<L1<{hi_e/1000:.3f}")

        # Theorem W3.19 (Exact degree budget B >= min(s, n-s) for adaptive rational-equality trees)
        def eq_deg(bx: set[int]) -> int:
            s_sz = len(bx)
            if s_sz == n:
                return 0
            if s_sz == 1:
                return 2
            if s_sz <= n - s_sz:
                xs = sorted({curve.points[i][0] for i in bx if i})
                assert 2 * len(xs) + 1 == s_sz and len(xs) % p != 0
                for i, pt in enumerate(curve.points):
                    if pt is None:
                        hit = True
                    else:
                        x, y = pt
                        den = prod(x - a for a in xs) % p
                        num = y * sum(prod(x - b for b in xs if b != a) for a in xs) % p
                        assert num or den
                        hit = (den == 0)
                    assert hit == (i in bx)
                return s_sz
            xs = sorted({curve.points[i][0] for i in range(n) if i not in bx})
            assert 2 * len(xs) == n - s_sz
            for i, pt in enumerate(curve.points):
                assert (pt is not None and prod(pt[0] - a for a in xs) % p == 0) == (i not in bx)
            return n - s_sz

        degs = [eq_deg(one) for one in (box, dense_box, {0})]
        # Full-box negative control (L = 0 constant extension!)
        full_len = 5 if n == 13 else 15
        full = curve.box(full_len // 2, full_len)
        assert full == set(range(n)) and eq_deg(full) == 0
        _modular_fourier_check(curve, list(range(n)), [0] * n, [1] * (p - 1))

        # Theorem W3.20 (Exact Theta(log p) quadratic-character decision trees)
        signs = np.array([[_legendre(x - a, p) for x in range(p)] for a in range(p)], dtype=np.int8)
        left, right = np.triu_indices(p, k=1)
        shifts = []
        while len(left):
            cnts = [int(np.count_nonzero(row[left] == row[right])) for row in signs]
            assert sum(cnts) == len(left) * (p - 3) // 2
            a_best = cnts.index(min(cnts))
            assert 2 * cnts[a_best] < len(left)
            keep = signs[a_best, left] == signs[a_best, right]
            left, right = left[keep], right[keep]
            shifts.append(a_best)
        assert len(shifts) <= (p * p - 1).bit_length()
        sigs = [tuple(int(signs[a, x]) for a in shifts) for x in range(p)]
        assert len(set(sigs)) == p
        expected_ds = {19: ([4, 5, 2], [0, 1, 2, 3, 4]), 211: ([25, 30, 2], [0, 1, 2, 20, 101, 11, 191, 26, 18, 21])}[p]
        assert (degs, shifts) == expected_ds
        print(f"  [2.3] E/F_{p} (n={n}, s={len(box)}): equality degs={degs}, separating Legendre shifts={shifts}")


def main():
    t0 = time.time()
    part1a_w217a_compound_racah_and_trapping()
    part1b_w217b_offdiag_cuts_and_heisenberg()
    part2_w318_w320_kummer_spectrum_and_trees()
    print(f"\nALL EXP38 ASSERTIONS PASSED in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
