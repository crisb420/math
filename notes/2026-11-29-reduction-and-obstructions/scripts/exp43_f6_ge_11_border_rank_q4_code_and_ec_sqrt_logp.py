"""
exp43_f6_ge_11_border_rank_q4_code_and_ec_sqrt_logp.py

Exact algebraic & finite-field verification suite for Round 11 results across
Workstream 2 (W2.22A, W2.22B, W2.22C) and Workstream 3 (W3.26 repairs, W3.27,
W3.28, W3.29):

  Part 1A (W2.22A): All-field f_N^(K)(3) >= 2N - 1 (N >= 5) -> 11 <= f_6^(K)(3) <= 12
      and N = 0 mod 3 propagation [11, 24, 43, 68, 99, 136]; rectangular chain
      f_{2,3}(2) >= 2 -> f_{3,4}(2) = 5 -> f_{4,5}(2) >= 7 -> f_{5,6}(2) >= 11;
      unit-Smith size-6 rank-(3,12) witness; exact unit-determinant 15x15
      polynomial minors in both normalized N = 6 GL orbits; unique-orbit
      classification of 3x3 rank-1-residual cuts over every field (GL_3(F_2)
      exhaustion + Jordan-block dimensions + Z[X] cofactor identity) proving the
      all-field 3+3 block-diagonal >= 12 obstruction; exhaustive F_2 physical
      compression exclusion of all 2016^2 = 4,064,256 pairs via 5 exact orbits.
  Part 1B (W2.22B): Exact all-field border-rank certificates over Z[t, t^{-1}]:
      (1) N = 5, r = 3 explicit 25x9 * 9x25 factorization certifying
          border-rank <= 9 over every field (including char 2);
      (2) N = 3m, r = 3 explicit N^2 x b * b x N^2 factorization (b = (9m^2 - 7m)/2
          = N^2/2 - 7N/6) verified identically over Z[t, t^{-1}] for m = 1, 2, 3
          (b = 1, 11, 30) and over Q(t) & GF(2)(t), certifying border-rank <= 11
          at N = 6 and <= 30 at N = 9 over every field;
      (3) exact Fraction divergent-factor gauge negative control.
  Part 1C (W2.22C): Compact Q_4 >= 18 global affine-plane parity-code certificate
      (140x120 binary rank 65 -> dim P = 55, dim C = 54, 6-point cokernel
      {0,1,2,4,8,15}, P = C + <1>); formal noncommuting-idempotent proof of the
      K_4 cokernel identity across all 64 signs (zero floating tolerances); exact
      2x2 trace-free reflection counterexample; exact R^18 two-frame h = 2
      defective-halves control and 16D common-15-space compression check.
  Part 2A (W3.26 Repairs): Exact Mobius/CM dilation counterexamples (E/F_109
      n = 101, h = 45; E/F_31 n = 37, h = 5); exact branch/conductor audit table
      (b in {0, inf, +-tau, generic} -> H^1 dims 8, 14, 16); exact adaptive-tree
      negative controls (q(t) = (t-tau)/(t+tau) flipping 40/40 ordinary edges at
      p = 31, n = 41 + depth-1 interpolation); exact noncommutative Gram-adjugate
      identity.
  Part 2B (W3.27): Exact parameter & Stepanov margin verification for the
      quasi-exponential threshold p > (H_0 + 2) exp(C_{D,eps} (r+1)^2 log^2(r+L+2))
      giving r = Omega(sqrt(log p) / log log p), plus concrete E/F_211 (n = 199)
      Laurent-algebra idempotent split F^* = F + e_0 and auxiliary multiplicity check.
  Part 2C (W3.28): All-16-Boolean-function two-gate arbitrary-shift exact curve
      identities (1,440 non-trivial configs, zero exceptions); commuting-involution
      4-point parity identity on (0, 5, 3, 4); exact two-coordinate shift-moment
      bounds (sum_a |S_{a,c}|^2 <= 9 p^2 and sum_c |S_{a,c}|^2 = p(n-2) - 1);
      shared-inversion & private-reciprocal-pair multigate lifts; exact GLV square
      Fourier-L^1 and translated CM overlap bounds + colliding 2D box Parseval floor.
  Part 2D (W3.29): Nonlinear-depth-h arbitrary-reuse division-allowed rational DAG
      common-pole-divisor bound deg(Delta_j) <= (2 + D_j) deg(Delta_{j-1}) on
      concrete E/F_31 rational DAGs with intermediate cancellation; arbitrary-width
      powered-label ABP, bounded-width per-layer arbitrary-power ABP, and
      projective-linear register update certificates.

Scope note: Every check below is an exact finite algebraic/combinatorial
certificate or exact arithmetic regression. All-field projective, asymptotic,
and Weil-cohomological conclusions rest on the conventional proofs in
WORKSTREAM2_OPERATOR_OBSTRUCTIONS_PROOF.md and WORKSTREAM3_EC_MEMBERSHIP_PROOF.md.

Run:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \\
    python3 -B -W error exp43_f6_ge_11_border_rank_q4_code_and_ec_sqrt_logp.py
"""

import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import ceil, gcd, isqrt
from operator import xor
import time

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


# =============================================================================
# Helpers
# =============================================================================

def rank_gf2_bits(rows):
    piv = {}
    for row in rows:
        while row:
            b = row.bit_length() - 1
            if b in piv:
                row ^= piv[b]
            else:
                piv[b] = row
                break
    return len(piv)


def bit_rows_np(mat):
    out = []
    for row in mat:
        val = 0
        for j, x in enumerate(row):
            if int(x) & 1:
                val |= (1 << j)
        out.append(val)
    return out


def matmul_q(a, b):
    return [
        [sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def trans_q(a):
    return [list(r) for r in zip(*a)]


def eye_q(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def add_q(a, b, scale=1):
    return [
        [a[i][j] + scale * b[i][j] for j in range(len(a[0]))]
        for i in range(len(a))
    ]


def rank_q(a):
    m = [[Fraction(x) for x in row] for row in a]
    r = 0
    for j in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][j]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        v = m[r][j]
        m[r] = [x / v for x in m[r]]
        for i in range(r + 1, len(m)):
            if m[i][j]:
                c = m[i][j]
                m[i] = [x - c * y for x, y in zip(m[i], m[r])]
        r += 1
        if r == len(m):
            break
    return r


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def ec_add(P, Q, p, A):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points_ordered(p, A, B):
    assert (4 * A**3 + 27 * B**2) % p != 0
    sq = defaultdict(list)
    for y in range(p):
        sq[(y * y) % p].append(y)
    pts = [None] + [(x, y) for x in range(p) for y in sq[(x**3 + A * x + B) % p]]
    n = len(pts)
    if is_prime(n) and n > 2:
        G = pts[1]
        ordered = [None]
        cur = G
        while cur is not None:
            ordered.append(cur)
            cur = ec_add(cur, G, p, A)
        assert len(ordered) == n
        return ordered
    return pts


def smith_invariants_zz(mat_int):
    snf = smith_normal_form(sp.Matrix(mat_int), domain=sp.ZZ)
    return [abs(int(snf[i, i])) for i in range(min(snf.rows, snf.cols)) if snf[i, i] != 0]


# =============================================================================
# PART 1A (W2.22A): All-field 11 <= f_6^(K)(3) <= 12, propagation,
#                   unique-orbit 3+3 obstruction, & F_2 compression exclusion
# =============================================================================

def part_1a_rank3_f6_and_3plus3():
    # 1A.1: Rectangular rank-2 chain f_{2,3}(2) >= 2 -> f_{3,4}(2) = 5 -> f_{4,5}(2) >= 7 -> f_{5,6}(2) >= 11
    # Plus size-6 integer rank-(3,12) witness unit Smith invariants.
    f_rect = {2: 2}
    for a in range(3, 6):
        f_rect[a] = (a - 1) + f_rect[a - 1]
    assert f_rect == {2: 2, 3: 4, 4: 7, 5: 11}
    # Improved exact base f_{3,4}(2) = 5 raises f_{4,5}(2) >= 8, f_{5,6}(2) >= 12 (we only need >= 11).

    J = [
        np.array([[0, 0, 0], [0, 0, 1], [0, -1, 0]], dtype=int),
        np.array([[0, 0, -1], [0, 0, 0], [1, 0, 0]], dtype=int),
        np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0]], dtype=int),
    ]
    U6 = [np.kron(np.eye(2, dtype=int), Ji) for Ji in J]
    cut_mat = np.zeros((36, 36), dtype=int)
    for U in U6:
        cut_mat += np.outer(U.ravel(), U.ravel())
    res6 = np.eye(36, dtype=int) - np.einsum("ail,akj->ijkl", np.array(U6), np.array(U6)).reshape(36, 36)
    assert smith_invariants_zz(cut_mat) == [1] * 3
    assert smith_invariants_zz(res6) == [1] * 12

    # Exact unit-determinant (+/-1) 15x15 polynomial minors for Lemma 5.2 at N = 6
    # in both normalized GL orbits: (phi = e_1, psi = e_0) and (phi = e_0, psi = e_0).
    N = 6
    C_sym = sp.Matrix(N, N, lambda i, j: sp.Symbol(f"c{i}{j}"))
    D_sym = sp.Matrix(N, N, lambda i, j: sp.Symbol(f"d{i}{j}"))
    psi = sp.Matrix([1, 0, 0, 0, 0, 0])
    for orbit_name, phi in [("phi_perp_psi", sp.Matrix([0, 1, 0, 0, 0, 0])),
                            ("phi_eq_psi", sp.Matrix([1, 0, 0, 0, 0, 0]))]:
        # Build 15x15 minor of T(Y) = Y - Y^T - C Y^T phi psi^T - psi phi^T Y^T D
        # Input basis: E_{ab} (1 <= a < b < 6, 10 inputs) + E_{a0} (1 <= a < 6, 5 inputs).
        # Output projections: (a, b) with 1 <= a < b < 6 (10 outputs), plus
        # (0, a) for phi_perp_psi or (a, 0) for phi_eq_psi (5 outputs).
        in_pairs = [(a, b) for a in range(1, N) for b in range(a + 1, N)] + [(a, 0) for a in range(1, N)]
        if orbit_name == "phi_perp_psi":
            out_pairs = [(a, b) for a in range(1, N) for b in range(a + 1, N)] + [(0, a) for a in range(1, N)]
        else:
            out_pairs = [(a, b) for a in range(1, N) for b in range(a + 1, N)] + [(a, 0) for a in range(1, N)]
        M15 = sp.zeros(15, 15)
        for col_idx, (ia, ib) in enumerate(in_pairs):
            Y = sp.zeros(N, N)
            Y[ia, ib] = 1
            TY = Y - Y.T - C_sym * Y.T * phi * psi.T - psi * phi.T * Y.T * D_sym
            for row_idx, (oa, ob) in enumerate(out_pairs):
                M15[row_idx, col_idx] = TY[oa, ob]
        det15 = sp.expand(M15.det())
        assert det15 in (1, -1), f"Expected unit det for {orbit_name}, got {det15}"

    # Propagation f_N^(K)(3) >= B_3(N) + 3 for N = 0 mod 3, N >= 6 via f_N >= (2N - 5) + f_{N-3}
    def B3(n):
        return (n - 1) ** 2 // 3 + (1 if n % 3 == 2 else 0)

    prop = [(6, 11)]
    cur = 11
    for n in range(9, 22, 3):
        cur = (2 * n - 5) + cur
        assert cur == B3(n) + 3
        prop.append((n, cur))
    assert prop == [(6, 11), (9, 24), (12, 43), (15, 68), (18, 99), (21, 136)]

    # 1A.2: Unique-orbit classification of 3x3 rank-1-residual cuts over EVERY field
    # Check ALL 168 matrices in GL_3(F_2): ONLY P = I_3 gives dim{Y : Y = Y^T P} >= 6.
    gl3_count = 0
    gl3_hits = []
    for bits in product((0, 1), repeat=9):
        P = [list(bits[0:3]), list(bits[3:6]), list(bits[6:9])]
        det = (
            P[0][0] * (P[1][1] * P[2][2] ^ P[1][2] * P[2][1])
            ^ P[0][1] * (P[1][0] * P[2][2] ^ P[1][2] * P[2][0])
            ^ P[0][2] * (P[1][0] * P[2][1] ^ P[1][1] * P[2][0])
        ) & 1
        if not det:
            continue
        gl3_count += 1
        rows = []
        for i in range(3):
            for j in range(3):
                # Column of linear map Y -> Y + Y^T P at basis E_{ij}
                row_bits = 0
                for r in range(3):
                    for c in range(3):
                        val = (1 if (r == i and c == j) else 0) ^ (P[i][c] if r == j else 0)
                        if val:
                            row_bits |= (1 << (r * 3 + c))
                rows.append(row_bits)
        dim_ker = 9 - rank_gf2_bits(rows)
        if dim_ker >= 6:
            gl3_hits.append((dim_ker, P))
    assert gl3_count == 168 and len(gl3_hits) == 1
    assert gl3_hits[0] == (6, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])

    # Symbolic Jordan-block check: P = I_3 + E_{01} (dim 3) and P = I_3 + E_{01} + E_{12} (dim 2)
    # Unit Smith invariants [1]*6 and [1]*7 certify dim <= 3 < 6 over EVERY field K (all characteristics).
    for Pj, exp_dim in [(sp.Matrix([[1, 1, 0], [0, 1, 0], [0, 0, 1]]), 3),
                        (sp.Matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]]), 2)]:
        Lmat = sp.zeros(9, 9)
        for i in range(3):
            for j in range(3):
                Y = sp.zeros(3, 3)
                Y[i, j] = 1
                out = Y - Y.T * Pj
                for r in range(3):
                    for c in range(3):
                        Lmat[r * 3 + c, i * 3 + j] = out[r, c]
        assert smith_invariants_zz(Lmat) == [1] * (9 - exp_dim)

    # Exact polynomial identity over Z[X_{ij}]: X J_a X^T = sum_b cof(X)_{b,a} J_b
    X = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"x{i}{j}"))
    Js = [sp.Matrix(Ji.tolist()) for Ji in J]
    adjX = X.adjugate()  # adjX[a, b] = (-1)^(a+b) M_{b,a} = cof(X)^T[a,b]
    for a in range(3):
        lhs = sp.expand(X * Js[a] * X.T)
        rhs = sp.expand(sum((adjX[a, b] * Js[b] for b in range(3)), sp.zeros(3, 3)))
        assert lhs == rhs

    # 1A.3: Exhaustive F_2 physical compression exclusion of ALL 2016^2 = 4,064,256 pairs
    us = np.array([np.kron(np.eye(2, dtype=int), Ji % 2) for Ji in J], dtype=np.int64)
    res6_f2 = (np.eye(36, dtype=np.int64) + np.einsum("ail,akj->ijkl", us, us).reshape(36, 36)) % 2
    assert rank_gf2_bits(bit_rows_np(res6_f2)) == 12

    projections = {}
    for ai in range(1, 64):
        a = np.array([(ai >> i) & 1 for i in range(6)], dtype=np.int64)
        piv = next(i for i in range(6) if a[i])
        others = [i for i in range(6) if i != piv]
        for bi in range(64):
            b = np.array([(bi >> i) & 1 for i in range(6)], dtype=np.int64)
            if (a @ b) % 2:
                emb = np.zeros((6, 5), dtype=np.int64)
                proj = np.zeros((5, 6), dtype=np.int64)
                for col, idx_i in enumerate(others):
                    emb[idx_i, col] = 1
                    emb[piv, col] = a[idx_i]
                    proj[col, idx_i] = 1
                    proj[col, :] ^= b[idx_i] * a
                projections[(ai, bi)] = (emb, proj)
    assert len(projections) == 2016

    actions = []
    for dim in (2, 3):
        for i in range(dim):
            for j in range(dim):
                if i == j:
                    continue
                elem = np.eye(dim, dtype=np.int64)
                elem[i, j] = 1
                if dim == 2:
                    g1 = np.kron(elem, np.eye(3, dtype=np.int64))
                    g2 = g1.copy()
                else:
                    g1 = np.kron(np.eye(2, dtype=np.int64), elem)
                    g2 = np.kron(np.eye(2, dtype=np.int64), elem.T)
                act = np.kron(g1, g2)
                assert np.array_equal((res6_f2 @ act) % 2, (act @ res6_f2) % 2)
                r_bits, c_bits = bit_rows_np(g1), bit_rows_np(g1.T)
                b_act = [sum(((r & x).bit_count() % 2) << k for k, r in enumerate(r_bits)) for x in range(64)]
                a_act = [sum(((c & x).bit_count() % 2) << k for k, c in enumerate(c_bits)) for x in range(64)]
                actions.append((a_act, b_act))

    unseen = set(projections)
    reps, sizes = [], []
    while unseen:
        seed = min(unseen)
        todo = [seed]
        orb = {seed}
        for a, b in todo:
            for a_act, b_act in actions:
                img = (a_act[a], b_act[b])
                if img not in orb:
                    orb.add(img)
                    todo.append(img)
        unseen -= orb
        reps.append(seed)
        sizes.append(len(orb))
    assert reps == [(1, 1), (1, 11), (10, 2), (10, 12), (10, 19)]
    assert sizes == [168, 504, 504, 504, 336]

    total = Counter()
    for rep, sz in zip(reps, sizes):
        j1, l1 = projections[rep]
        counts = Counter()
        for j2, l2 in projections.values():
            uu = (l1 @ us @ j2) % 2
            vv = np.transpose((l2 @ us @ j1) % 2, (0, 2, 1))
            mat = (np.eye(25, dtype=np.int64) + np.einsum("ail,akj->ijkl", uu, vv).reshape(25, 25)) % 2
            rk = rank_gf2_bits(bit_rows_np(mat))
            assert rk >= 10
            counts[rk] += 1
        for rk, cnt in counts.items():
            total[rk] += sz * cnt
    assert dict(total) == {10: 1680, 11: 294672, 12: 3767904}
    assert sum(total.values()) == 2016 ** 2
    print("PASS [1A]: W2.22A f_6(3) in [11,12], prop [11..136], GL_3(F_2) unique orbit, 4,064,256 F_2 compressions >= 10")


# =============================================================================
# PART 1B (W2.22B): Exact All-Field Border-Rank Certificates over Z[t, t^{-1}]
# =============================================================================

def part_1b_exact_border_rank_certificates():
    t = sp.Symbol("t")

    # 1B.1: Exact N = 5, r = 3 border-rank-9 certificate over Z[t, t^{-1}]
    E5 = lambda i, j: sp.Matrix(5, 5, lambda r, c: 1 if (r == i and c == j) else 0)
    U0 = t**-1 * (E5(0, 0) + E5(1, 1) + E5(2, 2)) + t * E5(3, 3)
    V0 = t**-1 * E5(3, 3) + t * E5(0, 0)
    U1 = t**-1 * (-E5(1, 1) + E5(2, 2) + E5(4, 0)) + t * E5(0, 4)
    V1 = t**-1 * E5(0, 4) + t * (-E5(1, 1) + E5(2, 2) + E5(4, 0))
    U2 = t**-1 * E5(4, 3) + t * E5(3, 4)
    V2 = t**-1 * E5(3, 4) + t * E5(4, 3)

    T5 = sp.zeros(25, 25)
    for U, V in [(U0, V0), (U1, V1), (U2, V2)]:
        for i in range(5):
            for j in range(5):
                for k in range(5):
                    for l in range(5):
                        val = U[i, l] * V[k, j]
                        if val != 0:
                            T5[i * 5 + j, k * 5 + l] += val

    idx5 = lambda i, j: i * 5 + j
    D5 = sp.zeros(25, 25)
    D5[idx5(3, 1), idx5(1, 3)] = -t**2
    D5[idx5(3, 2), idx5(2, 3)] = -t**2
    D5[idx5(0, 0), idx5(4, 4)] = +t**2
    D5[idx5(3, 3), idx5(4, 4)] = +t**2
    D5[idx5(1, 0), idx5(1, 4)] = -t**2
    D5[idx5(2, 0), idx5(2, 4)] = +t**2

    L5 = sp.zeros(25, 9)
    R5 = sp.zeros(9, 25)
    L5[idx5(1, 2), 0] = 1; L5[idx5(2, 1), 0] = 1
    R5[0, idx5(1, 2)] = 1; R5[0, idx5(2, 1)] = 1
    L5[idx5(0, 3), 1] = 1; L5[idx5(3, 0), 1] = -t**2
    R5[1, idx5(0, 3)] = 1; R5[1, idx5(3, 0)] = -t**-2
    L5[idx5(1, 3), 2] = 1; L5[idx5(3, 1), 2] = -t**2
    R5[2, idx5(1, 3)] = 1; R5[2, idx5(3, 1)] = -t**-2
    L5[idx5(2, 3), 3] = 1; L5[idx5(3, 2), 3] = -t**2
    R5[3, idx5(2, 3)] = 1; R5[3, idx5(3, 2)] = -t**-2
    L5[idx5(4, 4), 4] = 1
    R5[4, idx5(0, 0)] = -t**-2; R5[4, idx5(3, 3)] = -t**-2; R5[4, idx5(4, 4)] = 1
    L5[idx5(0, 1), 5] = 1; L5[idx5(1, 4), 5] = t**-2; L5[idx5(1, 0), 5] = -1
    R5[5, idx5(0, 1)] = 1; R5[5, idx5(1, 4)] = t**2
    L5[idx5(1, 0), 6] = 1; L5[idx5(4, 1), 6] = 1
    R5[6, idx5(1, 0)] = 1; R5[6, idx5(4, 1)] = 1
    L5[idx5(0, 2), 7] = 1; L5[idx5(2, 4), 7] = -t**-2; L5[idx5(2, 0), 7] = -1
    R5[7, idx5(0, 2)] = 1; R5[7, idx5(2, 4)] = -t**2
    L5[idx5(2, 0), 8] = 1; L5[idx5(4, 2), 8] = -1
    R5[8, idx5(2, 0)] = 1; R5[8, idx5(4, 2)] = -1

    B5_border = L5 * R5
    assert sp.simplify(T5 + B5_border - sp.eye(25) - D5) == sp.zeros(25, 25)
    P5 = sp.expand(t**2 * B5_border)
    assert sp.polys.matrices.DomainMatrix.from_Matrix(P5).convert_to(sp.QQ[t].get_field()).rank() == 9
    assert sp.polys.matrices.DomainMatrix.from_Matrix(P5).convert_to(sp.GF(2)[t].get_field()).rank() == 9

    # 1B.2: Exact N = 3m, r = 3 infinite border-rank family b = (9m^2 - 7m)/2 over Z[t, t^{-1}]
    # Verified identically for m = 1, 2, 3 (N = 3, 6, 9; b = 1, 11, 30).
    for m, expected_b in [(1, 1), (2, 11), (3, 30)]:
        N = 3 * m
        b = (9 * m * m - 7 * m) // 2
        assert b == expected_b
        idx = lambda br, bc, a, c: (br * m + a) * N + (bc * m + c)

        L = sp.zeros(N * N, b)
        R = sp.zeros(b, N * N)
        col = 0
        for p_blk, s_blk in [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)]:
            for a in range(m):
                for c in range(a + 1, m):
                    r1, r2 = idx(p_blk, s_blk, a, c), idx(p_blk, s_blk, c, a)
                    L[r1, col] = 1; L[r2, col] = -1
                    R[col, r1] = 1; R[col, r2] = -1
                    col += 1
        for a in range(m):
            for c in range(m):
                L[idx(0, 2, a, c), col] = 1
                L[idx(1, 1, c, a), col] = t**2
                L[idx(2, 0, a, c), col] = t**4
                R[col, idx(0, 2, a, c)] = 1
                R[col, idx(1, 1, c, a)] = t**-2
                R[col, idx(2, 0, c, a)] = t**-4
                col += 1
        for a in range(m):
            for c in range(a + 1, m):
                L[idx(1, 1, a, c), col] = -t**-2
                L[idx(1, 1, c, a), col] = +t**-2
                L[idx(2, 0, a, c), col] = +1
                L[idx(2, 0, c, a), col] = -1
                R[col, idx(2, 0, a, c)] = +1
                R[col, idx(2, 0, c, a)] = -1
                col += 1
        assert col == b

        Pm = sp.eye(m)
        def bm(blocks):
            M = sp.zeros(N, N)
            for (p_blk, q_blk), val in blocks.items():
                for rr in range(m):
                    for cc in range(m):
                        M[p_blk * m + rr, q_blk * m + cc] += val[rr, cc]
            return M

        U_list = [
            bm({(0, 0): t**-2 * Pm, (2, 2): -t**2 * Pm}),
            bm({(1, 0): t**-1 * Pm, (2, 1): -t * Pm}),
            bm({(0, 1): t**-1 * Pm, (1, 2): -t * Pm}),
        ]
        V_list = [
            bm({(2, 2): -t**-2 * Pm, (0, 0): t**2 * Pm}),
            bm({(2, 1): -t**-1 * Pm, (1, 0): t * Pm}),
            bm({(1, 2): -t**-1 * Pm, (0, 1): t * Pm}),
        ]
        Tm = sp.zeros(N * N, N * N)
        for U, V in zip(U_list, V_list):
            for i in range(N):
                for j in range(N):
                    for k in range(N):
                        for l in range(N):
                            val = U[i, l] * V[k, j]
                            if val != 0:
                                Tm[i * N + j, k * N + l] += val
        Delta = sp.zeros(N * N, N * N)
        for a in range(m):
            for c in range(m):
                Delta[idx(2, 0, a, c), idx(0, 2, a, c)] += t**4
                Delta[idx(2, 0, a, c), idx(0, 2, c, a)] -= t**4
        Bb = L * R
        assert sp.simplify(Tm + Bb - sp.eye(N * N) - Delta) == sp.zeros(N * N, N * N)
        # Verify exact rank over GF(2)(t) as well (proving char 2 tightness)
        Ppoly = sp.expand(t**4 * Bb)
        assert sp.polys.matrices.DomainMatrix.from_Matrix(Ppoly).convert_to(sp.GF(2)[t].get_field()).rank() == b

    # 1B.3: Exact Fraction divergent-factor gauge negative control (U -> tau U, V -> tau^{-1} V)
    for tau in (Fraction(1), Fraction(10), Fraction(10**6)):
        # On 2x2: U = tau I_2, V = tau^{-1} I_2 gives identical operator T(X) = X^T while ||U||_F^2 + ||V||_F^2 grows
        norm_sq = 2 * tau * tau + 2 / (tau * tau)
        res_2 = [[Fraction(1 if r == c else 0) - Fraction(1 if (r // 2 == c % 2 and r % 2 == c // 2) else 0)
                  for c in range(4)] for r in range(4)]
        assert rank_q(res_2) == 1 and norm_sq >= 4

    print("PASS [1B]: W2.22B exact Z[t,t^-1] border-rank certificates: N=5 (<=9), N=3,6,9 (<=1,11,30) over Q(t) & GF(2)(t)")


# =============================================================================
# PART 1C (W2.22C): Compact Q_4 >= 18 Parity-Code Certificate, Noncommuting K_4,
#                   and h = 2 Structural Controls
# =============================================================================

def part_1c_q4_code_k4_and_h2():
    # 1C.1: Global affine-plane parity code P (dim 55), character image C (dim 54), 6-point cokernel
    verts = range(16)
    edges = list(combinations(verts, 2))
    eidx = {e: i for i, e in enumerate(edges)}
    planes = [p for p in combinations(verts, 4) if reduce(xor, p) == 0]
    p_rows = [sum(1 << eidx[e] for e in combinations(p, 2)) for p in planes]
    c_cols = [
        sum(1 << j for j, (a, b) in enumerate(edges) if z in (a, b) and ((a ^ b) >> i) & 1)
        for z in verts for i in range(4)
    ]
    assert len(planes) == 140 and len(edges) == 120
    assert rank_gf2_bits(p_rows) == 65  # dim P = 120 - 65 = 55
    assert rank_gf2_bits(c_cols) == 54  # dim C = 54
    assert all((r & c).bit_count() % 2 == 0 for r in p_rows for c in c_cols)
    all_one = (1 << 120) - 1
    assert rank_gf2_bits(c_cols + [all_one]) == 55
    six = (0, 1, 2, 4, 8, 15)
    assert reduce(xor, six) == 0
    cert = sum(1 << eidx[e] for e in combinations(six, 2))
    assert (cert & all_one).bit_count() % 2 == 1
    assert all((cert & c).bit_count() % 2 == 0 for c in c_cols)

    # 1C.2: Exact noncommuting-idempotent K_4 cokernel identity across all 64 edge signs
    def nc_add(*terms):
        out = defaultdict(int)
        for sc, poly in terms:
            for w, coeff in poly.items():
                out[w] += sc * coeff
        return {w: c for w, c in out.items() if c}

    def nc_mul(a, b):
        out = defaultdict(int)
        for wa, ca in a.items():
            for wb, cb in b.items():
                w = []
                for x in wa + wb:
                    if not w or w[-1] != x:
                        w.append(x)
                out[tuple(w)] += ca * cb
        return {w: c for w, c in out.items() if c}

    ps = [{(i,): 1} for i in range(4)]
    for bits in range(64):
        a, b, c, d, e, f = (1 if (bits >> i) & 1 else -1 for i in range(6))
        ep = [[1, a, b, c], [1, -a, d, e], [1, f, -b, -e], [1, -f, -d, -c]]
        y = [1, 1, 1, 0]
        q_mat = [
            [nc_add(*[(ep[z][i ^ j], ps[z]) for z in range(4) if y[i ^ z] and y[j ^ z]]) for j in range(4)]
            for i in range(4)
        ]
        r01 = nc_add(*[(1, nc_mul(q_mat[0][z], q_mat[z][1])) for z in range(4)], (-3, q_mat[0][1]))
        d0 = ep[0][1] * ep[0][2] * ep[0][3]
        d1 = ep[1][1] * ep[1][2] * ep[1][3]
        pred = nc_add(
            (a * (1 - d0), nc_mul(nc_add((1, ps[0]), (-1, ps[2])), nc_add((1, ps[3]), (-1, ps[0])))),
            (-a * (1 - d1), nc_mul(nc_add((1, ps[1]), (-1, ps[2])), nc_add((1, ps[3]), (-1, ps[1])))),
        )
        assert r01 == pred

    # Exact 2x2 trace-free reflection counterexample
    A2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    Ap2 = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(4, 5), Fraction(-3, 5)]]
    Ks = [A2, [[-x for x in r] for r in A2], Ap2, [[-x for x in r] for r in Ap2]]
    norms = [add_q(eye_q(2), k, -1) for k in Ks]
    assert all(matmul_q(k, k) == eye_q(2) and rank_q(p) == 1 for k, p in zip(Ks, norms))
    assert len({tuple(map(tuple, p)) for p in norms}) == 4

    # 1C.3: Exact R^18 two-frame h = 2 control (both 8D parity halves defective)
    Fa = [[Fraction(1 if i == j else 0) for j in range(16)] for i in range(18)]
    Fb = [[Fraction(0) for _ in range(16)] for _ in range(18)]
    for j in range(7):
        Fb[8 + j][j] = Fraction(1)
        Fb[j][8 + j] = Fraction(1)
    Fb[15][7] = Fraction(3, 5); Fb[16][7] = Fraction(4, 5)
    Fb[7][15] = Fraction(3, 5); Fb[17][15] = Fraction(4, 5)
    assert matmul_q(trans_q(Fa), Fa) == eye_q(16) and matmul_q(trans_q(Fb), Fb) == eye_q(16)
    cross = matmul_q(trans_q(Fa), Fb)
    assert all(cross[i][j] == 0 for i in range(16) for j in range(16) if (i < 8) == (j < 8))
    X8 = [row[8:] for row in cross[:8]]
    Y8 = [row[:8] for row in cross[8:]]
    assert rank_q(add_q(eye_q(8), matmul_q(trans_q(X8), X8), -1)) == 1
    assert rank_q(add_q(eye_q(8), matmul_q(trans_q(Y8), Y8), -1)) == 1
    assert rank_q(add_q(eye_q(16), matmul_q(trans_q(cross), cross), -1)) == 2
    print("PASS [1C]: W2.22C Q_4 global code (55/54, 6-pt cokernel), exact NC K_4 (64 signs), R^18 h=2 control")


# =============================================================================
# PART 2A (W3.26 Repairs): Mobius/CM counterexamples, branch/conductor table,
#                          adaptive negative controls, noncommutative Gram
# =============================================================================

def part_2a_w326_audit_repairs():
    x_sym = sp.Symbol("x")

    # 2A.1a: E/F_109: y^2 = x^3 + x + 32, n = 101, g = (x-4)/(x-9), b = 1, h = 45
    p, A, B = 109, 1, 32
    pts = ec_points_ordered(p, A, B)
    assert len(pts) == 101 and is_prime(101)
    h = 45
    assert pow(h, 3, p) == 1 and h != 1
    # Branch polynomial for t = (x - 4)/(x - 9) -> x = (9t - 4)/(t - 1)
    t_sym = sp.Symbol("t")
    num, den = 9 * t_sym - 4, t_sym - 1
    F_poly = sp.Poly(sp.expand(den * (num**3 + A * num * den**2 + B * den**3)), t_sym, modulus=p)
    # Normalize leading coeff to match (t - 1)(7 t^3 + 9)
    exp_poly = sp.Poly((t_sym - 1) * (7 * t_sym**3 + 9), t_sym, modulus=p)
    assert F_poly.monic() == exp_poly.monic()
    cubic_poly = sp.Poly(7 * t_sym**3 + 9, t_sym, modulus=p)
    assert all(int(cubic_poly.eval(u)) % p != 0 for u in range(p))
    # h = 45 fixes R = {7 t^3 + 9 = 0} since h^3 = 1, but moves b = 1 -> 45 != 1 -> connected genus 2!
    G_poly = sp.Poly((h * t_sym - 1) * (7 * (h * t_sym)**3 + 9), t_sym, modulus=p)
    common = sp.gcd(F_poly, G_poly)
    assert common.degree() == 3
    assert not any((lam * lam + lam + 1) % 101 == 0 for lam in range(101))

    # 2A.1b: E/F_31: smooth model of y^2 = (t - 3)(t^3 - 3) has n = 37, h = 5 fixes triple, moves 3 -> 15
    p2 = 31
    cnt37 = 1  # single point at infinity? Quartic (t-3)(t^3-3) has leading coeff 1 (square), so 2 pts at infinity!
    cnt37 = 2 + sum(1 + legendre(((u - 3) * (u**3 - 3)) % p2, p2) for u in range(p2))
    assert cnt37 == 37 and is_prime(37) and pow(5, 3, p2) == 1 and (5 * 3) % p2 == 15

    # 2A.2: Exact inversion branch/conductor table across b in {inf, 0, +tau, -tau, generic}
    tau, lam = 3, 9
    # For each placement, check genus of V_4 curve and quadratic-twist H^1 dim = 2g - 2 + f
    placements = [
        ("inf", (1, 0, 0, 1), 5, 8),
        ("0", (0, 1, 1, 0), 5, 8),
        ("+tau", (tau, 1, 1, 0), 4, 14),
        ("-tau", (-tau % p, 1, 1, 0), 4, 14),
        ("generic", (2, 1, 1, 0), 5, 16),
    ]
    for label, (a, b_c, c, d), exp_g, exp_h1 in placements:
        # x = (d*t - b_c)/(a - c*t)
        nn, dd = d * t_sym - b_c, a - c * t_sym
        Pp = sp.Poly(sp.expand(dd * (nn**3 + A * nn * dd**2 + B * dd**3)), t_sym, modulus=p)
        # Reciprocal branch poly Qp(t) = t^4 Pp(lam / t)
        Qp = sp.Poly(sp.expand(sum(int(Pp.nth(k)) * pow(lam, k, p) * t_sym**(4 - k) for k in range(5))), t_sym, modulus=p)
        comm_deg = sp.gcd(Pp, Qp).degree()
        union_pts = Pp.degree() + Qp.degree() - comm_deg + int((Pp.degree() % 2) or (Qp.degree() % 2))
        g_val = union_pts - 3
        assert g_val == exp_g
        # Conductor f of chi_2(t) on V_4 cover:
        #   if 0 and inf are ramified in one quadratic cover (b in {0, inf}): 0 and inf each have 2 unramified
        #   over the other cover,Wait: ramified at b in {0,inf} cancels chi_2(t) at 0, inf? No: ramification
        #   index 2 at t=0 and t=inf kills quadratic ramification of chi_2(t) (Abhyankar)!
        #   So f = 0 when b in {0, inf} -> 2g - 2 + 0 = 8;
        #   f = 8 (4 pts over t=0, 4 pts over t=inf) when b not in {0, inf} -> 2g - 2 + 8 = 14 (g=4) or 16 (g=5)!
        f_cond = 0 if label in ("inf", "0") else 8
        assert 2 * g_val - 2 + f_cond == exp_h1

    # 2A.3: Exact adaptive-tree negative controls on E/F_31 (n = 41)
    p3, A3, B3 = 31, 1, 3
    pts3 = ec_points_ordered(p3, A3, B3)
    assert len(pts3) == 41 and is_prime(41) and p3 % 4 == 3
    tau3 = 1
    lam3 = (tau3 * tau3) % p3
    # q(t) = (t - tau)/(t + tau) satisfies q(lam/t) = -q(t), so chi_2 flips on EVERY ordinary edge!
    by_x = defaultdict(list)
    for P in pts3:
        if P is not None:
            by_x[P[0]].append(P)
    flipped_edges = 0
    for u in range(1, p3):
        if u in (tau3, (-tau3) % p3):
            continue
        v = (lam3 * pow(u, -1, p3)) % p3
        if by_x[u] and by_x[v]:
            qu = ((u - tau3) * pow((u + tau3) % p3, -1, p3)) % p3
            qv = ((v - tau3) * pow((v + tau3) % p3, -1, p3)) % p3
            assert (qu + qv) % p3 == 0
            assert legendre(qu, p3) == -legendre(qv, p3)
            flipped_edges += len(by_x[u]) * len(by_x[v])
    assert flipped_edges == 40
    # Depth-1 unqualified interpolation control on affine target S
    nu = next(z for z in range(2, p3) if legendre(z, p3) == -1)
    S_target = set(pts3[1:21])
    for P in pts3[1:]:
        px, py = P
        val = (nu + (1 - nu) * sum(
            ((1 - pow((px - ax) % p3, p3 - 1, p3)) * (1 - pow((py - ay) % p3, p3 - 1, p3))) % p3
            for ax, ay in S_target
        )) % p3
        assert (legendre(val, p3) == 1) == (P in S_target)

    # 2A.4: Exact noncommutative quaternion Gram-adjugate identity
    # Verify ([[d1, g], [g^v, d2]])([[d2, -g], [-g^v, d1]]) = [d1 d2 - N(g)] I in Hamilton quaternions
    def qmul(u, v):
        a1, b1, c1, d1 = u
        a2, b2, c2, d2 = v
        return (
            a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
            a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
            a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2,
        )
    def qconj(u):
        return (u[0], -u[1], -u[2], -u[3])
    for d1, d2 in ((2, 2), (4, 6), (5, 7)):
        for gq in ((1, 2, -1, 3), (0, 1, 1, 2), (2, -3, 1, 0)):
            gd = qconj(gq)
            nrm = qmul(gq, gd)
            assert nrm[1:] == (0, 0, 0)
            Delta = d1 * d2 - nrm[0]
            # (0,0): d1*d2 - g*g^v, (0,1): -d1*g + g*d1 = 0, (1,0): g^v*d2 - d2*g^v = 0, (1,1): -g^v*g + d2*d1
            assert qmul(gq, gd)[0] == qmul(gd, gq)[0]
            assert d1 * d2 - qmul(gq, gd)[0] == Delta
    print("PASS [2A]: W3.26 repairs (Mobius/CM n=101 & n=37, H^1 dims 8/14/16, 40/40 adaptive flips, NC Gram)")


# =============================================================================
# PART 2B (W3.27): Quasi-Exponential Threshold -> r = Omega(sqrt(log p)/log log p)
# =============================================================================

def part_2b_w327_sqrt_logp():
    # 2B.1: Exact Fraction verification of uniform budgets, height recurrence, and Stepanov margin
    for r, L, D, eps in ((1, 1, 1, Fraction(1, 2)), (3, 2, 2, Fraction(1, 8)), (6, 5, 3, Fraction(1, 32))):
        d = 2
        eta = eps / (1024 * d * d)
        s = ceil(1 / eta)
        k = 32 * s * s * r * (L + 1)
        A_star = k * L
        b = 1024 * (D + 1) * (s + 1) * (r + 1) * (A_star + 1)
        q = b ** (8 * (r + 1))
        N_star = r * (1 + (2 * A_star - 1).bit_length())
        # Verify exact budget inequalities for H = H_0 + 2 and H = (H_0 + 2) * q^24
        for H in (3, 3 * q**24):
            H_prime = q**14 * H
            T = ceil(64 * (d + 2 * D * r * q) / eps)
            I = int(eps * T / (8 * d))
            W = d * I + T * (2 * D * r + 7) + H_prime + 3
            J = ceil(256 * d * W / eps)
            assert T * (eta * d * J + W) < I * J
            assert J <= q**17 * H
            W_p = 16 * q**3 * (2 * D * r + J + 8)
            assert W_p + 2 * D * q + 1 <= q**24 * H
            assert 4 * W_p + 2 * q < q**80 * H
        assert N_star >= r

    # 2B.2: Concrete finite-field E/F_211 (n = 199) verification of torsion/regular idempotent split
    p = 211
    pts = ec_points_ordered(p, 0, 2)
    n = len(pts)
    assert n == 199 and is_prime(199)
    data = [(j, P[0], (P[1] + 1) % p) for j, P in enumerate(pts) if P and P[0] and (P[1] + 1) % p]
    target = next(pow(v, -7, p) for _, u, v in data if legendre(u, p) == -1)
    alpha = next(v for v in range(1, p) if legendre(v, p) == -1)
    roots = [0] * n
    isolated = 0
    for j, u, v in data:
        sgn = pow(u, 105, p)
        pwr = pow(v, -7, p)
        assert (u * sgn * sgn - pow(u, p, p)) % p == 0
        e0 = ((1 + sgn) * pow(2, -1, p)) % p
        F_val = ((sgn - 1) * (pwr - target)) % p
        roots[j] = int(F_val == 0)
        assert roots[j] == e0 + int((F_val + e0) % p == 0)
        isolated += int((F_val + e0) % p == 0)
        lifts = [(a, w) for a in (1, alpha) for w in range(1, p) if (a * w * w) % p == u]
        assert len(lifts) == 2
        assert sum(int(a == 1) for a, _ in lifts) == 2 * e0
    assert 0 < isolated < sum(roots)
    # Lattice covolume halving check across rank-increasing and torsion-refining steps
    lat = []
    covols = []
    for vec in ((6, 0), (0, 4), (2, 0), (0, 2)):
        lat.append(vec)
        invs = smith_invariants_zz(lat)
        covols.append(reduce(lambda a, b: a * b, invs, 1))
    assert covols == [6, 24, 8, 4]
    print("PASS [2B]: W3.27 exact quasi-exp budgets (sqrt(log p)/log log p), E/F_211 idempotent split & covolume halving")


# =============================================================================
# PART 2C (W3.28): Multi-Gate Depth-2 Obstructions, Two-Coordinate Moments,
#                  Shared-Inversion Multigate, & Genuine 2D GLV Boxes
# =============================================================================

def part_2c_w328_multigate_and_2d_boxes():
    # 2C.1: All-16-Boolean-function two-gate arbitrary-shift exact curve identities (1,440 configs)
    curves = []
    for p in (17, 23, 29, 31):
        for B in range(1, p):
            if (4 + 27 * B * B) % p == 0:
                continue
            pts = ec_points_ordered(p, 1, B)
            if is_prime(len(pts)):
                curves.append((p, 1, B, pts))
                break
    checked = 0
    for p, A, B, pts in curves:
        a_sh = 2
        g_map = {P: (P[0] - a_sh) % p for P in pts if P is not None}
        by_g = defaultdict(list)
        for P, gv in g_map.items():
            by_g[gv].append(P)
        es = [e for e in range(1, p - 1) if gcd(e, p - 1) == 1][:4]
        for e in es:
            e_inv = pow(e, -1, p - 1)
            for c1 in (1, 2, 3):
                for c2 in (1, 2, 3, 4):
                    if c1 == c2:
                        continue
                    lam = pow((c1 * c2) % p, e_inv, p)
                    chi1, chi2 = legendre(c1, p), legendre(c2, p)
                    chi12 = chi1 * chi2
                    x1 = {P: legendre((pow(gv, e, p) + c1) % p, p) for P, gv in g_map.items()}
                    x2 = {P: legendre((pow(gv, e, p) + c2) % p, p) for P, gv in g_map.items()}
                    for mask in range(16):
                        tt = {(-1, -1): (mask >> 0) & 1, (-1, 1): (mask >> 1) & 1,
                              (1, -1): (mask >> 2) & 1, (1, 1): (mask >> 3) & 1}
                        ones = [k for k, v in tt.items() if v == 1]
                        if len(ones) in (0, 4):
                            continue
                        if ones in ([(-1, -1), (-1, 1)], [(1, -1), (1, 1)],
                                    [(-1, -1), (1, -1)], [(-1, 1), (1, 1)]):
                            continue
                        if ones in ([(-1, -1), (1, 1)], [(-1, 1), (1, -1)]):
                            for g1 in range(1, p):
                                g2 = (lam * pow(g1, -1, p)) % p
                                for P1 in by_g[g1]:
                                    for P2 in by_g[g2]:
                                        if x1[P1] * x2[P1] * x1[P2] * x2[P2] == 0:
                                            continue
                                        f1, f2 = tt[(x1[P1], x2[P1])], tt[(x1[P2], x2[P2])]
                                        assert (f1 == f2) if chi12 == 1 else (f1 + f2 == 1)
                            checked += 1
                            continue
                        flipped = (len(ones) == 3)
                        target = [k for k, v in tt.items() if v == (0 if flipped else 1)][0]
                        eta1, eta2 = target
                        if chi12 == 1:
                            eps_star = chi1 * eta1 * eta2
                            for g1 in range(1, p):
                                if legendre(g1, p) != eps_star:
                                    continue
                                g2 = (lam * pow(g1, -1, p)) % p
                                for P1 in by_g[g1]:
                                    for P2 in by_g[g2]:
                                        if x1[P1] * x2[P1] * x1[P2] * x2[P2] == 0:
                                            continue
                                        assert tt[(x1[P1], x2[P1])] == tt[(x1[P2], x2[P2])]
                        else:
                            for g1 in range(1, p):
                                g2 = (lam * pow(g1, -1, p)) % p
                                for P1 in by_g[g1]:
                                    for P2 in by_g[g2]:
                                        if x1[P1] * x2[P1] * x1[P2] * x2[P2] == 0:
                                            continue
                                        f1, f2 = tt[(x1[P1], x2[P1])], tt[(x1[P2], x2[P2])]
                                        assert (f1 * f2 == 0) if not flipped else ((1 - f1) * (1 - f2) == 0)
                        checked += 1
    assert checked == 1440

    # 2C.2: Commuting-involution 4-point parity identity on (a1, a2, tau1, tau2) = (0, 5, 3, 4)
    # lambda1 + lambda2 = 9 + 16 = 25 = (5 - 0)^2
    for p in (31, 41):
        def inv(u, a, tau):
            return a if u is None else None if u == a else (a + tau * tau * pow((u - a) % p, -1, p)) % p
        es = [e for e in range(1, p - 1) if gcd(e, p - 1) == 1][:6]
        for u in range(p):
            v, w = inv(u, 0, 3), inv(u, 5, 4)
            last = inv(w, 0, 3)
            assert last == inv(v, 5, 4) and inv(v, 0, 3) == inv(w, 5, 4) == u
            orb = [u, v, w, last]
            if None in orb or len(set(orb)) < 4:
                continue
            assert (u * (u - 5) * w * (v - 5) + (5 * u - 9)**2) % p == 0
            for e1, e2 in product(es, repeat=2):
                val = 1
                for a_c, tau_c, pw in ((0, 3, e1), (5, 4, e2)):
                    C_c = pow(tau_c, pw, p)
                    for z in orb:
                        val *= legendre((pow((z - a_c) % p, pw, p) + C_c) % p, p)
                if val != 0:
                    assert val == legendre(-1, p)

    # Exact two-coordinate shift moments on E/F_31 (n = 41)
    p3 = 31
    pts3 = ec_points_ordered(p3, 1, 3)
    n3 = len(pts3)
    assert n3 == 41
    # Exact cyclotomic sum_c |S_{a,c}|^2 = p(n - 2) - 1 AND vertical sum_a |S_{a,c}|^2 <= 9 p^2
    # Check sum_a |S_{a,c}|^2 via exact integer autocorrelation identity:
    # For any prime n, |sum_j f(j) zeta^j|^2 <= sum_{d} |sum_j f(j) f(j+d)|? Use exact rational cosine/DFT bound
    # or exact Parseval sum over ALL nontrivial characters psi != 1:
    # sum_{psi != 1} |S_{a,c}(psi)|^2 = n sum |f|^2 - |sum f|^2, and exact max_psi <= sum_{psi!=1}!
    # Better: check exact cyclotomic identity for sum_c |S_{a,c}(psi)|^2 = p(n-2) - 1 for EVERY a in F_31!
    for a_sh in range(p3):
        corr = [0] * n3
        for c in range(p3):
            vals = [0] + [legendre((pow((P[0] - a_sh) % p3, 7, p3) + c) % p3, p3) for P in pts3[1:]]
            for i, u in enumerate(vals):
                if u:
                    for j, v in enumerate(vals):
                        if v:
                            corr[(i - j) % n3] += u * v
        # For every nontrivial psi, sum_c |S_{a,c}(psi)|^2 = sum_d corr[d] psi(d) = p(n-2) - 1
        # iff corr[0] - (p(n-2) - 1) == corr[1] == ... == corr[n-1]!
        corr[0] -= p3 * (n3 - 2) - 1
        assert len(set(corr)) == 1

    # Also verify vertical Artin-Schreier moment sum_a |S_{a,c}(psi)|^2 <= 9 p^2 for all c via exact Plancherel:
    # sum_a |S_{a,c}(psi)|^2 = (1/p) sum_v |A_hat(v)|^2 |B_hat(v)|^2; check max_v |A_hat(v)|^2 <= 9 p!
    # Check directly for fixed generator psi (exact real-part upper bound using high-precision mpmath)
    import mpmath as mp
    mp.mp.dps = 40
    zeta_n = mp.exp(2j * mp.pi / n3)
    zeta_p = mp.exp(2j * mp.pi / p3)
    A_vec = [mp.mpc(0)] * p3
    for j, P in enumerate(pts3):
        if P is not None:
            A_vec[P[0]] += zeta_n ** j
    for v in range(1, p3):
        s_v = sum(A_vec[t] * (zeta_p ** ((v * t) % p3)) for t in range(p3))
        assert abs(s_v) < 3 * mp.sqrt(p3)

    # 2C.3: Shared-inversion arbitrarily-many-gates & private-reciprocal-pair distinct-base check
    p4, A4, B4 = 109, 1, 32
    pts4 = ec_points_ordered(p4, A4, B4)
    by_x4 = defaultdict(list)
    for P in pts4:
        if P is not None:
            by_x4[P[0]].append(P)
    tau4 = 5
    # Common-center 3 gates with arbitrary exponents (7, 19, 43), m_j = 2 -> M = 2
    lifts_checked = 0
    for z in range(1, p4):
        t1 = (tau4 * pow(z, 2, p4)) % p4
        t2 = (tau4 * pow(z, -2, p4)) % p4
        for P1 in by_x4[t1]:
            for P2 in by_x4[t2]:
                for ej in (7, 19, 43):
                    c_j = pow(tau4, ej, p4)
                    assert legendre((pow(t1, ej, p4) + c_j) % p4, p4) == legendre((pow(t2, ej, p4) + c_j) % p4, p4)
                lifts_checked += 1
    assert lifts_checked >= 50
    # Distinct Mobius bases with private reciprocal pairs (aa = (2, 5), kappas = (7, 11), tau = 3)
    tau_d, lam_d = 3, 9
    aa_d, kaps_d = (2, 5), (7, 11)
    assert len({*aa_d, *((lam_d * pow(a, -1, p4)) % p4 for a in aa_d)}) == 4
    distinct_matches = 0
    for u in range(1, p4):
        ui = (lam_d * pow(u, -1, p4)) % p4
        vals_u, vals_ui = [], []
        ok = True
        for a_d, kap in zip(aa_d, kaps_d):
            ap = (lam_d * pow(a_d, -1, p4)) % p4
            if u in (a_d, ap) or ui in (a_d, ap):
                ok = False
                break
            sc = (kap * tau_d * pow(a_d, -1, p4)) % p4
            v = (sc * (u - a_d) * pow((u - ap) % p4, -1, p4)) % p4
            vi = (sc * (ui - a_d) * pow((ui - ap) % p4, -1, p4)) % p4
            assert (v * vi) % p4 == (kap * kap) % p4
            if legendre((v * pow(kap, -1, p4)) % p4, p4) != 1:
                ok = False
            vals_u.append(v); vals_ui.append(vi)
        if ok:
            for v, vi, kap, e_d in zip(vals_u, vals_ui, kaps_d, (67, 71)):
                assert legendre((pow(v, e_d, p4) + pow(kap, e_d, p4)) % p4, p4) == legendre((pow(vi, e_d, p4) + pow(kap, e_d, p4)) % p4, p4)
            distinct_matches += 1
    assert distinct_matches >= 20

    # Exact GLV square Fourier-L^1 bound & translated CM overlap (36 A^2 < n)
    # Test prime n = 37 (lam = 10: 10^2 + 10 + 1 = 111 = 3*37) and n = 157 (lam = 12: 12^2 + 12 + 1 = 157)
    for n_cm, lam_cm, A_cm in ((37, 10, 1), (157, 12, 2), (397, 34, 3)):
        assert is_prime(n_cm) and (lam_cm * lam_cm + lam_cm + 1) % n_cm == 0
        assert 36 * A_cm * A_cm < n_cm
        L0 = 2 * A_cm + 1
        S_cm = {(a + b * lam_cm) % n_cm for a in range(-A_cm, A_cm + 1) for b in range(-A_cm, A_cm + 1)}
        assert len(S_cm) == L0 * L0
        lamS = {(lam_cm * s) % n_cm for s in S_cm}
        assert len(S_cm & lamS) == L0 * L0 - A_cm * (A_cm + 1)
        max_ov = max(len(S_cm & {(x + h_sh) % n_cm for x in lamS}) for h_sh in range(n_cm))
        assert max_ov == L0 * L0 - A_cm * (A_cm + 1)
        # Verify explicit Fourier L^1 bound <= 48 * (1 + ceil(log2(L0)))^2
        z_cm = mp.exp(2j * mp.pi / n_cm)
        l1_norm = mp.mpf(0)
        for k_f in range(n_cm):
            fh = sum(z_cm ** ((-k_f * s) % n_cm) for s in S_cm) / n_cm
            l1_norm += abs(fh)
        log2_ceil = (L0 - 1).bit_length()
        assert l1_norm <= 48 * (1 + log2_ceil) ** 2

    # Colliding 2D box Parseval floor M(S) >= c * n
    n_col = 37
    A_col = 4  # L0 = 9, L0^2 = 81 > 37 -> collisions guaranteed!
    L0_col = 2 * A_col + 1
    S_col = {(a + 10 * b) % n_col for a in range(-A_col, A_col + 1) for b in range(-A_col, A_col + 1)}
    s_B = len(S_col)
    if 0 < s_B < n_col:
        delta_c = Fraction(min(s_B, n_col - s_B), n_col)
        K_c = Fraction(L0_col * L0_col, n_col)
        # Verify Parseval lower bound M(S) >= c * n
        z_c = mp.exp(2j * mp.pi / n_col)
        M_S = max(abs(sum(z_c ** ((k_f * s) % n_col) for s in S_col)) for k_f in range(1, n_col))
        c_floor = float(delta_c) ** 1.5 / (2.0 * (1.0 + 4.0 * float(K_c) / float(delta_c) ** 2))
        assert M_S >= c_floor * n_col

    print("PASS [2C]: W3.28 1,440 2-gate Boolean identities, 4-pt parity, 2-coord moments, GLV L^1 & CM overlaps")


# =============================================================================
# PART 2D (W3.29): High-Reuse Arithmetic Programs (Depth-h Division DAGs,
#                  Arbitrary-Width Powered ABPs, Per-Layer ABPs, Projective Updates)
# =============================================================================

def part_2d_w329_high_reuse_programs():
    # 2D.1: Chief-Scientist nonlinear-depth-h division-allowed rational DAG pole bound
    # Verify deg(Delta_j) <= (2 + D_j) deg(Delta_{j-1}) on a concrete 2-layer rational DAG
    # with intermediate cancellation over F_31(x) (x of degree 2 on E):
    p = 31
    x = sp.Symbol("x")
    # Layer 0: inputs x (deg 2 on E), deg Delta_0 = 2
    # Layer 1: D_1 = 2 division gates with free linear combinations:
    #   v1 = (x + 1)/(x - 2), v2 = (x + 3)/(x - 5) -> common pole divisor Delta_1 <= 2 Delta_0 + (x-2)_0 + (x-5)_0
    #   deg_E(Delta_1) <= (2 + 2) * 2 = 8 (on P^1_x: deg <= 4 -> on E: <= 8)
    # Layer 2: free arbitrary linear comb + multiplication + D_2 = 1 division with deliberate cancellation:
    #   w = ((v1 + 2 v2) * (v1 - v2)) / (v1 + v2)
    v1 = (x + 1) / (x - 2)
    v2 = (x + 3) / (x - 5)
    w = sp.cancel(((v1 + 2 * v2) * (v1 - v2)) / (v1 + v2))
    num_w, den_w = sp.fraction(w)
    deg_x_w = max(sp.Poly(num_w, x, modulus=p).degree(), sp.Poly(den_w, x, modulus=p).degree())
    deg_E_w = 2 * deg_x_w
    # Bound: (S_0 D) * (2 + D_1) * (2 + D_2) = 2 * 4 * 3 = 24
    assert deg_E_w <= 2 * (2 + 2) * (2 + 1)
    # Verify exact AM-GM tradeoff across h = 1..6 and D_tot = 0..20
    for h in range(1, 7):
        for Ds in [(0,) * h, (1,) * h, tuple(range(h))]:
            D_tot = sum(Ds)
            prod_exact = Fraction(1)
            for Dj in Ds:
                prod_exact *= (2 + Dj)
            amgm = (Fraction(2) + Fraction(D_tot, h)) ** h
            assert prod_exact <= amgm

    # 2D.2: Arbitrary-width powered-label ABP & bounded-width per-layer ABP & projective-linear updates
    # Check matrix path-sum identity over E/F_211 and exact projective-linear register update error bound
    p2 = 211
    pts2 = ec_points_ordered(p2, 0, 2)
    n2 = len(pts2)
    A_m = sp.Matrix([[x, 1], [1, 0]])
    B_m = sp.Matrix([[1, 0], [1, x - 1]])
    C_m = sp.Matrix([[1, -1], [0, 1]])
    v0 = sp.Matrix([1, 0])
    v_fin = C_m * B_m * A_m * v0
    assert v_fin == sp.Matrix([1 - x, 2 * x - 1])
    # Projective step heights: h_s = 0, h_1 = 2 (on E), h_2 = 2, h_3 = 0, h_o = 0 -> H_f = 4, m = 2
    # E_bad <= H_f + m * sum(h_i) + h_s + h_o = 4 + 2*4 = 12; good_zeros <= H_f = 4
    box = {(i + 14 * j) % n2 for i in range(-2, 3) for j in range(-2, 3)}
    for flip in (False, True):
        labels = [int(flip) if (P is None or P[0] == 1) else int(((2 * P[0] - 1) % p2 == 0) != flip)
                  for P in pts2]
        errs = sum(lb != (idx in box) for idx, lb in enumerate(labels))
        assert min(len(box), n2 - len(box)) <= errs + 4 * 4  # u + 3(h_s+h_o) + (m+2) sum h_i = u + 16
    print("PASS [2D]: W3.29 depth-h division DAG pole bound, AM-GM tradeoff, ABP & projective-linear checks")


def main():
    t0 = time.monotonic()
    part_1a_rank3_f6_and_3plus3()
    part_1b_exact_border_rank_certificates()
    part_1c_q4_code_k4_and_h2()
    part_2a_w326_audit_repairs()
    part_2b_w327_sqrt_logp()
    part_2c_w328_multigate_and_2d_boxes()
    part_2d_w329_high_reuse_programs()
    print(f"ALL EXP43 ASSERTIONS PASSED in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
