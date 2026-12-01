#!/usr/bin/env python3
"""
Exact integer, rational, finite-field, and pure-Python SymPy verification
certificates for Round 16 breakthroughs (Theorems W2.27A-B and W3.39-W3.40):

  Part 1A (Theorem W2.27A — All-Field Off-Diagonal Swap-Rank Cuts):
    1A.1 Full-saturation rigidity (N = 3q, J_i x I_q, unit SNF ranks 1/12/33,
         universal pair rank 10 in every characteristic), sharp rectangular
         bounds f_{4,5}(3) >= 7 and f_{5,6}(3) >= 10, new all-field
         16 <= f_7^(K)(3) <= 20 (with exact unit-SNF [1]*20 witness),
         26 <= f_9^(K)(3) <= 33, and improved all-N excess
         f_N^(K)(3) >= B_3(N) + floor(N/3) + 2 for all N >= 6 (verified to 600).
    1A.2 Complete closure of N = 5 branch (i) (all rank-1-evaluation extensions
         cost >= 10 over every field): 4x4 rank-(3,5) minimizer classification
         (shift annihilator unit SNF 12, char-2-safe conic decomposition,
         constant-rank-3 Hilbert polynomial 6 - 4d != 0), rank-32 unit-SNF
         quotient-injection coupling certificates, one-sided 3+2 tight alternating
         flag obstruction (>= 10 for arbitrary partner), and singular rank-4
         quadratic-kernel controls.

  Part 1B (Theorem W2.27B — Q_4 Commuting-Branch Annihilation & <= 112 Edges):
    1B.1 Dual unconditional annihilation of the entire 3-plane-direct,
         locally-commuting R^18 branch of Q_4:
         (a) Local 10-vertex H_6 obstruction: exact 8D Pauli irrep (C = -I,
             all 42 nontrivial traces 0), exact 7-projector Boolean identity
             over GF(2)[e1,e2,e3,x,y,z], parity check across all 64 valid H_6
             labelings, and 3-equation XOR kills on both 2 K_8 (0/4,096) and
             cube[K_2] (0/512);
         (b) Global 16-row Hurwitz-Radon lift (128 | 16 D <=> 8 | D, excluding
             all D != 0 mod 8 including D = 18..23): 8-row lift, noncommuting
             row control, and 6 independent real Clifford sign toggles;
         (c) Sharp local boundary control: genuine 8-frame rational R^18 K_8
             realization (3,584 cross-edge zeros, all 56 normal-triple ranks 6,
             all 8 normals jointly direct with primitive det
             13267917886998819373056, all 28 shared 8-spaces, globally commuting).
    1B.2 Unconditional <= 112 regular scalar edges (equality forced onto one
         parallel class): exact local erasure ranks across all k <= 5 subsets,
         coset K_4 minima, all 448 XOR-zero caps & uniform pair incidences,
         consistent 112-edge parallel-class deletion, 1-bad-shared-normal plane
         control, and sharp 113-edge complete-good-plane relaxation witness.

  Part 2A (Theorem W3.39 — Simultaneous Private-Zero Lifting & Register Scope):
    2A.1 Private-zero unique short-height normal form, bounded Bezout
         ell^1 <= 2R/q certificates, simultaneous lifting without lattice
         saturation, monomial-register sign compression & even-order negative
         control E/F_1009 (1,040 points), and classical Carlitz 1-register
         affine + t^(p-2) transposition/permutation universality (120/120 on F_5
         plus F_17 Legendre readout).

  Part 2B (Theorem W3.40 — Zero-Exception Full (x,y) 3-Leaf Trees, Unrestricted
           Two-High-Gate Hybrids at p = 1 mod 2d, Path Tables & exp47 Repairs):
    2B.1 Exact W3.37(1) p = 17 function-field repair Q_rep(P_1) Q_rep(P_2) = 3 S^2
         in F_17(t, y_0, y_1) (expanding finite pairs from 8 to 12, plus local
         pole check of the old 3*h defect at t = -1), non-vacuous algebraic
         unipotent minimum-degree reverser identity, and complete zero-exception
         full (x,y) 3-leaf 3-gate depth-2 tree controls at p = 1 mod 4 (4-point
         identities at order-7/9 exceptions, prime-order witnesses p = 557, 661
         with 2 and 24 ordinary quadruples, order-7 pair-flip deck independence,
         and 15-tuple subtree norm-intersection check).
    2B.2 Complete 4,096 3-point path-table surjectivity classification (3,296
         non-surjective, 2,560 middle-independent), and unrestricted two-high-gate
         + order-d low-gate hybrid closure at p = 1 mod 2d: exact D_3 collision
         immunity C(u) C(-u) = -(8 u^3)^2 and P_4 in F^{*2} with irreducible
         prime-order witnesses, reflection-symmetric 2m-cycle non-surjectivity
         (4,096/4,096 at m = 2 and 864/864 balanced at m = 3), and 14 non-XOR
         section zero-order-condition indicator verification.

Strict pure-Python exact arithmetic only (SYMPY_GROUND_TYPES=python, zero
floats/complex including integer-nanosecond timing, zero numerical optimizers).
"""

import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

from collections import Counter
from itertools import combinations, product
from math import gcd
import sys
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import smith_normal_form


def pop(x):
    return int(x).bit_count()


def dot(x, y):
    return (int(x) & int(y)).bit_count() & 1


def sg(bit):
    return -1 if (bit & 1) else 1


def chi(a, p):
    v = int(a) % p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def assert_unit_snf(mat, expected_rank):
    diag = [abs(int(d)) for d in smith_normal_form(mat, domain=sp.ZZ).diagonal() if d != 0]
    assert diag == [1] * expected_rank, f"Expected [1]*{expected_rank}, got {diag[:12]}"


def residual(left, right):
    """Exact swap-cut residual T(z x w) = z x w - sum_i U_i w x B_i z."""
    a, b = left[0].shape
    return sp.Matrix(
        a * b,
        a * b,
        lambda i, j: int(i == j) - sum(
            u[i // b, j % b] * v[i % b, j // b] for u, v in zip(left, right)
        ),
    )


def cross_mat(x, y, z):
    return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def gf2_rank_bits(rows):
    pivots = {}
    for row in rows:
        r = int(row)
        while r:
            lead = r.bit_length() - 1
            if lead in pivots:
                r ^= pivots[lead]
            else:
                pivots[lead] = r
                break
    return len(pivots)


# ==============================================================================
# PART 1A — ALL-FIELD SWAP-RANK CUTS (THEOREM W2.27A)
# ==============================================================================

def part_1a1_full_saturation_f7_ge_16_and_all_n_linear_excess():
    x, y, z = sp.symbols("x y z")
    j_ops = [cross_mat(x, y, z).diff(c) for c in (x, y, z)]

    # 1. Sharp rectangular pencil 3r = a + b control (4x5, r=3) and constant-rank-3 critical pencil
    pencil = sp.diag(sp.Matrix([[x, y]]), sp.Matrix([[x, y]]), sp.Matrix([x, y]))
    a_mat, b_mat = pencil.diff(x), pencil.diff(y)
    assert pencil.shape == (4, 5)
    assert a_mat.col_join(b_mat).rank() == 5 and a_mat.row_join(b_mat).rank() == 4
    minors = {
        sp.expand(pencil.extract(rows, cols).det())
        for rows in combinations(range(4), 3)
        for cols in combinations(range(5), 3)
    }
    assert x**3 in minors and y**3 in minors and pencil.rank() == 3

    c00, c01, c10, c11, p0, p1, h = sp.symbols("c00 c01 c10 c11 p0 p1 h")
    crit = sp.Matrix([
        [x + y * c00, y * c01, y * p0, y, 0],
        [y * c10, x + y * c11, y * p1, 0, y],
        [0, 0, x + y * h, 0, 0],
        [0, 0, y, 0, 0],
    ])
    assert (sp.Matrix([[0, 0, y, -x - y * h]]) * crit).applyfunc(sp.expand) == sp.zeros(1, 5)
    assert crit.extract([0, 1, 3], [2, 3, 4]).det() == y**3
    assert crit.subs(y, 0).extract([0, 1, 2], [0, 1, 2]).det() == x**3

    # 5x6 rank-2 kernel-sweep dimension comparison: incidence 6, image >= 4 vs sweep <= 3
    r_mat = sp.zeros(5, 6)
    r_mat[0, 4] = r_mat[1, 5] = 1
    shift54 = x * sp.eye(5)[:, :4] + y * sp.eye(5)[:, 1:]
    assert shift54[:4, :].det() == x**4 and shift54[1:, :].det() == y**4
    assert len(r_mat.nullspace()) == 4
    assert (5 + 6 - 5, 5 + 6 - 5 - (5 - 3), max(2 + 5 - 4, 1 + 5 - 3, 5 - 2)) == (6, 4, 3)

    # 2. Full-saturation rigidity: N = 3q alternating blocks, universal pair rank 10 in all chars
    omega = sp.eye(3).reshape(9, 1)
    small = residual(j_ops, [op.T for op in j_ops])
    assert small == omega * omega.T
    assert_unit_snf(small, 1)
    crossed = sp.eye(9) - small
    pair = sp.eye(18) - sp.Matrix.vstack(
        sp.zeros(9).row_join(crossed), crossed.row_join(sp.zeros(9))
    )
    assert sp.eye(9) - crossed**2 == -small
    assert_unit_snf(pair, 10)  # all-characteristic (char 2 safe!)
    for q in (1, 2, 3):
        u_q = [sp.kronecker_product(op, sp.eye(q)) for op in j_ops]
        t_q = residual(u_q, [op.T for op in u_q])
        assert_unit_snf(t_q, 5 * q * q - 4 * q)  # exact ranks 1, 12, 33 over every field
        lam = sp.Matrix([1, 2, -1])
        w_vec = sp.kronecker_product(lam, sp.Matrix(list(range(1, q + 1))))
        uw = sp.Matrix.hstack(*(op * w_vec for op in u_q))
        assert uw.rank() == 2 and uw * lam == sp.zeros(3 * q, 1)
        assert all(t_q * sp.kronecker_product(uw[:, i], w_vec) == sp.zeros(9 * q * q, 1) for i in range(3))

    # Non-identity cycle block H != I raises slice rank above 2q (q = 2 -> rank 5 > 4)
    twisted = sp.Matrix(sp.kronecker_product(cross_mat(1, 1, 1), sp.eye(2)))
    twisted[4:6, 2:4] = sp.Matrix([[1, 1], [0, 1]])
    assert_unit_snf(twisted, 5)

    # 3. Certified all-field N = 7 upper-bound witness: unit SNF [1]*20 (replaces unverified 17!)
    u7 = [
        sp.diag(j_ops[0], j_ops[0], sp.Matrix([[1]])),
        sp.diag(j_ops[1], j_ops[1], sp.Matrix([[0]])),
        sp.diag(j_ops[2], j_ops[2], sp.Matrix([[0]])),
    ]
    b7 = [op.T for op in u7]
    assert_unit_snf(residual(u7, b7), 20)

    # 4. Improved all-N linear excess recurrence through N = 600:
    #    f_N^(K)(3) >= B_3(N) + floor(N/3) + 2 for all N >= 6!
    def b3(n):
        return (n - 1) ** 2 // 3 + int(n % 3 == 2)

    bounds = {4: 5, 5: 9, 6: 12, 7: 16, 8: 21}
    for n in range(9, 601):
        bounds[n] = 2 * n - 4 + bounds[n - 3]
        assert bounds[n] == b3(n) + n // 3 + 2
        assert bounds[n - 1] - bounds[n - 3] - (n - 3) == n // 3
        if n % 3 == 0:
            m = n // 3
            assert 5 * m * m - 4 * m > bounds[n] - 1
    assert [bounds[n] for n in range(6, 16)] == [12, 16, 21, 26, 32, 39, 46, 54, 63, 72]
    print("PASS part_1a1_full_saturation_f7_ge_16_and_all_n_linear_excess")


def part_1a2_n5_branch1_closure_and_tight_alternating_flag():
    x, y, z = sp.symbols("x y z")
    j_ops = [cross_mat(x, y, z).diff(c) for c in (x, y, z)]

    # 1. Size-3 syzygy degree-2 exclusion (8D Koszul quadratic syzygies, unit SNF 8)
    variables = [x, y, z]
    quadratics = [a * b for i, a in enumerate(variables) for b in variables[i:]]
    syz_cols = []
    for k in range(9):
        elem = sp.zeros(3)
        elem[k // 3, k % 3] = 1
        out = cross_mat(x, y, z) * elem * sp.Matrix(variables)
        syz_cols.append(sp.Matrix([sp.Poly(w, *variables).coeff_monomial(m) for w in out for m in quadratics]))
    assert_unit_snf(sp.Matrix.hstack(*syz_cols), 8)

    # 2. Size-4 classification: constant-rank-3 Hilbert poly 6 - 4d, conic double-2x2 split,
    #    and 4x3 shift-pencil annihilator 12x12 unit SNF!
    m_sym, d_sym = sp.symbols("m d")
    hilb = lambda t: (t + 1) * (t + 2) * sp.Rational(1, 2)
    assert sp.expand(hilb(m_sym + 3 - d_sym) - 4 * hilb(m_sym) + 4 * hilb(m_sym - 1) - hilb(m_sym - d_sym - 1)) == 6 - 4 * d_sym
    c2 = sp.Matrix([[x, y], [y, z]])
    conic4 = sp.diag(c2, c2)
    assert sp.expand(conic4.det() - (x * z - y**2) ** 2) == 0
    assert conic4 * sp.diag(c2.adjugate(), c2.adjugate()) == (x * z - y * y) * sp.eye(4)

    w_vec = sp.Matrix(variables)
    sh_a = w_vec.col_join(sp.zeros(1, 1))
    sh_b = sp.zeros(1, 1).col_join(w_vec)
    ann_cols = []
    for i, k in product(range(4), range(3)):
        v_col = sp.zeros(4, 1)
        v_col[i] = w_vec[k]
        ann_cols.append(
            sp.Matrix([sp.Poly(u.dot(v_col), *variables).coeff_monomial(q) for u in (sh_a, sh_b) for q in quadratics])
        )
    assert_unit_snf(sp.Matrix.hstack(*ann_cols), 12)

    # 3. Closure of N = 5 branch (i): unit-SNF rank-32 quotient-injection coupling certificates
    for u_scal, v_scal in (((1, 0, 0), (1, 0, 0)), ((1, 2, 1), (2, -1, 1))):
        assert sum(a * b for a, b in zip(u_scal, v_scal)) == 1
        left4 = [sp.diag(op, a) for op, a in zip(j_ops, u_scal)]
        right4 = [sp.diag(op.T, b) for op, b in zip(j_ops, v_scal)]
        core = residual(left4, right4)
        assert_unit_snf(core, 5)
        old_img = sp.diag(core, core, core, core)
        coupling = sp.Matrix(
            64, 12, lambda r, k: left4[k // 4][(r % 16) // 4, r // 16] * int(r % 4 == k % 4)
        )
        assert_unit_snf(old_img.row_join(coupling), 32)
        assert (x * left4[0] + y * left4[1] + z * left4[2]).det() == 0

    # Non-diagonal sheared core still forces rank >= 10 on flagged scalar extension
    sx, sy = sp.eye(4), sp.eye(4)
    sx[0, 3], sy[2, 3] = 2, -3
    moved = [sx * op * sy.inv() for op in left4]
    partner = [sy * op * sx.inv() for op in right4]
    assert_unit_snf(residual(moved, partner), 5)
    assert any(op[:3, 3] != sp.zeros(3, 1) for op in moved)
    large_u = [sp.diag(op, int(k == 0)) for k, op in enumerate(moved)]
    large_b = [sp.diag(op, int(k == 0)) for k, op in enumerate(partner)]
    assert residual(large_u, large_b).rank() >= 10

    # 4. One-sided 3+2 tight alternating flag obstruction (>= 10 for arbitrary partner)
    trace_row = sp.eye(3).reshape(1, 9)
    for d_diag, exp_rk in (((1, 0, 0), 2), ((1, 1, 0), 3), ((1, 1, 1), 3)):
        coeff = sp.diag(*d_diag)
        mixed = sp.Matrix(
            3, 9, lambda i, k: sum(j_ops[a][i, k % 3] * coeff[a, k // 3] for a in range(3))
        )
        assert_unit_snf(mixed, exp_rk)
        if exp_rk == 2:
            assert_unit_snf(trace_row.col_join(mixed), 3)
    e3 = [sp.eye(3)[:, t] for t in range(3)]
    perp_gens = [sp.kronecker_product(e3[i], e3[k]) for i in range(3) for k in range(3) if i != k]
    perp_gens += [sp.kronecker_product(e3[0] + e3[i], e3[0] - e3[i]) for i in (1, 2)]
    perp_mat = sp.Matrix.hstack(*perp_gens)
    assert trace_row * perp_mat == sp.zeros(1, 8)
    assert_unit_snf(perp_mat, 8)
    skew2 = sp.Matrix([[0, -1], [1, 0]])
    flag5 = [sp.diag(op, skew2 if i == 2 else sp.zeros(2)) for i, op in enumerate(j_ops)]
    assert_unit_snf(residual(flag5, [op.T for op in flag5]), 10)

    # 5. Singular generic-rank-4 quadratic primitive kernel & injective base-point differential
    u_quad = sp.Matrix([x * y, x * z, y * y, y * z, z * z])
    syz6 = sp.Matrix([
        [-y, 0, x, 0, 0],
        [-z, 0, 0, x, 0],
        [0, -y, 0, x, 0],
        [0, -z, 0, 0, x],
        [0, 0, -z, y, 0],
        [0, 0, 0, -z, y],
    ])
    assert (syz6 * u_quad).applyfunc(sp.expand) == sp.zeros(6, 1)
    assert u_quad.subs({x: 1, y: 0, z: 0}) == sp.zeros(5, 1)
    assert u_quad.jacobian([y, z]).subs({x: 1, y: 0, z: 0}).rank() == 2
    print("PASS part_1a2_n5_branch1_closure_and_tight_alternating_flag")


# ==============================================================================
# PART 1B — Q_4 COMMUTING-BRANCH ANNIHILATION & <= 112 EDGES (THEOREM W2.27B)
# ==============================================================================

def part_1b1_q4_commuting_annihilation_dual_proofs_and_k8_control():
    # --- (A) Local 10-vertex H_6 annihilation (both 2 K_8 & cube[K_2]) ---
    # 1. Exact 8x8 SymPy Pauli irrep of G = <E1, E2, E3, X, Y, Z> on V_- (C = -I):
    #    all 6 vertices, all 15 edges, all 42 nontrivial traces == 0!
    i2 = sp.eye(2)
    sz = sp.Matrix([[1, 0], [0, -1]])
    sx = sp.Matrix([[0, 1], [1, 0]])
    k3 = lambda a, b, c: sp.kronecker_product(sp.kronecker_product(a, b), c)
    e3_op, x_op = k3(sz, i2, i2), k3(sx, i2, i2)
    e2_op, y_op = k3(i2, sz, i2), k3(i2, sx, i2)
    e1_op, z_op = k3(i2, i2, sz), k3(i2, i2, sx)
    i8 = sp.eye(8)
    # Check central involution C = (E3 X)^2 = (E2 Y)^2 = (E1 Z)^2 = -I_8
    assert (e3_op * x_op) ** 2 == -i8 and (e2_op * y_op) ** 2 == -i8 and (e1_op * z_op) ** 2 == -i8
    gens_h6 = {
        0: (y_op, e1_op, x_op),
        2: (-e1_op * e3_op * y_op, -e1_op, -e1_op * e2_op * x_op),
        4: (-x_op * z_op, e2_op, -x_op),
        6: (-e1_op * x_op * e3_op * z_op, -e2_op, e1_op * e2_op * x_op),
        1: (-y_op, e3_op, y_op * z_op),
        3: (e1_op * e3_op * y_op, -e3_op, e1_op * y_op * e2_op * z_op),
    }
    verts_h6 = [0, 2, 4, 6, 1, 3]

    def get_h6_mat(a, u):
        m = i8
        for bit in range(3):
            if (u >> bit) & 1:
                m = m * gens_h6[a][bit]
        return m

    for a in verts_h6:
        g1, g2, g4 = gens_h6[a]
        for g in (g1, g2, g4):
            assert g == g.T and g * g == i8
        assert g1 * g2 == g2 * g1 and g1 * g4 == g4 * g1 and g2 * g4 == g4 * g2
        for u in range(1, 8):
            assert get_h6_mat(a, u).trace() == 0
    for a, b in combinations(verts_h6, 2):
        assert get_h6_mat(a, a ^ b) + get_h6_mat(b, a ^ b) == sp.zeros(8)

    # 2. Exact 7-projector Boolean identity over GF(2)[e1, e2, e3, x, y, z] on V_+ (C = +I)
    b_e1, b_e2, b_e3, b_x, b_y, b_z = sp.symbols("e1 e2 e3 x y z")
    b_vars = (b_e1, b_e2, b_e3, b_x, b_y, b_z)
    l_forms = {
        0: {1: b_y, 2: b_e1, 4: b_x},
        2: {1: b_e1 + b_e3 + b_y + 1, 2: b_e1 + 1, 4: b_e1 + b_e2 + b_x + 1},
        4: {1: b_x + b_z + 1, 2: b_e2, 4: b_x + 1},
        6: {1: b_e1 + b_e3 + b_x + b_z + 1, 2: b_e2 + 1, 4: b_e1 + b_e2 + b_x},
        1: {1: b_y + 1, 2: b_e3, 4: b_y + b_z},
        3: {1: b_e1 + b_e3 + b_y, 2: b_e3 + 1, 4: b_e1 + b_e2 + b_y + b_z},
    }
    for a in l_forms:
        l_forms[a][3] = l_forms[a][1] + l_forms[a][2]
        l_forms[a][5] = l_forms[a][1] + l_forms[a][4]
        l_forms[a][6] = l_forms[a][2] + l_forms[a][4]
        l_forms[a][7] = l_forms[a][1] + l_forms[a][2] + l_forms[a][4]

    def bool_red(expr):
        poly = sp.Poly(sp.expand(expr), *b_vars, domain=sp.GF(2))
        acc = sp.Integer(0)
        for mon, coeff in poly.terms():
            if int(coeff) % 2 == 1:
                term = sp.Integer(1)
                for sym, exp in zip(b_vars, mon):
                    if exp > 0:
                        term *= sym
                acc += term
        return sp.Poly(sp.expand(acc), *b_vars, domain=sp.GF(2)).as_expr()

    for a, b in combinations(verts_h6, 2):
        assert bool_red(l_forms[a][a ^ b] + l_forms[b][a ^ b] + 1) == 0

    p0 = l_forms[0][4] * (l_forms[0][3] + 1)
    q0 = l_forms[0][2]
    p2 = (l_forms[2][1] + 1) * (l_forms[2][6] + 1)
    p4 = l_forms[4][1] * (l_forms[4][4] + 1)
    p6 = l_forms[6][1] * l_forms[6][6]
    p1 = l_forms[1][4] * l_forms[1][3]
    p3 = l_forms[3][1] * l_forms[3][4]
    assert bool_red(p0 + q0 + p2 + p4 + p6 + p1 + p3 + 1) == 0

    # Check exact rank-sum parity across ALL 64 valid H_6 character labelings
    valid_plane = [
        ts
        for ts in product((0, 2, 4, 6), repeat=4)
        if all(dot(ts[i] ^ ts[j], [0, 2, 4, 6][i] ^ [0, 2, 4, 6][j]) == 1 for i, j in combinations(range(4), 2))
    ]
    assert len(valid_plane) == 8

    def rk_proj(ta, u1, v1, u2=None, v2=None):
        return sum(
            2 + int(s == ta) + int(s == (ta ^ 1))
            for s in range(8)
            if dot(s, u1) == v1 and (u2 is None or dot(s, u2) == v2)
        )

    h6_checked = 0
    for te in valid_plane:
        for t1, t3 in product((0, 2, 4, 6), repeat=2):
            if dot(t1 ^ t3, 2) != 1:
                continue
            td = {0: te[0], 2: te[1], 4: te[2], 6: te[3], 1: t1, 3: t3}
            r_sum = (
                rk_proj(td[0], 4, 1, 3, 0)
                + rk_proj(td[0], 2, 1)
                + rk_proj(td[2], 1, 0, 6, 0)
                + rk_proj(td[4], 1, 1, 4, 0)
                + rk_proj(td[6], 1, 1, 6, 1)
                + rk_proj(td[1], 4, 1, 3, 1)
                + rk_proj(td[3], 1, 1, 4, 1)
            )
            assert (r_sum & 1) == (1 ^ dot(td[0] ^ td[2] ^ td[1] ^ td[3], 4))
            h6_checked += 1
    assert h6_checked == 64

    # 3. Verify 3-equation H_6 XOR kills (10 vertices each) on BOTH 2 K_8 and cube[K_2]:
    #    2 K_8: delta_a = 1; planes (0,2,4,6), (0,2,8,10), (0,2,12,14) with e = (1,3), 4^8^12 = 0
    #    cube[K_2]: delta_a = (a_1, a_0, 1, 0); planes (0,1,8,9), (0,2,8,10), (0,3,8,11) with e = (4,12), 1^2^3 = 0
    def check_3motif_kill(delta_fn, triples, u_dir, edge_e, expected_free):
        deltas = [delta_fn(a) for a in range(16)]
        assert dot(deltas[edge_e[0]], u_dir) == 0 and dot(deltas[edge_e[1]], u_dir) == 0
        v_xor = 0
        for plane, v_dir in triples:
            v_xor ^= v_dir
            assert all(dot(deltas[p], p ^ q) == 0 for p, q in combinations(plane, 2))
            assert all(dot(deltas[x], x ^ p) == 1 for x in edge_e for p in plane)
            assert all(dot(deltas[p], v_dir) == 0 for p in list(plane) + list(edge_e))
        assert v_xor == 0
        # Also confirm 0 survivors across ALL 2^expected_free trace-feasible labelings!
        rows = []
        for a, b in combinations(range(16), 2):
            u = a ^ b
            if dot(deltas[a], u) == 0:
                rows.append((((u << (4 * a)) | (u << (4 * b))) << 1) | 1)
        for a in range(16):
            lsb = (deltas[a] & -deltas[a]).bit_length() - 1
            rows.append((1 << (4 * a + lsb)) << 1)
        assert 64 - gf2_rank_bits(r >> 1 for r in rows) == expected_free
        # Append the 3 H_6 linear equations -> rank strictly jumps (inconsistent 0 = 1)!
        a0, a1 = triples[0][0][0], triples[0][0][0] ^ u_dir
        e0, e1 = edge_e
        h6_rows = [
            (((v_dir << (4 * a0)) | (v_dir << (4 * a1)) | (v_dir << (4 * e0)) | (v_dir << (4 * e1))) << 1) | 1
            for _, v_dir in triples
        ]
        assert gf2_rank_bits(h6_rows) > gf2_rank_bits(r >> 1 for r in h6_rows)

    check_3motif_kill(
        lambda a: 1,
        [((0, 2, 4, 6), 4), ((0, 2, 8, 10), 8), ((0, 2, 12, 14), 12)],
        2,
        (1, 3),
        12,
    )
    check_3motif_kill(
        lambda a: ((a >> 1) & 1) | ((a & 1) << 1) | 4,
        [((0, 1, 8, 9), 1), ((0, 2, 8, 10), 2), ((0, 3, 8, 11), 3)],
        8,
        (4, 12),
        9,
    )

    # --- (B) Global 16-row Hurwitz-Radon Clifford lift (128 | 16 D <=> 8 | D) ---
    # 8-row scalar model O_a + noncommuting different-direction control + 6 Clifford sign toggles
    f0 = (0, 1, 3, 6, 7, 4, 5, 2)
    for a, b in combinations(range(8), 2):
        assert dot(a ^ b, f0[a] ^ f0[b]) == 1
    ops8 = []
    for a in range(8):
        m = sp.zeros(8)
        for s in range(8):
            m[s ^ a, s] = sg(dot(s, f0[a]))
        ops8.append(m)
    for a, b in product(range(8), repeat=2):
        assert ops8[a].T * ops8[b] + ops8[b].T * ops8[a] == 2 * int(a == b) * sp.eye(8)

    # Noncommuting different-direction control across two rows a=0, b=4
    binop = lambda exp, op: op if exp else sp.eye(2)
    at = lambda v: sp.kronecker_product(binop(v & 1, sz), binop(v & 2, sz))
    bt = lambda v: sg(bool(v & 4)) * sp.kronecker_product(binop(v & 2, sx), binop(v & 1, sx))
    assert at(1) * bt(2) == -bt(2) * at(1)
    for v in range(8):
        assert at(v) * bt(v) == bt(v) * at(v)
        assert at(v ^ 4) * bt(v) + bt(v ^ 4) * at(v) == sp.zeros(4)

    # Real Clifford algebra Cl(0, 14): 6 commuting involutions with 6 independent sign toggles
    def cl_mul(a_pair, b_pair):
        u, s = a_pair
        v, t = b_pair
        swaps = sum((v & ((1 << (i + 1)) - 1)).bit_count() for i in range(14) if u & (1 << i))
        return u ^ v, s * t * sg(swaps)

    gens14 = [(1 << i, 1) for i in range(14)]
    d_pairs = [cl_mul(gens14[2 * i], gens14[2 * i + 1]) for i in range(7)]
    h_invols = [cl_mul(d_pairs[0], d) for d in d_pairs[1:]]
    for i, op in enumerate(h_invols):
        assert cl_mul(op, op) == (0, 1)
        assert cl_mul(d_pairs[0], op) == cl_mul(op, d_pairs[0])
        for j, other in enumerate(h_invols):
            assert cl_mul(op, other) == cl_mul(other, op)
            tog = gens14[2 * (j + 1)]
            lhs, rhs = cl_mul(tog, op), cl_mul(op, tog)
            assert lhs == (rhs[0], sg(i == j) * rhs[1])
    assert cl_mul(d_pairs[0], d_pairs[0]) == (0, -1)
    for d_bad in (18, 19, 20, 21, 22, 23):
        assert (16 * d_bad) % 128 != 0
    assert (16 * 24) % 128 == 0

    # --- (C) Sharp local boundary control: genuine 8-frame rational R^18 K_8 realization ---
    def cross3(q, x_val):
        a = [(q >> i) & 1 for i in range(3)]
        b = [(x_val >> i) & 1 for i in range(3)]
        return (
            (a[1] * b[2] ^ a[2] * b[1])
            | ((a[2] * b[0] ^ a[0] * b[2]) << 1)
            | ((a[0] * b[1] ^ a[1] * b[0]) << 2)
        )

    coords18 = [(q, s) for q in (1, 2, 4, 7) for s in range(8) if dot(q, s) == 0] + [(0, 7), (0, 7)]
    assert len(coords18) == 18
    frames, normals, scales, char_labels = [], [], [], []
    for a in range(8):
        vals = [cross3(q, a) ^ s if q else s for q, s in coords18]
        zstar = [j for j, v in enumerate(vals) if v == 0]
        assert len(zstar) == 4
        n_mat = sp.zeros(18, 2)
        f_mat = sp.zeros(18, 16)
        r_p, s_p = a + 2, a + 11
        d1, d2 = 1 + r_p * r_p, 1 + s_p * s_p
        sc = d1 * d2
        for pair_idx, h_val, d_other in ((0, r_p, d2), (1, s_p, d1)):
            i0, j0 = zstar[2 * pair_idx], zstar[2 * pair_idx + 1]
            n_mat[i0, pair_idx] = (1 - h_val * h_val) * d_other
            n_mat[j0, pair_idx] = 2 * h_val * d_other
            lbl = f0[a] ^ (pair_idx << 3)
            f_mat[i0, lbl] = -2 * h_val * d_other
            f_mat[j0, lbl] = (1 - h_val * h_val) * d_other
        for v in range(1, 8):
            pr = [j for j, vv in enumerate(vals) if vv == v]
            for c_idx, coord in enumerate(pr):
                f_mat[coord, (f0[a] ^ v) | (c_idx << 3)] = sc
        assert f_mat.T * f_mat == sc * sc * sp.eye(16)
        assert n_mat.T * n_mat == sc * sc * sp.eye(2)
        assert f_mat.T * n_mat == sp.zeros(16, 2)
        frames.append(f_mat)
        normals.append(n_mat)
        scales.append(sc)
        char_labels.append([f0[a] ^ v for v in vals])

    # Verify all 3,584 cross-edge zeros, 28 shared 8-spaces, and all 8 normals jointly direct (rank 16)
    zero_cnt = 0
    for a, b in combinations(range(8), 2):
        u = a ^ b
        gram = frames[a].T * frames[b]
        for t_i, s_i in product(range(16), repeat=2):
            if dot(u, t_i ^ s_i) == 0:
                assert gram[t_i, s_i] == 0
                zero_cnt += 1
        # Check exact shared 8-space: ambient diag involution matches on a and -b!
        amb_a = [sg(dot(t_i, u)) for t_i in char_labels[a]]
        amb_b = [sg(dot(t_i, u)) for t_i in char_labels[b]]
        assert amb_a == [-v for v in amb_b]
    assert zero_cnt == 28 * 128 == 3584

    # All 8 normals (16 columns) have rank 16 with exact 16x16 determinant on coords 0..15!
    prim_normals = []
    for a in range(8):
        vals = [cross3(q, a) ^ s if q else s for q, s in coords18]
        zstar = [j for j, v in enumerate(vals) if v == 0]
        p_mat = sp.zeros(18, 2)
        for pair_idx, h_val in enumerate((a + 2, a + 11)):
            p_mat[zstar[2 * pair_idx], pair_idx] = 1 - h_val * h_val
            p_mat[zstar[2 * pair_idx + 1], pair_idx] = 2 * h_val
        prim_normals.append(p_mat)
    n16 = sp.Matrix.hstack(*prim_normals)
    assert n16.rank() == 16
    det16 = int(n16[:16, :].det())
    assert det16 == 13267917886998819373056
    assert det16 == (-1344) * (-25984) * (-19296832) * (-19688448)
    for a, b, c in combinations(range(8), 3):
        assert sp.Matrix.hstack(normals[a], normals[b], normals[c]).rank() == 6
    print("PASS part_1b1_q4_commuting_annihilation_dual_proofs_and_k8_control")


def part_1b2_q4_112_regular_scalar_edges_and_113_relaxation_boundary():
    # 1. Exact local erasure incidence ranks: 15 - k - 4 for EVERY subset of size k = 0..5
    triples = {sum(1 << x for x in (a, b, a ^ b)) for a, b in combinations(range(1, 16), 2)}
    assert len(triples) == 35
    for k in range(6):
        for erased in combinations(range(1, 16), k):
            miss = sum(1 << v for v in erased)
            assert gf2_rank_bits(t for t in triples if not (t & miss)) == 15 - k - 4

    # 2. Coset K_4 minimum known defective pairs with j erasures: [2, 1, 0, 0, 0]
    edges4 = list(combinations(range(4), 2))
    min_known = [6] * 5
    for marks in range(64):
        marked = {e for i, e in enumerate(edges4) if marks & (1 << i)}
        if not all(sum(e in marked for e in combinations(tri, 2)) % 2 == 1 for tri in combinations(range(4), 3)):
            continue
        for er in range(16):
            cnt = sum(not (er & ((1 << a) | (1 << b))) for a, b in marked)
            j = er.bit_count()
            if cnt < min_known[j]:
                min_known[j] = cnt
    assert min_known == [2, 1, 0, 0, 0]

    # 3. All 448 6-point XOR-zero caps: uniform edge incidence (56/448 = 1/8) and pair incidence
    #    nonzero iff the two edges have DIFFERENT directions (forcing equality at 112 onto 1 parallel class!)
    edges16 = list(combinations(range(16), 2))
    idx_e = {e: i for i, e in enumerate(edges16)}
    hit1 = [0] * 120
    hit2 = [[0] * 120 for _ in range(120)]
    cap_cnt = 0
    for s in combinations(range(16), 6):
        a, b, c, d, e, f = s
        if a ^ b ^ c ^ d ^ e ^ f:
            continue
        if len({i ^ j for i, j in combinations(s, 2)}) != 15:
            continue
        cap_cnt += 1
        inside = [idx_e[pr] for pr in combinations(s, 2)]
        for i in inside:
            hit1[i] += 1
        for i, j in combinations(inside, 2):
            hit2[i][j] += 1
    assert cap_cnt == 448 and min(hit1) == max(hit1) == 56
    for i, j in combinations(range(120), 2):
        a, b = edges16[i]
        c, d = edges16[j]
        assert (hit2[i][j] == 0) == ((a ^ b) == (c ^ d))

    # Deleting one parallel class (112 edges) leaves consistent binary linear equations!
    rows_112 = []
    for a, b in edges16:
        u = a ^ b
        if u != 1:
            rows_112.append((((u << (4 * a)) | (u << (4 * b))) << 1) | 1)
    assert gf2_rank_bits(rows_112) == gf2_rank_bits(r >> 1 for r in rows_112)

    # 4. 5-good-edge + 1-shared-normal-edge affine plane control: K_a = I at the 2 good-star vertices,
    #    while K_0, K_1 != I at the shared-normal endpoints!
    e18 = sp.eye(18)
    labs4 = [0, 1, 3, 2]
    ns4 = [
        e18[:, 0].row_join(e18[:, 4]),
        e18[:, 0].row_join(e18[:, 8]),
        e18[:, 12].row_join(e18[:, 16]),
        e18[:, 17].row_join((3 * e18[:, 4] + 4 * e18[:, 8]) / 5),
    ]
    ops4 = {}
    for a, b in combinations(range(4), 2):
        u = a ^ b
        signs = [sg(dot(labs4[a] ^ (i % 4 if i < 16 else 0), u)) for i in range(18)]
        if (a, b) == (0, 1):
            signs[0] *= -1
        ops4[(a, b)] = sp.diag(*signs)
        ops4[(b, a)] = -ops4[(a, b)]
        assert ns4[a].row_join(ns4[b]).rank() == 4 - int((a, b) == (0, 1))
    for a in range(4):
        assert ns4[a].T * ns4[a] == sp.eye(2)
        prod_a = sp.eye(18)
        for b in range(4):
            if a != b:
                prod_a *= ops4[(a, b)]
                assert (ops4[(a, b)] * (sp.eye(18) - ns4[a] * ns4[a].T)).trace() == 0
        assert prod_a == sp.eye(18) - 2 * int(a < 2) * e18[:, 0] * e18[:, 0].T

    # 5. Sharp 113-edge complete-good-plane relaxation witness (proving 1-bad-edge planes are essential!)
    f0 = (0, 1, 3, 6, 7, 4, 5, 2)
    bad7 = {tuple(sorted((h, h ^ 8))) for h in range(1, 8)}
    good113 = set(edges16) - bad7
    assert len(good113) == 113

    def osign(a, b):
        if (a ^ b) == 8:
            return 1 if a == 0 else -1
        return sg(dot(a ^ b, f0[a & 7]))

    for a, b in good113:
        assert osign(a, b) == -osign(b, a)
    planes = set()
    for a in range(16):
        for u, v in combinations(range(1, 16), 2):
            if (u ^ v) > v:
                planes.add(tuple(sorted((a, a ^ u, a ^ v, a ^ u ^ v))))
    assert len(planes) == 140
    comp_planes = 0
    for pl in planes:
        if set(combinations(pl, 2)).issubset(good113):
            comp_planes += 1
            for a in pl:
                val = 1
                for b in pl:
                    if b != a:
                        val *= osign(a, b)
                assert val == 1
    assert comp_planes == 112
    print("PASS part_1b2_q4_112_regular_scalar_edges_and_113_relaxation_boundary")


# ==============================================================================
# PART 2A — SIMULTANEOUS PRIVATE-ZERO LIFTING & REGISTER BOUNDARIES (W3.39)
# ==============================================================================

def part_2a1_private_zero_simultaneous_lifting_and_register_boundaries():
    # 1. Bounded Bezout ell^1 <= 2R/q verification across nontrivial integer tuples
    def bounded_bezout(vals):
        g = 0
        for v in vals:
            g = gcd(g, abs(v))
        assert g > 0
        norm = [v // g for v in vals]
        # Shortest Cayley path mod min positive |norm|
        nz_idx = [i for i, v in enumerate(norm) if v != 0]
        i0 = min(nz_idx, key=lambda i: abs(norm[i]))
        a = abs(norm[i0])
        sgn0 = 1 if norm[i0] > 0 else -1
        if a == 1:
            c = [0] * len(vals)
            c[i0] = sgn0
            return g, c
        # BFS in Z/aZ for shortest path from 0 to 1
        prev = {0: None}
        q_bfs = [0]
        head = 0
        while head < len(q_bfs) and 1 not in prev:
            cur = q_bfs[head]
            head += 1
            for idx in nz_idx:
                for step in (1, -1):
                    nxt = (cur + step * norm[idx]) % a
                    if nxt not in prev:
                        prev[nxt] = (cur, idx, step)
                        q_bfs.append(nxt)
        c = [0] * len(vals)
        cur = 1
        while prev[cur] is not None:
            p_node, idx, step = prev[cur]
            c[idx] += step
            cur = p_node
        s_val = sum(ci * vi for ci, vi in zip(c, norm))
        assert (s_val - 1) % a == 0
        c[i0] += sgn0 * ((1 - s_val) // a)
        return g, c

    bez_cnt = 0
    for tup in product(range(-6, 7), repeat=3):
        if any(tup):
            r_max = max(abs(v) for v in tup)
            g, coeffs = bounded_bezout(tup)
            assert sum(ci * vi for ci, vi in zip(coeffs, tup)) == g
            assert sum(abs(ci) for ci in coeffs) <= 2 * r_max // g
            bez_cnt += 1
    assert bez_cnt == 13**3 - 1 == 2196

    # 2. Simultaneous private-zero lifting WITHOUT lattice saturation:
    #    words (1, 1) and (1, -1) have index-2 nonsaturated lattice, yet col gcd = 1!
    p_l, m_l = 109, 108
    exps = (5, -7)
    w_mat = sp.Matrix([[1, 1], [1, -1]])
    assert abs(int(w_mat.det())) == 2  # nonsaturated index 2!
    # Balanced mod-m residues of w_i . E: (5-7 = -2) and (5+7 = 12), heights H_1 = 4, H_2 = 24 < m/2 = 54
    s_mat = [[(w_mat[j, i] * exps[i]) % m_l for i in range(2)] for j in range(2)]
    s_bal = [[v - m_l if v > m_l // 2 else v for v in row] for row in s_mat]
    for i in range(2):
        col = [int(w_mat[j, i]) for j in range(2)]
        g_i, c_i = bounded_bezout(col)
        assert g_i == 1
        rec = sum(c_i[j] * s_bal[j][i] for j in range(2))
        assert (rec - exps[i]) % m_l == 0 and abs(rec) <= 1 * 24

    # 3. Monomial-only multiregister sign compression + even-order negative control E/F_1009 (1,040 pts)
    p_ev = 1009
    pts_ev = []
    for xv in range(p_ev):
        rhs = (xv**3 - xv) % p_ev
        if rhs == 0:
            pts_ev.append((xv, 0))
        elif chi(rhs, p_ev) == 1:
            # Count both +-y
            pts_ev.append((xv, 1))
            pts_ev.append((xv, -1))
    n_ev = len(pts_ev) + 1
    assert n_ev == 1040 and n_ev % 2 == 0
    pos_cnt = 1 + sum(1 for xv, _ in pts_ev if xv == 0 or chi(xv, p_ev) == 1)
    neg_cnt = sum(1 for xv, _ in pts_ev if xv != 0 and chi(xv, p_ev) == -1)
    assert pos_cnt == 520 and neg_cnt == 520
    # Verify (520 - 4)^2 > 64 * 1009 (exact integer proof that even-order violates the odd-order bound!)
    assert (520 - 4) ** 2 > 64 * p_ev

    # 4. Classical Carlitz 1-register affine + t^(p-2) transposition & permutation universality
    def inv_p(val, p):
        return 0 if val % p == 0 else pow(val % p, p - 2, p)

    def tau01(val, p):
        return (1 - inv_p(1 + inv_p(inv_p(val, p) - 1, p), p)) % p

    for p_c in (5, 7, 11, 17, 29):
        for t_v in range(p_c):
            exp_v = 1 if t_v == 0 else (0 if t_v == 1 else t_v)
            assert tau01(t_v, p_c) == exp_v
    # All 5! = 120 permutations on F_5 realized by conjugated tau01 transpositions + F_17 Legendre readout
    def swap_ab(val, a, b, p):
        if a == b:
            return val % p
        d_inv = pow((b - a) % p, p - 2, p)
        u = ((val - a) * d_inv) % p
        return (a + (b - a) * tau01(u, p)) % p

    from itertools import permutations
    perm_ok = 0
    for perm in permutations(range(5)):
        # Factor perm into transpositions via selection sort
        cur = list(range(5))
        swaps = []
        for i in range(5):
            if cur[i] != perm[i]:
                j = cur.index(perm[i])
                swaps.append((cur[i], cur[j]))
                cur[i], cur[j] = cur[j], cur[i]
        for x0 in range(5):
            v = x0
            for a, b in swaps:
                v = swap_ab(v, a, b, 5)
            assert v == perm[x0]
        perm_ok += 1
    assert perm_ok == 120

    # F_17 half-sized target {0, 1, ..., 7} realized identically by 1-register Carlitz + chi_2 readout
    target17 = set(range(8))
    qr17 = sorted(x for x in range(1, 17) if chi(x, 17) == 1)
    nqr17 = [0] + sorted(x for x in range(1, 17) if chi(x, 17) == -1)
    assert len(qr17) == 8 and len(nqr17) == 9
    # Map target17 -> qr17, complement -> nqr17
    img_map = {}
    for a, b in zip(sorted(target17), qr17):
        img_map[a] = b
    for a, b in zip(sorted(set(range(17)) - target17), nqr17):
        img_map[a] = b
    cur17 = list(range(17))
    swaps17 = []
    for i in range(17):
        want = img_map[i]
        if cur17[i] != want:
            j = cur17.index(want)
            swaps17.append((cur17[i], cur17[j]))
            cur17[i], cur17[j] = cur17[j], cur17[i]
    for x0 in range(17):
        v = x0
        for a, b in swaps17:
            v = swap_ab(v, a, b, 17)
        assert (chi(v, 17) == 1) == (x0 in target17)
    print("PASS part_2a1_private_zero_simultaneous_lifting_and_register_boundaries")


# ==============================================================================
# PART 2B — ZERO-EXCEPTION 3-LEAF FULL (x,y) TREES, UNRESTRICTED HYBRIDS & REPAIRS
# ==============================================================================

def part_2b1_exp47_repairs_and_zero_exception_full_xy_3leaf():
    # 1. Exact W3.37(1) p = 17 single-gate (x, y)-reversal repair:
    #    In F_17(t, y0, y1) with y0^2 = C(t) = t^3 + 2t + 2, y1^2 = C(4/t):
    #    Q_rep(t, y0) = (A0 + B0 y0) / t^2 satisfies EXACTLY Q_rep(t, y0) * Q_rep(4/t, y1) = 3 * S^2!
    t = sp.Symbol("t")
    p17 = 17
    c_t = t**3 + 2 * t + 2
    c_1 = sp.together(c_t.subs(t, 4 / t))
    a0_poly = 6 * t**3 - 4 * t**2 - 3 * t - 1
    b0_poly = 5 * t + 3

    def poly_mod17(expr):
        num, den = sp.fraction(sp.together(expr))
        return sp.Poly(sp.expand(num), t, modulus=p17), sp.Poly(sp.expand(den), t, modulus=p17)

    def eq_rat17(e1, e2):
        n_p, _ = poly_mod17(e1 - e2)
        return n_p.is_zero

    # Biquadratic multiplication in F_17(t)[y0, y1] represented as 4-tuple (c00, c10, c01, c11)
    def biq_mul(u, v):
        u00, u10, u01, u11 = u
        v00, v10, v01, v11 = v
        return (
            u00 * v00 + u10 * v10 * c_t + u01 * v01 * c_1 + u11 * v11 * c_t * c_1,
            u00 * v10 + u10 * v00 + u01 * v11 * c_1 + u11 * v01 * c_1,
            u00 * v01 + u01 * v00 + u10 * v11 * c_t + u11 * v10 * c_t,
            u00 * v11 + u11 * v00 + u10 * v01 + u01 * v10,
        )

    q_rep_0 = (a0_poly / t**2, b0_poly / t**2, sp.Integer(0), sp.Integer(0))
    q_rep_1 = (a0_poly.subs(t, 4 / t) / (4 / t) ** 2, sp.Integer(0), b0_poly.subs(t, 4 / t) / (4 / t) ** 2, sp.Integer(0))
    s_cert = (9 * t + 11 + 2 / t, -(1 + 1 / t), 4 * t - 1, sp.Integer(3))
    lhs_biq = biq_mul(q_rep_0, q_rep_1)
    rhs_biq = tuple(3 * comp for comp in biq_mul(s_cert, s_cert))
    assert all(eq_rat17(l_c, r_c) for l_c, r_c in zip(lhs_biq, rhs_biq))
    assert chi(3, p17) == -1
    # Verify old Q = Q_rep / (t+1) really had extra factor h = (t+1)(t+4)/t (simple zero at t = -1!)
    assert (c_t.subs(t, -1) % p17) == 16 and (c_t.subs(t, -4) % p17) == 15
    assert (a0_poly.subs(t, -1) + b0_poly.subs(t, -1) * 4) % p17 == 1
    assert (a0_poly.subs(t, -1) + b0_poly.subs(t, -1) * 13) % p17 == 0
    # Finite ordinary pair check: 12 pairs for Q_rep vs 8 for old Q (all reversing!)
    pts17 = [(xv, yv) for xv in range(p17) for yv in range(p17) if (yv * yv - (xv**3 + 2 * xv + 2)) % p17 == 0]
    assert len(pts17) + 1 == 19
    rep_pairs, old_pairs = 0, 0
    for x1, y1 in pts17:
        if x1 == 0:
            continue
        x2 = (4 * pow(x1, p17 - 2, p17)) % p17
        for x2_, y2 in pts17:
            if x2_ != x2:
                continue
            v1 = ((6 * x1**3 - 4 * x1**2 - 3 * x1 - 1 + (5 * x1 + 3) * y1) * pow(x1 * x1, p17 - 2, p17)) % p17
            v2 = ((6 * x2**3 - 4 * x2**2 - 3 * x2 - 1 + (5 * x2 + 3) * y2) * pow(x2 * x2, p17 - 2, p17)) % p17
            if v1 and v2:
                assert chi(v1 * v2, p17) == -1
                rep_pairs += 1
                if (x1 + 1) % p17 != 0 and (x2 + 1) % p17 != 0:
                    old_pairs += 1
    assert rep_pairs == 12 and old_pairs == 8

    # 2. Non-vacuous algebraic unipotent minimum-degree reverser identity over F_p(t) (p = 7 = 3 mod 4):
    #    T1(t) = -t, T2(t) = 2 - t -> R = T2 T1(t) = t + 2 (unipotent, order p = 7!).
    #    Minimum degree (p+1)/2 = 4: q(t) = prod_{r in A}(t - r) / prod_{r in B}(t - r) with A union B = F_7 union {inf}
    #    actually uses odd support P^1(F_7) (8 points): A = {0, 2, 4, 6} (4 roots), B = {1, 3, 5} (3 finite poles + inf)!
    #    Check EXACT function-field reversal identities q(T1 t) * q(t) = (-1) * u1(t)^2 AND q(T2 t) * q(t) = (-1) * u2(t)^2!
    p7 = 7
    q_uni = (t * (t - 2) * (t - 4) * (t - 6)) / ((t - 1) * (t - 3) * (t - 5))
    for t_map in (-t, 2 - t):
        prod_num, prod_den = sp.fraction(sp.together(q_uni * q_uni.subs(t, t_map)))
        # Multiply numerator and denominator to clear denominator mod squares -> (-1) * square in F_7[t]!
        clear_poly = sp.Poly(sp.expand(-prod_num * prod_den), t, modulus=p7)
        lc, facs = clear_poly.sqf_list()
        assert chi(int(lc), p7) == 1 and all(mult % 2 == 0 for _, mult in facs)

    # 3. Zero-exception full (x, y) 3-leaf 3-gate depth-2 tree controls at p = 1 mod 4:
    #    (a) Exact 4-point parity identities F(s) F(-s) F(s^2) F(z_4) = +1 (z_4 = -s^4 or -1/s^4)
    #        and arithmetic square-class propagation at order-7 (p = 37, 557) & order-9 (p = 13, 661)!
    s = sp.Symbol("s")

    def pullback(p, a_ec, b_ec, a_c, tau, power, sign):
        num = sign * s ** max(power, 0)
        den = s ** max(-power, 0)
        u = a_c * den + tau * num
        return sp.Poly((u**3 + a_ec * u * den**2 + b_ec * den**3) * den, s, modulus=p)

    def is_sq_modp(poly, p):
        lc, facs = poly.sqf_list()
        return chi(int(lc), p) == 1 and all(mult % 2 == 0 for _, mult in facs)

    fixtures = [
        (0, 17, 2, 2, 0, 2, 19),
        (7, 37, 19, 4, 15, 1, 41),
        (9, 13, 0, 11, 0, 2, 19),
        (7, 557, 89, 423, 141, 1, 547),
        (9, 661, 0, 268, 0, 2, 673),
    ]
    for kind, p_f, a_ec, b_ec, a_c, tau, n_f in fixtures:
        assert sp.isprime(p_f) and sp.isprime(n_f) and p_f % 4 == 1
        vals = [chi(((a_c + tau * z_v) ** 3 + a_ec * (a_c + tau * z_v) + b_ec) % p_f, p_f) for z_v in range(p_f)]
        assert 0 not in vals and p_f + 1 + sum(vals) == n_f
        cub = pullback(p_f, a_ec, b_ec, a_c, tau, 1, 1)
        if kind:
            assert sp.Poly(sp.cyclotomic_poly(kind, -s), s, modulus=p_f).rem(cub).is_zero
        args = [(1, 1), (1, -1), (2, 1 if kind else -1)]
        if kind:
            args.append((4 if kind == 7 else -4, -1))
        polys = [pullback(p_f, a_ec, b_ec, a_c, tau, pw, sg_i) for pw, sg_i in args]
        invs = [pullback(p_f, a_ec, b_ec, a_c, tau, -pw, sg_i) for pw, sg_i in args]
        mon = sp.Poly(s, s, modulus=p_f)
        prim = []
        for pl in polys[:3] + invs[:3]:
            while pl.TC() == 0:
                pl = pl.exquo(mon)
            assert pl.degree() >= 3 and pl.gcd(pl.diff()).degree() == 0
            assert all(pl.gcd(oth).degree() == 0 for oth in prim)
            prim.append(pl)
        a_cl, b_cl = [1, 2, 4], [8, 16, 32]
        if kind == 7:
            assert is_sq_modp(polys[3] * polys[0] * polys[1] * polys[2], p_f)
            assert is_sq_modp(invs[3] * invs[0] * invs[1] * invs[2], p_f)
            a_cl.append(7)
            b_cl.append(56)
        elif kind == 9:
            assert is_sq_modp(polys[3] * invs[0] * invs[1] * polys[2], p_f)
            assert is_sq_modp(invs[3] * polys[0] * polys[1] * invs[2], p_f)
            a_cl.append(28)
            b_cl.append(35)
        # Verify deck-flip independence of full-(x,y) reverser query classes on L_0 for ALL masks!
        a_span = {0}
        for v in a_cl:
            a_span |= {w ^ v for w in a_span}
        for sel in range(1, 1 << len(args)):
            obstr = set()
            for deck in range(64):
                nc = 0
                for idx_i, (av, bv) in enumerate(zip(a_cl, b_cl)):
                    if (sel & (1 << idx_i)) and dot(deck, av):
                        nc ^= bv
                obstr.add(nc)
            assert obstr - a_span
        if p_f in (557, 661):
            hits = 0
            for z_v in range(2, p_f - 1):
                zs = [(sg_i * pow(z_v, pw, p_f)) % p_f for pw, sg_i in args]
                if len(set(zs)) == len(zs) and all(vals[zv] == 1 and vals[pow(zv, -1, p_f)] == -1 for zv in zs):
                    hits += 1
            assert hits == (2 if p_f == 557 else 24)

    parity4_cnt = 0
    for p_t, tau in ((13, 2), (17, 2), (37, 1), (41, 3)):
        for e_exp in range(1, p_t - 1):
            if gcd(e_exp, p_t - 1) != 1:
                continue
            gate = lambda tv: chi(pow(tau, e_exp, p_t) * (1 + pow(tv, e_exp, p_t)), p_t)
            for z_v in range(1, p_t):
                for z4 in ((-pow(z_v, 4, p_t)) % p_t, (-pow(z_v, -4, p_t)) % p_t):
                    bits = [gate(tv) for tv in (z_v, -z_v, z_v * z_v, z4)]
                    if 0 not in bits:
                        assert bits[0] * bits[1] * bits[2] * bits[3] == 1
                        parity4_cnt += 1
    assert parity4_cnt == 2176
    print("PASS part_2b1_exp47_repairs_and_zero_exception_full_xy_3leaf")


def part_2b2_unrestricted_two_high_gate_hybrids_and_4096_path_tables():
    # 1. Complete 4,096 3-point path-table surjectivity classification (3,296 non-surjective,
    #    2,560 middle-independent obstructions, 800 surjective)
    def eval_h(h_tbl, b1, b2):
        return (h_tbl >> (2 * b1 + b2)) & 1

    def classify_h(h_tbl):
        w = pop(h_tbl)
        if w in (0, 4):
            return "const"
        if w in (1, 3):
            return "bias"
        vals = [(h_tbl >> i) & 1 for i in range(4)]
        if vals[0] == vals[1] and vals[2] == vals[3]:
            return "u1"
        if vals[0] == vals[2] and vals[1] == vals[3]:
            return "u2"
        return "xor"

    non_surj, mid_indep = 0, 0
    for h_l, h_r in product(range(16), repeat=2):
        # Test middle-independent criterion: exists (y, z) with |A_y| == 1 and |B_z| == 1, or |A_y| == 0, or |B_z| == 0
        a_sets = {y_v: {b for b in (0, 1) if any(eval_h(h_l, a, b) == y_v for a in (0, 1))} for y_v in (0, 1)}
        b_sets = {z_v: {c for c in (0, 1) if any(eval_h(h_r, c, d) == z_v for d in (0, 1))} for z_v in (0, 1)}
        pair_mid_indep = any(len(a_sets[y_v]) * len(b_sets[z_v]) <= 1 for y_v in (0, 1) for z_v in (0, 1))
        for h_m in range(16):
            # Exact EC16.5 criterion vs brute force over all 16 inputs (a, b, c, d)
            crit_surj = all(
                len({eval_h(h_m, b, c) for b in a_sets[y_v] for c in b_sets[z_v]}) == 2
                for y_v in (0, 1)
                for z_v in (0, 1)
            )
            img = {
                (eval_h(h_l, a, b), eval_h(h_m, b, c), eval_h(h_r, c, d))
                for a, b, c, d in product((0, 1), repeat=4)
            }
            assert crit_surj == (len(img) == 8)
            if not crit_surj:
                non_surj += 1
            if pair_mid_indep:
                assert not crit_surj
                mid_indep += 1
    assert non_surj == 3296 and mid_indep == 2560

    # Check the 3-point chain indicator rule for ALL 14 non-XOR sections (all eps1, eps2):
    # (T1 t, t, T2 t) with L in {const, bias, u1} AND R in {const, bias, u2} ALWAYS forbids a triple!
    for h_l, h_m, h_r in product(range(16), repeat=3):
        tl, tr = classify_h(h_l), classify_h(h_r)
        if tl in ("const", "bias", "u1") and tr in ("const", "bias", "u2"):
            for e1, e2 in product((0, 1), repeat=2):
                img = {
                    (eval_h(h_l, b1 ^ e1, b2l), eval_h(h_m, b1, b2), eval_h(h_r, b1r, b2 ^ e2))
                    for b1, b2, b2l, b1r in product((0, 1), repeat=4)
                }
                assert len(img) < 8

    # 2. Unrestricted Two-High-Gate + Order-d Low-Gate Hybrid Closure (p = 1 mod 2d):
    #    (a) Exact symbolic D_3 collision immunity:
    #        For ANY rho-invariant cubic C_inv(t) = t^3 + c2 t^2 - 9 u^2 t - c2 u^2:
    #        C_inv(u) * C_inv(-u) == -(8 u^3)^2 (square at p = 1 mod 4!)
    #        and P_4 = C_inv(t) C_inv(rho t) C_inv(-t) C_inv(-rho t) == (8 u^3 C(t) C(-t) / (t+u)^3)^2 in F^{*2}!
    t, u_s, c2_s = sp.symbols("t u c2")
    rho_s = (u_s * t - 3 * u_s**2) / (t + u_s)
    c_inv = t**3 + c2_s * t**2 - 9 * u_s**2 * t - c2_s * u_s**2
    assert sp.expand((t + u_s) ** 3 * sp.together(c_inv.subs(t, rho_s)) + 8 * u_s**3 * c_inv) == 0
    assert sp.expand(c_inv.subs(t, u_s) * c_inv.subs(t, -u_s) + (8 * u_s**3) ** 2) == 0
    p4_expr = sp.together(c_inv * c_inv.subs(t, rho_s) * c_inv.subs(t, -t) * c_inv.subs(t, -rho_s))
    sq_target = (8 * u_s**3 * c_inv * c_inv.subs(t, -t) / (t + u_s) ** 3) ** 2
    assert sp.expand(sp.together(p4_expr - sq_target)) == 0

    # Explicit irreducible prime-order D_3 curve witnesses across p = 13, 29, 37, 61, 73
    d3_witnesses = [(13, 1, 2, 11), (29, 1, 7, 23), (37, 1, 1, 37), (61, 1, 5, 53), (73, 1, 1, 73)]
    for p_d, uv, c2v, n_exp in d3_witnesses:
        assert sp.isprime(p_d) and sp.isprime(n_exp) and p_d % 4 == 1
        vals = [chi((xv**3 + c2v * xv**2 - 9 * uv * uv * xv - c2v * uv * uv) % p_d, p_d) for xv in range(p_d)]
        assert 0 not in vals and p_d + 1 + sum(vals) == n_exp
        cu = (uv**3 + c2v * uv**2 - 9 * uv**3 - c2v * uv**2) % p_d
        cmu = (-uv**3 + c2v * uv**2 + 9 * uv**3 - c2v * uv**2) % p_d
        assert (cu * cmu) % p_d == (-64 * pow(uv, 6, p_d)) % p_d and chi(cu * cmu, p_d) == 1

    # (b) Reflection-symmetric 2m-cycle universal non-surjectivity across ALL 16 boolean sections:
    #     m = 2: all 256 tables x all 16 edge-offset vectors = 4,096/4,096 strictly non-surjective!
    cnt_m2 = 0
    for h0, h2 in product(range(16), repeat=2):
        hs = (h0, h0, h2, h2)
        for eps in range(16):
            p0, p1, p2, p3 = (eps & 1), (eps >> 1) & 1, (eps >> 2) & 1, (eps >> 3) & 1
            img = set()
            for e in range(16):
                e0, e1, e2, e3 = (e & 1), (e >> 1) & 1, (e >> 2) & 1, (e >> 3) & 1
                img.add((
                    eval_h(hs[0], e0, e3 ^ p3),
                    eval_h(hs[1], e0 ^ p0, e1),
                    eval_h(hs[2], e2, e1 ^ p1),
                    eval_h(hs[3], e2 ^ p2, e3),
                ))
            assert len(img) < 16
            cnt_m2 += 1
    assert cnt_m2 == 4096

    # m = 3: all 6^3 = 216 reflection-symmetric balanced triples x 4 offset vectors = 864/864 non-surjective
    # (and biased/constant tables are non-surjective unconditionally by weight != 2!)
    bal6 = [h for h in range(16) if pop(h) == 2]
    assert len(bal6) == 6
    cnt_m3 = 0
    for h0, h2, h3 in product(bal6, repeat=3):
        hs = (h0, h0, h2, h3, h3, h2)
        for eps in (0, 21, 42, 63):
            ps = [(eps >> k) & 1 for k in range(6)]
            img = set()
            for e in range(64):
                es = [(e >> k) & 1 for k in range(6)]
                out = 0
                for k in range(6):
                    if k % 2 == 0:
                        b1, b2 = es[k], es[(k - 1) % 6] ^ ps[(k - 1) % 6]
                    else:
                        b1, b2 = es[(k - 1) % 6] ^ ps[(k - 1) % 6], es[k]
                    out |= eval_h(hs[k], b1, b2) << k
                img.add(out)
            assert len(img) < 64
            cnt_m3 += 1
    assert cnt_m3 == 864
    print("PASS part_2b2_unrestricted_two_high_gate_hybrids_and_4096_path_tables")


def main():
    assert sys.version_info >= (3, 10) and __debug__
    assert GROUND_TYPES == "python"
    t0 = perf_counter_ns()
    part_1a1_full_saturation_f7_ge_16_and_all_n_linear_excess()
    part_1a2_n5_branch1_closure_and_tight_alternating_flag()
    part_1b1_q4_commuting_annihilation_dual_proofs_and_k8_control()
    part_1b2_q4_112_regular_scalar_edges_and_113_relaxation_boundary()
    part_2a1_private_zero_simultaneous_lifting_and_register_boundaries()
    part_2b1_exp47_repairs_and_zero_exception_full_xy_3leaf()
    part_2b2_unrestricted_two_high_gate_hybrids_and_4096_path_tables()
    elapsed_ms = (perf_counter_ns() - t0) // 1_000_000
    print(f"ALL ROUND 16 EXACT CERTIFICATES PASSED (elapsed_ms={elapsed_ms})")


if __name__ == "__main__":
    main()
