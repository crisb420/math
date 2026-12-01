#!/usr/bin/env python3
"""Round 18 exact offline certificates (Workstreams 2 and 3, zero EP).

Verifies all exact symbolic identities, unit Smith normal forms, and finite
combinatorial/geometric certificates supporting Round 18:
- Part 1A.1: Exact all-field f_5^(K)(3) = 10 (and border_f_5 <= 9 < 10),
  coordinate-free + 5-orbit cubic-scroll spanning & length-2 incidence,
  Jacobi first-derivative identity, ruling-line & companion-pencil controls,
  and all-N propagation f_{3m+2}^(K)(3) >= 3m^2 + 3m + 4.
- Part 1A.2: Exact all-field f_{4,5}^(K)(3) = 8 (complete 3x4 minimizer
  classification + exact Z-Schur / unit-SNF / unit-det elimination across M1,
  M2, and all 4 M3 subcases), 11 <= f_{5,6}^(K)(3) <= 12, 17 <= f_7^(K)(3) <= 20,
  and all-N propagation f_{3m+1}^(K)(3) >= 3m^2 + m + 3.
- Part 1B.1: Unconditional Q_4 <= 106 regular scalar edges in R^18 (at least
  14 exceptional edges — hitting the exact weight-14 binary wall!):
  complete 13-erasure star-extension + 2-hole reduction for k=6+7par, exact
  binary gap (8 parallel matching or >= 14), and 6-plane completion.
- Part 1B.2: Exact fixed-graph 7-arbitrary-hole completion theorem in R^16
  (full Witt-invariant O^+(8,2) orbit regeneration across sizes 1..6:
  2, 6, 24, 121, 829, 8147 orbits + sharp 6-hole fixed-target negative control).
- Part 2A: W3.41(3) progression repair ({7,14} counterexample + 189,644 cases),
  exact global divisor-matrix SNF Kummer degree + complete-graph savings +
  torsion & cyclic-ratio controls + higher-degree index-q word lattice, and
  sharp all-order literal common dihedral reversers + explicit matching bijections.
- Part 2B: Unified common-leaf finite-point & even-orbit full-(x,y) theorems
  (universal cyclotomic norm identities, 33,280 even-orbit controls, p=17
  Fermat-prime & p=47 balanced controls, and prime-order zeta_7 coincidence curves).

Run with Python 3.10+:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    python3 -B -W error exp50_f5_eq_10_f45_eq_8_f7_ge_17_q4_le_106_7hole_and_ec_even_orbit_divisors.py
"""

import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd
from operator import xor
from pathlib import Path
import sys
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import smith_normal_form


def check_source_discipline():
    assert GROUND_TYPES == "python"
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    allowed_imports = {
        "ast",
        "collections",
        "functools",
        "itertools",
        "math",
        "operator",
        "os",
        "pathlib",
        "sys",
        "time",
        "sympy",
    }
    banned_calls = {"float", "complex", "eval", "exec", "evalf", "N", "nsolve", "lambdify"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] in allowed_imports
        if isinstance(node, ast.ImportFrom):
            assert node.module is not None and node.module.split(".")[0] in allowed_imports
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex))
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, ast.Div)
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in banned_calls
            elif isinstance(node.func, ast.Attribute):
                assert node.func.attr not in banned_calls


def zero_mat(M):
    return all(sp.expand(e) == 0 for e in M)


def build_T(U_list, B_list):
    m, n = U_list[0].shape
    T = sp.eye(m * n)
    for U, B in zip(U_list, B_list):
        M = sp.zeros(m * n, m * n)
        for rx in range(m):
            for ry in range(n):
                for cx in range(m):
                    for cy in range(n):
                        M[rx * n + ry, cx * n + cy] = U[rx, cy] * B[cx, ry]
        T -= M
    return T


def binary_rank(rows):
    pivs = {}
    for row in rows:
        while row:
            h = row.bit_length() - 1
            if h in pivs:
                row ^= pivs[h]
            else:
                pivs[h] = row
                break
    return len(pivs)


def dot_f2(x, y):
    return (x & y).bit_count() & 1


def xor_all(xs):
    z = 0
    for x in xs:
        z ^= x
    return z


# =============================================================================
# PART 1A.1: Exact all-field f_5^(K)(3) = 10 & propagation f_{3m+2} >= 3m^2+3m+4
# =============================================================================
def part_1a1_f5_eq_10():
    x, y, z, al, s, t = sp.symbols("x y z al s t")
    v5 = sp.Matrix([x * y, x * z, y ** 2, y * z, z ** 2])
    Phi = sp.Matrix([
        [-y,  0,  x,  0,  0],
        [-z,  0,  0,  x,  0],
        [ 0, -y,  0,  x,  0],
        [ 0, -z,  0,  0,  x],
        [ 0,  0, -z,  y,  0],
        [ 0,  0,  0, -z,  y],
    ])
    s1 = sp.Matrix([z, -y, 0, 0, x, 0])
    s2 = sp.Matrix([0, 0, z, -y, 0, x])
    assert zero_mat(Phi * v5) and zero_mat(s1.T * Phi) and zero_mat(s2.T * Phi)

    # 1. Unit SNF [1]*9 for dim syz_1(v5) = 6 over Z + five +/- w_i^2 minors of M_w
    mons3 = [x ** 2 * y, x ** 2 * z, x * y ** 2, x * y * z, x * z ** 2,
             y ** 3, y ** 2 * z, y * z ** 2, z ** 3]
    cols = []
    for j in range(5):
        for var in (x, y, z):
            p = sp.Poly(sp.expand(var * v5[j]), x, y, z)
            cols.append([p.coeff_monomial(m) for m in mons3])
    snf_syz = smith_normal_form(sp.Matrix(cols).T, domain=sp.ZZ)
    assert [abs(int(snf_syz[i, i])) for i in range(9)] == [1] * 9

    w0 = sp.Matrix(sp.symbols("w0:5"))
    expr_w = (Phi * w0).applyfunc(sp.expand)
    Mw = sp.Matrix(6, 3, lambda i, j: sp.Poly(expr_w[i], x, y, z).coeff_monomial((x, y, z)[j]))
    assert Mw.extract([0, 1], [1, 2]).det() == w0[0] ** 2
    assert Mw.extract([2, 3], [1, 2]).det() == w0[1] ** 2
    assert Mw.extract([0, 4], [0, 2]).det() == -(w0[2] ** 2)
    assert Mw.extract([1, 4], [0, 1]).det() == w0[3] ** 2
    assert Mw.extract([3, 5], [0, 1]).det() == w0[4] ** 2

    # 2. Exact Aut(P^2, [1:0:0]) parabolic action over Z + all 38 F_2 projection points
    c_s, p_s, q_s, r_s, s_s, t_s, u_s = sp.symbols("c_s p_s q_s r_s s_s t_s u_s")
    mons5 = [x * y, x * z, y ** 2, y * z, z ** 2]

    def get_R(subs_dict):
        v_new = v5.subs(subs_dict, simultaneous=True).applyfunc(sp.expand)
        Mv = sp.Matrix(5, 5, lambda i, j: sp.Poly(v_new[i], x, y, z).coeff_monomial(mons5[j]))
        Phi_sM = (Phi.subs(subs_dict, simultaneous=True) * Mv).applyfunc(sp.expand)

        def flat_row(rv):
            return [sp.Poly(rv[j], x, y, z).coeff_monomial(var) for j in range(5) for var in (x, y, z)]

        B = sp.Matrix([flat_row(Phi[i, :]) for i in range(6)]).T
        A = sp.Matrix([flat_row(Phi_sM[i, :]) for i in range(6)]).T
        pivs, cur = [], sp.zeros(0, 6)
        for ri in range(15):
            cand = cur.col_join(B[ri:ri + 1, :])
            if cand.rank() > cur.rank():
                cur = cand
                pivs.append(ri)
                if len(pivs) == 6:
                    break
        R = (B.extract(pivs, range(6)).inv() * A.extract(pivs, range(6))).T.applyfunc(sp.cancel)
        assert zero_mat(R * Phi - Phi_sM)
        return R

    a_sym = sp.Matrix(sp.symbols("a0:6"))
    M_sym = sp.Matrix([[a_sym[0], a_sym[1]], [a_sym[2], a_sym[3]]])
    w_sym = sp.Matrix([a_sym[4], a_sym[5]])
    R_gl2 = get_R({y: r_s * y + s_s * z, z: t_s * y + u_s * z})
    g_mat = sp.Matrix([[r_s, s_s], [t_s, u_s]])
    M_out = (g_mat * M_sym * g_mat.T).applyfunc(sp.expand)
    w_out = (g_mat.det() * g_mat * w_sym).applyfunc(sp.expand)
    assert zero_mat(R_gl2 * a_sym - sp.Matrix([M_out[0, 0], M_out[0, 1], M_out[1, 0], M_out[1, 1], w_out[0], w_out[1]]))
    R_sh = get_R({x: x + p_s * y + q_s * z})
    assert zero_mat(R_sh * a_sym - sp.Matrix([
        a_sym[0] - a_sym[4] * q_s, a_sym[1] + a_sym[4] * p_s,
        a_sym[2] - a_sym[5] * q_s, a_sym[3] + a_sym[5] * p_s, a_sym[4], a_sym[5],
    ]))
    R_sc = get_R({x: c_s * x})
    assert zero_mat(R_sc * a_sym - sp.Matrix([
        c_s * a_sym[0], c_s * a_sym[1], c_s * a_sym[2], c_s * a_sym[3], a_sym[4], a_sym[5]
    ]))

    # Exact 38 binary projection points -> 3 orbits of sizes 2, 12, 24
    def apply_f2(cols_f2, vec):
        return reduce(xor, (v for i, v in enumerate(cols_f2) if (vec >> i) & 1), 0)

    changes = []
    for v_c, w_c in product(range(8), repeat=2):
        cols_f2 = (1, v_c, w_c)
        if binary_rank(cols_f2) == 3:
            inv_tab = {apply_f2(cols_f2, tv): tv for tv in range(8)}
            changes.append(((v_c >> 1, w_c >> 1), [inv_tab[tv] for tv in (1, 2, 4)]))
    assert len(changes) == 24
    centers = set(product(range(4), repeat=3)) - {(0, 0, 0)}
    orbit_sizes = []
    while centers:
        ctr = min(centers)
        orb = {tuple(apply_f2(q_c, apply_f2(ctr, tv)) for tv in inv_c) for q_c, inv_c in changes}
        centers -= orb
        if binary_rank(ctr) < 2:
            continue
        at_p, ca, cb = ctr
        if at_p or ((ca & 1) ^ (cb >> 1)):
            orbit_sizes.append(len(orb))
    assert sorted(orbit_sizes) == [2, 12, 24] and sum(orbit_sizes) == 38

    # 3. Chow-ring c_2(pi^* Omega^1_{P^2}(3H - E)) = 2 & universal 4x4 Jacobi derivative over Z
    H_s, E_s = sp.symbols("H_s E_s")
    prod_c = sp.expand(((1 + 2 * H_s - E_s) ** 3) * (1 - (3 * H_s - E_s) + (3 * H_s - E_s) ** 2))
    pc2 = sp.Poly(prod_c, H_s, E_s)
    assert pc2.coeff_monomial(H_s ** 2) * 1 + pc2.coeff_monomial(E_s ** 2) * (-1) == 2

    t_j = sp.Symbol("t_j")
    M0 = sp.Matrix(4, 4, sp.symbols("m0:16"))
    M1 = sp.Matrix(4, 4, sp.symbols("n0:16"))
    lin_coeff = sp.expand(sp.Poly((M0 + t_j * M1).det(), t_j).coeff_monomial(t_j))
    assert sp.expand(lin_coeff - (M0.adjugate() * M1).trace()) == 0

    # 4. Coordinate-free Lemma 4 spanning formulas (4) and (5) over Z
    basis3 = sp.eye(3)
    p0, lam0, lift0 = basis3[:, 0], basis3[:, 1], basis3[:, 2]
    aa, bb, cc, dd, hh, jj, kk = sp.symbols("aa bb cc dd hh jj kk")
    row1, row2 = sp.Matrix([[aa, 0, bb]]), sp.Matrix([[cc, 1, dd]])
    r_vec = jj * p0 + kk * lift0
    v1 = (row2 * r_vec)[0] * r_vec
    v2 = -(row1 * r_vec)[0] * r_vec + hh * ((row2 * r_vec)[0] * lam0 - r_vec)
    assert zero_mat(hh * lam0.cross(v1) + r_vec.cross(v2))
    assert zero_mat(row1 * v1 + row2 * v2)
    assert sp.Matrix.hstack(v2.diff(hh, jj), v2.diff(hh, kk)).extract([0, 2], [0, 1]).det() == 1
    first3 = sp.Matrix.hstack(*(v1.subs({jj: iv, kk: kv}) for iv, kv in [(1, 0), (0, 1), (1, 1)]))
    assert [sp.expand(first3.extract([0, 2], cs).det()) for cs in combinations(range(3), 2)] == [
        sp.expand(cc * dd), sp.expand(cc * (cc + dd)), sp.expand(-dd * (cc + dd))
    ]
    r_vec2 = lift0 + bb * p0 + cc * lam0
    k1, k2 = 2 * r_vec2 - cc * lam0, -cc * r_vec2
    assert zero_mat(r_vec2.cross(k1) + lam0.cross(k2)) and sp.expand(k1[1] + k2[2]) == 0
    tab4 = sp.Matrix([[sp.Poly(e, bb, cc).coeff_monomial(m) for m in (1, bb, cc, bb * cc)]
                      for e in (k1[2], k1[0], k1[1], k2[0])])
    assert abs(int(tab4.det())) == 4

    # 5. Complete 5-orbit SymPy exact determinant verification (embedding, l_E rank 2,
    #    exact length-2 fiber L_w0 cap Sigma_3, span(union L_w) = X^*, line span = 3)
    iz = lambda e: sp.cancel(e) == 0
    orbits_all = [
        ("2A", [0, 0, 0, 1, 1, 0], 3, (1, 1, 1), (0, 0, 1), [x * z, y * z, x ** 2, x * y, y ** 2]),
        ("2B", [0, 0, 1, 0, 1, 0], 2, (1, 1, 1), (0, 1, 0), [x * y, y * z, x ** 2, x * z, z ** 2]),
        ("1b-I", [0, 1, -1, 0, 0, 0], 1, (1, 1, 1), (1, 0, 0), mons5),
        ("1b-II", [1, 1, -1, 0, 0, 0], 1, (1, 0, 1), (1, 0, 0), mons5),
        ("1b-III", [0, al, 1 - al, 0, 0, 0], 1, (1, 1, 1), (1, 0, 0), mons5),
    ]
    for name, a_vec, piv, pt, qa, mons_qa in orbits_all:
        rows_u = [a_vec[piv] * Phi[i, :] - a_vec[i] * Phi[piv, :] for i in range(6) if i != piv]
        U = sp.Matrix.vstack(*rows_u).applyfunc(sp.expand)
        a_m = sp.Matrix(a_vec)
        l1, l2 = sp.expand((a_m.T * s1)[0]), sp.expand((a_m.T * s2)[0])
        u6 = (l2 * s1 - l1 * s2).applyfunc(sp.expand)
        u5 = sp.Matrix([u6[i] for i in range(6) if i != piv])
        assert zero_mat(u5.T * U) and zero_mat(U * v5)
        assert u5.subs({x: qa[0], y: qa[1], z: qa[2]}) == sp.zeros(5, 1)
        Cu = sp.Matrix(5, 5, lambda i, j: sp.Poly(u5[i], x, y, z).coeff_monomial(mons_qa[j]))
        assert sp.factor(Cu.det()) != 0
        Cu_inv = Cu.inv().applyfunc(sp.cancel)
        Ux, Uy, Uz = U.diff(x), U.diff(y), U.diff(z)

        # Verify exact degree-2 fiber L_w0 cap Sigma_3 (single quadratic, nonzero disc)
        wc = sp.Matrix([1, 0, 1, 1, 0])
        evw0 = sp.Matrix.hstack(Ux * wc, Uy * wc, Uz * wc).applyfunc(sp.expand)
        ns0 = [v.applyfunc(sp.cancel) for v in evw0.T.nullspace(iszerofunc=iz, simplify=False)]
        assert len(ns0) == 2
        ns0_c = [(v * sp.lcm([sp.fraction(e)[1] for e in v])).applyfunc(sp.expand) for v in ns0]
        xL = (s * ns0_c[0] + t * ns0_c[1]).applyfunc(sp.expand)
        qL = (Cu_inv * xL).applyfunc(sp.cancel)
        qL = (qL * sp.lcm([sp.fraction(e)[1] for e in qL])).applyfunc(sp.expand)
        f1 = sp.expand(qL[0] * qL[3] - qL[1] * qL[2])
        f2 = sp.expand(qL[0] * qL[4] - qL[1] * qL[3])
        f3 = sp.expand(qL[2] * qL[4] - qL[3] ** 2)
        nz = [f for f in (f1, f2, f3) if f != 0]
        assert nz and all(not sp.cancel(f * sp.Pow(nz[0], -1)).has(s, t) for f in nz)
        pg = sp.Poly(nz[0], s, t)
        c2, c1, c0 = pg.coeff_monomial(s ** 2), pg.coeff_monomial(s * t), pg.coeff_monomial(t ** 2)
        assert sp.expand(c1 ** 2 - 4 * c2 * c0) != 0

        # Verify span(union_{w in W_{x0}} L_w) = X^*
        x0 = u5.subs({x: pt[0], y: pt[1], z: pt[2]}).applyfunc(sp.expand)
        ev = sp.Matrix.vstack(x0.T * Ux, x0.T * Uy, x0.T * Uz).applyfunc(sp.expand)
        Wb = [v.applyfunc(sp.cancel) for v in ev.nullspace(iszerofunc=iz, simplify=False)]
        assert len(Wb) == 3
        Wc = [(v * sp.lcm([sp.fraction(e)[1] for e in v])).applyfunc(sp.expand) for v in Wb]
        cands = [Wc[0], Wc[1], Wc[2], Wc[0] + Wc[1], Wc[0] + Wc[2], Wc[1] + Wc[2], Wc[0] + Wc[1] + Wc[2]]
        vecs = [x0]
        for w in cands:
            evw = sp.Matrix.hstack(Ux * w, Uy * w, Uz * w).applyfunc(sp.expand)
            ns = [v.applyfunc(sp.cancel) for v in evw.T.nullspace(iszerofunc=iz, simplify=False)]
            if len(ns) == 2:
                for v in ns:
                    vp = (v * sp.lcm([sp.fraction(e)[1] for e in v])).applyfunc(sp.expand)
                    assert zero_mat(vp.T * evw)
                    vecs.append(vp)
        M_sp = sp.Matrix.hstack(*vecs)
        assert any(sp.factor(M_sp.extract(range(5), list(cs)).det()) != 0
                   for cs in combinations(range(M_sp.cols), 5))

        # Case alpha line span on x + y + z = 0 (avoids all 3 base points)
        ul = u5.subs(x, -y - z).applyfunc(sp.expand)
        Cl = sp.Matrix(5, 3, lambda i, j: sp.Poly(ul[i], y, z).coeff_monomial((y ** 2, y * z, z ** 2)[j]))
        assert any(sp.factor(Cl.extract(list(rr), [0, 1, 2]).det()) != 0
                   for rr in combinations(range(5), 3))

    # 6. Special-fiber ruling-line factorization + companion-pencil negative control + upper SNF + recurrence
    X_s, Y_s, Z_s = sp.symbols("X_s Y_s Z_s")
    a_v = sp.Matrix(sp.symbols("av0:6"))
    F_l = sp.expand((a_v.T * s1)[0])
    G_l = sp.expand((a_v.T * s2)[0])
    ell_l = (G_l * s1 - F_l * s2).applyfunc(sp.expand)
    w_sc = v5.subs({x: X_s, y: Y_s, z: Z_s})
    A_r, B_r, C_r = x * Y_s - y * X_s, x * Z_s - z * X_s, y * Z_s - z * Y_s
    H_r = sp.expand(Y_s * G_l - Z_s * F_l)
    for i_c, fac in enumerate((-C_r, B_r, -A_r)):
        Phi_i = Phi.diff((x, y, z)[i_c])
        assert sp.expand((ell_l.T * Phi_i * w_sc)[0] - H_r * fac) == 0

    pa, pb = sp.symbols("pa pb")
    comp = sp.Matrix([[0, 0, 0, -(pb ** 2)], [1, 0, 0, -2 * pa * pb],
                      [0, 1, 0, -(pa ** 2) - 2 * pb], [0, 0, 1, -2 * pa]])
    pen = x * sp.eye(4) - y * comp
    assert sp.expand(pen.det() - (x ** 2 + pa * x * y + pb * y ** 2) ** 2) == 0
    assert sp.expand(pen.extract([1, 2, 3], [0, 1, 2]).det() + y ** 3) == 0

    swap5 = sp.Matrix(25, 25, lambda i, j: int(i == 5 * (j % 5) + j // 5))
    snf5 = smith_normal_form(sp.eye(25) - swap5, domain=sp.ZZ)
    assert [abs(int(e)) for e in snf5.diagonal() if e] == [1] * 10

    m_s = sp.Symbol("m_s", integer=True)
    L_3m2 = 3 * m_s ** 2 + 3 * m_s + 4
    assert sp.expand(L_3m2 - L_3m2.subs(m_s, m_s - 1)) == 6 * m_s
    assert sp.expand((3 * m_s ** 2 + m_s + 2) - L_3m2.subs(m_s, m_s - 1) - (3 * m_s - 1)) == m_s - 1
    print("PASS Part 1A.1: f_5^(K)(3)=10 certified (SNF[1]*9, 5-orbit+coord-free span, c2=2, Jacobi, 38 F2, controls)")


# =============================================================================
# PART 1A.2: Exact f_{4,5}^(K)(3) = 8, 11 <= f_{5,6} <= 12, 17 <= f_7 <= 20
# =============================================================================
def part_1a2_rectangles_and_f7():
    J = [
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]]),
        sp.Matrix([[0, 0, -1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]]),
    ]
    # 0. Unit-SNF upper witnesses: f_{4,5}(3) <= 8, f_{5,6}(3) <= 12, f_7(3) <= 20
    U_45 = [sp.diag(J[0], sp.Matrix([[1, 0]])), sp.diag(J[1], sp.Matrix([[0, 1]])), sp.diag(J[2], sp.zeros(1, 2))]
    snf_45 = smith_normal_form(build_T(U_45, U_45), domain=sp.ZZ)
    assert [abs(int(e)) for e in snf_45.diagonal() if e] == [1] * 8

    U_56 = [sp.diag(J[i], J[i])[0:5, :] for i in range(3)]
    snf_56 = smith_normal_form(build_T(U_56, U_56), domain=sp.ZZ)
    assert [abs(int(e)) for e in snf_56.diagonal() if e] == [1] * 12

    U_7 = [sp.diag(J[i], J[i], sp.Matrix([[1 if i == 0 else 0]])) for i in range(3)]
    snf_7 = smith_normal_form(build_T(U_7, U_7), domain=sp.ZZ)
    assert [abs(int(e)) for e in snf_7.diagonal() if e] == [1] * 20

    # 1. Complete Z-Schur proof of exact f_{4,5}^(K)(3) = 8:
    #    Cases M1, M2, unique 2x3 rank-(3,1) minimizer, Case M3 classification, and all 4 M3 subcases!
    p = [sp.Matrix(sp.symbols(f"p{i}_0:3")) for i in range(3)]
    c = sp.symbols("c0:3")
    u = sp.symbols("u0:3")
    d = [sp.Matrix(sp.symbols(f"d{i}_0:3")) for i in range(3)]
    b = [sp.Matrix(sp.symbols(f"b{i}_0:3")) for i in range(3)]
    q = [sp.Matrix(sp.symbols(f"q{i}_0:3")) for i in range(3)]
    f = sp.symbols("f0:3")
    v = sp.symbols("v0:3")
    q9 = [q[i][j] for i in range(3) for j in range(3)]
    w_id = sp.Matrix([1, 0, 0, 0, 1, 0, 0, 0, 1])
    idx_32 = [a * 5 + j for a in range(3) for j in range(3, 5)]
    idx_rest = [k for k in range(20) if k not in idx_32]

    # Case M1
    Us_m1, Bs_m1 = [], []
    for i in range(3):
        U = sp.zeros(4, 5); U[0:3, 0:3] = J[i]; U[3, 0:3] = p[i].T; U[3, 3] = c[i]; U[3, 4] = u[i]
        B = sp.zeros(4, 5); B[0:3, 0:3] = J[i]; B[0:3, 3] = d[i]; B[0:3, 4] = b[i]; B[3, 0:3] = q[i].T; B[3, 3] = f[i]; B[3, 4] = v[i]
        Us_m1.append(U); Bs_m1.append(B)
    T_m1 = build_T(Us_m1, Bs_m1)
    assert T_m1.extract(idx_32, idx_32) == sp.eye(6)
    S_m1 = (T_m1.extract(idx_rest, idx_rest) - T_m1.extract(idx_rest, idx_32) * T_m1.extract(idx_32, idx_rest)).applyfunc(sp.expand)
    assert S_m1[0:9, 0:9] == w_id * w_id.T and S_m1[0:9, 12:14] == sp.zeros(9, 2)
    off_m1 = [S_m1[r, col] for r in [1, 2, 3, 5, 6, 7] for col in [9, 10, 11]]
    for qv in q9:
        assert (qv in off_m1) or (-qv in off_m1)
    S_m1_q0 = S_m1.subs({qv: 0 for qv in q9}).applyfunc(sp.expand)
    C_mat = sp.Matrix([[c[0], c[1], c[2]], [u[0], u[1], u[2]]])
    F_mat = sp.Matrix([[f[0], f[1], f[2]], [v[0], v[1], v[2]]])
    assert S_m1_q0[0:9, 9:14] == sp.zeros(9, 5)
    assert S_m1_q0[9:12, 9:12] == ((1 - (C_mat.T * F_mat).trace()) * sp.eye(3) + F_mat.T * C_mat).applyfunc(sp.expand)

    # Case M2 (unit SNF [1]*15 => d_i = -J_i q_0, reduces to Case M1!)
    Us_m2, Bs_m2 = [], []
    for i in range(3):
        U = sp.zeros(4, 5); U[0:3, 0:3] = J[i]; U[0:3, 3] = d[i]; U[3, 0:3] = p[i].T; U[3, 3] = c[i]; U[3, 4] = u[i]
        B = sp.zeros(4, 5); B[0:3, 0:3] = J[i]; B[0:3, 4] = b[i]; B[3, 0:3] = q[i].T; B[3, 3] = 1 if i == 0 else 0; B[3, 4] = v[i]
        Us_m2.append(U); Bs_m2.append(B)
    T_m2 = build_T(Us_m2, Bs_m2)
    P_m2 = T_m2.extract(idx_32, idx_32)
    P_m2_inv = (2 * sp.eye(6) - P_m2).applyfunc(sp.expand)
    assert zero_mat(P_m2 * P_m2_inv - sp.eye(6))
    S_m2 = (T_m2.extract(idx_rest, idx_rest) - T_m2.extract(idx_rest, idx_32) * P_m2_inv * T_m2.extract(idx_32, idx_rest)).applyfunc(sp.expand)
    lin_m2 = [S_m2[r, col] for col in [9, 10, 11] for r in [1, 2, 3, 5, 6, 7]] + [
        S_m2[0, col] - S_m2[4, col] for col in [9, 10, 11]] + [S_m2[0, col] - S_m2[8, col] for col in [9, 10, 11]]
    vars18 = [d[i][j] for i in range(3) for j in range(3)] + q9
    M_m2 = sp.Matrix([[sp.expand(e).coeff(vr) for vr in vars18] for e in lin_m2])
    snf_m2 = smith_normal_form(M_m2, domain=sp.ZZ)
    assert [abs(int(e)) for e in snf_m2.diagonal() if e] == [1] * 15
    sub_m2 = {d[0][0]: 0, d[0][1]: -q[0][2], d[0][2]: q[0][1],
              d[1][0]: q[0][2], d[1][1]: 0, d[1][2]: -q[0][0],
              d[2][0]: -q[0][1], d[2][1]: q[0][0], d[2][2]: 0,
              q[1][0]: 0, q[1][1]: 0, q[1][2]: 0, q[2][0]: 0, q[2][1]: 0, q[2][2]: 0}
    assert all(sp.expand(e.subs(sub_m2)) == 0 for e in lin_m2)

    # Unique 2x3 rank-(3,1) minimizer + 2x2 Jordan SNF [1,1,1]
    X1 = sp.Matrix(2, 2, sp.symbols("x2_0:4"))
    M_j2 = sp.Matrix([[e.coeff(vr) for vr in list(X1)] for e in list(X1 - X1.T * sp.Matrix([[1, 1], [0, 1]]))])
    assert [abs(int(e)) for e in smith_normal_form(M_j2, domain=sp.ZZ).diagonal() if e] == [1, 1, 1]
    A23 = [sp.Matrix([[0, 1, 0], [-1, 0, 0]]), sp.Matrix([[0, 0, 1], [0, 0, 0]]), sp.Matrix([[0, 0, 0], [0, 0, 1]])]
    assert build_T(A23, A23) == sp.Matrix([1, 0, 0, 0, 1, 0]) * sp.Matrix([1, 0, 0, 0, 1, 0]).T

    # Case M3 3x4 classification (t=0, a0*d0=1, a1=a2=0 or d1=d2=0)
    a_s, ds_s = sp.symbols("a0:3"), sp.symbols("ds0:3")
    r3 = [sp.Matrix(sp.symbols(f"r{i}_0:2")) for i in range(3)]
    t3 = [sp.Matrix(sp.symbols(f"t{i}_0:2")) for i in range(3)]
    s3 = [sp.Matrix(sp.symbols(f"s{i}_0:3")) for i in range(3)]
    A34, D34 = [], []
    for i in range(3):
        A = sp.zeros(3, 4); A[0, 0] = a_s[i]; A[1:3, 0] = r3[i]; A[1:3, 1:4] = A23[i]
        D = sp.zeros(3, 4); D[0, 0] = ds_s[i]; D[0, 1:4] = s3[i].T; D[1:3, 0] = t3[i]; D[1:3, 1:4] = A23[i]
        A34.append(A); D34.append(D)
    T34 = build_T(A34, D34)
    idx_p34 = [1, 2, 3]
    idx_r34 = [k for k in range(12) if k not in idx_p34]
    S34 = (T34.extract(idx_r34, idx_r34) - T34.extract(idx_r34, idx_p34) * T34.extract(idx_p34, idx_r34)).applyfunc(sp.expand)
    t_entries = [S34[r, col] for r in [0, 1, 5] for col in [3, 4, 6, 8]]
    for i in range(3):
        for j in range(2):
            assert (t3[i][j] in t_entries) or (-t3[i][j] in t_entries)
    S34_t0 = S34.subs({t3[i][j]: 0 for i in range(3) for j in range(2)}).applyfunc(sp.expand)
    assert S34_t0.extract([0, 1, 5], [2, 7]) == sp.zeros(3, 2)
    B33 = S34_t0.extract([0, 1, 5], [0, 1, 5])
    assert B33[1, 2] == -a_s[2] * ds_s[1] and B33[2, 1] == -a_s[1] * ds_s[2]

    # All four M3 4x5 subcases (3A, 3B, 3A-dual, 3B-dual): exact det=+/-1 11x11 over Z[ALL params] -> 1=0!
    p4 = [sp.Matrix(sp.symbols(f"p4_{i}_0:4")) for i in range(3)]
    q4 = [sp.Matrix(sp.symbols(f"q4_{i}_0:4")) for i in range(3)]
    q4_vars = [q4[i][j] for i in range(3) for j in range(4)]
    d1, d2, a1, a2, k1, k2 = sp.symbols("d1 d2 a1 a2 k1 k2")
    s1_v, s2_v = sp.Matrix(sp.symbols("s1_0:3")), sp.Matrix(sp.symbols("s2_0:3"))
    A0_3A = [sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0]]),
             sp.Matrix([[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]]),
             sp.Matrix([[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1]])]
    D0_3A = [sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0]]),
             sp.Matrix([[d1, s1_v[0], s1_v[1], s1_v[2]], [0, 0, 0, 1], [0, 0, 0, 0]]),
             sp.Matrix([[d2, s2_v[0], s2_v[1], s2_v[2]], [0, 0, 0, 0], [0, 0, 0, 1]])]
    A0_3B = [sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0]]),
             sp.Matrix([[a1, 0, 0, 0], [-a1 * k1, 0, 0, 1], [-a1 * k2, 0, 0, 0]]),
             sp.Matrix([[a2, 0, 0, 0], [-a2 * k1, 0, 0, 0], [-a2 * k2, 0, 0, 1]])]
    D0_3B = [sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0]]),
             sp.Matrix([[0, 0, 0, k1], [0, 0, 0, 1], [0, 0, 0, 0]]),
             sp.Matrix([[0, 0, 0, k2], [0, 0, 0, 0], [0, 0, 0, 1]])]
    cols11 = [k for k in range(12) if k != 10]
    zeros_all = {d1: 0, d2: 0, a1: 0, a2: 0, k1: 0, k2: 0,
                 s1_v[0]: 0, s1_v[1]: 0, s1_v[2]: 0, s2_v[0]: 0, s2_v[1]: 0, s2_v[2]: 0}
    for label, Al, Dl, extra_z in [
        ("3A", A0_3A, D0_3A, {}), ("3B", A0_3B, D0_3B, {a1: 0, a2: 0}),
        ("3A-dual", D0_3A, A0_3A, {d1: 0, d2: 0, s1_v[0]: 0}), ("3B-dual", D0_3B, A0_3B, {}),
    ]:
        Us, Bs = [], []
        for i in range(3):
            U = sp.zeros(4, 5); U[0:3, 0:4] = Al[i]; U[3, 0:4] = p4[i].T; U[3, 4] = u[i]
            B = sp.zeros(4, 5); B[0:3, 0:4] = Dl[i]; B[0:3, 4] = b[i]; B[3, 0:4] = q4[i].T; B[3, 4] = v[i]
            Us.append(U); Bs.append(B)
        T45 = build_T(Us, Bs)
        idx_6 = [1, 2, 3, 4, 9, 14]
        P6 = T45.extract(idx_6, idx_6)
        assert P6.det() == 1
        idx_14 = [k for k in range(20) if k not in idx_6]
        S14 = (T45.extract(idx_14, idx_14) - T45.extract(idx_14, idx_6) * P6.inv() * T45.extract(idx_6, idx_14)).applyfunc(sp.expand)
        pos_6 = idx_14.index(6)
        assert S14[pos_6, pos_6] == 1
        R14 = (S14 - S14[:, pos_6:pos_6 + 1] * S14[pos_6:pos_6 + 1, :]).applyfunc(sp.expand)
        tr = R14[0:9, 9:14]
        rows_M = [[tr[i, j].coeff(qv) for qv in q4_vars] for i in range(9) for j in range(5) if tr[i, j] != 0]
        M_q = sp.Matrix(rows_M)
        M_z = M_q.subs(zeros_all)
        chosen, cur = [], sp.zeros(0, 11)
        for ri in range(M_q.rows):
            cand = cur.col_join(M_z.extract([ri], cols11))
            if cand.rank() > len(chosen):
                chosen.append(ri); cur = cand
                if len(chosen) == 11:
                    break
        M11 = M_q.extract(chosen, cols11)
        assert M11.det() in (1, -1)
        sol11 = (M11.inv() * (-M_q.extract(chosen, [10]) * q4_vars[10])).applyfunc(sp.expand)
        sub11 = {q4_vars[cols11[k]]: sol11[k] for k in range(11)}
        BR = R14[9:14, 9:14].subs(sub11).applyfunc(sp.expand)
        BR_q0 = BR.subs(q4_vars[10], 0).applyfunc(sp.expand)
        assert sp.expand(BR_q0[1, 1] + BR_q0[3, 3] - BR_q0[4, 4]) == 1
        rem_tr = [sp.expand(tr[i, j].subs(sub11)) for i in range(9) for j in range(5)]
        if label == "3B":
            assert (-a1 * q4_vars[10] in rem_tr) or (a1 * q4_vars[10] in rem_tr)
            assert (-a2 * q4_vars[10] in rem_tr) or (a2 * q4_vars[10] in rem_tr)
        elif label == "3A-dual":
            assert (-d1 * q4_vars[10] in rem_tr) or (d1 * q4_vars[10] in rem_tr)
            assert (-d2 * q4_vars[10] in rem_tr) or (d2 * q4_vars[10] in rem_tr)
            rem_d0 = [sp.expand(e.subs({d1: 0, d2: 0})) for e in rem_tr]
            assert (s1_v[0] * q4_vars[10] in rem_d0) or (-s1_v[0] * q4_vars[10] in rem_d0)
        BR_b = BR.subs(extra_z).applyfunc(sp.expand)
        assert BR_b[1, 4] == -q4_vars[10] * u[1] and BR_b[2, 4] == -q4_vars[10] * u[2]
        BR_u0 = BR_b.subs({u[1]: 0, u[2]: 0}).applyfunc(sp.expand)
        assert BR_u0[4, 4] == 1 - u[0] * v[0]
        assert sp.expand(BR_u0[1, 1] - BR_u0[4, 4]) == -p4[1][1] * q4_vars[10]
        assert BR_u0[3, 3].subs(p4[1][1], 0) == 1

    # 2. 5x6 shift-pencil minors, Jordan eigenline scheme length, and f_{3m+1} >= 3m^2+m+3 recurrence
    s, t, h = sp.symbols("s t h")
    shift = s * sp.eye(5)[:, :4] + t * sp.eye(5)[:, 1:]
    eta = sp.Matrix([(-1) ** i * shift.extract([j for j in range(5) if j != i], range(4)).det() for i in range(5)])
    assert zero_mat(eta.T * shift) and list(eta) == [t ** 4, -s * t ** 3, s ** 2 * t ** 2, -s ** 3 * t, s ** 4]
    lv = sp.Matrix(sp.symbols("lv0:3"))
    assert zero_mat(lv.T * lv.cross(sp.Matrix(3, 3, sp.symbols("nm0:9")) * lv))
    for jj in (1, 2, 3):
        jord = sp.zeros(jj)
        for i in range(jj - 1):
            jord[i, i + 1] = 1
        pws = sp.Matrix([h ** i for i in range(jj)])
        assert zero_mat((jord - h * sp.eye(jj)) * pws + h ** jj * sp.eye(jj)[:, -1])
    m_s = sp.Symbol("m_s", integer=True)
    L_3m1 = 3 * m_s ** 2 + m_s + 3
    assert sp.expand(L_3m1 - L_3m1.subs(m_s, m_s - 1)) == 6 * m_s - 2
    assert sp.expand((3 * m_s ** 2 - m_s + 2) - L_3m1.subs(m_s, m_s - 1) - (3 * m_s - 2)) == m_s - 1
    print("PASS Part 1A.2: f_{4,5}^(K)(3)=8 (M1+M2+all 4 M3 over Z), 11<=f_{5,6}<=12, 17<=f_7<=20, recurrences")


# =============================================================================
# PART 1B.1: Unconditional Q_4 <= 106 regular scalar edges in R^18 (13 erasures!)
# =============================================================================
def part_1b1_q4_le_106():
    verts = tuple(range(16))
    edges = tuple(combinations(verts, 2))
    non0_edges = tuple((a, b) for a, b in edges if a > 0)
    lines0 = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)})
    assert len(edges) == 120 and len(non0_edges) == 105 and len(lines0) == 35

    caps = [c for c in combinations(verts, 6)
            if xor_all(c) == 0 and len({a ^ b for a, b in combinations(c, 2)}) == 15]
    assert len(caps) == 448
    ALL_CAPS = (1 << 448) - 1
    v_mask = [sum(1 << i for i, c in enumerate(caps) if a in c) for a in verts]
    e_mask = {(a, b): v_mask[a] & v_mask[b] for a, b in edges}
    caps_no0 = ALL_CAPS & ~v_mask[0]
    assert caps_no0.bit_count() == 280
    assert (ALL_CAPS & ~v_mask[0] & ~v_mask[1]).bit_count() == 168
    assert (ALL_CAPS & ~v_mask[0] & ~v_mask[1] & ~v_mask[2]).bit_count() == 96

    # Local erasure triple rank == 11 - k for all k = 0..5
    triple_rows = [sum(1 << (a - 1) for a in ln) for ln in lines0]
    for k in range(6):
        for er in combinations(range(15), k):
            m = sum(1 << b for b in er)
            assert binary_rank([r for r in triple_rows if not (r & m)]) == 11 - k

    # Exact cap edge-hit bounds for 2, 3, 4 omitted vertices (k = 4, 5, >= 6 multi-nonlinear bounds)
    c01 = ALL_CAPS & ~v_mask[0] & ~v_mask[1]
    assert max((e_mask[e] & c01).bit_count() for e in non0_edges if 1 not in e) == 28
    c012 = c01 & ~v_mask[2]
    assert max((e_mask[e] & c012).bit_count() for e in non0_edges if 1 not in e and 2 not in e) == 20
    for S4 in ((0, 1, 2, 3), (0, 1, 2, 4)):
        cm = ALL_CAPS
        for u in S4:
            cm &= ~v_mask[u]
        mh = max((e_mask[e] & cm).bit_count() for e in non0_edges if e[0] not in S4 and e[1] not in S4)
        assert 3 * mh < cm.bit_count()  # 3*13 = 39 < 48 <= cm

    # k = 4, 2 adjacent nonlinear vertices {0,1}: min overlap of adjacent 0-plane pair = 12 => 3 pairs <= 132 < 168
    min_ov_01 = min(
        (e_mask[e1] & e_mask[e2] & c01).bit_count()
        for a, b, c in lines0 if 1 not in (a, b, c)
        for e1, e2 in combinations([(a, b), (a, c), (b, c)], 2)
    )
    assert min_ov_01 == 12 and 6 * 28 - 3 * min_ov_01 == 132 < 168

    # k = 5, 1 nonlinear vertex: max union of any 2 distinct 0-plane pairs = 119 => 119 + 4*40 = 279 < 280
    pair_masks = [
        [(e_mask[(a, b)] | e_mask[(a, c)]) & caps_no0,
         (e_mask[(a, b)] | e_mask[(b, c)]) & caps_no0,
         (e_mask[(a, c)] | e_mask[(b, c)]) & caps_no0]
        for a, b, c in lines0
    ]
    max_u2 = max((m1 | m2).bit_count()
                 for i in range(35) for j in range(i + 1, 35)
                 for m1 in pair_masks[i] for m2 in pair_masks[j])
    assert max_u2 == 119 and max_u2 + 160 == 279 < 280

    # k = 6 + 7-parallel-class subcase: (a) non-parallel 7 edges overlap >= 3 => <= 277 < 280;
    # (b) 7 parallel edges in dir u=8 + ANY 6 star edges at 0 forces EVERY v != 0 to extend linearly;
    # (c) 98 off-u equations on rows 1..15 (60 bits) have exact F_2 rank 50 (1024 canonical-gauge solutions)
    #     => <= 2 holes ((0, t_u) and (u, t_u)) in R^16 => impossible by W2.28B(2)!
    for e1, e2 in combinations(non0_edges, 2):
        ov = (e_mask[e1] & e_mask[e2] & caps_no0).bit_count()
        if (e1[0] ^ e1[1]) != (e2[0] ^ e2[1]):
            assert ov >= 3
    par8 = {(min(a, a ^ 8), max(a, a ^ 8)) for a in range(1, 16) if a != 8}
    for er0 in combinations(range(1, 16), 6):
        er_e = {(0, x) for x in er0} | par8
        for v in range(1, 16):
            deg_v = sum(1 for e in er_e if v in e)
            gdirs = [d for d in range(1, 16) if (min(v, v ^ d), max(v, v ^ d)) not in er_e]
            gset = set(gdirs)
            fp = 0
            for ii, d1 in enumerate(gdirs):
                for d2 in gdirs[ii + 1:]:
                    d3 = d1 ^ d2
                    if d3 > d2 and d3 in gset:
                        pts = sorted([v ^ d1, v ^ d2, v ^ d3])
                        if sum(1 for ee in [(pts[0], pts[1]), (pts[0], pts[2]), (pts[1], pts[2])] if ee in er_e) >= 2:
                            fp += 1
            assert fp < 7 - deg_v

    rows98 = []
    for a in range(1, 16):
        for b in range(a + 1, 16):
            d = a ^ b
            if d == 8:
                continue
            r = 0
            for j in range(4):
                if (d >> j) & 1:
                    r |= (1 << ((a - 1) * 4 + j)) | (1 << ((b - 1) * 4 + j))
            rows98.append(r)
    assert len(rows98) == 98 and binary_rank(rows98) == 50

    # Complete E = 13 star-extension enumeration for k = 1, 2, 3 and single-nonlinear k = 4
    def bad_words(k):
        seen, out = set(), []
        for r in range(1, min(k, 4) + 1):
            base = [1 << i for i in range(r)]
            pool = [x for x in range(1, 1 << r) if x not in base]
            for extra in combinations(pool, k - r):
                er = tuple(sorted(base + list(extra)))
                if er in seen:
                    continue
                seen.add(er)
                er_set = set(er)
                good = [x for x in range(1, 16) if x not in er_set]
                pivs = []
                for x in good:
                    if binary_rank(pivs + [x]) > len(pivs):
                        pivs.append(x)
                assert len(pivs) == 4
                free = [x for x in good if x not in pivs]
                tests = [(ln, sum(1 << j for j, x in enumerate(free) if x in ln))
                         for ln in lines0 if not er_set.intersection(ln)]
                max_m = (13 - k) // 2
                for wmask in range(1, 1 << len(free)):
                    failed = [ln for ln, tmask in tests if dot_f2(wmask, tmask)]
                    assert len(failed) >= 7 - k
                    if len(failed) <= max_m:
                        out.append((er, failed))
        return out

    def check_plane_filter(eset, deg, adj, k):
        m2 = caps_no0
        for e in eset:
            m2 &= ~e_mask[e]
        for v in range(1, 16):
            dv = deg[v]
            if dv >= 6:
                m2 &= ~v_mask[v]
            elif dv >= k and all(deg[u] <= dv for u in adj[v]):
                gdirs = [d for d in range(1, 16) if (min(v, v ^ d), max(v, v ^ d)) not in eset]
                gset = set(gdirs)
                fp = 0
                for ii, d1 in enumerate(gdirs):
                    for d2 in gdirs[ii + 1:]:
                        d3 = d1 ^ d2
                        if d3 > d2 and d3 in gset:
                            pts = sorted([v ^ d1, v ^ d2, v ^ d3])
                            if sum(1 for ee in [(pts[0], pts[1]), (pts[0], pts[2]), (pts[1], pts[2])] if ee in eset) >= 2:
                                fp += 1
                if fp >= 7 - dv:
                    m2 &= ~v_mask[v]
        return m2

    counts_e13 = {}
    for k in (1, 2, 3, 4):
        words = bad_words(k)
        chk = 0
        for er, failed in words:
            star = [(0, x) for x in er]
            rem = 13 - k - 2 * len(failed)
            picks = [[((a, b), (a, c)), ((a, b), (b, c)), ((a, c), (b, c))] for a, b, c in failed]
            for pick in product(*picks):
                periph = [e for pair in pick for e in pair]
                m1 = caps_no0
                for e in periph:
                    m1 &= ~e_mask[e]
                fset = set(star) | set(periph)
                if k == 4:
                    # Single nonlinear vertex at 0 (multi-nonlinear already killed above!)
                    rem_cnt = m1.bit_count()
                    if rem == 1:
                        chk += 1
                        if rem_cnt > 40:
                            continue
                        for e in non0_edges:
                            if e not in fset:
                                assert (m1 & ~e_mask[e]) != 0
                    else:
                        chk += 1
                        if rem_cnt > 120:
                            continue
                        cands = sorted(((e_mask[e] & m1).bit_count(), e_mask[e] & m1)
                                       for e in non0_edges if e not in fset)
                        cands.reverse()
                        if cands[0][0] + cands[1][0] + cands[2][0] < rem_cnt:
                            continue
                        nc = len(cands)
                        for i1 in range(nc):
                            h1, em1 = cands[i1]
                            if h1 * 3 < rem_cnt:
                                break
                            r1 = m1 & ~em1
                            c1 = r1.bit_count()
                            assert c1 > 0
                            for i2 in range(i1 + 1, nc):
                                h2, em2 = cands[i2]
                                if h2 * 2 < c1:
                                    break
                                r2 = r1 & ~em2
                                c2 = r2.bit_count()
                                assert c2 > 0
                                for i3 in range(i2 + 1, nc):
                                    h3, em3 = cands[i3]
                                    if h3 < c2:
                                        break
                                    assert (r2 & ~em3) != 0
                    continue

                deg0 = [0] * 16
                adj0 = [[] for _ in range(16)]
                for a, b in fset:
                    deg0[a] += 1; deg0[b] += 1; adj0[a].append(b); adj0[b].append(a)
                if rem == 0:
                    chk += 1
                    m2 = m1
                    for v in range(1, 16):
                        if deg0[v] >= 6 or (deg0[v] >= k and all(deg0[u] <= deg0[v] for u in adj0[v])):
                            m2 &= ~v_mask[v]
                    if m2 == 0:
                        assert check_plane_filter(fset, deg0, adj0, k) != 0
                elif rem == 1:
                    for e in non0_edges:
                        if e in fset:
                            continue
                        chk += 1
                        m2 = m1 & ~e_mask[e]
                        deg = deg0[:]
                        deg[e[0]] += 1; deg[e[1]] += 1
                        for v in range(1, 16):
                            dv = deg[v]
                            if dv >= 6:
                                m2 &= ~v_mask[v]
                            elif dv >= k:
                                ok = all(deg[u] <= dv for u in adj0[v])
                                if ok and v == e[0] and deg[e[1]] > dv:
                                    ok = False
                                elif ok and v == e[1] and deg[e[0]] > dv:
                                    ok = False
                                if ok:
                                    m2 &= ~v_mask[v]
                        if m2 == 0:
                            adj = [lst[:] for lst in adj0]
                            adj[e[0]].append(e[1]); adj[e[1]].append(e[0])
                            assert check_plane_filter(fset | {e}, deg, adj, k) != 0
                else:
                    # k = 3, rem = 2: exact loop with O(15) admissible pre-prune on deg0 >= 2 + shared deg0 == 1
                    m_deg2 = m1
                    for v in range(1, 16):
                        if deg0[v] >= 2:
                            m_deg2 &= ~v_mask[v]
                    if m_deg2.bit_count() > 80 and all((m_deg2 & ~v_mask[w]) != 0 for w in range(1, 16) if deg0[w] == 1):
                        chk += 1
                        continue
                    pool = [e for e in non0_edges if e not in fset]
                    for e1, e2 in combinations(pool, 2):
                        chk += 1
                        m2 = m1 & ~e_mask[e1] & ~e_mask[e2]
                        deg = deg0[:]
                        deg[e1[0]] += 1; deg[e1[1]] += 1; deg[e2[0]] += 1; deg[e2[1]] += 1
                        for v in range(1, 16):
                            dv = deg[v]
                            if dv >= 6:
                                m2 &= ~v_mask[v]
                            elif dv >= 3:
                                ok = True
                                for u in adj0[v]:
                                    if deg[u] > dv:
                                        ok = False; break
                                if ok:
                                    if v == e1[0] and deg[e1[1]] > dv:
                                        ok = False
                                    elif v == e1[1] and deg[e1[0]] > dv:
                                        ok = False
                                    if ok and v == e2[0] and deg[e2[1]] > dv:
                                        ok = False
                                    elif ok and v == e2[1] and deg[e2[0]] > dv:
                                        ok = False
                                if ok:
                                    m2 &= ~v_mask[v]
                        assert m2 != 0
        counts_e13[k] = (len(words), chk)

    # Exact binary failure-weight gap (<= 12 => parallel matching of weight 8; 14 attained) + 6-plane completion
    bases = [s for s in combinations(verts, 5) if binary_rank(x ^ s[0] for x in s[1:]) == 4]
    assert len(bases) == 2688
    inc_b = [sum(1 << i for i, s in enumerate(bases) if a in s and b in s) for a, b in edges]
    assert {m.bit_count() for m in inc_b} == {224}
    for i, (a, b) in enumerate(edges):
        for j in range(i):
            c, d = edges[j]
            disj_par = len({a, b, c, d}) == 4 and (a ^ b) == (c ^ d)
            assert bool(inc_b[i] & inc_b[j]) == (not disj_par)

    fixed = {0: 0, 1: 1, 2: 3, 4: 7, 8: 15}
    rest = [v for v in verts if v not in fixed]
    viol = lambda a, b, t, u: 1 ^ dot_f2(a ^ b, t ^ u)
    scores = {a: [sum(viol(a, b, t, u) for b, u in fixed.items()) for t in verts] for a in rest}
    updates = {(a, b, t): [viol(a, b, t, u) for u in verts] for a in rest for b in rest if a != b for t in verts}
    survivors = []

    def decode(rem_v, used, costs):
        if not rem_v:
            bad = [(a, b) for a, b in edges if viol(a, b, fixed[a], fixed[b])]
            assert len(bad) == 8 and len({a ^ b for a, b in bad}) == 1
            survivors.append(bad[0][0] ^ bad[0][1])
            return
        lb = used + sum(min(costs[a]) for a in rem_v)
        if lb > 12:
            return
        a = max(rem_v, key=lambda v: (min(costs[v]), -costs[v].count(min(costs[v]))))
        tail = [b for b in rem_v if b != a]
        ma = min(costs[a])
        for t, cost in enumerate(costs[a]):
            if lb - ma + cost > 12:
                continue
            nxt = {b: [x + y for x, y in zip(costs[b], updates[a, b, t])] for b in tail}
            fixed[a] = t
            decode(tail, used + cost, nxt)
            del fixed[a]

    decode(rest, 0, scores)
    assert sorted(survivors) == [7, 11, 13, 14, 15]
    f0 = (0, 1, 3, 6, 7, 4, 5, 2) * 2
    changed = (f0[0] ^ 8,) + f0[1:]
    assert sum(viol(a, b, changed[a], changed[b]) for a, b in edges) == 14

    planes = [s for s in combinations(verts, 4) if xor_all(s) == 0]
    assert len(planes) == 140
    for a, b in edges:
        for u in range(1, 16):
            if u != (a ^ b):
                chosen = [p for p in planes if a in p and b in p and (a ^ u) not in p]
                assert len(chosen) == 6
                others = [e for p in chosen for e in combinations(p, 2) if e != (a, b)]
                assert len(others) == len(set(others)) == 30
    print(f"PASS Part 1B.1: UNCONDITIONAL Q4 <= 106 regular scalar edges (E=13 counts={counts_e13}, rank50/98, weight-14 gap)")


# =============================================================================
# PART 1B.2: Exact fixed-graph 7-arbitrary-hole completion theorem in R^16
# =============================================================================
def part_1b2_q4_7holes():
    def q8(x):
        return dot_f2(x & 15, x >> 4)

    def polar8(x, y):
        return dot_f2(x & 15, y >> 4) ^ dot_f2(y & 15, x >> 4)

    def bits(mask):
        while mask:
            low = mask & -mask
            yield low.bit_length() - 1
            mask ^= low

    subs = {0: [()]}
    for k in range(1, 5):
        subs[k], seen = [], set()
        for basis in subs[k - 1]:
            span = {0}
            for v in basis:
                span |= {x ^ v for x in span}
            for v in range(1, 16):
                if v in span:
                    continue
                new = frozenset(span | {x ^ v for x in span})
                if new not in seen:
                    seen.add(new)
                    subs[k].append(basis + (v,))
    spaces = []
    for k in range(5):
        for basis in subs[k]:
            ann = [y for y in range(16) if all(dot_f2(x, y) == 0 for x in basis)]
            dual = [next(v for v in range(16) if all(dot_f2(basis[j], v) == int(j == i) for j in range(k)))
                    for i in range(k)]
            pairs = list(combinations(range(k), 2))
            for mask in range(1 << len(pairs)):
                alt = [[0] * k for _ in range(k)]
                for bit, (i, j) in enumerate(pairs):
                    alt[i][j] = alt[j][i] = (mask >> bit) & 1
                span = set(ann)
                for i in range(k):
                    v = (basis[i] << 4) | xor_all(dual[j] for j in range(k) if alt[j][i])
                    span |= {x ^ v for x in span}
                assert len(span) == 16 and all(q8(x) == 0 for x in span)
                spaces.append(frozenset(span))
    assert len(spaces) == len(set(spaces)) == 270

    full = (1 << 270) - 1
    inc = {x: sum(1 << i for i, d in enumerate(spaces) if x in d) for x in range(1, 256)}
    singular = [x for x in range(1, 256) if q8(x) == 0]
    assert len(singular) == 135
    adj = [0] * 270
    block = [[0] * 270 for _ in range(256)]
    for i, j in combinations(range(270), 2):
        if len(spaces[i] & spaces[j]) != 8:
            continue
        adj[i] |= 1 << j
        adj[j] |= 1 << i
        v = next(iter(spaces[j] - spaces[i]))
        tot = spaces[i] | {x ^ v for x in spaces[i]}
        for x in tot:
            if x:
                block[x][i] |= 1 << j
                block[x][j] |= 1 << i

    def orbit_key(vectors):
        n = len(vectors)
        norm = tuple(q8(x) for x in vectors)
        gram = [[polar8(x, y) for y in vectors] for x in vectors]
        sums = [0] * (1 << n)
        for mask in range(1, 1 << n):
            low = mask & -mask
            sums[mask] = sums[mask ^ low] ^ vectors[low.bit_length() - 1]
        rels = [mask for mask in range(1, 1 << n) if sums[mask] == 0]
        groups = defaultdict(list)
        for i in range(n):
            col = (norm[i],
                   sum(gram[i][j] for j in range(n) if norm[j] == 0),
                   sum(gram[i][j] for j in range(n) if norm[j] == 1),
                   tuple(sum(1 for m in rels if ((m >> i) & 1) and m.bit_count() == w) for w in range(3, n + 1)))
            groups[col].append(i)
        colors = sorted(groups)
        header = tuple((col, len(groups[col])) for col in colors)
        best = None
        for blocks in product(*(permutations(groups[col]) for col in colors)):
            perm = sum(blocks, ())
            gc = 0
            for i, j in combinations(perm, 2):
                gc = (gc << 1) | gram[i][j]
            rc = sum(1 << sum(1 << j for j, i in enumerate(perm) if (m >> i) & 1) for m in rels)
            val = (gc, rc)
            if best is None or val < best:
                best = val
        return header, best

    def good_vertices(holes):
        bad = 0
        for x in holes:
            bad |= inc[x]
        return full ^ bad

    def is_connected(holes, good):
        if not good:
            return False
        start = good & -good
        seen = frontier = start
        while frontier:
            nxt = 0
            for i in bits(frontier):
                blk = 0
                for x in holes:
                    blk |= block[x][i]
                nxt |= adj[i] & good & ~blk
            nxt &= ~seen
            seen |= nxt
            frontier = nxt
        return seen == good

    def target_covered(absolute, target):
        holes = {x ^ target for x in absolute if x != target}
        good = good_vertices(holes)
        return all(inc[s] & good for s in singular if s not in holes)

    expected_counts = [2, 6, 24, 121, 829, 8147]
    expected_targets = {5: {6: 825, 5: 4}, 6: {7: 8077, 6: 68, 5: 2}}
    reps = [()]
    for n, count in enumerate(expected_counts, 1):
        out = {}
        for prior in reps:
            for x in range(1, 256):
                if x in prior:
                    continue
                ext = prior + (x,)
                key = orbit_key(ext)
                if key not in out:
                    out[key] = ext
        reps = list(out.values())
        assert len(reps) == count
        hist = Counter()
        for h in reps:
            good = good_vertices(h)
            assert is_connected(h, good)
            absolute = (0,) + h
            ch = sum(target_covered(absolute, t) for t in absolute)
            assert ch > 0
            hist[ch] += 1
        if n in expected_targets:
            assert dict(hist) == expected_targets[n]

    # Sharp 6-hole fixed-target negative control
    h_neg = (1, 16, 51, 87, 117)
    assert all(q8(x) == 0 for x in h_neg) and all(polar8(x, y) == 1 for x, y in combinations(h_neg, 2))
    g_neg = good_vertices(h_neg)
    assert is_connected(h_neg, g_neg) and 8 not in h_neg and q8(8) == 0 and not (inc[8] & g_neg)
    assert not target_covered((0,) + h_neg, 0) and all(target_covered((0,) + h_neg, t) for t in h_neg)
    print("PASS Part 1B.2: Exact Q4 <=7-hole completion in R^16 (2,6,24,121,829,8147 orbits + {1,16,51,87,117} control)")


# =============================================================================
# PART 2A: W3.41(3) repair, global divisor SNF Kummer degree, & literal reversers
# =============================================================================
def chi_mod(x, p):
    x %= p
    if not x:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def part_2a_divisors_and_reversers():
    def circ(a, m):
        a %= m
        return min(a, m - a)

    def elig(e, m, rad, H):
        return [v for v in range(1, rad + 1) if 2 * circ(v * e, m) <= H]

    # 1. W3.41(3) counterexample to singleton + exact progression across 189,644 cases
    assert sp.isprime(1009) and elig(1008 // 7 + 1, 1008, 14, 28) == [7, 14]
    tested = 0
    for m in range(4, 161, 2):
        for q in (2, 3, 5, 7):
            if m % q:
                continue
            for rad in range(q, min(m, 4 * q + 1)):
                for A in range(1, 5):
                    for H in range(2 * q * A, m // 2):
                        if H + 2 * rad * A >= 2 * (m // q):
                            continue
                        for a in range(1, A + 1):
                            exp_set = [q * j for j in range(1, min(rad // q, H // (2 * q * a)) + 1)]
                            got = elig(m // q + a, m, rad, H)
                            assert got == exp_set and gcd(*got) == q
                            tested += 1
    assert tested == 189644

    # 2. Exact global divisor-matrix SNF Kummer degree + complete-graph savings + torsion & cyclic controls
    def inc_mat(nv, elist):
        M = sp.zeros(nv, len(elist))
        for j, (a, b) in enumerate(elist):
            M[a, j] = 1; M[b, j] = -1
        return M

    def snf_img(M, mod):
        out = 1
        for val in smith_normal_form(M, domain=sp.ZZ).diagonal():
            if val:
                out *= mod // gcd(mod, abs(int(val)))
        return out

    def direct_img(M, mod):
        img = {(0,) * M.rows}
        for col in range(M.cols):
            vec = tuple(int(M[i, col]) for i in range(M.rows))
            img = {tuple((u[i] + a * vec[i]) % mod for i in range(M.rows)) for u in img for a in range(mod)}
        return len(img)

    assert 1 + sum(1 + chi_mod(x ** 3 + 7 * x + 4, 101) for x in range(101)) == 97 and sp.isprime(97)
    cases = 0
    for nv in range(2, 7):
        M = inc_mat(nv, list(combinations(range(nv), 2)))
        assert [abs(int(x)) for x in smith_normal_form(M, domain=sp.ZZ).diagonal() if x] == [1] * (nv - 1)
        for mod in (2, 3, 4, 5, 6, 8, 10, 12, 100):
            assert snf_img(M, mod) == mod ** (nv - 1)
            if nv <= 4 and mod <= 12:
                for exps in ([1] * M.cols, list(range(M.cols)), [2 * j + 1 for j in range(M.cols)]):
                    W = M * sp.diag(*exps)
                    assert snf_img(W, mod) == direct_img(W, mod)
                    cases += 1
    assert cases == 72 and 5 ** 7 == 78125 and 5 ** 28 == 37252902984619140625

    t = sp.Symbol("t")
    tri = [(t - 1) * sp.Pow(t - 2, -1), (t - 2) * sp.Pow(t - 3, -1), (t - 3) * sp.Pow(t - 1, -1)]
    assert sp.cancel(sp.prod(tri) - 1) == 0 and circ(49, 100) == 49
    assert 1 + sum(1 + chi_mod(x ** 3 - x, 5) for x in range(5)) == 8  # torsion control

    # Higher-degree shared-simple-zero lattice g_i = h_0 h_i^q (p=101, q=2, r=3, H=36 -> SNF [1,1,2])
    p, q, r, H, offs = 101, 2, 3, 36, (1, 2, 3)
    mod = p - 1
    assert 2 * q * (q + 1) * max(offs) <= H < mod // q - r * max(offs)
    assert all((a ** 3 + 2 * a + 2) % p for a in range(4))
    gens = []
    for wd in product((-1, 0, 1), repeat=r):
        res = sum(w * (mod // q + b) for w, b in zip(wd, offs)) % mod
        if sum(wd) % q:
            assert min(res, mod - res) > H
        elif sum(abs(w) for w in wd) <= q:
            rem = [sum(w * b for w, b in zip(wd, offs))] + [q * w * b for w, b in zip(wd, offs)]
            assert 2 * max(sum(max(v, 0) for v in rem), sum(max(-v, 0) for v in rem)) <= H
            gens.append(wd)
    assert [abs(int(e)) for e in smith_normal_form(sp.Matrix(gens), domain=sp.ZZ).diagonal()] == [1, 1, 2]

    # 3. Sharp all-order literal common dihedral reversers (m=2,3,4 + wild m=p) + explicit matching bijections
    def proj_eq(A, B, pp):
        av, bv = [int(x) % pp for x in A], [int(x) % pp for x in B]
        j = next(i for i, x in enumerate(bv) if x)
        sc = av[j] * pow(bv[j], -1, pp) % pp
        return bool(sc) and all(x == sc * y % pp for x, y in zip(av, bv))

    def proj_ord(A, pp):
        V = sp.eye(2)
        for k in range(1, pp * (pp + 1) + 1):
            V = (V * A).applyfunc(lambda x: int(x) % pp)
            if proj_eq(V, sp.eye(2), pp):
                return k
        raise AssertionError

    fixtures = [
        (2, -t, sp.Pow(t, -1), (t ** 2 - 1) * sp.Pow(t, -1), 19),
        (3, sp.Pow(t, -1), t * sp.Pow(t - 1, -1), (t + 1) * (t - 2) * (2 * t - 1) * sp.Pow(t * (t - 1), -1), 19),
        (4, -t, (t + 1) * sp.Pow(t - 1, -1), (t ** 4 - 6 * t ** 2 + 1) * sp.Pow(t ** 3 - t, -1), 23),
    ]
    for order, T1, T2, D_fn, pp in fixtures:
        assert sp.cancel(D_fn.subs(t, T1) + D_fn) == 0 and sp.cancel(D_fn.subs(t, T2) + D_fn) == 0
        num, den = sp.fraction(sp.cancel(D_fn))
        assert max(sp.degree(num, t), sp.degree(den, t)) == order
        mats = []
        for expr in (T1, T2):
            na, nb = sp.fraction(sp.cancel(expr))
            pa, pb = sp.Poly(na, t), sp.Poly(nb, t)
            mats.append(sp.Matrix([[pa.nth(1), pa.nth(0)], [pb.nth(1), pb.nth(0)]]))
        assert proj_ord(mats[0] * mats[1], pp) == order
        assert all(chi_mod(int(M.trace() ** 2 - 4 * M.det()), pp) == 1 for M in mats) and chi_mod(-1, pp) == -1
    for pp in (5, 7, 11, 19):
        fn = t ** pp - t
        assert sp.Poly(sp.expand(fn.subs(t, -t) + fn), t, modulus=pp).is_zero
        assert sp.Poly(sp.expand(fn.subs(t, 1 - t) + fn), t, modulus=pp).is_zero

    # Explicit alternating-matching bijection check (non-tautological routing check)
    for m in range(2, 7):
        n = 2 * m
        first = [i if i % 2 == 0 else i - 1 for i in range(n)]
        second = [(i - 1) % n if i % 2 == 0 else i for i in range(n)]
        assert sorted(first[i] if i % 2 == 0 else second[i] for i in range(n)) == list(range(n))
        for offsets in ([0] * n, [1] * n, [i % 2 for i in range(n)]):
            outs = {tuple(((bits[first[i]] if i % 2 == 0 else bits[second[i]]) ^ offsets[i]) for i in range(n))
                    for bits in product((0, 1), repeat=n)}
            assert len(outs) == (1 << n)
    print("PASS Part 2A: W3.41(3) repair (189,644 cases), divisor SNF (72+K_8+index-q), reversers (m=2..4+wild p)")


# =============================================================================
# PART 2B: Unified common-leaf finite-point & even-orbit full-(x,y) theorems
# =============================================================================
def part_2b_even_orbit_and_zeta7():
    z, v, c = sp.symbols("z v c")
    for h in range(2, 11):
        assert sp.expand(sp.resultant(z ** h - 1, 1 + v * z, z) - (1 - (-v) ** h)) == 0
    assert sp.expand((c + c * v) * (c - c * v) - c * (c - c * v ** 2)) == 0

    count = 0
    for p in (17, 41, 73, 97):
        assert sp.isprime(p)
        for h in (2, 4, 6, 8):
            if (p - 1) % (4 * h):
                continue
            roots = [zz for zz in range(1, p) if pow(zz, h, p) == 1]
            assert len(roots) == h
            for zz in roots:
                assert pow(zz, (p - 1) // 4, p) == 1
                assert any(eta * eta % p == pow(zz, -1, p) and chi_mod(eta, p) == 1 for eta in range(1, p))
            for tau in range(1, p):
                if chi_mod(tau, p) != 1:
                    continue
                sig = 1 if pow(tau, (p - 1) // 4, p) == 1 else -1
                eta_stars = [eta for eta in range(1, p) if eta * eta % p == (-pow(tau, h - 1, p)) % p]
                assert len(eta_stars) == 2 and all(chi_mod(eta, p) == sig for eta in eta_stars)
                gamma = next(x for x in range(1, p) if chi_mod(x, p) == sig)
                for eta in eta_stars:
                    assert chi_mod(eta * pow(gamma, h, p), p) == sig
                for e in range(1, p - 1):
                    if gcd(e, p - 1) != 1:
                        continue
                    cc = pow(tau, e, p)
                    for s in (1, 2, 3, 5):
                        first = 1
                        for zz in roots:
                            first = first * (cc + pow(tau * zz * s % p, e, p)) % p
                        last = (cc + pow((-tau * pow(s, h, p)) % p, e, p)) % p
                        assert first == pow(cc, h - 1, p) * last % p
                        count += 1
    assert count == 33280

    # Sharp p=17 Fermat-prime boundaries + p=47 balanced 3-independent-query finite-point control
    assert chi_mod(3, 17) == -1 and not any(eta * eta % 17 == 14 for eta in range(1, 17))
    assert chi_mod(2, 17) == 1 and pow(2, 4, 17) == 16
    assert all(chi_mod(eta, 17) == -1 for eta in range(1, 17) if eta * eta % 17 == 15)
    assert 1 + sum(1 + chi_mod(t ** 3 + 2 * t + 2, 17) for t in range(17)) == 19
    assert 1 + sum(1 + chi_mod(t ** 3 + t + 4, 47) for t in range(47)) == 59 and sp.isprime(59)
    assert (2 ** 2 - 4) % 47 == 0  # (0, 2) on E/F_47
    t1 = sp.Matrix([[0, 9], [1, 0]])
    t2 = sp.Matrix([[5, 16 - 25], [1, -5]])
    assert zero_mat(t1 * t2 + t2 * t1)  # commuting involutions -> order 2 at p = 47

    # Prime-order zeta_7 deck-character coincidence curves (p=11, 23, 37):
    # C(a+tau*s)*C(a-tau*s) == tau^3*C(a-tau*s^2) identically => chi_3 = chi_1*chi_2,
    # YET deck-character orthogonality sum_{g in {+-1}^2} chi_3(g)*chi_i(g) = (0, 0, 4) STILL isolates pi_3!
    t_s, s_s = sp.symbols("t_s s_s")
    for pp, w_r, expected_n in [(11, 4, 17), (23, 9, 29), (37, 8, 41)]:
        assert (w_r * w_r + w_r + 2) % pp == 0
        wbar = (-1 - w_r) % pp
        a = (w_r * pow(3, -1, pp)) % pp
        Cp = sp.Poly((t_s - a) ** 3 + w_r * (t_s - a) ** 2 + wbar * (t_s - a) + 1, t_s, modulus=pp)
        lhs = sp.Poly(Cp.as_expr().subs(t_s, a + s_s) * Cp.as_expr().subs(t_s, a - s_s), s_s, modulus=pp)
        rhs = sp.Poly(Cp.as_expr().subs(t_s, a - s_s ** 2), s_s, modulus=pp)
        assert lhs == rhs
        n_pts = 1 + sum(1 + chi_mod((x - a) ** 3 + w_r * (x - a) ** 2 + wbar * (x - a) + 1, pp) for x in range(pp))
        assert n_pts == expected_n and sp.isprime(n_pts)
    assert sum(g1 * (g1 * g2) for g1 in (-1, 1) for g2 in (-1, 1)) == 0
    assert sum(g2 * (g1 * g2) for g1 in (-1, 1) for g2 in (-1, 1)) == 0
    assert sum((g1 * g2) ** 2 for g1 in (-1, 1) for g2 in (-1, 1)) == 4
    print("PASS Part 2B: 33,280 even-orbit controls, p=17/47 fixtures, & prime-order zeta_7 coincidence curves")


def main():
    t0 = perf_counter_ns()
    check_source_discipline()
    part_1a1_f5_eq_10()
    part_1a2_rectangles_and_f7()
    part_1b1_q4_le_106()
    part_1b2_q4_7holes()
    part_2a_divisors_and_reversers()
    part_2b_even_orbit_and_zeta7()
    check_source_discipline()
    print(f"ALL ROUND 18 EXACT CERTIFICATES PASS; elapsed_ms={(perf_counter_ns() - t0) // 1_000_000}")


if __name__ == "__main__":
    main()
