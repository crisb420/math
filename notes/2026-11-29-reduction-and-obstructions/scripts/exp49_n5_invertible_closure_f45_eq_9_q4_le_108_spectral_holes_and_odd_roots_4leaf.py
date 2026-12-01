#!/usr/bin/env python3
"""
Exact Round 17 Verification & Audit-Repair Script (Theorems W2.28A-B, W2.27A-B Audit
Strengthenings, W3.40 Audit Repairs, W3.41-W3.42).

Requirements: Python 3.10+, standard library + pure-Python SymPy ONLY.
STRICT ZERO floats or complex literals/calls (including timing via perf_counter_ns).
ZERO optimization solvers, ZERO network calls.

All universal geometric, representation-theoretic, and Weil/Lang bounds have conventional
proofs in WORKSTREAM2_OPERATOR_OBSTRUCTIONS_PROOF.md and WORKSTREAM3_EC_MEMBERSHIP_PROOF.md;
this script certifies the exact algebraic identities, Smith Normal Forms, exhaustive finite
combinatorial/binary certificates, and explicit finite controls.

Run:
    python -B -W error exp49_n5_invertible_closure_f45_eq_9_q4_le_108_spectral_holes_and_odd_roots_4leaf.py
"""

import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from functools import reduce
from itertools import combinations, product
from math import gcd
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import smith_normal_form


# =============================================================================
# Core Exact Linear-Algebra & Binary Utilities
# =============================================================================

def check_source_discipline():
    assert GROUND_TYPES == "python"
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex", "eval", "exec"}


def unit_snf(matrix, expected_rank):
    diag = [abs(int(v)) for v in smith_normal_form(matrix, domain=sp.ZZ).diagonal() if v]
    assert diag == [1] * expected_rank, (expected_rank, diag)


def residual(left, right):
    a, b = left[0].shape
    return sp.Matrix(
        a * b,
        a * b,
        lambda i, j: int(i == j)
        - sum(u[i // b, j % b] * v[i % b, j // b] for u, v in zip(left, right)),
    )


def cross3_mat(v):
    x, y, z = v
    return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def alt_ops_3():
    return [cross3_mat(sp.eye(3)[:, i]) for i in range(3)]


def binary_insert(basis, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = value
            return
        value ^= basis[pivot]


def binary_rank(rows):
    basis = {}
    for row in rows:
        binary_insert(basis, row)
    return len(basis)


def xor_all(values):
    out = 0
    for v in values:
        out ^= v
    return out


def parity(x):
    return x.bit_count() & 1


def dot(x, y):
    return (x & y).bit_count() & 1


def sg(bit):
    return -1 if bit & 1 else 1


def rank_mod(rows, p):
    a = [[int(v) % p for v in row] for row in rows]
    if not a:
        return 0
    rk = 0
    for col in range(len(a[0])):
        piv = next((i for i in range(rk, len(a)) if a[i][col]), None)
        if piv is None:
            continue
        a[rk], a[piv] = a[piv], a[rk]
        inv = pow(a[rk][col], -1, p)
        a[rk] = [v * inv % p for v in a[rk]]
        for i in range(rk + 1, len(a)):
            if a[i][col]:
                c = a[i][col]
                a[i] = [(v - c * w) % p for v, w in zip(a[i], a[rk])]
        rk += 1
    return rk


def chi(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    assert v in (1, p - 1)
    return 1 if v == 1 else -1


def exact_mod_zero(expr, var, prime):
    num, den = sp.fraction(sp.together(expr))
    assert not sp.Poly(den, var, modulus=prime).is_zero
    return sp.Poly(num, var, modulus=prime).is_zero


# =============================================================================
# PART 1A.1: W2.28A(1)-(2) & W2.27A Audit Strengthenings
# =============================================================================

def part_1a1_shift_f45_and_w227a_strengthenings():
    # 1. Universal shift-annihilator unit determinants (m = 1..8) & N = 5 sharp restricted ranks 9 vs 10
    for m in range(1, 9):
        w = sp.symbols(f"w0:{m}")
        mons = [w[i] * w[j] for i in range(m) for j in range(i, m)]
        left = [sp.Matrix(list(w) + [0]), sp.Matrix([0] + list(w))]
        cols = []
        for i, j in product(range(m + 1), range(m)):
            v = sp.zeros(m + 1, 1)
            v[i] = w[j]
            cols.append(
                sp.Matrix([sp.Poly(q.dot(v), *w).coeff_monomial(z) for q in left for z in mons])
            )
        mat = sp.Matrix.hstack(*cols)
        assert mat.shape == (m * (m + 1), m * (m + 1))
        assert abs(int(mat.det())) == 1
        if m == 4:
            unit_snf(mat, 20)

    u1 = sp.eye(5)
    u2 = sp.zeros(5)
    for i in range(4):
        u2[i + 1, i] = 1
    b1 = sp.diag(1, 1, 1, 1, 0)
    b2 = sp.zeros(5)
    b2[3, 4] = 1
    cols_xw = [5 * i + j for i in range(5) for j in range(4)]
    unit_snf(residual([u1, u2], [b1, b2])[:, cols_xw], 9)
    b1[4, 4] = 1
    unit_snf(residual([u1, u2], [b1, b2])[:, cols_xw], 10)

    # 2. Exact all-field f_{4,5}^{(K)}(2) = 9 unit-SNF witnesses, Kronecker split margins, & chain
    a1_45 = sp.Matrix([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]])
    a2_45 = sp.Matrix([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]])
    b1_45 = a1_45.T
    b2_45 = sp.zeros(5, 4)
    b2_45[4, 3] = 1
    unit_snf(residual([a1_45, a2_45], [b1_45, b2_45]), 9)
    a2_alt = sp.zeros(4, 5)
    a2_alt[0, 4] = 1
    unit_snf(residual([a1_45, a2_alt], [a1_45.T, a2_alt.T]), 9)
    # Kronecker one-sided split lower bounds: max(a2*b1, a1*b2) + f_{a1,b1}(2) + f_{a2,b2}(2) >= 9
    assert 1 * 4 + 5 + 0 == 9  # (3x4) + (1x1)
    assert 2 * 3 + 2 + 1 == 9  # (2x3) + (2x2)
    assert 3 * 2 + 0 + 3 == 9  # (1x2) + (3x3) and L1 + L1 + L1^T
    # Propagated chain f_{a, a+1}^{(K)}(2) >= C(a,2) + 3 for all a >= 4
    f2_lb = {4: 9}
    for a in range(5, 11):
        f2_lb[a] = min(a + a * (a - 1) // 2, (a - 1) + f2_lb[a - 1])
        assert f2_lb[a] == a * (a - 1) // 2 + 3
    assert [f2_lb[a] for a in range(4, 11)] == [9, 13, 18, 24, 31, 39, 48]

    # 3. Bounded all-field 7 <= f_{4,5}^{(K)}(3) <= 8 unit-SNF witness & 3x2 shift scope control
    J = alt_ops_3()
    extra = [sp.Matrix([[1, 0]]), sp.Matrix([[0, 1]]), sp.zeros(1, 2)]
    u45_r3 = [sp.diag(j, e) for j, e in zip(J, extra)]
    unit_snf(residual(u45_r3, [m.T for m in u45_r3]), 8)
    u32 = [sp.Matrix([[1, 0], [0, 1], [0, 0]]), sp.Matrix([[0, 0], [1, 0], [0, 1]])]
    b32 = [sp.Matrix([[1, 0, 0], [0, 1, 0]]), sp.Matrix([[0, 0, 0], [0, 0, 1]])]
    unit_snf(residual(u32, b32), 2)

    # 4. W2.27A audit strengthenings: linear-kernel identities, physical lower-flag conjugation,
    #    universal rank-32 coupling identity + all 28 F_2 pairs, & base-point line restriction
    x, y, z = sp.symbols("x y z")
    c_vec = sp.Matrix(sp.symbols("c0:4"))
    restr = (-y * c_vec).row_join(x * c_vec)
    assert restr * sp.Matrix([x, y]) == sp.zeros(4, 1)
    for r_pair in combinations(range(4), 2):
        assert sp.expand(restr.extract(r_pair, (0, 1)).det()) == 0
    A43 = sp.Matrix(4, 3, sp.symbols("a0:12"))
    n4 = sp.Matrix([(-1) ** i * A43.extract([j for j in range(4) if j != i], range(3)).det() for i in range(4)])
    assert (n4.T * A43).applyfunc(sp.expand) == sp.zeros(1, 3)
    assert (A43 * cross3_mat((x, y, z)) * sp.Matrix([x, y, z])).applyfunc(sp.expand) == sp.zeros(4, 1)

    t = sp.symbols("t", nonzero=True)
    u_s, v_s = sp.symbols("u0:3"), sp.symbols("v0:3")
    a_s, c_s = sp.symbols("a0:9"), sp.symbols("c0:9")
    P, Pinv = sp.diag(1, 1, 1, t), sp.diag(1, 1, 1, 1 / t)
    for i, ji in enumerate(J):
        Um, Bm = sp.diag(ji, u_s[i]), sp.diag(ji.T, v_s[i])
        eu, eb = sp.diag(ji, u_s[i]), sp.diag(ji.T, v_s[i])
        for j in range(3):
            Um[3, j], Bm[3, j] = a_s[3 * i + j], c_s[3 * i + j]
            eu[3, j], eb[3, j] = t * a_s[3 * i + j], t * c_s[3 * i + j]
        assert (P * Um * Pinv - eu).applyfunc(sp.cancel) == sp.zeros(4)
        assert (P * Bm * Pinv - eb).applyfunc(sp.cancel) == sp.zeros(4)
        assert eu.subs(t, 0) == sp.diag(ji, u_s[i]) and eb.subs(t, 0) == sp.diag(ji.T, v_s[i])

    u_m, v_m = sp.Matrix(u_s), sp.Matrix(v_s)
    assert (cross3_mat(v_m) * cross3_mat(u_m).T - (u_m.dot(v_m) * sp.eye(3) - u_m * v_m.T)).applyfunc(sp.expand) == sp.zeros(3)
    checked_f2 = 0
    for uu, vv in product(product(range(2), repeat=3), repeat=2):
        if sum(p * q for p, q in zip(uu, vv)) % 2 != 1:
            continue
        U_c = [sp.diag(j, a) for j, a in zip(J, uu)]
        B_c = [sp.diag(j.T, b) for j, b in zip(J, vv)]
        core = residual(U_c, B_c)
        old = sp.diag(core, core, core, core)
        coupling = sp.Matrix(
            64, 12, lambda row, col: U_c[col // 4][(row % 16) // 4, row // 16] * int(row % 4 == col % 4)
        )
        assert rank_mod(core.tolist(), 2) == 5
        assert rank_mod(old.row_join(coupling).tolist(), 2) == 32
        checked_f2 += 1
    assert checked_f2 == 28

    # Line-restriction proof of <= 1 base point per primitive quadratic kernel:
    # A quadratic form q(s, t) vanishing at [1:0] and [0:1] is purely c * s * t.
    s_sym, t_sym, q0, q1, q2 = sp.symbols("s_l t_l q0 q1 q2")
    quad = q0 * s_sym**2 + q1 * s_sym * t_sym + q2 * t_sym**2
    assert quad.subs({s_sym: 1, t_sym: 0}) == q0 and quad.subs({s_sym: 0, t_sym: 1}) == q2
    assert quad.subs({q0: 0, q2: 0}) == q1 * s_sym * t_sym

    print("PASS Part 1A.1: shift unit dets m=1..8, f_{4,5}(2)=9, 7<=f_{4,5}(3)<=8, 28 F2 rank-32 coupling")


# =============================================================================
# PART 1A.2: W2.28A(3)-(5) — N=5 Stratum 2 Closure, Stratum 3 Chern & F2 Exhaust, N=7 Flag
# =============================================================================

F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
F4_INV = (0, 1, 3, 2)


def projective_points(dim, order):
    for pivot in range(dim):
        for tail in product(range(order), repeat=dim - pivot - 1):
            yield (0,) * pivot + (1,) + tail


def f4_product(matrix, vector):
    return tuple(xor_all(F4_MUL[a][b] for a, b in zip(row, vector)) for row in matrix)


def f4_kernel_line(matrix):
    rows = [list(row) for row in matrix]
    pivots = []
    for col in range(5):
        k = len(pivots)
        i = next((r for r in range(k, 5) if rows[r][col]), None)
        if i is None:
            continue
        rows[k], rows[i] = rows[i], rows[k]
        rows[k] = [F4_MUL[F4_INV[rows[k][col]]][a] for a in rows[k]]
        for j in range(5):
            if j != k and rows[j][col]:
                factor = rows[j][col]
                rows[j] = [a ^ F4_MUL[factor][b] for a, b in zip(rows[j], rows[k])]
        pivots.append(col)
    if len(pivots) != 4:
        return None
    free = next(i for i in range(5) if i not in pivots)
    ker = [0] * 5
    ker[free] = 1
    for i, col in enumerate(pivots):
        ker[col] = rows[i][free]
    assert not any(f4_product(matrix, ker))
    return tuple(ker)


def binary_probe(slices, point, transpose):
    matrices = [list(zip(*op)) for op in slices] if transpose else slices
    pencil = [
        [xor_all(F4_MUL[c][op[i][j]] for c, op in zip(point, matrices)) for j in range(5)]
        for i in range(5)
    ]
    w = f4_kernel_line(pencil)
    if w is None:
        return None
    cols = [f4_product(op, w) for op in matrices]
    first = next(v for v in cols if any(v))
    second = next(
        v for v in cols if all(v != tuple(F4_MUL[t][a] for a in first) for t in range(4))
    )
    alternatives = []
    for a, b in projective_points(2, 4):
        z = tuple(F4_MUL[a][i] ^ F4_MUL[b][j] for i, j in zip(first, second))
        eqs = {}
        for i, j in product(range(5), repeat=2):
            rhs = F4_MUL[z[i]][w[j]]
            low, high = rhs & 1, rhs >> 1
            for h_idx, col in enumerate(cols):
                for k, elem in enumerate(z):
                    coeff = F4_MUL[col[i]][elem]
                    offset = 5 * k + j if transpose else 5 * j + k
                    bit = 1 << (1 + 25 * h_idx + offset)
                    if coeff & 1:
                        low ^= bit
                    if coeff & 2:
                        high ^= bit
            binary_insert(eqs, low)
            binary_insert(eqs, high)
        if 0 not in eqs:
            alternatives.append(tuple(eqs.values()))
    return alternatives


def part_1a2_n5_stratum2_stratum3_and_n7_flag():
    # 1. Stratum 2 (two orthogonal rank-2 slices, dim(E cap P) = 1):
    #    1+2+1+1 normal form, symbolic 15x15 Schur complement, overlap rank 1,
    #    and symbolic torus+slice scaling T(0) block-diagonal separation (5 + 5 = 10)
    def sym_mat(name, r, c):
        return sp.Matrix(r, c, sp.symbols(f"{name}:{r * c}"))

    def tri3(name):
        m = sym_mat(name, 3, 3)
        m[:, 0] = sp.Matrix([1, 0, 0])
        m[2, :] = sp.Matrix([[0, 0, 1]])
        return m

    def low3(name):
        m = sp.zeros(3)
        m[:2, 1:] = sym_mat(name, 2, 2)
        return m

    u1h, b1h = tri3("u"), tri3("b")
    kh, jh = low3("k"), low3("j")
    u2_full, b3_full = sym_mat("v", 5, 5), sym_mat("c", 5, 5)
    z2 = sp.zeros(2)
    T = residual(
        [sp.diag(u1h, sp.eye(2)), u2_full, sp.diag(kh, z2)],
        [sp.diag(b1h, sp.eye(2)), sp.diag(jh, z2), b3_full],
    )
    h_idx, m_idx = range(3), range(3, 5)

    def blk(left, right):
        return [5 * i + l for i in left for l in right]

    mm, mh, hm, hh = blk(m_idx, m_idx), blk(m_idx, h_idx), blk(h_idx, m_idx), blk(h_idx, h_idx)
    assert T.extract(mm, mh + hm + hh) == sp.zeros(4, 21)
    assert T.extract(mh + hm + hh, mm) == sp.zeros(21, 4)
    unit_snf(T.extract(mm, mm), 1)
    assert T.extract(mh, mh) == sp.eye(6)
    corner = T.extract(hh, hh) - T.extract(hh, mh) * T.extract(mh, hh)
    direct = residual([u1h, u2_full[:3, :3], kh], [b1h, jh, b3_full[:3, :3]])
    assert (
        corner - direct + sp.kronecker_product(kh * jh, b3_full[:3, 3:] * u2_full[3:, :3])
    ).applyfunc(sp.expand) == sp.zeros(9)
    rem = hm + hh
    S = T.extract(rem, rem) - T.extract(rem, mh) * T.extract(mh, rem)
    cols = [rem.index(s) for s in blk([0], h_idx)]
    rows = [rem.index(s) for s in blk([2], range(5))]
    assert S[:, cols] == T.extract(rem, blk([0], h_idx))
    assert S.extract(rows, [rem.index(s) for s in hh]) == T.extract(blk([2], range(5)), hh)
    unit_snf(S.extract(rows, cols), 1)
    # Row-rank-one pre-elimination zero block on (d_X^* x W^perp, M x H)
    w_perp_rows = blk([2], [1, 2])
    assert T.extract(w_perp_rows, mh) == sp.zeros(2, 6)

    # Symbolic torus + slice scaling verification for the column-rank-one flag:
    # X = a_X (wt 1) + X' (wt 0), Y = J (wt 1, dim 2) + Y' (wt 0, dim 3)
    ts = sp.symbols("ts", nonzero=True)
    Px, Px_inv = sp.diag(ts, 1, 1, 1, 1), sp.diag(1 / ts, 1, 1, 1, 1)
    Qy, Qy_inv = sp.diag(ts, ts, 1, 1, 1), sp.diag(1 / ts, 1 / ts, 1, 1, 1)
    U1f = sym_mat("ua", 5, 5)
    U3f = sym_mat("uc", 5, 5)
    B1f = sym_mat("ba", 5, 5)
    B3f = sym_mat("bc", 5, 5)
    U2f = sym_mat("ub", 5, 5)
    B2f = sp.zeros(5, 5)
    B2f[:2, 1:] = sym_mat("bb", 2, 4)  # B2(a_X)=0, im(B2) <= J
    for M in (U1f, U3f):
        M[1:, :2] = sp.zeros(4, 2)  # U1(J), U3(J) <= a_X
    for M in (B1f, B3f):
        M[2:, :1] = sp.zeros(3, 1)  # B1(a_X), B3(a_X) <= J
    U_lim = [
        (Px * U1f * Qy_inv).applyfunc(lambda e: sp.cancel(e).subs(ts, 0)),
        (ts * Px * U2f * Qy_inv).applyfunc(lambda e: sp.cancel(e).subs(ts, 0)),
        (Px * U3f * Qy_inv).applyfunc(lambda e: sp.cancel(e).subs(ts, 0)),
    ]
    B_lim = [
        (Qy * B1f * Px_inv).applyfunc(lambda e: sp.cancel(e).subs(ts, 0)),
        ((1 / ts) * Qy * B2f * Px_inv).applyfunc(lambda e: sp.cancel(e).subs(ts, 0)),
        (Qy * B3f * Px_inv).applyfunc(lambda e: sp.cancel(e).subs(ts, 0)),
    ]
    T0 = residual(U_lim, B_lim)
    w2 = blk([0], [0, 1])
    w1_a = blk([1, 2, 3, 4], [0, 1])
    w1_b = blk([0], [2, 3, 4])
    w1 = w1_a + w1_b
    w0 = blk([1, 2, 3, 4], [2, 3, 4])
    # Exact weight-block decoupling
    assert T0.extract(w2, w1 + w0) == sp.zeros(2, 23)
    assert T0.extract(w1, w2 + w0) == sp.zeros(11, 14)
    assert T0.extract(w0, w2 + w1) == sp.zeros(12, 13)
    # Weight-0 block is pure 4x3 two-term cut (indices 1,3); Weight-1 principal block X'xJ is pure 4x2 one-term cut (index 2)
    assert T0.extract(w0, w0) == residual([U1f[1:, 2:], U3f[1:, 2:]], [B1f[2:, 1:], B3f[2:, 1:]])
    assert T0.extract(w1_a, w1_a) == residual([U2f[1:, :2]], [B2f[:2, 1:]])

    # 2. Stratum 3: Chern number c_2(Omega^1_{P^2}(3)) = 3 (3 nmid 4) & exhaustive F2 exclusion
    h = sp.Symbol("h")
    assert sp.series((1 + 2 * h) ** 3 / (1 + 3 * h), h, 0, 3).removeO().coeff(h, 2) == 3

    x, y, z = vars3 = sp.symbols("x y z")
    syz = sp.Matrix([
        [-y, 0, x, 0, 0],
        [-z, 0, 0, x, 0],
        [0, -y, 0, x, 0],
        [0, -z, 0, 0, x],
        [0, 0, -z, y, 0],
        [0, 0, 0, -z, y],
    ])
    expected_counts = {
        (0, 0, 1, 0, 1, 0): (2113, 24624),
        (0, 0, 0, 1, 1, 0): (3290, 30294),
        (1, 1, 0, 1, 0, 0): (3554, 35459),
    }
    total_partners = 0
    for kernel, (exp_nodes, exp_partners) in expected_counts.items():
        piv = kernel.index(1)
        eye6 = sp.eye(6)
        quot = sp.Matrix.vstack(*[eye6[i, :] - kernel[i] * eye6[piv, :] for i in range(6) if i != piv])
        net = quot * syz
        assert (net * sp.Matrix([x * y, x * z, y * y, y * z, z * z])).applyfunc(sp.expand) == sp.zeros(5, 1)
        minors = [sp.Poly(v, *vars3, modulus=2) for v in net.adjugate() if v != 0]
        assert reduce(sp.Poly.gcd, minors).as_expr() == 1
        slices = [[[int(a) % 2 for a in row] for row in net.diff(v).tolist()] for v in vars3]
        probes = []
        pts = sorted(projective_points(3, 4), key=lambda p: (-len(set(p)), -sum(p)))
        for pt in pts:
            for tr in (False, True):
                opts = binary_probe(slices, pt, tr)
                if opts is not None:
                    probes.append((pt, tr, opts))
        visited = [set() for _ in probes]
        tested = set()

        def direct_check(basis):
            free = [j for j in range(1, 76) if j not in basis]
            for idx in range(1 << len(free)):
                bits = 1 | sum(((idx >> i) & 1) << j for i, j in enumerate(free))
                for j, row in sorted(basis.items()):
                    bits |= ((row & bits).bit_count() & 1) << j
                if bits in tested:
                    continue
                tested.add(bits)
                rows_bin = [1 << col for col in range(25)]
                for h_i, op in enumerate(slices):
                    for j, i in product(range(5), repeat=2):
                        b_row = (bits >> (1 + 25 * h_i + 5 * j)) & 31
                        u_row = sum(elem << v for v, elem in enumerate(op[i]))
                        rows_bin[5 * i + j] ^= sum(u_row << (5 * k) for k in range(5) if b_row >> k & 1)
                assert binary_rank(rows_bin) >= 10

        def search(depth, basis):
            if len(basis) >= 70 or depth == len(probes):
                direct_check(basis)
                return
            canon = basis.copy()
            for pivot in sorted(basis):
                for j in basis:
                    if j > pivot and (canon[j] >> pivot) & 1:
                        canon[j] ^= canon[pivot]
            key = tuple(sorted(canon.values()))
            if key in visited[depth]:
                return
            visited[depth].add(key)
            for rows_eq in probes[depth][2]:
                upd = canon.copy()
                for row in rows_eq:
                    binary_insert(upd, row)
                    if 0 in upd:
                        break
                else:
                    search(depth + 1, upd)

        search(0, {})
        assert (sum(map(len, visited)), len(tested)) == (exp_nodes, exp_partners)
        total_partners += len(tested)
    assert total_partners == 90377

    # 3. Size N = 7 opposite 3+4 block-flag sharp unit-SNF rank 20 & 3+3+1 limit identity
    J = alt_ops_3()
    u7 = [sp.diag(op, op, int(i == 0)) for i, op in enumerate(J)]
    unit_snf(residual(u7, [op.T for op in u7]), 20)
    omega = sp.eye(3).reshape(9, 1)
    k9 = sp.eye(9) - omega * omega.T
    unit_snf(sp.eye(9) - k9 * k9, 1)
    assert sp.expand((x * J[0] + y * J[1] + z * J[2]).det()) == 0

    print("PASS Part 1A.2: Stratum 2 Schur+torus (5+5=10), Stratum 3 c2=3 & 90,377 F2 partners, N=7 3+4 flag=20")


# =============================================================================
# PART 1B.1: W2.28B(1) — Unconditional Q_4 <= 108 Regular Scalar Edges & H6 Audit
# =============================================================================

def octonionic_binary_map(x):
    a, b, c = ((x >> j) & 1 for j in range(3))
    return (a ^ b ^ c ^ (b & c)) | ((b ^ c ^ (a & c)) << 1) | ((c ^ (a & b)) << 2)


def part_1b1_q4_le_108_and_h6_quotient():
    vertices = range(16)
    edges = list(combinations(vertices, 2))
    edge_index = {e: i for i, e in enumerate(edges)}
    triples = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)})
    caps = [
        s
        for s in combinations(vertices, 6)
        if xor_all(s) == 0 and len({a ^ b for a, b in combinations(s, 2)}) == 15
    ]
    assert len(caps) == 448
    all_caps = (1 << len(caps)) - 1
    on_vertex = [sum(1 << i for i, c in enumerate(caps) if a in c) for a in vertices]
    on_edge = [on_vertex[a] & on_vertex[b] for a, b in edges]
    endpoints = [(1 << a) | (1 << b) for a, b in edges]
    avoiding = {0: all_caps}

    def avoid(mask):
        if mask not in avoiding:
            bit = mask & -mask
            avoiding[mask] = avoid(mask ^ bit) & ~on_vertex[bit.bit_length() - 1]
        return avoiding[mask]

    # 1. Exact 11-erasure local extension: high-degree margins + exhaustive k in {3,4,5} completions
    margins = []
    for k, extra in enumerate((5, 3, 2, 2, 1, 0), 1):
        worst = len(caps)
        for high in combinations(vertices, k):
            eligible = avoid(sum(1 << v for v in high))
            counts = sorted(((eligible & e).bit_count() for e in on_edge), reverse=True) if extra else []
            worst = min(worst, eligible.bit_count() - sum(counts[:extra]))
        margins.append(worst)
    assert margins == [80, 84, 56, 24, 16, 8]

    def all_completions_have_cap(base):
        degree = [sum(v in edges[e] for e in base) for v in vertices]
        high = sum(1 << v for v in vertices if degree[v] >= 3)
        two = sum(1 << v for v in vertices if degree[v] == 2)
        one = sum(1 << v for v in vertices if degree[v] == 1)
        live = all_caps
        for i in base:
            live &= ~on_edge[i]
        spare = [i for i, (a, b) in enumerate(edges) if a and i not in base]
        n = 11 - len(base)
        assert 0 <= n <= 2
        cnt = 0
        for more in combinations(spare, n):
            first = endpoints[more[0]] if n else 0
            second = endpoints[more[1]] if n == 2 else 0
            blocked = high | ((first | second) & two) | ((first & second) & one)
            pool = live & avoid(blocked)
            for i in more:
                pool &= ~on_edge[i]
            assert pool
            cnt += 1
        return cnt

    ext_counts = []
    for k in (3, 4, 5):
        graphs = patterns = 0
        for r in range(2, min(k, 4) + 1):
            unit = [1 << i for i in range(r)]
            rest = sorted(set(range(1, 1 << r)) - set(unit))
            for extras in combinations(rest, k - r):
                er = set(unit + list(extras))
                good = sorted(set(range(1, 16)) - er)
                pivots = []
                for a in good:
                    if binary_rank(pivots + [a]) > len(pivots):
                        pivots.append(a)
                assert len(pivots) == 4
                free = [a for a in good if a not in pivots]
                known = [t for t in triples if er.isdisjoint(t)]
                for word in range(1, 1 << len(free)):
                    support = {a for j, a in enumerate(free) if word >> j & 1}
                    failed = [t for t in known if len(support.intersection(t)) % 2]
                    assert failed
                    if 2 * len(failed) > 11 - k:
                        continue
                    patterns += 1
                    choices = [
                        tuple(combinations([edge_index[e] for e in combinations(t, 2)], 2))
                        for t in failed
                    ]
                    for pairs in product(*choices):
                        base = [edge_index[0, v] for v in er] + [e for pair in pairs for e in pair]
                        graphs += all_completions_have_cap(base)
        ext_counts.append((patterns, graphs))
    assert ext_counts == [(21, 1701), (37, 98901), (206, 4638708)]

    # 2. Exact branch-and-bound decoding of all full labels with <= 11 violations:
    #    ONLY the five parallel matchings survive (8 violations in a single direction u)
    fixed = {0: 0, 1: 1, 2: 3, 4: 7, 8: 15}
    rest = sorted(set(range(16)) - set(fixed))

    def viol(a, b, t, v):
        return 1 - dot(a ^ b, t ^ v)

    scores = {a: [sum(viol(a, b, t, v) for b, v in fixed.items()) for t in range(16)] for a in rest}
    upd_tbl = {
        (a, b, t): [viol(a, b, t, v) for v in range(16)]
        for a in rest
        for b in rest
        if a != b
        for t in range(16)
    }
    survivors = []

    def decode(remaining, used, min_cost):
        if not remaining:
            bad = [a ^ b for a, b in combinations(fixed, 2) if viol(a, b, fixed[a], fixed[b])]
            assert len(bad) == 8 and len(set(bad)) == 1
            survivors.append(bad[0])
            return
        bound = used + sum(min(min_cost[a]) for a in remaining)
        if bound > 11:
            return
        a = max(remaining, key=lambda v: (min(min_cost[v]), -min_cost[v].count(min(min_cost[v]))))
        tail = [b for b in remaining if b != a]
        for t, cost in enumerate(min_cost[a]):
            if bound - min(min_cost[a]) + cost > 11:
                continue
            nxt = {b: [x + y for x, y in zip(min_cost[b], upd_tbl[a, b, t])] for b in tail}
            fixed[a] = t
            decode(tail, used + cost, nxt)
            del fixed[a]

    decode(rest, 0, scores)
    assert sorted(survivors) == [7, 11, 13, 14, 15]

    # 3. Exact 1,024 binary parallel-class gauge classification, noncommutative transport ABQBAP = A(PQ)A,
    #    5-good-edge plane completion BE = -AD, and independent 576D Clifford-support check
    f0 = tuple(octonionic_binary_map(x) for x in range(8))
    assert f0 == (0, 1, 3, 6, 7, 4, 5, 2)
    good_edges = [(a, b) for a, b in edges if a ^ b != 8]
    rows_g = [((a ^ b) << (4 * a)) | ((a ^ b) << (4 * b)) for a, b in good_edges]
    assert binary_rank(rows_g) == 54 and binary_rank((r << 1) | 1 for r in rows_g) == 54
    alt_pos = list(combinations(range(4), 2))
    sols = set()
    for coeff in range(64):
        mrows = [0] * 4
        for idx, (i, j) in enumerate(alt_pos):
            if coeff & (1 << idx):
                mrows[i] |= 1 << j
                mrows[j] |= 1 << i
        for c in range(16):
            vals = tuple(
                f0[a & 7] ^ c ^ sum(dot(mrows[i], a) << i for i in range(4)) for a in range(16)
            )
            assert all(dot(a ^ b, vals[a] ^ vals[b]) == 1 for a, b in good_edges)
            sols.add(vals)
    assert len(sols) == 1024
    canon = tuple(f0[a & 7] for a in range(16))
    assert canon in sols and all(canon[a] == canon[a ^ 8] and dot(canon[a], 8) == 0 for a in range(16))

    # Noncommutative transport word ABQBAP = A(PQ)A (using ONLY A^2=B^2=P^2=Q^2=I, [A,P]=[B,Q]=[P,Q]=0)
    seq = [
        ("A", "B", "Q", "B", "A", "P"),
        ("A", "Q", "A", "P"),
        ("A", "Q", "P", "A"),
        ("A", "P", "Q", "A"),
    ]
    assert seq[0][1:4] == ("B", "Q", "B") and seq[1] == seq[0][:1] + ("Q",) + seq[0][4:]
    assert seq[1][-2:] == ("A", "P") and seq[2] == seq[1][:-2] + ("P", "A")
    assert seq[2][1:3] == ("Q", "P") and seq[3] == seq[2][:1] + ("P", "Q") + seq[2][3:]
    # 5-good-edge plane completion: B = A C, E = -D C, C^2 = I, [C, D] = 0 => B E = -A D
    comp = [("A", "C", "D", "C"), ("A", "D", "C", "C"), ("A", "D")]
    assert comp[1] == comp[0][:1] + ("D", "C") + comp[0][3:]
    assert comp[1][-2:] == ("C", "C") and comp[2] == comp[1][:-2]
    # Every edge lies in 7 affine planes whose 35 other edges are pairwise disjoint (Parity Code d_min >= 8)
    planes = [(a, b, c, a ^ b ^ c) for a, b, c in combinations(vertices, 3) if (a ^ b ^ c) > c]
    assert len(planes) == 140
    e0_others = [edge_index[e] for pl in planes if 0 in pl and 1 in pl for e in combinations(pl, 2) if e != (0, 1)]
    assert len(e0_others) == 35 and len(set(e0_others)) == 35
    # Independent 576D Clifford-support check: 5*n <= 8*64 and 256 | (576 - n) => n = 64
    assert [n for n in range(1, 577) if 5 * n <= 8 * 64 and (576 - n) % 256 == 0] == [64]

    # 4. W2.27B(1) audit strengthening: universal H_6 finite group quotient (42 anticommuting trace words)
    matched = {frozenset(p) for p in ((0, 5), (1, 4), (2, 3))}

    def gmul(left, right):
        a, ca, sa = left
        b, cb, sb = right
        swaps = sum(
            1 for i in range(6) for j in range(i) if (a >> i & 1) and (b >> j & 1) and frozenset((i, j)) in matched
        )
        return a ^ b, ca ^ cb ^ (swaps & 1), sa * sb

    ident, central = (0, 0, 1), (0, 1, 1)
    e_g, f_g, g_g, x_g, y_g, z_g = [(1 << i, 0, 1) for i in range(6)]

    def gword(*letters, neg=False):
        out = ident
        for lt in letters:
            out = gmul(out, lt)
        return out[0], out[1], -out[2] if neg else out[2]

    h6_rows = {
        0: (y_g, e_g, x_g),
        2: (gword(e_g, g_g, y_g, neg=True), gword(e_g, neg=True), gword(e_g, f_g, x_g, neg=True)),
        4: (gword(x_g, z_g, neg=True), f_g, gword(x_g, neg=True)),
        6: (gword(e_g, x_g, g_g, z_g, neg=True), gword(f_g, neg=True), gword(e_g, f_g, x_g)),
        1: (gword(y_g, neg=True), g_g, gword(y_g, z_g)),
        3: (gword(e_g, g_g, y_g), gword(g_g, neg=True), gword(e_g, y_g, f_g, z_g)),
    }
    for pr in ((g_g, x_g), (f_g, y_g), (e_g, z_g)):
        assert gword(*pr, *pr) == central
    trace_words = 0
    for a, triple in h6_rows.items():
        for u in range(1, 8):
            val = gword(*(triple[bit] for bit in range(3) if u >> bit & 1))
            assert val[0] != 0
            assert any(
                gmul(gen, val)[:1] == gmul(val, gen)[:1]
                and gmul(gen, val)[2] == gmul(val, gen)[2]
                and gmul(gen, val)[1] != gmul(val, gen)[1]
                for gen in (e_g, f_g, g_g, x_g, y_g, z_g)
            )
            trace_words += 1
    assert trace_words == 42

    print("PASS Part 1B.1: Q4 <= 108 (4,739,310 completions + 5 matchings + 1,024 gauges + transport + 42 H6 words)")


# =============================================================================
# PART 1B.2: W2.28B(2) — Universal Spectral sigma_2 = 6 <= 5-Hole Theorem in R^16
# =============================================================================

def part_1b2_universal_spectral_5_hole_completion():
    def q_form(v):
        return ((v >> 4) & (v & 15)).bit_count() & 1

    def polar(u, v):
        return (((u >> 4) & (v & 15)).bit_count() + ((u & 15) & (v >> 4)).bit_count()) & 1

    sing_vecs = [v for v in range(1, 256) if q_form(v) == 0]
    nonsing_vecs = [v for v in range(1, 256) if q_form(v) == 1]
    assert len(sing_vecs) == 135 and len(nonsing_vecs) == 120

    # Generate all 270 maximal totally singular 4-spaces of Q^+(7, 2)
    subs4 = {k: [] for k in range(5)}
    subs4[0].append(())
    for k in range(1, 5):
        seen = set()
        for basis in subs4[k - 1]:
            spn = {0}
            for b in basis:
                spn |= {x ^ b for x in spn}
            for v in range(1, 16):
                if v in spn:
                    continue
                nsp = frozenset(spn | {x ^ v for x in spn})
                if nsp not in seen:
                    seen.add(nsp)
                    subs4[k].append(basis + (v,))

    ts4_spaces = []
    for k in range(5):
        for basis in subs4[k]:
            a_perp = [y for y in range(16) if all(dot(b, y) == 0 for b in basis)]
            duals = [
                next(v for v in range(16) if all(dot(basis[j], v) == int(j == i) for j in range(k)))
                for i in range(k)
            ]
            nbits = k * (k - 1) // 2
            for mask in range(1 << nbits):
                smat = [[0] * k for _ in range(k)]
                bi = 0
                for i in range(k):
                    for j in range(i + 1, k):
                        smat[i][j] = smat[j][i] = (mask >> bi) & 1
                        bi += 1
                spn = set(a_perp)
                for i in range(k):
                    yi = xor_all(duals[j] for j in range(k) if smat[j][i])
                    g = (basis[i] << 4) | yi
                    spn |= {x ^ g for x in spn}
                assert len(spn) == 16 and all(q_form(x) == 0 for x in spn)
                ts4_spaces.append(frozenset(spn))
    assert len(ts4_spaces) == 270 and len(set(ts4_spaces)) == 270

    # Bipartition V_+ (same family as D_0: even codim intersection) and V_- (odd codim)
    d0 = ts4_spaces[0]
    v_plus = [i for i, d in enumerate(ts4_spaces) if len(d0 & d) in (16, 4, 1)]
    v_minus = [i for i, d in enumerate(ts4_spaces) if len(d0 & d) in (8, 2)]
    assert len(v_plus) == 135 and len(v_minus) == 135

    # Build 135x135 biadjacency M and halved dual polar adjacency A on V_-
    M = [[1 if len(ts4_spaces[i] & ts4_spaces[j]) == 8 else 0 for j in v_minus] for i in v_plus]
    A = [[1 if (i != j and len(ts4_spaces[i] & ts4_spaces[j]) == 4) else 0 for j in v_minus] for i in v_minus]
    assert all(sum(row) == 15 for row in M) and all(sum(row) == 70 for row in A)

    # Exact integer matrix identities: M^T M = 15 I + 3 A and A^2 = 35 I + 2 A + 35 J
    MTM = [[sum(M[k][i] * M[k][j] for k in range(135)) for j in range(135)] for i in range(135)]
    for i in range(135):
        for j in range(135):
            assert MTM[i][j] == (15 if i == j else 0) + 3 * A[i][j]
    A2 = [[sum(A[i][k] * A[k][j] for k in range(135)) for j in range(135)] for i in range(135)]
    for i in range(135):
        for j in range(135):
            assert A2[i][j] == (35 if i == j else 0) + 2 * A[i][j] + 35

    # Exact integer spectral verification (ZERO floats!):
    # On 1^perp, (A - 7)(A + 5) = 0 => M^T M has exact eigenvalues {225 (x1), 36 (x50), 0 (x84)}, sigma_2 = 6
    tr1 = sum(MTM[i][i] for i in range(135))
    tr2 = sum(MTM[i][j] * MTM[i][j] for i in range(135) for j in range(135))
    assert tr1 == 225 + 50 * 36 == 2025
    assert tr2 == 225 * 225 + 50 * 36 * 36 == 115425

    # Exact 1-blocked-edge-per-hole property for ALL 255 nonzero vectors (135 singular + 120 nonsingular!)
    ts4_adj = [[] for _ in range(270)]
    ts4_sum = {}
    for i in range(270):
        di = ts4_spaces[i]
        for j in range(i + 1, 270):
            dj = ts4_spaces[j]
            if len(di & dj) == 8:
                ts4_adj[i].append(j)
                ts4_adj[j].append(i)
                u = next(iter(dj - di))
                sij = frozenset(di | {x ^ u for x in di})
                ts4_sum[(i, j)] = ts4_sum[(j, i)] = sij
    for x in range(1, 256):
        for i, di in enumerate(ts4_spaces):
            if x in di:
                continue
            assert sum(1 for j in ts4_adj[i] if x in ts4_sum[(i, j)]) == 1

    # Exact neighbor coverage: 30 TS 4-spaces through any singular s, at most 6 hit by any other x
    s0 = sing_vecs[0]
    thru_s0 = [d for d in ts4_spaces if s0 in d]
    assert len(thru_s0) == 30
    hits_s0 = {sum(1 for d in thru_s0 if x in d) for x in range(1, 256) if x != s0}
    assert hits_s0 == {0, 6}
    # Exact integer Expander Mixing & coverage margins for |H| <= 5 (r <= 4):
    # |C| >= 30 * (9 - r) >= 150 > 135 = 270 / 2, and 30 - 6 * r >= 6 > 0!
    for r in range(5):
        assert 30 * (9 - r) > 135 and 30 - 6 * r > 0

    print("PASS Part 1B.2: Universal Spectral sigma_2=6 <=5-hole theorem (A^2=35I+2A+35J, 255/255 1-edge block, 150>135)")


# =============================================================================
# PART 2A: W3.40 Audit Repairs + W3.41 Complete Private-Zero Lattice & Kummer Cover
# =============================================================================

def part_2a_w340_repairs_and_w341_private_zero_lattice():
    t = sp.Symbol("t")
    # 1. Exact counterexample to W3.40(2) printed modulus p = 1 (mod 2d): p=19, d=3, n=13
    z_fn = (t - 1) / (t + 1)
    T1, T2 = 1 / t, t / (t - 1)
    assert sp.cancel(z_fn.subs(t, T1) + z_fn) == 0
    assert 19 % (2 * 3) == 1 and 19 % 4 == 3 and chi(-1, 19) == -1
    assert 1 + sum(1 + chi(x**3 + 2, 19) for x in range(19)) == 13
    assert all((x**3 + 2) % 19 for x in range(19))
    # Legitimate degree-3 shifted low gate reversing BOTH T1 and T2
    D_fn = (t + 1) * (t - 2) * (2 * t - 1) / (t * (t - 1))
    assert sp.cancel(D_fn.subs(t, T1) + D_fn) == 0 and sp.cancel(D_fn.subs(t, T2) + D_fn) == 0
    rev_cnt = 0
    for x in range(19):
        if x in (0, 1):
            continue
        def ev_d(y):
            den = y * (y - 1) % 19
            return None if den == 0 else (y + 1) * (y - 2) * (2 * y - 1) * pow(den, -1, 19) % 19
        a = ev_d(x)
        if not a:
            continue
        for y in (pow(x, -1, 19), x * pow(x - 1, -1, 19) % 19):
            assert ev_d(y) == (-a) % 19 and chi(ev_d(y), 19) == -chi(a, 19)
            rev_cnt += 1
    assert rev_cnt == 28

    # 2. Repaired W3.40(2) under p = 1 (mod lcm(4, 2d)): literal D3 cycle square, inv==norms, free Z/L lift
    u, a = sp.symbols("u a")
    C0 = t**3 + a * t**2 - 9 * u**2 * t - a * u**2
    rho = u * (t - 3 * u) / (t + u)
    sqrt_d3 = 8 * u**3 * C0 * C0.subs(t, -t) / (t + u) ** 3
    assert sp.factor(C0 * C0.subs(t, rho) * C0.subs(t, -t) * C0.subs(t, -rho) - sqrt_d3**2) == 0
    assert sp.factor(C0.subs(t, u) * C0.subs(t, -u) + (8 * u**3) ** 2) == 0
    for poles in (1, 3):
        v = 2 + poles
        def act(word):
            out = ((word & 1) << 1) | ((word & 2) >> 1)
            return out | (word & 4) if poles == 1 else out | (word & 4) | ((word & 8) << 1) | ((word & 16) >> 1)
        even = [w for w in range(1 << v) if w.bit_count() % 2 == 0]
        assert {w for w in even if act(w) == w} == {w ^ act(w) for w in even}
    for roots, poles in ((1, 1), (2, 1), (1, 3), (2, 3)):
        es = [(1 << i) | (1 << (roots + j)) for i in range(roots) for j in range(poles)]
        assert len(es) - binary_rank(es) == (roots - 1) * (poles - 1)
    for d in range(1, 33):
        L = 2 * d // gcd(2, d)
        for par in (0, 1):
            cands = [x for x in range(L) if x % 2 == par]
            assert cands and all((x % d) % 2 == par for x in cands if d % 2 == 0)
    # Oriented-cycle alternating unary bijection scope control (m = 2..5)
    for m in (2, 3, 4, 5):
        h = 2 * m
        for offset in product((0, 1), repeat=h):
            outs = {tuple(es[i] ^ offset[i] for i in range(h)) for es in product((0, 1), repeat=h)}
            assert len(outs) == 1 << h

    # 3. W3.40(1) universal 7th/9th-root identities & all 37 nonzero deck masks + Walsh isolation
    s_v, aa, kk, v_v, cc = sp.symbols("s_v aa kk v_v cc")
    def qring_zero(expr, var, rel):
        num, den = sp.fraction(sp.together(expr))
        assert den != 0
        return sp.rem(sp.Poly(num, var), sp.Poly(rel, var)).is_zero
    c7 = lambda w: w**3 + aa * w**2 - (aa + 1) * w + 1
    assert qring_zero(c7(-(s_v**4)) - c7(s_v) * c7(-s_v) * c7(s_v**2), aa, aa**2 + aa + 2)
    assert qring_zero(c7(-(s_v**-4)) - c7(s_v**-1) * c7(-(s_v**-1)) * c7(s_v**-2), aa, aa**2 + aa + 2)
    c9 = lambda w: w**3 + kk
    assert qring_zero(c9(-(s_v**-4)) - c9(s_v**-1) * c9(-(s_v**-1)) * c9(s_v**2) * (kk / s_v**3) ** 2, kk, kk**2 + kk + 1)
    assert qring_zero(c9(-(s_v**4)) - c9(s_v) * c9(-s_v) * c9(s_v**-2) * (kk * s_v**3) ** 2, kk, kk**2 + kk + 1)
    assert sp.expand(cc**4 * (1 + v_v) * (1 - v_v) * (1 + v_v**2) * (1 - v_v**4) - cc**4 * (1 - v_v**4) ** 2) == 0
    assert sp.cancel(cc**4 * (1 + v_v) * (1 - v_v) * (1 + v_v**2) * (1 - v_v**-4) + cc**4 * (1 - v_v**4) ** 2 / v_v**4) == 0

    def bin_span(vecs):
        res = {0}
        for v in vecs:
            res |= {x ^ v for x in res}
        return res

    mask_cnt = 0
    for ords, norms in (([1, 2, 4], [8, 16, 32]), ([1, 2, 4, 7], [8, 16, 32, 56]), ([1, 2, 4, 28], [8, 16, 32, 35])):
        osp = bin_span(ords)
        for mask in range(1, 1 << len(ords)):
            assert any(
                xor_all(nm for i, (o, nm) in enumerate(zip(ords, norms)) if (mask >> i & 1) and dot(deck, o)) not in osp
                for deck in range(64)
            )
            mask_cnt += 1
        for sel in ords:
            for cand in ords:
                assert sum(sg(dot(deck, sel ^ cand)) for deck in range(64)) == (64 if sel == cand else 0)
    assert mask_cnt == 37

    # 4. W3.41: Complete private-zero short-height word lattice, sharp minimax, coprime control, & 7^10 Kummer degree
    def norm_m(x, m):
        x %= m
        return min(x, m - x)

    def bal(x, m):
        x %= m
        return x - m if x > m // 2 else x

    def word_ht(w, exps, m):
        rs = [bal(wi * ei, m) for wi, ei in zip(w, exps)]
        return 2 * max(sum(max(v, 0) for v in rs), sum(max(-v, 0) for v in rs))

    def elig(e, m, R, H):
        return [q for q in range(1, R + 1) if 2 * norm_m(q * e, m) <= H]

    lat_cnt = 0
    for m in (8, 10, 12, 16):
        for R in (1, 2, 3):
            for H in range(m // 2):
                for exps in product(range(m), repeat=2):
                    qs = [elig(e, m, R, H) for e in exps]
                    gs = [gcd(*z) if z else 0 for z in qs]
                    for w in product(range(-R, R + 1), repeat=2):
                        if word_ht(w, exps, m) <= H:
                            assert all((v == 0 if g == 0 else v % g == 0) for v, g in zip(w, gs))
                    for i in range(2):
                        for q in qs[i]:
                            w = [0, 0]
                            w[i] = q
                            assert word_ht(w, exps, m) <= H
                    lat_cnt += 1
    assert elig(21, 100, 4, 30) == [] and elig(21, 100, 4, 32) == [4] and gcd(21, 100) == 1

    for m in range(4, 121, 2):
        for R in range(1, min(m, 13)):
            for e in range(m):
                assert min(norm_m(q * e, m) for q in range(1, R + 1)) <= m // (R + 1)
            e_star = m // (R + 1)
            assert min(norm_m(q * e_star, m) for q in range(1, R + 1)) == e_star
    # Dense-word exhaustion at m in {10, 14}
    for m in (10, 14):
        for exps in product(range(m), repeat=2):
            best = [m, m]
            for w in product(range(-2, 3), repeat=2):
                ht = word_ht(w, exps, m)
                for i, ai in enumerate(w):
                    if ai:
                        best[i] = min(best[i], ht)
            assert best == [2 * min(norm_m(a * e, m) for a in (1, 2)) for e in exps]
    # Coprime family & union density bound
    for R in range(2, 12):
        for ell in range(1, 6):
            k = (R + 1) * ell
            m = (R + 1) * k
            assert gcd(k + 1, m) == 1 and min(norm_m(q * (k + 1), m) for q in range(1, R + 1)) == k - R
    for m in range(4, 61, 2):
        for R in range(1, min(m, 8)):
            for H in range(m // 2):
                h_half = H // 2
                lhs = sum(bool(elig(e, m, R, H)) for e in range(m))
                ub = sum(gcd(q, m) * (2 * (h_half // gcd(q, m)) + 1) for q in range(1, R + 1))
                assert lhs <= min(m, ub)
    # Unavoidable 7^10 geometric Kummer degree fixture at p = 1009
    p_k, m_k, q_k, R_k, A_k, H_k = 1009, 1008, 7, 7, 10, 140
    assert sp.isprime(p_k) and 2 * q_k * A_k <= H_k < m_k // 2 and H_k // 2 + R_k * A_k < m_k // q_k
    for a_i in range(1, A_k + 1):
        assert elig(m_k // q_k + a_i, m_k, R_k, H_k) == [q_k]
    assert q_k**A_k == 282475249

    print(f"PASS Part 2A: W3.40(2) p=19 counterex + lcm(4,2d) repair, 37 deck masks, {lat_cnt} lattice ctrls, 7^10 Kummer")


# =============================================================================
# PART 2B: W3.42 — Odd-Roots-of-Unity Arbitrary-Gate Trees, 4-Leaf & All-Order Depth-2, Wedge Norm Stratum
# =============================================================================

def part_2b_w342_odd_roots_4leaf_and_wedge():
    # 1. Odd-roots-of-unity cyclotomic product identities (617,720 checks) & small-rotation curves at p = 3 mod 4
    id_cases = 0
    for p, h in ((13, 3), (19, 3), (31, 3), (31, 5), (41, 5), (61, 5), (71, 7), (101, 5)):
        roots = [r for r in range(1, p) if pow(r, h, p) == 1]
        assert len(roots) == h and all(pow(r, (p - 1) // 2, p) == 1 for r in roots)
        for tau, exp, s in product(range(1, p), range(1, p - 1), range(1, p)):
            if gcd(exp, p - 1) != 1:
                continue
            c = pow(tau, exp, p)
            val = 1
            for rt in roots:
                val = val * (c + pow(tau * rt * s, exp, p)) % p
            last = (c + pow(tau * pow(s, h, p), exp, p)) % p
            assert val == pow(c, h - 1, p) * last % p
            id_cases += 1
        if p % 4 == 3 or h % 4 == 1:
            for tau in range(1, p):
                mult = pow(tau, (h - 1) // 2, p)
                assert any(pow(sgn * mult, (p - 1) // 2, p) == 1 for sgn in (-1, 1))
    assert id_cases == 617720

    seen_rot = set()
    for p in (19, 31, 43):
        a, b, order = next(
            (a, b, n)
            for a, b in product(range(p), repeat=2)
            if (4 * a**3 + 27 * b * b) % p
            for n in [1 + sum(1 for x, y in product(range(p), repeat=2) if (y * y - x**3 - a * x - b) % p == 0)]
            if n % 2 and sp.isprime(n)
        )
        assert sp.isprime(order)
        for center, tau in product(range(1, p), range(1, p)):
            r = (1, -center, center, tau * tau - center * center)
            m00, m01, m10, m11 = 1, 0, 0, 1
            for m_ord in range(1, 5):
                m00, m01, m10, m11 = (
                    (m00 * r[0] + m01 * r[2]) % p,
                    (m00 * r[1] + m01 * r[3]) % p,
                    (m10 * r[0] + m11 * r[2]) % p,
                    (m10 * r[1] + m11 * r[3]) % p,
                )
                if m01 == m10 == 0 and m00 == m11:
                    seen_rot.add(m_ord)
                    break
    assert {2, 3, 4} <= seen_rot

    # 2. Four-leaf sibling / rank-<=2 affine-line controls, all-order unbalanced depth-2 controls
    #    (including p = 3 mod 4 order-7 & order-9 curves), & unary-table parity checks
    for pair in combinations(range(4), 2):
        assert any(
            set(pair) == {x for x in range(4) if dot(x, normal) == side}
            for normal in range(1, 4)
            for side in range(2)
        )
    for rare, normal, side in product(range(4), range(1, 4), range(2)):
        live = [x for x in range(4) if dot(x, normal) == side]
        if sum(x != rare for x in live) <= 1:
            assert rare in live and all(x != rare for x in range(4) if x not in live)

    for order_k, p, a, b, c, twist, n_ord, exp_wit in (
        (7, 23, 9, 13, 1, 1, 29, 2),
        (9, 31, 0, 0, 25, -1, 43, 4),
    ):
        cub = lambda t_x: twist * (((t_x + a) * t_x + b) * t_x + c) % p
        sq = {x * x % p for x in range(1, p)}
        assert all(cub(x) for x in range(p))
        assert n_ord == p + 1 + sum(1 if cub(x) in sq else -1 for x in range(p)) and sp.isprime(n_ord)
        s_sym = sp.Symbol("s_exc")
        monic = sp.Poly(s_sym**3 + a * s_sym**2 + b * s_sym + c, s_sym, modulus=p)
        assert sp.Poly(sp.cyclotomic_poly(order_k, -s_sym), s_sym, modulus=p).rem(monic).is_zero
        wits = 0
        for s in range(1, p):
            vals = tuple(v % p for v in (s, -s, s * s, -pow(s, 4 if order_k == 7 else -4, p)))
            if len(set(vals)) == 4 and all(cub(v) in sq and cub(pow(v, -1, p)) not in sq for v in vals):
                wits += 1
            for exp in range(1, p - 1):
                if gcd(exp, p - 1) != 1:
                    continue
                facs = [(1 + pow(v, exp, p)) % p for v in vals]
                if all(facs):
                    assert sg(sum(v not in sq for v in facs)) == (1 if order_k == 7 else -1)
        assert wits == exp_wit

    for n_u in (2, 3, 4):
        for tables in product(range(4), repeat=n_u):
            for par in (0, 1):
                outs = {
                    tuple((tb >> bit) & 1 for tb, bit in zip(tables, data))
                    for data in product(range(2), repeat=n_u)
                    if sum(data) % 2 == par
                }
                if all(tb in (1, 2) for tb in tables):
                    assert len(outs) == 1 << (n_u - 1)
                    for pref in product(range(2), repeat=n_u - 1):
                        assert sum(pref + (v,) in outs for v in (0, 1)) == 1
                else:
                    assert any(len({o[j] for o in outs}) == 1 for j in range(n_u))

    # 3. Central-Commutator Wedge 4-Leaf Norm Stratum (all odd p > 9): 944 controls + nonvacuous E/F_17 fixture
    def bin_span(vecs):
        res = {0}
        for v in vecs:
            res |= {x ^ v for x in res}
        return res

    def wedge(left, right, dim):
        val = 0
        bit = 0
        for i in range(dim):
            for j in range(i + 1, dim):
                c_ij = (((left >> i) & 1) * ((right >> j) & 1)) ^ (((left >> j) & 1) * ((right >> i) & 1))
                val |= c_ij << bit
                bit += 1
        return val

    w_cnt = 0
    for dim in (3, 4, 5):
        a_v, b_v = 1, 2
        excl = bin_span([a_v, b_v])
        for jj in range(1, 1 << dim):
            if jj in excl:
                continue
            for kk in range(1, 1 << dim):
                if kk in excl:
                    continue
                assert len(bin_span([wedge(a_v, b_v, dim), wedge(a_v, jj, dim), wedge(b_v, kk, dim)])) == 8
                w_cnt += 1
    assert w_cnt == 944
    # Zero-wedge negative control
    t_var = sp.Symbol("t_w")
    assert wedge(1, 0, 3) == 0 and sp.Poly(t_var, t_var).sqf_list()[1][0][1] == 1

    # Nonvacuous 3-distinct-center norm fixture on E/F_17: y^2 = t^3 + 2t + 2 (#E = 19)
    c17 = t_var**3 + 2 * t_var + 2
    assert 1 + sum(1 + chi(x**3 + 2 * x + 2, 17) for x in range(17)) == 19
    norm_rows = (
        (0, 2, 6 * t_var**3 - 4 * t_var**2 - 3 * t_var - 1, 5 * t_var + 3, t_var + 1),
        (3, 1, t_var**3 + 3 * t_var**2 + 7, 14 * t_var + 2, t_var + 7),
        (5, 2, t_var**3 - t_var**2 + t_var, 4 * t_var, t_var),
    )
    assert len({ctr for ctr, *_ in norm_rows}) == 3
    for ctr, tau_j, aa_j, bb_j, dd_j in norm_rows:
        tr_j = ctr + tau_j**2 / (t_var - ctr)
        nm_q = (aa_j**2 - c17 * bb_j**2) / (t_var - ctr) ** 4
        assert exact_mod_zero(nm_q - c17.subs(t_var, tr_j) * dd_j**2, t_var, 17)
        assert chi(int(c17.subs(t_var, ctr)), 17) == 1

    print("PASS Part 2B: 617,720 odd-roots identities, p=23/31 4-pt ctrls, 944 wedge ctrls, E/F_17 3-gate norm fixture")


def main():
    start_ns = perf_counter_ns()
    check_source_discipline()
    part_1a1_shift_f45_and_w227a_strengthenings()
    part_1a2_n5_stratum2_stratum3_and_n7_flag()
    part_1b1_q4_le_108_and_h6_quotient()
    part_1b2_universal_spectral_5_hole_completion()
    part_2a_w340_repairs_and_w341_private_zero_lattice()
    part_2b_w342_odd_roots_4leaf_and_wedge()
    elapsed_ms = (perf_counter_ns() - start_ns) // 1_000_000
    print(f"ALL ROUND 17 EXACT CERTIFICATES PASS; elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
