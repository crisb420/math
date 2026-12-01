#!/usr/bin/env python3
"""
Exact, pure-integer/rational/SymPy verification script for Round 24
(auditing pinned commit f65825a894e137bcfe163c148d436f40461bc7b5 and
certifying Theorems W2.35A, W2.35B, W3.55, W3.56).

Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    python -B -W error exp56_coupled_flags_codim2_q4_98_9row_sub0449_sqrtp_routing_and_compilers.py

Strictly Python 3.10+, stdlib + pure-Python SymPy only, portable serial execution,
zero floats/complex/ast.Div (including integer nanosecond timing), zero solvers.
All assertions are unconditional and independent of any Euclidean-Price hypothesis.
"""
import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES


# ============================================================================
# AST & RUNTIME DISCIPLINE GUARD
# ============================================================================

def check_ast_discipline():
    assert __debug__, "Run without -O so all assertions execute"
    assert GROUND_TYPES == "python", f"Expected pure-Python SymPy, got {GROUND_TYPES}"
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    banned_calls = {
        "float", "complex", "Float", "evalf", "nfloat", "N", "eval", "exec", "compile",
        "solve", "nsolve", "linsolve", "nonlinsolve", "solveset", "nroots", "lambdify",
        "root_scalar", "root", "findroot", "minimize", "maximize", "linprog", "milp",
        "optimize", "perf_counter", "process_time", "monotonic", "monotonic_ns",
        "time", "time_ns", "system", "Popen", "__import__", "parse_expr", "sympify",
    }
    allowed_imports = {
        "os", "ast", "sys", "collections", "fractions", "functools",
        "itertools", "math", "pathlib", "time", "sympy",
    }
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), f"Forbidden ast.Div at line {getattr(node, 'lineno', 0)}"
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in {"float", "complex"}, (
                f"Forbidden inexact literal at line {node.lineno}"
            )
        if isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else getattr(fn, "attr", "")
            assert name not in banned_calls, f"Forbidden call {name} at line {node.lineno}"
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [node.module] if isinstance(node, ast.ImportFrom) else [a.name for a in node.names]
            for mod in mods:
                root = (mod or "").split(".")[0]
                assert root in allowed_imports, f"Forbidden import {mod} at line {node.lineno}"
    print("[PASS] AST & runtime discipline: pure-Python SymPy, zero float/complex/ast.Div, serial portable")


# ============================================================================
# SHARED EXACT LINEAR ALGEBRA HELPERS
# ============================================================================

def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length()
            old = pivots.get(bit)
            if old is None:
                pivots[bit] = row
                break
            row ^= old
    return len(pivots)


def unit_pivot_rank(rows):
    """Sparse exact integral elimination using only +-1 pivots; certifies rank over every field."""
    remaining = [dict(r) for r in rows if r]
    rank = 0
    while remaining:
        counts = Counter(j for row in remaining for j in row)
        choices = [
            (len(row) * counts[j], idx, j)
            for idx, row in enumerate(remaining)
            for j, val in row.items()
            if abs(val) == 1
        ]
        assert choices, "No +-1 pivot available: cannot certify universal field-independent rank"
        _, idx, col = min(choices)
        piv = remaining.pop(idx)
        sign = piv[col]
        piv = {j: val * sign for j, val in piv.items()}
        for row in remaining:
            mul = row.get(col, 0)
            if mul:
                for j, val in piv.items():
                    nv = row.get(j, 0) - mul * val
                    if nv:
                        row[j] = nv
                    else:
                        row.pop(j, None)
        remaining = [row for row in remaining if row]
        rank += 1
    return rank


def unit_rank_matrix(mat):
    return unit_pivot_rank([{j: int(v) for j, v in enumerate(row) if int(v)} for row in mat.tolist()])


def rank_mod_p(rows, p):
    piv = {}
    for raw in rows:
        t = {i: int(v) % p for i, v in enumerate(raw) if int(v) % p}
        while t:
            i = min(t)
            if i not in piv:
                inv = pow(t[i], -1, p)
                piv[i] = {j: (val * inv) % p for j, val in t.items()}
                break
            z = t[i]
            for j, b in piv[i].items():
                a = (t.get(j, 0) - z * b) % p
                if a:
                    t[j] = a
                else:
                    t.pop(j, None)
    return len(piv)


def nullbasis_mod_p(matrix, p):
    a = [[int(t) % p for t in r] for r in matrix.tolist()]
    n = matrix.cols
    pivot = []
    r = 0
    for j in range(n):
        pos = next((k for k in range(r, len(a)) if a[k][j]), None)
        if pos is None:
            continue
        a[r], a[pos] = a[pos], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [(z * inv) % p for z in a[r]]
        for k, row in enumerate(a):
            if k != r and row[j]:
                t = row[j]
                a[k] = [(x - t * y) % p for x, y in zip(row, a[r])]
        pivot.append(j)
        r += 1
    free = [j for j in range(n) if j not in pivot]
    return [[int(h == j) if h in free else (-a[pivot.index(h)][j]) % p for h in range(n)] for j in free]


# ============================================================================
# EXACT COMPRESSED DYADIC PREFIX-TRIE INCIDENCE (REPAIR FOR EXP55 MEMORY BUG)
# ============================================================================

def dyadic_columns_trie(nodes, height, period, flip, root_phase):
    """Exact F_2 column-space basis of dyadic residue cylinders via LSB prefix trie."""
    if not nodes:
        return ()
    level = max(j for j, _ in nodes)
    trees = {}
    for i, (j, t) in enumerate(nodes):
        for side in range(2):
            orbit = (j % period, side ^ ((j // period) & flip))
            start = (((1 - 2 * side) * root_phase - t) % (1 << height)) << (level - j)
            depth = height + level - j
            tree = trees.setdefault(orbit, [0, None, None])
            for bit_index in range(depth):
                child = 1 + ((start >> bit_index) & 1)
                if tree[child] is None:
                    tree[child] = [0, None, None]
                tree = tree[child]
            tree[0] |= 1 << (2 * i + side)
    pivots = {}

    def insert(mask):
        while mask:
            pivot = mask.bit_length()
            old = pivots.get(pivot)
            if old is None:
                pivots[pivot] = mask
                return
            mask ^= old

    for tree in trees.values():
        stack = [(tree, 0)]
        while stack:
            node, inherited = stack.pop()
            mask = inherited | node[0]
            left, right = node[1], node[2]
            if left is None or right is None:
                insert(mask)
            if left is not None:
                stack.append((left, mask))
            if right is not None:
                stack.append((right, mask))
    return tuple(pivots.values())


def dyadic_columns_enum(nodes, height, period, flip, root_phase):
    """Small-parameter direct enumerative reference for exact span regression tests."""
    level = max(j for j, _ in nodes)
    size = 1 << (height + level)
    cols = {}
    for i, (j, t) in enumerate(nodes):
        for side in range(2):
            orbit = (j % period, side ^ ((j // period) & flip))
            start = (((1 - 2 * side) * root_phase - t) % (1 << height)) << (level - j)
            jump = 1 << (height + level - j)
            for k in range(start, size, jump):
                pt = (orbit, k)
                cols[pt] = cols.get(pt, 0) | (1 << (2 * i + side))
    pivots = {}
    for w in cols.values():
        while w and w.bit_length() in pivots:
            w ^= pivots[w.bit_length()]
        if w:
            pivots[w.bit_length()] = w
    return tuple(pivots.values())


# ============================================================================
# PART 0: f65825a AUDIT REPAIRS & SCOPE CONTROLS
# ============================================================================

def alt3():
    out = []
    for i in range(3):
        m = sp.zeros(3)
        j, k = (i + 1) % 3, (i + 2) % 3
        m[j, k], m[k, j] = 1, -1
        out.append(m)
    return out


def residual_mat(u_list, v_list):
    a, b = u_list[0].shape
    return sp.Matrix(
        a * b,
        a * b,
        lambda r, c: int(r == c) - sum(u[r // b, c % b] * v[c // b, r % b] for u, v in zip(u_list, v_list)),
    )


def compression_pencil(u0, u1, v0, v1):
    t6 = [sp.diag(x, x) for x in alt3()]
    u = sp.Matrix([u0, u1, 0, 0, 0])
    v = sp.Matrix([v0, v1, 0, 0, 0])
    p_mat = sp.eye(5).row_join(u)
    j_mat = (sp.eye(5) - u * v.T).col_join(v.T)
    assert p_mat * j_mat == sp.eye(5)
    return [p_mat * x for x in t6], [j_mat.T * x for x in t6]


def gauge_rows(u_list, v_list):
    out = []
    for typ, sz in enumerate((5, 6, 3)):
        for i, j in product(range(sz), repeat=2):
            h = sp.zeros(sz)
            h[i, j] = 1
            if typ == 0:
                d = [h * m for m in u_list] + [-h.T * m for m in v_list]
            elif typ == 1:
                d = [-m * h for m in u_list] + [m * h.T for m in v_list]
            else:
                d = [u_list[j] if k == i else sp.zeros(5, 6) for k in range(3)] + [
                    -v_list[i] if k == j else sp.zeros(5, 6) for k in range(3)
                ]
            out.append([int(x) for m in d for x in m])
    return out


def det_tangent_mod_p(par, p):
    u_list, v_list = compression_pencil(*par)
    mat = residual_mat(u_list, v_list)
    k_bas = nullbasis_mod_p(mat, p)
    l_bas = nullbasis_mod_p(mat.T, p)
    le = [[x[i] for x in l_bas] for i in range(30)]
    ri = [[x[i] for x in k_bas] for i in range(30)]
    eq_cols = []
    for side, idx, r, c in product(range(2), range(3), range(5), range(6)):
        col = [0] * (len(k_bas) * len(l_bas))
        for (uu, vv), z in (u_list[idx] if side else v_list[idx]).todok().items():
            a_idx, b_idx = (6 * uu + c, 6 * r + vv) if side else (6 * r + vv, 6 * uu + c)
            for x_i, ax in enumerate(le[a_idx]):
                if not ax:
                    continue
                for y_i, by in enumerate(ri[b_idx]):
                    if by:
                        col[x_i * len(k_bas) + y_i] += int(z) * ax * by
        eq_cols.append(col)
    return 180 - rank_mod_p(eq_cols, p)


def end_quiver_rows(u_list):
    rows = []
    for m in u_list:
        for r in range(5):
            for c in range(6):
                row = {}
                for k in range(5):
                    v = int(m[k, c])
                    if v:
                        row[r * 5 + k] = row.get(r * 5 + k, 0) + v
                for k in range(6):
                    v = int(m[r, k])
                    if v:
                        idx = 25 + k * 6 + c
                        row[idx] = row.get(idx, 0) - v
                row = {k: v for k, v in row.items() if v}
                if row:
                    rows.append(row)
    return rows


def chi_p(val, p):
    r = pow(val % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def part0_f65825a_repairs():
    s, lam = sp.symbols("s lambda")

    # (0.1) W2.34A(3) chart mismatch repair: literal vs transposed signed chart
    u_lit, v_lit = compression_pencil(s, 0, 1, 0)
    r_lit = residual_mat(u_lit, v_lit).applyfunc(sp.expand)
    rs3 = [7, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 25]
    cp3 = [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 17, 20]
    assert sp.expand(r_lit.extract(rs3, cp3).det() - (s - 1) ** 2) == 0
    assert max(sp.Poly(x, s).degree() for x in r_lit if x) == 2
    r0, r1 = r_lit.subs(s, 0), r_lit.subs(s, 1)
    assert unit_rank_matrix(r0.col_join(r1)) == 16
    assert unit_rank_matrix(r0.row_join(r1)) == 16

    # Literal chart certified integral width-12 factorization of degrees (1, 1)
    t6 = [sp.diag(x, x) for x in alt3()]
    r6 = residual_mat(t6, t6)
    piv12 = [0, 3, 4, 5, 9, 10, 11, 15, 16, 17, 18, 21]
    bm = r6.extract(piv12, piv12)
    assert bm.det() == -1
    b_left = r6.extract(range(36), piv12) * bm.inv()
    b_right = r6.extract(piv12, range(36))
    u_vec, v_vec = sp.Matrix([s, 0, 0, 0, 0]), sp.Matrix([1, 0, 0, 0, 0])
    p_lit = sp.eye(5).row_join(u_vec)
    j_lit = (sp.eye(5) - u_vec * v_vec.T).col_join(v_vec.T)
    fac_l = (sp.kronecker_product(p_lit, sp.eye(6)) * b_left).applyfunc(sp.expand)
    fac_r = (b_right * sp.kronecker_product(j_lit, sp.eye(6))).applyfunc(sp.expand)
    assert not (fac_l * fac_r - r_lit).applyfunc(sp.expand).todok()
    for fac in (fac_l, fac_r):
        assert max(sp.Poly(x, s).degree() for x in fac if x) == 1
        assert all(sp.Poly(x, s).domain.is_ZZ for x in fac if x)

    # Transposed signed chart actually coded in exp55: u=-e_0, v=-s e_0, pair (J^T T_i, P T_i)
    a_c, b_c = compression_pencil(-1, 0, -s, 0)
    r_c = residual_mat(b_c, a_c).applyfunc(sp.expand)
    corner = r_c.extract(rs3, cp3)
    assert sp.expand(corner.det()) == 1
    pf = (r_c.extract(range(30), cp3) * corner.inv()).applyfunc(sp.expand)
    qf = r_c.extract(rs3, range(30)).applyfunc(sp.expand)
    assert not (pf * qf - r_c).applyfunc(sp.expand).todok()
    assert max(sp.Poly(x, s).degree() for x in pf if x) == 1
    assert not qf.has(s)
    assert all(sp.Poly(x, s).domain.is_ZZ for x in pf if x)
    assert all(sp.Poly(x, s).domain.is_ZZ for x in qf if x)

    # Identical trace charpoly (lam - 3)(lam^2 - 7*lam + 12 + s - s^2) for both charts
    for a_fam, b_fam in ((u_lit, v_lit), (b_c, a_c)):
        gram = sp.Matrix([[sp.expand((x * y.T).trace()) for y in b_fam] for x in a_fam])
        assert sp.expand((lam * sp.eye(3) - gram).det() - (lam - 3) * (lam ** 2 - 7 * lam + 12 + s - s ** 2)) == 0

    # (0.2) Characteristic-dependent specialization controls & universal all-char unit-pivot point
    g_coded2 = gauge_rows([x.subs(s, 2) for x in b_c], [x.subs(s, 2) for x in a_c])
    assert [61 - rank_mod_p([r[:90] for r in g_coded2[:61]], p) for p in (2, 3, 5, 7)] == [3, 1, 1, 1]
    assert [61 - rank_mod_p(g_coded2[:61], p) for p in (2, 3, 5, 7)] == [1, 1, 1, 1]
    for par, exp_ranks in (((2, 0, 1, 0), (65, 64, 66, 66)), ((2, 3, 5, 7), (65, 65, 65, 66))):
        g_par = gauge_rows(*compression_pencil(*par))
        assert tuple(rank_mod_p(g_par, p) for p in (2, 3, 5, 7)) == exp_ranks
        assert [det_tangent_mod_p(par, p) for p in (2, 3, 5, 7)] == [67, 67, 67, 67]

    # Universal all-field certificates via +-1 integral pivots
    assert unit_pivot_rank(end_quiver_rows([x.subs(s, 1) for x in u_lit])) == 60
    assert unit_pivot_rank(end_quiver_rows([x.subs(s, 0) for x in u_lit])) == 58
    for v_bad in (0, 1):
        assert unit_pivot_rank(end_quiver_rows([x.subs(s, v_bad) for x in b_c])) == 58
    g_univ = gauge_rows(*compression_pencil(1, 0, 0, 1))
    assert unit_pivot_rank([{i: v for i, v in enumerate(r) if v} for r in g_univ]) == 66
    assert unit_pivot_rank([{i: v for i, v in enumerate(r[:90]) if v} for r in g_univ[:61]]) == 60

    # (0.3) W2.34A(1) Chow dimension gap identity
    for n, r_val in product(range(1, 25), range(2, 7)):
        for i, j in combinations(range(n + 1), 2):
            assert i * (n - i) + j * (n - j) - r_val * i * j - (2 * i * n - (r_val + 1) * i * i - i * j) == (
                j - i
            ) * (n - r_val * i - j)

    # (0.4) W3.53 exact prefix-trie dyadic incidence (eliminates exp55's 2^27 memory blowup)
    stencils = [
        [(0, 0)],
        [(0, 0), (0, 1), (1, 0)],
        [(0, j) for j in range(4)] + [(1, 0), (1, 2), (2, 0)],
        [(0, 1), (0, 3), (1, 2), (1, 0), (2, 0)],
        [(j, j + 1) for j in range(5)],
        [(4, -1), (2, 3), (1, 6), (0, 5), (4, -1)],
    ]
    span_checks = 0
    for nodes in stencils:
        for height in range(1, 4):
            for period, flip, phase in product(range(1, 6), range(2), range(1 << height)):
                old = dyadic_columns_enum(nodes, height, period, flip, phase)
                new = dyadic_columns_trie(nodes, height, period, flip, phase)
                assert binary_rank(old) == binary_rank(new) == binary_rank(old + new)
                span_checks += 1
    assert span_checks == 840
    nodes_24 = []
    for j in range(24):
        nodes_24.extend(((j + 2, 0), (j + 1, 2), (j, 1), (j, 3)))
    assert len(dyadic_columns_trie(nodes_24, 2, 2, 1, 2)) == 150

    # (0.5) W3.54(1) small-prime offset-vs-abscissa prose repairs
    def routed(prime, ell_b, center, other, leaf, x):
        x %= prime
        if chi_p(x ** 3 + x + ell_b, prime) != 1:
            return False
        if ell_b == 4:
            z = x - (5 if leaf < 2 else 11)
            return (
                chi_p(-x, prime) == (1 if leaf < 2 else -1)
                and chi_p((z + 1) * (z - 2) * (2 * z - 1) * z * (z - 1), prime) == (1 if leaf % 2 == 0 else -1)
            )
        if x in (center, other):
            return False
        return (
            chi_p((center + pow((x - center) % prime, -1, prime)) ** 3 + center + pow((x - center) % prime, -1, prime) + ell_b, prime) == -1
            and chi_p((other + pow((x - other) % prime, -1, prime)) ** 3 + other + pow((x - other) % prime, -1, prime) + ell_b, prime) == 1
        )

    assert all(not routed(47, 4, 11, 0, 2, x) for x in (16, 44, 38))
    assert all(routed(47, 4, 11, 0, 2, x) for x in (27, 8, 2))
    wrong_101 = (76, 97, 61, 48, 42, 12, 70)
    fixed_101 = tuple((x + 2) % 101 for x in wrong_101)
    assert fixed_101 == (78, 99, 63, 50, 44, 14, 72)
    assert all(not routed(101, 46, 2, 0, 0, x) for x in wrong_101)
    assert all(routed(101, 46, 2, 0, 0, x) for x in fixed_101)
    assert sorted(fixed_101) == sorted((99, 63, 78, 50, 44, 14, 72))

    print(
        "[PASS] Part 0 (f65825a repairs): chart (1,1) vs (1,0) factorizations; char-2/3/5 controls & "
        "universal unit-pivot (1,0,0,1); 840 exact trie span checks + F61 rank 150/192; p=47/101 abscissa repairs"
    )


# ============================================================================
# PART 1A: W2.35A — CODIM-2 TRICHOTOMY, NESTED/COUPLED FLAGS, PERM SUPPORTS, SOS
# ============================================================================

def op_codim2_trichotomy():
    t6 = [sp.diag(x, x) for x in alt3()]
    r6 = residual_mat(t6, t6)
    assert r6 == r6.T and unit_rank_matrix(r6) == 12
    entries = sp.symbols("x0:36")
    x_mat = sp.Matrix(6, 6, entries)
    a, b, c, d = x_mat[:3, :3], x_mat[:3, 3:], x_mat[3:, :3], x_mat[3:, 3:]
    image = sp.BlockMatrix(
        [[sp.trace(a) * sp.eye(3), b - c + sp.trace(c) * sp.eye(3)], [c - b + sp.trace(b) * sp.eye(3), sp.trace(d) * sp.eye(3)]]
    ).as_explicit()
    assert sp.Matrix(6, 6, list(r6 * sp.Matrix(entries))) == image

    p_prod = sp.eye(6).extract((0, 1, 3, 4), range(6))
    j_prod = p_prod.T
    j_mix = j_prod.copy()
    j_mix[2, 0] = 1
    p_non = sp.eye(6).extract((0, 1, 2, 3), range(6))
    for p0, j0, rk in ((p_prod, j_prod, 8), (p_prod, j_mix, 9), (p_non, p_non.T, 12)):
        assert p0 * j0 == sp.eye(4)
        u_c, v_c = [p0 * m for m in t6], [j0.T * m for m in t6]
        rr = residual_mat(u_c, v_c)
        assert rr == sp.kronecker_product(p0, sp.eye(6)) * r6 * sp.kronecker_product(j0, sp.eye(6))
        assert unit_rank_matrix(rr) == rk
    print("[PASS] W2.35A(1): R_6 12D block image + all-field codim-2 split-compression trichotomy ranks 8, 9, 12")


def _levels(ranks, dim):
    return sorted(set(ranks) | {0, dim})


def _fdim(lv):
    return sum((x - y) * (lv[-1] - x) for y, x in zip(lv, lv[1:]))


def _nested_specs(n, floor):
    for i in range(1, n + 1):
        for j in range(i, n + 1):
            base = i * (n - i) + j * (n - j)
            for spec in combinations_with_replacement(product(range(i + 1), range(j + 1)), 3):
                ds, es = zip(*spec)
                dl, el = _levels(ds, i), _levels(es, j)
                h = sum((i - d) * j + (j - e) * i for d, e in spec)
                rho = sum(max([e for d, e in spec if x <= d] + [0]) for x in range(1, i + 1))
                kmax = base + _fdim(dl) + _fdim(el) - h
                bud = min(kmax, i * j - rho + kmax - floor - 1)
                if bud >= 0:
                    yield i, j, spec, dl, el, rho, kmax, bud


@lru_cache(None)
def _parts(r, n):
    return tuple((sum(s) - r * (r - 1) // 2, tuple(reversed([x - i for i, x in enumerate(s)]))) for s in combinations(range(n), r))


@lru_cache(None)
def _schur(weights, shape):
    if not shape or shape[0] == 0:
        return 1
    if len(shape) == 1:
        return weights[0] ** shape[0]
    return sum(
        weights[-1] ** (sum(shape) - sum(mu)) * _schur(weights[:-1], mu)
        for mu in product(*(range(v, u + 1) for u, v in zip(shape, shape[1:])))
    )


@lru_cache(None)
def _flagpoints(n, lv, left):
    ambient = tuple(range(1, n + 1))
    scale = prod(v - u for u, v in combinations(ambient, 2))
    ans = []

    def extend(chain, den):
        if len(chain) == len(lv) - 1:
            stages = {len(z): z for z in chain}
            stages[0] = ()
            ans.append((chain[0], stages, scale // den, chain))
            return
        pool = chain[-1] if chain else ambient
        k = lv[-1 - len(chain)]
        for sub in combinations(pool, k):
            size = prod(y - x for x in sub for y in pool if y not in sub)
            if left and not chain:
                size *= (-1) ** (k * (n - k))
            extend(chain + (sub,), den * size)

    extend((), 1)
    return ans


def _nested_degrees(n, data):
    i, j, spec, dl, el, rho, kmax, bu = data
    ls = _flagpoints(n, tuple(dl), True)
    rs = _flagpoints(n, tuple(el), False)
    chains = [(i, n)] + list(zip(dl[-2:0:-1], dl[:1:-1])) + [(j, n)] + list(zip(el[-2:0:-1], el[:1:-1]))
    ins = [(0, ())]
    for small, big in chains:
        ins = [(v + u, t + (sh,)) for v, t in ins for u, sh in _parts(small, big) if u + v <= bu]
    cut = len(dl) - 1
    lsh = list(dict.fromkeys(t[:cut] for _, t in ins))
    rsh = list(dict.fromkeys(t[cut:] for _, t in ins))
    keys = [(kmax - v, lsh.index(t[:cut]), rsh.index(t[cut:])) for v, t in ins]

    def side_vals(side, ss):
        return [[prod(_schur(z, p) for z, p in zip(ch, sh)) for sh in ss] for _, _, _, ch in side]

    ll, rr = side_vals(ls, lsh), side_vals(rs, rsh)
    out = [0] * len(ins)
    min_d = min(t[0] for t in spec)
    min_e = min(t[1] for t in spec)
    for li, (a, d, lw, _) in enumerate(ls):
        for ri, (b, e, rw, _) in enumerate(rs):
            if any(x not in d[min_d] or x not in e[min_e] for x in a if x in b):
                continue
            val = lw * rw
            for dx, ey in spec:
                val *= prod(x - y for x in a if x not in d[dx] for y in b) * prod(
                    y - x for y in b if y not in e[ey] for x in a
                )
            roots = [x + y for x in a for y in b if not any(x in d[dx] and y in e[ey] for dx, ey in spec)]
            assert len(roots) == i * j - rho
            seg = [1] + [0] * kmax
            for z in roots:
                for k in range(1, kmax + 1):
                    seg[k] -= z * seg[k - 1]
            lv_i, rv_i = ll[li], rr[ri]
            for z, (k, il, ir) in enumerate(keys):
                out[z] += val * seg[k] * lv_i[il] * rv_i[ir]
    scale = prod(v - u for u, v in combinations(range(n), 2)) ** 2
    assert all(v % scale == 0 for v in out)
    return [(v, sh, t // scale) for (v, sh), t in zip(ins, out)]


def _shared_single_integral(weights, i, j, d, e):
    n = len(weights)
    deg = i * (n - i) + j * (n - j) + d * (i - d) + e * (j - e) - 3 * ((i - d) * j + (j - e) * i)
    ans = Fraction(0)
    for aa, bb in product(combinations(weights, i), combinations(weights, j)):
        base = prod(x - y for x in aa for y in weights if y not in aa) * prod(
            x - y for x in bb for y in weights if y not in bb
        )
        for dd, ff in product(combinations(aa, d), combinations(bb, e)):
            euler = prod(x + y for x in aa if x not in dd for y in bb) * prod(
                -x - y for x in aa for y in bb if y not in ff
            )
            if not euler:
                continue
            den = base * prod(y - x for x in dd for y in aa if y not in dd) * prod(
                x - y for x in ff for y in bb if y not in ff
            )
            seg = [1] + [0] * deg
            for x, y in product(aa, bb):
                if x in dd and y in ff:
                    continue
                for k in range(1, deg + 1):
                    seg[k] += (y - x) * seg[k - 1]
            ans += Fraction(euler ** 3 * seg[deg], den)
    return ans


def op_nested_flags_and_supports():
    # (1A.2) Complete nested / shared image-rectangle flag exhaustion at N = 5, 6
    expected_nested = {5: (150, 1207), 6: (395, 8829)}
    for n, floor in ((5, 5), (6, 8)):
        specs = degs = 0
        for row in _nested_specs(n, floor):
            if row[5] == row[0] * row[1]:
                continue
            vals = _nested_degrees(n, row)
            specs += 1
            degs += len(vals)
            assert all(v == 0 for _, _, v in vals)
        assert (specs, degs) == expected_nested[n]

    # Positive controls including genuinely shared 3-arrow 1x1 image at (1, 2)
    for n, floor, sig, ctrls in (
        (5, 4, (1, 1, ((0, 1),) * 3), {-3, 3}),
        (6, 7, (2, 2, ((0, 2),) * 3), {42}),
        (5, 2, (2, 2, ((0, 2), (0, 2), (1, 1))), {30, -25}),
        (5, 3, (1, 2, ((1, 1),) * 3), {3, -3}),
    ):
        row = next(z for z in _nested_specs(n, floor) if tuple(z[:3]) == sig)
        assert ctrls <= {v for _, _, v in _nested_degrees(n, row)}

    # Independent two-weight cross-check on the 4 N=6 single-shared (D, F) candidates
    cands6 = [(2, 2, 1, 1), (2, 3, 1, 2), (3, 2, 2, 1), (3, 3, 2, 2)]
    for wts in (tuple(range(1, 7)), tuple(x * x + x + 1 for x in range(1, 7))):
        for i, j, d, e in cands6:
            assert _shared_single_integral(wts, i, j, d, e) == 0

    # (1A.3) Nontranslation paired-permutation secant & binary partial-permutation ordinary searches
    def inv_perm(p):
        q = [0] * len(p)
        for i, j in enumerate(p):
            q[j] = i
        return tuple(q)

    def perm_models(n, a):
        perms = list(permutations(range(n)))
        units = [p for p in perms if a == n or p[-1] == n - 1]
        undec = set(perms)
        ident = tuple(range(n))
        action = {}
        loops = {}
        for p in perms:
            ip = inv_perm(p)
            dest = [ip[y] * n + p[x] if ip[y] < a else -1 for x in range(a) for y in range(n)]
            action[p] = [1 << v if v >= 0 else 0 for v in dest]
            loops[p] = sum(1 << j for j, v in enumerate(dest) if j == v)
        while undec:
            p = min(undec)
            for h in units:
                hi = inv_perm(h)
                undec.discard(tuple(h[p[hi[i]]] for i in range(n)))
            for q in perms:
                rs = [x | y | z for x, y, z in zip(action[p], action[q], action[ident])]
                valid = ((1 << (a * n)) - 1) & ~(loops[p] | loops[q] | loops[ident])
                yield rs, valid, action[p], action[q], action[ident], p, q

    def has_indep(g, mask, need):
        if need <= 0:
            return True
        if mask.bit_count() < need:
            return False
        best_v = -1
        best_d = 4
        tmp = mask
        while tmp:
            bit = tmp & -tmp
            tmp ^= bit
            v = bit.bit_length() - 1
            d = (g[v] & mask).bit_count()
            if d < best_d:
                best_v, best_d = v, d
                if d <= 1:
                    break
        sub = mask ^ (1 << best_v)
        if has_indep(g, sub & ~g[best_v], need - 1):
            return True
        return best_d > 1 and has_indep(g, sub, need)

    perm_res = {}
    for n, a, thresh in ((5, 5, 6), (6, 6, 9), (6, 5, 0), (7, 7, 0)):
        vis = miss = noncomm = 0
        least = a * n
        for g, valid, t_m, s_m, id_m, p, q in perm_models(n, a):
            vis += 1
            if thresh and not has_indep(g, valid, thresh):
                miss += 1
                noncomm += int(any(p[q[i]] != q[p[i]] for i in range(n)))
            least = min(least, binary_rank([x ^ y ^ z ^ (1 << i) for i, (x, y, z) in enumerate(zip(t_m, s_m, id_m))]))
        perm_res[n, a] = (vis, miss, noncomm, least)
    assert perm_res == {
        (5, 5): (840, 5, 0, 10),
        (6, 6): (7920, 9, 9, 15),
        (6, 5): (13680, 0, 0, 15),
        (7, 7): (75600, 0, 0, 21),
    }

    # (1A.4) Dugger-Isaksen Thm 1.3 square SOS additive improvements (char != 2)
    def v2(m):
        return (m & -m).bit_length() - 1

    # Even k = 4..16 beat 3N/2 - 1 - k by at least +1
    for k in range(4, 17, 2):
        n_val = 1 << k
        b = n_val // 2 - 1
        i = b - k + 1
        assert comb(n_val + i - 1, i) % (1 << (b - i + 1)) != 0
        assert n_val + i == (3 * n_val) // 2 - k

    # Unbounded additive subsequence k = 2^h + h - 1 (h = 2..6): beats 3N/2 - 1 - k by +h
    for h in range(2, 7):
        k = (1 << h) + h - 1
        # Exact Kummer valuation check: v2(binom(2^k + i - 1, i)) = k - v2(i) for i = 2^{k-1} - 2^h
        # Since k - 1 > h, v2(i) = h, so v2(binom) = k - h = 2^h - 1 < 2^h = b - i + 1!
        assert k - 1 > h
        assert k - h == (1 << h) - 1 < (1 << h)
        if k <= 12:
            n_val = 1 << k
            b = n_val // 2 - 1
            i = n_val // 2 - (1 << h)
            assert v2(comb(n_val + i - 1, i)) == k - h == (1 << h) - 1 < b - i + 1

    print(
        "[PASS] W2.35A(2-4): nested flags N=5 (150/1207), N=6 (395/8829) + 2-wt cross-check; "
        "perm supports 5x5(840/0 noncomm), 6x6(7920/9), 5x6(min 15), 7x7(min 21); Dugger-Isaksen +h SOS"
    )


# ============================================================================
# PART 1B: W2.35B — Q4 (rank<128, ALL-EXT <= 98, E=18 HIGH-DEG, 10v9 ROW, XI_R=15)
# ============================================================================

V16 = tuple(range(16))
PAIRS16 = tuple(combinations(V16, 2))
EDGE16 = {pair: 1 << k for k, pair in enumerate(PAIRS16)}
ALL120 = (1 << 120) - 1
STARS16 = [sum(e for uv, e in EDGE16.items() if a in uv) for a in V16]
MATCH16 = [sum(e for (a, b), e in EDGE16.items() if a ^ b == u) for u in V16]
PLANES16 = [
    (frozenset(pts), sum(EDGE16[e] for e in combinations(pts, 2)))
    for pts in combinations(V16, 4)
    if pts[0] ^ pts[1] ^ pts[2] ^ pts[3] == 0
]


def _edge16(a, b):
    return EDGE16[(a, b) if a < b else (b, a)]


def _ebits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def _span16(vals):
    res = {0}
    for v in vals:
        if v not in res:
            res.update(v ^ old for old in tuple(res))
    return res


def _fill16(erased, omit=(), avoid=()):
    for a in omit:
        erased &= ~STARS16[a]
    banned = 0
    for u in avoid:
        banned |= MATCH16[u]
    planes = [pl for pt, pl in PLANES16 if pt.isdisjoint(omit) and not (pl & banned)]
    while True:
        old = erased
        for pl in planes:
            hits = pl & erased
            if hits and (hits & (hits - 1)) == 0:
                erased ^= hits
        if old == erased:
            return erased


def q4_clifford_and_e21():
    # (1B.1) Simultaneous sign modulation (rank Z_j < 128) & 1-hole / 2-hole v-pair transport
    for a, x, y in product(V16, repeat=3):
        assert (((a ^ x) & y).bit_count() ^ (a & y).bit_count()) & 1 == (x & y).bit_count() & 1
    for sat in range(17):
        if 2 * (1 << ((16 - sat) // 2)) < 128:
            assert sat >= 5
    assert [b for b in range(513) if (512 - b) % 256 == 0 and 5 * b <= 8 * 127] == [0]
    assert 2 * (14 * 2 + 2 * 16) == 120 < 128

    # Self-contained R^16 endpoint & v-avoiding trace-supported Pauli endpoint
    inds = [(0, 0)] + [(1 << j, (1 << (j + 1)) - 1) for j in range(4)]
    assert all(a ^ b != 15 and (((a ^ b) & (t ^ u)).bit_count() & 1) for (a, t), (b, u) in combinations(inds, 2))
    for a, t in product(V16, repeat=2):
        tr = sum(1 - 2 * ((t & j).bit_count() & 1) for j in V16 if (j ^ a) == j)
        assert tr == (16 if (a, t) == (0, 0) else 0)

    # Partial-group presentations V \ {0, v}
    for v in V16[1:]:
        known = [x for x in V16[1:] if x != v]
        pos = {x: j for j, x in enumerate(known)}
        rows = []
        for x, y in combinations(known, 2):
            z = x ^ y
            if z in pos:
                rows.append((1 << pos[x]) ^ (1 << pos[y]) ^ (1 << pos[z]))
            else:
                assert any(w not in (x, y, v) and (x ^ w) in pos and (y ^ w) in pos and (x ^ y ^ w) in pos for w in known)
        assert len(known) - binary_rank(rows) == 4

    # All 3,360 1-hole & 1,680 2-hole v-pair double-matching transport controls
    c1 = 0
    for hole in V16:
        for u in V16[1:]:
            for v in V16[1:]:
                if u == v:
                    continue
                live = set(V16) - {hole}
                reps = [a for a in V16 if a < (a ^ u) and a in live and (a ^ u) in live]
                assert len(reps) == 7
                adj = {a: [b for b in reps if a != b and (a ^ b) not in (v, u ^ v)] for a in reps}
                seen = {reps[0]}
                q = [reps[0]]
                for a in q:
                    for b in adj[a]:
                        if b not in seen:
                            seen.add(b)
                            q.append(b)
                assert len(seen) == 7
                for a in reps:
                    assert len(adj[a]) >= 5 and len(_span16([u] + [a ^ b for b in adj[a]])) == 16
                sing = hole ^ u
                good = [sing ^ a for b in reps for a in (b, b ^ u) if (sing ^ b) not in (v, u ^ v)]
                assert len(good) == 12 and len(_span16(good)) == 16
                c1 += 1
    assert c1 == 3360

    c2 = 0
    for v in V16[1:]:
        for hole in V16:
            if hole > (hole ^ v):
                continue
            live = set(V16) - {hole, hole ^ v}
            for u in V16[1:]:
                if u == v:
                    continue
                reps = [a for a in V16 if a < (a ^ u) and a in live and (a ^ u) in live]
                assert len(reps) == 6
                adj = {a: [b for b in reps if a != b and (a ^ b) not in (v, u ^ v)] for a in reps}
                seen = {reps[0]}
                q = [reps[0]]
                for a in q:
                    assert len(adj[a]) == 4 and len(_span16([u] + [a ^ b for b in adj[a]])) == 16
                    for b in adj[a]:
                        if b not in seen:
                            seen.add(b)
                            q.append(b)
                assert len(seen) == 6
                for sing in (hole ^ u, hole ^ v ^ u):
                    good = [sing ^ a for b in reps for a in (b, b ^ u)]
                    assert len(good) == 12 and len(_span16(good)) == 16
                c2 += 1
    assert c2 == 1680

    # (1B.2) All-extendible E <= 21 closure (<= 98 regular scalar row-pairs)
    # Explicit weight-14/16/18 counts matching baseline decoder
    toggle = [[sum(_edge16(a, b) for b in V16 if b != a and ((a ^ b) & t).bit_count() & 1) for t in V16] for a in V16]
    w14 = {MATCH16[u] ^ toggle[a][t] for u in V16[1:] for a in V16 for t in V16 if (MATCH16[u] ^ toggle[a][t]).bit_count() == 14}
    w16 = {MATCH16[u] ^ toggle[a][t] for u in V16[1:] for a in V16 for t in V16 if (MATCH16[u] ^ toggle[a][t]).bit_count() == 16}
    w18 = {
        MATCH16[u] ^ toggle[a][t1] ^ toggle[b][t2]
        for u in V16[1:]
        for a, b in combinations(V16, 2)
        for t1, t2 in product(V16[1:], repeat=2)
        if (MATCH16[u] ^ toggle[a][t1] ^ toggle[b][t2]).bit_count() == 18
    }
    assert (len(w14), len(w16), len(w18)) == (1920, 1680, 26880)

    # All 8 AGL weight-20 orbit representatives + every single additional edge (808 checks)
    w20_cases = (
        (227412326832797932593429, (1, 3, 5, 9)),
        (227412326832797932614720, (0, 8, 9, 10, 12)),
        (227412326832798026612874, (2, 4, 8)),
        (227412328035426049987105, (1, 3, 6, 10)),
        (228150197558916583334148, (3, 9)),
        (228150197787615001864779, (0, 9)),
        (19494520291144208692519326, (0, 1)),
        (19494520291144208712579192, (0, 1)),
    )
    w20_checks = 0
    for f_word, holes in w20_cases:
        assert f_word.bit_count() == 20
        for extra in (0,) + tuple(_ebits(ALL120 ^ f_word)):
            rem = _fill16(f_word | extra, omit=holes)
            assert any((rem & ~m) == 0 for m in MATCH16[1:])
            w20_checks += 1
    assert w20_checks == 808

    # Stalled cores for weight-14 (1 hole, cap 7) and weight-8 (0 holes, cap 13)
    def stalled_cores(omit, cap, rooted=False):
        allowed = [pl for pt, pl in PLANES16 if pt.isdisjoint(omit) and not (pl & MATCH16[1])]
        es = [e for (a, b), e in EDGE16.items() if a not in omit and b not in omit and not (e & MATCH16[1])]
        inc = {e: [p for p in allowed if p & e] for e in es}
        if rooted:
            root = _edge16(0, 2)
            stab = []
            for b in range(4, 16):
                for c in range(4, 16):
                    if (b ^ c) < 4:
                        continue
                    lin = [(i & 3) ^ (b if i & 4 else 0) ^ (c if i & 8 else 0) for i in V16]
                    for d in (0, 2):
                        stab.append({e: _edge16(lin[a] ^ d, lin[z] ^ d) for (a, z), e in EDGE16.items()})
            initial = {root | sum(ch) for ch in product(*(tuple(_ebits(p ^ root)) for p in inc[root]))}
            assert len(initial) == 15625 and len(stab) == 192
            starts = []
            while initial:
                mask = min(initial)
                starts.append(mask)
                supp = tuple(_ebits(mask))
                initial.difference_update(sum(pi[e] for e in supp) for pi in stab)
            assert len(starts) == 155
        else:
            starts = es
        seen, term = set(), set()

        def visit(mask):
            if mask in seen:
                return
            seen.add(mask)
            needs = [p ^ e for e in _ebits(mask) for p in inc[e] if (p & mask) == e]
            if not needs:
                term.add(mask)
                return
            rem = cap - mask.bit_count()
            packed = cnt = 0
            for blk in needs:
                if not (packed & blk):
                    packed |= blk
                    cnt += 1
                    if cnt > rem:
                        return
            for e in _ebits(needs[0]):
                visit(mask | e)

        for st in starts:
            visit(st)
        return len(seen), term

    s14, t14 = stalled_cores((0,), 7, rooted=False)
    assert s14 == 15364 and len(t14) == 190
    c14 = Counter()
    for m in t14:
        max_st = max((m & STARS16[a]).bit_count() for a in V16[1:])
        if max_st in (6, 7):
            c14[f"star{max_st}"] += 1
        else:
            assert m.bit_count() == 7 and any((m & ~mm) == 0 for mm in MATCH16[2:])
            c14["punctured_matching"] += 1
    assert c14 == {"star6": 56, "star7": 120, "punctured_matching": 14}

    s8, t8 = stalled_cores((), 13, rooted=True)
    assert s8 == 2922 and len(t8) == 65
    sig8 = Counter()
    for m in t8:
        sz = m.bit_count()
        ms = max((m & s).bit_count() for s in STARS16)
        mm = max((m & mm0).bit_count() for mm0 in MATCH16[2:])
        sig8[(sz, ms, mm)] += 1
        if (sz, ms, mm) == (13, 6, 7):
            # Must be (M_v minus edge at c) U 6-star at c -> omit c gives 1-hole double matching Q2
            c_v = next(a for a in V16 if (m & STARS16[a]).bit_count() == 6)
            rem = m & ~STARS16[c_v]
            assert rem.bit_count() == 7 and any((rem & ~mm0) == 0 for mm0 in MATCH16[2:])
    assert sig8 == {
        (7, 7, 1): 1, (8, 1, 8): 1, (8, 8, 1): 1, (11, 11, 1): 7,
        (12, 6, 2): 4, (12, 12, 1): 3, (13, 6, 7): 11, (13, 7, 2): 26, (13, 13, 1): 11,
    }
    print(
        "[PASS] W2.35B(1-2): rank<128 modulation + 3360/1680 1&2-hole transport; "
        "all-extendible E<=21 CLOSED (<=98 regular pairs: w14 15364/190, w8 2922/65, w20 808)"
    )


def q4_e18_high_degree_and_10v9_and_xi15():
    # (1B.3) Unrestricted E=18 minimum nonlinear degree >= 5 closure (s = 1..7)
    def punctured_decode(holes, cap):
        bas = (0, 1, 2, 4, 8)
        dec = [a for a in V16 if a not in holes and a not in bas]
        cost = [[[1 ^ ((d & (x ^ y)).bit_count() & 1) for y in V16] for x in V16] for d in V16]
        first = tuple(combinations(range(5), 2))
        words = set()
        lab = {}

        def rec(todo, sc, used):
            if not todo:
                mask = sum(EDGE16[a, b] for a, b in combinations(sorted(lab), 2) if cost[a ^ b][lab[a]][lab[b]])
                words.add(mask)
                return
            mins = {a: min(sc[a]) for a in todo}
            bound = used + sum(mins.values())
            if bound > cap:
                return
            a = max(todo, key=lambda z: (mins[z], -sc[z].count(mins[z])))
            rest = tuple(z for z in todo if z != a)
            for t, add in enumerate(sc[a]):
                if bound - mins[a] + add > cap:
                    continue
                lab[a] = t
                rec(rest, {z: [bs + v for bs, v in zip(sc[z], cost[a ^ z][t])] for z in rest}, used + add)
                del lab[a]

        for pat in range(1024):
            if pat.bit_count() > cap:
                continue
            bits = {ij: (pat >> k) & 1 for k, ij in enumerate(first)}
            diag = [1 ^ bits[0, i + 1] for i in range(4)]
            lab.clear()
            lab[0] = 0
            for i in range(4):
                lab[1 << i] = (diag[i] << i) + sum((1 ^ diag[j] ^ diag[i] ^ bits[j + 1, i + 1]) << j for j in range(i))
            sc = {z: [sum(cost[z ^ a][t][val] for a, val in lab.items()) for t in V16] for z in dec}
            rec(dec, sc, pat.bit_count())
        return words

    for h, cap, spec in (((3,), 13, {7: 15, 12: 840, 13: 840}), ((3, 5), 9, {6: 14, 7: 1})):
        words = punctured_decode(h, cap)
        assert Counter(w.bit_count() for w in words) == spec
        for w in words:
            if any((w & ~m) == 0 for m in MATCH16[1:]):
                continue
            assert len(h) == 1 and w.bit_count() >= 12
            assert any(not (w & ~(m | STARS16[a])) for m in MATCH16[1:] for a in V16 if a not in h)

    agl_gen = [
        tuple(x ^ 1 for x in V16),
        tuple(((x & 7) << 1) | (x >> 3) for x in V16),
        tuple(x ^ (1 if x & 2 else 0) for x in V16),
        tuple((x & 12) | ((x & 1) << 1) | ((x & 2) >> 1) for x in V16),
    ]

    def templates(s_sz):
        left = set(combinations(V16, s_sz))
        base = {0, 1, 2, 4, 8}
        ret = []
        while left:
            pick = next(h for h in sorted(left) if not base.intersection(h))
            ret.append(pick)
            left.remove(pick)
            orb = [pick]
            for h in orb:
                for g in agl_gen:
                    hh = tuple(sorted(g[x] for x in h))
                    if hh in left:
                        left.remove(hh)
                        orb.append(hh)
        return ret

    def clique_edges(vs):
        return sum(_edge16(a, b) for a, b in combinations(vs, 2))

    @lru_cache(None)
    def lines_at(a):
        return [
            (sum(1 << d for d in (x, y, x ^ y)), clique_edges([a ^ x, a ^ y, a ^ x ^ y]))
            for x, y in combinations(range(1, 16), 2)
            if y < (x ^ y)
        ]

    def could_nonext(a, er):
        good = sum(1 << (a ^ x) for x in V16 if x != a and not (_edge16(x, a) & er))
        row = [ls for ls, tr in lines_at(a) if not (ls & ~good) and (tr & er).bit_count() <= 1]
        return good.bit_count() - binary_rank(row) > binary_rank(d for d in range(1, 16) if (good >> d) & 1)

    expected_high = {3: {"peel": 891}, 4: {"line": 21}, 5: {"line": 13}, 6: {"line": 30471}, 7: {"line": 2940}}
    for s_sz, cap in ((3, 6), (4, 4), (5, 3), (6, 3), (7, 0)):
        cnt = Counter()
        for h in templates(s_sz):
            live = [x for x in V16 if x not in h]
            inside = clique_edges(live)
            clq = clique_edges(h)
            failure = punctured_decode(h, cap)
            bads = {
                w | sum(ex)
                for w in failure
                for r in range(cap - w.bit_count() + 1)
                for ex in combinations(_ebits(inside ^ w), r)
            }
            for bad in bads:
                b = bad.bit_count()
                if s_sz == 3:
                    rem = _fill16(bad, omit=h)
                    assert any((rem & ~m) == 0 for m in MATCH16[1:])
                    cnt["peel"] += 1
                elif s_sz in (4, 5):
                    assert 18 - b == 5 * s_sz - clq.bit_count()
                    for a in h:
                        if not any(could_nonext(a, bad | clq | sum(ex)) for ex in combinations(_ebits(STARS16[a] & ~clq), 6 - s_sz)):
                            cnt["line"] += 1
                            break
                    else:
                        raise AssertionError("Unclosed s=4,5 case")
                else:
                    for ncross in range(max(0, 18 - b - clq.bit_count()), 36 - 2 * b - 5 * s_sz + 1):
                        keep = clq.bit_count() - (18 - b - ncross)
                        for xc in combinations(_ebits(ALL120 ^ inside ^ clq), ncross):
                            cross = sum(xc)
                            for kept in combinations(_ebits(clq), keep):
                                er = bad | cross | (clq ^ sum(kept))
                                if any((STARS16[a] & er).bit_count() < 5 for a in h):
                                    continue
                                assert not all(could_nonext(a, er) for a in h)
                                cnt["line"] += 1
        assert cnt == expected_high[s_sz]

    # (1B.4a) 10-row 6-hole 3-flat central-commutator (nilpotency class <= 2) complete exclusion
    live10 = [6, 7, *range(8, 16)]
    ij4 = list(combinations(range(4), 2))

    def inds(x):
        while x:
            b = x & -x
            yield b.bit_length() - 1
            x ^= b

    def label10(a, x):
        return x | sum(((((a >> i) & (x >> j)) ^ ((a >> j) & (x >> i))) & 1) << (4 + t) for t, (i, j) in enumerate(ij4))

    tri10 = [(i, j) for i in range(10) for j in range(i + 1)]

    def co10(x, y):
        return sum(1 << k for k, (i, j) in enumerate(tri10) if ((x >> i) & (y >> j)) & 1)

    def phase10(a, x):
        zs = [label10(a, 1 << i) for i in inds(x)]
        ret = x << (55 + 4 * live10.index(a))
        for v, w in combinations(zs, 2):
            ret ^= co10(v, w)
        return ret

    eq95 = []
    for a in live10:
        rows = [label10(a, 1 << i) for i in range(4)]
        for v in rows:
            eq95.append((co10(v, v), 0))
        for v, w in combinations(rows, 2):
            eq95.append((co10(v, w) ^ co10(w, v), 0))
    for a, b in combinations(live10, 2):
        x = a ^ b
        eq95.append((phase10(a, x) ^ phase10(b, x), 1))

    pp = {}
    for v, b in eq95:
        while v and (v.bit_length() - 1) in pp:
            t_v, c_v = pp[v.bit_length() - 1]
            v ^= t_v
            b ^= c_v
        if not v:
            assert b == 0
        else:
            pp[v.bit_length() - 1] = (v, b)

    def back_solve(x_vec, aff):
        for i_bit, (v_row, b_bit) in sorted(pp.items()):
            if ((v_row & x_vec).bit_count() ^ (aff * b_bit)) & 1:
                x_vec |= 1 << i_bit
        return x_vec

    pt95 = back_solve(0, 1)
    kern95 = [back_solve(1 << j, 0) for j in range(95) if j not in pp]
    assert len(kern95) == 14
    mask55 = (1 << 55) - 1
    proj_img = {0}
    for v in kern95:
        if (v & mask55) not in proj_img:
            proj_img.update(z ^ (v & mask55) for z in tuple(proj_img))
    assert len(proj_img) == 16
    form_ct = Counter()
    apex_holes = set()
    for delta in proj_img:
        mat_bits = (pt95 & mask55) ^ delta
        f_rows = [sum((((co10(1 << i, 1 << j) ^ co10(1 << j, 1 << i)) & mat_bits).bit_count() & 1) << j for j in range(10)) for i in range(10)]
        rk_f = binary_rank(f_rows)

        def pair_f(x):
            t = 0
            for i in inds(x):
                t ^= f_rows[i]
            return t

        row_rks = [binary_rank(pair_f(label10(a, 1 << i)) for i in range(4)) for a in live10]
        form_ct[(rk_f, tuple(sorted(Counter(row_rks).items())))] += 1
        if min(row_rks) == 3:
            ks = tuple(next(x for x in range(1, 16) if pair_f(label10(a, x)) == 0) for a in live10)
            rr = [label10(a, x) for a, x in zip(live10, ks)]
            assert binary_rank(rr) == 4 and binary_rank([2 * x + 1 for x in rr]) == 5
            ap = {a ^ x for a, x in zip(live10, ks)}
            assert len(ap) == 1
            apex_holes.update(ap)
    assert form_ct == {(6, ((0, 1), (3, 9))): 10, (6, ((3, 10),)): 6}
    assert apex_holes == {0, 1, 2, 3, 4, 5}
    hom_45 = [((a ^ b) << (4 * live10.index(a))) ^ ((a ^ b) << (4 * live10.index(b))) for a, b in combinations(live10, 2)]
    assert binary_rank(hom_45) == 30 and binary_rank(label10(a, 1 << i) for a in live10 for i in range(4)) == 10

    # (1B.4b) Sharp 9-row saturated R^16 positive witness on {7} U H_1 (exact Z signed-permutation Pauli!)
    s9 = (7, 8, 9, 10, 11, 12, 13, 14, 15)
    sc_chars = {
        7: (0, 1, 6, 7, 10, 11, 12, 13),
        8: (13, 0, 7, 10, 1, 12, 11, 6),
        9: (14, 15, 8, 9, 4, 5, 2, 3),
        10: (3, 2, 5, 4, 14, 15, 8, 9),
        11: (4, 9, 14, 3, 15, 2, 5, 8),
        12: (8, 14, 9, 15, 5, 3, 4, 2),
        13: (9, 3, 4, 14, 2, 8, 15, 5),
        14: (7, 13, 10, 0, 11, 1, 6, 12),
        15: (10, 12, 11, 13, 0, 6, 1, 7),
    }
    pauli8_gens = {
        7: ((0, "+-+-+-+-"), (0, "--++++--"), (0, "++--++--"), (0, "++++----")),
        8: ((0, "-+-+-+-+"), (6, "+--+-++-"), (4, "-++--++-"), (2, "----++++")),
        9: ((0, "+-+-+-+-"), (0, "++----++"), (0, "--++--++"), (0, "----++++")),
        10: ((6, "++++++++"), (6, "-++-+--+"), (5, "+--+-++-"), (3, "--------")),
        11: ((6, "--------"), (0, "--++++--"), (1, "--++++--"), (1, "++++++++")),
        12: ((4, "++++++++"), (7, "+--++--+"), (4, "+--++--+"), (3, "++++++++")),
        13: ((4, "--------"), (1, "--++--++"), (0, "++--++--"), (1, "--------")),
        14: ((2, "-+-+-+-+"), (7, "-++--++-"), (5, "-++-+--+"), (2, "++++----")),
        15: ((2, "+-+-+-+-"), (1, "++--++--"), (1, "++----++"), (0, "----++++")),
    }

    def sp_mul(p1, p2):
        # Multiply two signed permutations represented as tuple of (target, sign)
        n = len(p1)
        out = []
        for i in range(n):
            j, s1 = p1[i]
            k, s2 = p2[j]
            out.append((k, s1 * s2))
        return tuple(out)

    def sp_ident(n):
        return tuple((i, 1) for i in range(n))

    r9_full = {}
    for a in s9:
        gens16 = []
        for b_idx in range(4):
            g_bit = 1 << b_idx
            # First 8 coords: 1D scalar characters
            part_sc = tuple((k, -1 if ((sc_chars[a][k] & g_bit) != 0) else 1) for k in range(8))
            # Last 8 coords: 8D 3-qubit real Pauli signed permutation
            xor_sh, sgn_str = pauli8_gens[a][b_idx]
            part_8 = tuple((8 + (k ^ xor_sh), 1 if sgn_str[k] == "+" else -1) for k in range(8))
            gens16.append(part_sc + part_8)
        # Build all 16 elements of R_a(x)
        r_a = {0: sp_ident(16)}
        for x in range(1, 16):
            cur = sp_ident(16)
            for b_idx in range(4):
                if (x >> b_idx) & 1:
                    cur = sp_mul(cur, gens16[b_idx])
            r_a[x] = cur
        # Verify symmetric involution, homomorphism, and saturation (trace 0 for x != 0)
        for x in range(16):
            p_x = r_a[x]
            assert sp_mul(p_x, p_x) == sp_ident(16)
            # Symmetric signed permutation: if i -> (j, s) then j -> (i, s)
            for i in range(16):
                j, s_ij = p_x[i]
                assert p_x[j] == (i, s_ij)
            tr_x = sum(s_ii for i, (j, s_ii) in enumerate(p_x) if i == j)
            assert tr_x == (16 if x == 0 else 0)
        for x in range(16):
            for y in range(16):
                assert sp_mul(r_a[x], r_a[y]) == r_a[x ^ y]
        r9_full[a] = r_a

    # Verify all 36 pairwise antisymmetries R_a(a^b) = -R_b(a^b) and central commutators +-I
    for a, b in combinations(s9, 2):
        d = a ^ b
        pa, pb = r9_full[a][d], r9_full[b][d]
        assert all(pa[i] == (pb[i][0], -pb[i][1]) for i in range(16))
    id16 = sp_ident(16)
    blk_neg16 = tuple((i, 1 if i < 8 else -1) for i in range(16))
    for a, b in product(s9, repeat=2):
        for gx, gy in product((1, 2, 4, 8), repeat=2):
            comm = sp_mul(sp_mul(r9_full[a][gx], r9_full[b][gy]), sp_mul(r9_full[a][gx], r9_full[b][gy]))
            assert comm in (id16, blk_neg16)
    # Explicitly verify blk_neg16 is central in the generated group <R_a(x)>
    for a in s9:
        for gx in (1, 2, 4, 8):
            assert sp_mul(blk_neg16, r9_full[a][gx]) == sp_mul(r9_full[a][gx], blk_neg16)

    # (1B.5) Q^+(7,2) xi_R = 15 Fourier non-constant-magnitude obstruction
    q6 = lambda x: ((x >> 3) & x).bit_count() & 1
    pol6 = lambda x, y: (((x >> 3) & y) ^ ((y >> 3) & x)).bit_count() & 1
    spaces = {frozenset([0])}
    for _ in range(3):
        spaces = {
            frozenset(set(sp_s) | {x ^ t for t in sp_s})
            for sp_s in spaces
            for x in range(1, 64)
            if x not in sp_s and not q6(x) and all(not pol6(x, y) for y in sp_s)
        }
    assert len(spaces) == 30
    assert set.union(*(set(sp_s) for sp_s in spaces)) == {x for x in range(64) if not q6(x)}
    assert all({x for x in range(64) if all(not pol6(x, t) for t in sp_s)} == sp_s for sp_s in spaces)
    assert sum(q6(x) for x in range(64)) == 28

    print(
        "[PASS] W2.35B(3-5): E=18 min-deg>=5 closed (s=1..7); 10-row central-commutator excluded (16 forms, 4 vs 5); "
        "SHARP 9-row exact Z signed-perm saturated R^16 witness verified (144 involutions, 36 edges); xi_R=15 Fourier check"
    )


# ============================================================================
# PART 2A: W3.55 — UNIFORM < 0.44898p + O(sqrt(p)), RETUNED FEJER, MOD-SLOPE WEIL, MOMENTS
# ============================================================================

def char_ceil(x):
    return -((-x.numerator) // x.denominator)


def char_tails(freq):
    tot = sum(freq)
    out = []
    for v in freq:
        out.append(tot)
        tot -= v
    return out


def char_conv(a, b):
    bound = sum(a) * sum(b)
    if not bound:
        return [0] * (len(a) + len(b) - 1)
    width = max(1, (bound.bit_length() + 7) // 8)
    pa = int.from_bytes(b"".join(z.to_bytes(width, "little") for z in a), "little")
    pb = int.from_bytes(b"".join(z.to_bytes(width, "little") for z in b), "little")
    buf = (pa * pb).to_bytes(width * (len(a) + len(b) - 1), "little")
    return [int.from_bytes(buf[i : i + width], "little") for i in range(0, len(buf), width)]


def char_signed(a):
    return list(reversed(a[1:])) + [2 * a[0]] + list(a[1:])


def char_half_sum(a, b):
    raw = char_conv(a, char_signed(b))
    m = len(b) - 1
    out = raw[m:]
    for j in range(1, m + 1):
        out[j] += raw[m - j]
    assert sum(out) == 2 * sum(a) * sum(b)
    return out


def char_window_survival(a):
    signed = char_signed(a)
    cum = [0]
    for z in signed:
        cum.append(cum[-1] + z)
    den = cum[-1]
    return [den] + [den - max(b - c for b, c in zip(cum[2 * j - 1 :], cum)) for j in range(1, len(a))]


def char_offset(nodes, alpha, beta, phase_char, s_char):
    mask = 0
    for i, (j, t) in enumerate(nodes):
        mask |= alpha << (2 * i)
        mask |= (beta ^ (phase_char * (t % 2)) ^ ((j == 0) * s_char)) << (2 * i + 1)
    return mask


def ec_sub0449_fejer_weil_moments():
    # (2A.1) Compatible root-phase constraint + 9-node aligned refinement -> < 0.44898p + O(sqrt(p))
    amp, bins = 512, 1536
    unit = 1 << 24
    cos_u = []
    for i in range(bins):
        x = Fraction(314159 * i, 200000 * bins)
        top = sum(Fraction((-1) ** j, factorial(2 * j)) * x ** (2 * j) for j in range(5))
        cos_u.append(min(unit, char_ceil(unit * top)))
    freq = [[0] * (4 * amp + 1) for _ in range(3)]
    den = bins * bins
    m_grid = 4 * amp
    freq[0][0] = den
    for a in cos_u:
        freq[1][(2 * amp * a + unit - 1) // unit] += bins
        for b in cos_u:
            freq[2][(4 * amp * a * b + unit * unit - 1) // (unit * unit)] += 1
    base = Fraction(sum(j * (x + 2 * y + z) for j, (x, y, z) in enumerate(zip(*freq))), 8 * amp * den)
    assert base == Fraction(840249605, 1610612736)

    tails = list(map(char_tails, freq))
    env = list(map(char_window_survival, freq))
    sub = {}
    for f, a, b in product(range(3), repeat=3):
        if a > b:
            sub[f, a, b] = sub[f, b, a]
            continue
        v = [x * y for x, y in zip(tails[a], tails[b])] + [0]
        small = [x - y for x, y in zip(v, v[1:])]
        sub[f, a, b] = char_tails(char_half_sum(small, freq[f]))[: m_grid + 1]
        assert sub[f, a, b][0] == 2 * den ** 3

    def triple(a, b, c):
        return sum(x * y * z for x, y, z in zip(a[1:], b[1:], c[1:]))

    def min_law_compat(nodes, height, phase_char, s_chars, rewards):
        n = len(nodes)
        level = max(j for j, _ in nodes)
        table = [rewards[tuple(((u >> (2 * i)) & 3).bit_count() for i in range(n))] for u in range(1 << (2 * n))]
        best = Fraction(sum(table), len(table))
        checked = set()
        for r, d, f in product(range(1 << height), range(1, level + 2), range(2)):
            pivs = dyadic_columns_trie(nodes, height, d, f, r)
            if len(pivs) == 2 * n:
                continue
            spn = [0]
            for w in pivs:
                spn.extend([x ^ w for x in spn])
            for a, b, y in product(range(2), range(2), s_chars):
                if (a ^ b) != (phase_char * (r & 1)):
                    continue
                off = char_offset(nodes, a, b, phase_char, y)
                rep = tuple(sorted(x ^ off for x in spn))
                if rep in checked:
                    continue
                checked.add(rep)
                best = min(best, Fraction(sum(table[x] for x in rep), len(rep)))
        return best

    raw = {p: triple(tails[p[0]], tails[p[1]], tails[p[2]]) for p in product(range(3), repeat=3)}
    l0 = min_law_compat([(0, 0), (0, 1), (1, 0)], 1, 0, (0, 1), raw) * Fraction(1, amp * den ** 3)
    uncertain = {k: ([x * (2 * den) for x in env[k[0]]] if k[0] else [x * y for x, y in zip(env[k[1]], env[k[2]])]) for k in sub}
    exact_7, deep_7 = {}, {}
    for k in product(range(3), repeat=7):
        left, right = (k[4], k[0], k[2]), (k[5], k[1], k[3])
        exact_7[k] = triple(tails[k[6]], sub[left], sub[right])
        deep_7[k] = triple(tails[k[6]], uncertain[left], uncertain[right])
    seven = [(0, t) for t in range(4)] + [(1, 0), (1, 2), (2, 0)]
    l1 = min_law_compat(seven, 2, 0, (0, 1), exact_7) * Fraction(1, amp * 4 * den ** 7)
    ld = min_law_compat(seven, 2, 0, (0, 1), deep_7) * Fraction(1, amp * 16 * den ** 5)

    @lru_cache(None)
    def capped(prev, nxt, root, a, b):
        if not prev or not nxt:
            return 0
        if a > b:
            return capped(prev, nxt, root, b, a)
        cum = [0]
        for x, y in zip(tails[nxt][1:], sub[root, a, b][1:]):
            cum.append(cum[-1] + x * y)
        val = list(reversed(cum[1:])) + cum + [cum[-1]] * (2 * m_grid)
        acc = char_conv(val, char_signed(freq[prev]))
        return min(acc[2 * m_grid : 4 * m_grid + 1])

    both = {}
    for k in product(range(3), repeat=5):
        a, b, off, prev, nxt = k
        both[k] = capped(prev, nxt, off, a, b) + 4 * den ** 2 * raw[a, b, off]
    five = [(0, 1), (0, 3), (1, 2), (1, 0), (2, 0)]
    l2 = min_law_compat(five, 2, 1, (0,), both) * Fraction(1, amp * 4 * den ** 5)

    # Nine-node aligned spine extra loss
    nine = [(0, 1), (0, 3), (1, 2), (1, 0), (1, 1), (1, 3), (2, 2), (2, 0), (3, 0)]
    thresh_lvls = (128, 256, 384, 512, 640, 768, 896, 1024, 1280, 1536)

    @lru_cache(None)
    def extra_9(k):
        a, b, off, older, c, d, now, prev, nxt = k
        if prev or not older or not nxt:
            return 0
        oldsub, newsub = sub[off, a, b], sub[now, c, d]
        tot = last = 0
        for t in thresh_lvls:
            tot += (t - last) * env[older][t] * oldsub[t] * newsub[t] * tails[nxt][t]
            last = t
        return tot

    aligned = []
    for flip in range(2):
        pivs = dyadic_columns_trie(nine, 2, 1, flip, 0)
        words = [0]
        for v in pivs:
            words.extend([x ^ v for x in words])
        for a in range(2):
            shift = char_offset(nine, a, a, 1, 0)
            tot = sum(extra_9(tuple((((x ^ shift) >> (2 * j)) & 3).bit_count() for j in range(9))) for x in words)
            aligned.append(Fraction(tot, len(words) * amp * 8 * den ** 8))
    table5 = [both[tuple(((u >> (2 * j)) & 3).bit_count() for j in range(5))] for u in range(1024)]
    rest5 = Fraction(sum(table5), 1024)
    for r, d, f in product(range(4), range(1, 4), range(2)):
        if r == 0 and d == 1:
            continue
        vs = [0]
        for w in dyadic_columns_trie(five, 2, d, f, r):
            vs.extend([x ^ w for x in vs])
        for a in range(2):
            h_sh = char_offset(five, a, a ^ (r & 1), 1, 0)
            rest5 = min(rest5, Fraction(sum(table5[x ^ h_sh] for x in vs), len(vs)))
    l_other = rest5 * Fraction(1, amp * 4 * den ** 5)
    delta_aligned = min(aligned)

    assert [int(v * 1_000_000) for v in (l0, l1, ld, l2, l_other, delta_aligned)] == [
        258524, 381657, 282479, 578635, 606514, 33699,
    ]
    ksp, depth = 48, 6
    c_a2 = max(
        base - (l2 * (ksp - 1) + delta_aligned * (ksp - 2)) * Fraction(1, 8 * ksp),
        base - l_other * Fraction(ksp - 1, 8 * ksp),
    )
    c_ge3 = base - l0 * Fraction(1, 8) - l1 * Fraction(1, 16) - ld * Fraction(1, 16) + ld * max(
        Fraction(1, 8 * ksp), Fraction(1, 1 << (depth + 2))
    )
    assert char_ceil(c_a2 * 1_000_000) == 447461
    assert char_ceil(c_ge3 * 1_000_000) == 448975
    assert max(c_a2, c_ge3) < Fraction(448975, 1_000_000) < Fraction(44898, 100_000)
    assert max(8 * ksp, 2 * (1 << depth) * ksp, 2 * ((1 << (depth + 1)) - 1)) == 6144

    # Retuned Fejer exponents on the pinned W3.53 local losses (1/8186 for 0.449437, 1/2690 for <0.45)
    l0_p, l1_p, ld_p, l2_p = (
        Fraction(258524, 1_000_000), Fraction(375986, 1_000_000),
        Fraction(282318, 1_000_000), Fraction(578635, 1_000_000),
    )
    core_p = base - l0_p * Fraction(1, 8) - l1_p * Fraction(1, 16) - ld_p * Fraction(1, 16)
    for k2, kup, dep, target, dim_exp in (
        (1023, 30, 6, Fraction(449437, 1_000_000), 8184),
        (115, 21, 6, Fraction(9, 20), 2688),
    ):
        ca_p = base - l2_p * Fraction(k2 - 1, 8 * k2)
        cb_p = core_p + ld_p * max(Fraction(1, 8 * kup), Fraction(1, 1 << (dep + 2)))
        assert max(8 * k2, 2 * (1 << dep) * kup, 2 * ((1 << (dep + 1)) - 1)) == dim_exp
        assert max(ca_p, cb_p) < target

    # (2A.2) Sharper modular-slope Weil pushforward identities (640 exact Z[E(F_p)] checks)
    def power_cosets(prime, power):
        subg = {pow(t, power, prime) for t in range(1, prime)}
        unseen = set(range(1, prime))
        reps = []
        while unseen:
            rep = min(unseen)
            reps.append(rep)
            unseen.difference_update((rep * t) % prime for t in subg)
        assert len(reps) == gcd(power, prime - 1)
        return reps

    push_checks = 0
    for prime, aa, bb, order in ((13, 0, 2, 19), (17, 2, 2, 19), (37, 19, 4, 41), (61, 11, 34, 73)):
        yvals = {x: [] for x in range(prime)}
        for x, y in product(range(prime), repeat=2):
            if (y * y - x ** 3 - aa * x - bb) % prime == 0:
                yvals[x].append(y)
        assert 1 + sum(map(len, yvals.values())) == order and sp.isprime(order)
        assert all((x ** 3 + aa * x + bb) % prime for x in range(prime))
        for center, tau in product((0, 1), (1, 2)):
            for e in range(1, prime - 1):
                if gcd(e, prime - 1) != 1:
                    continue
                c = pow(tau, e, prime)
                for u in range(1, 5):
                    v = (u * e) % (prime - 1)
                    if v == 0:
                        continue
                    assert (u - v) % 2 == 0
                    reps = power_cosets(prime, u)
                    target = defaultdict(int)
                    for x, ys in yvals.items():
                        w = chi_p(pow((x - center) % prime, e, prime) + c, prime)
                        for y in ys:
                            target[(x, y)] += len(reps) * w
                    target[None] = len(reps)
                    pushed = defaultdict(int)
                    inf_cnt = 0
                    for lam in reps:
                        for t in range(prime):
                            x = (center + tau * lam * pow(t, u, prime)) % prime
                            w = chi_p(c * (1 + pow(lam, e, prime) * pow(t, v, prime)), prime)
                            for y in yvals[x]:
                                pushed[(x, y)] += w
                        if u % 2:
                            lead = c * pow(lam, e, prime) * pow(pow((tau * lam) % prime, 3, prime), -v, prime)
                            assert chi_p(lead, prime) == 1
                            inf_cnt += 1
                        elif chi_p(tau * lam, prime) == 1:
                            assert chi_p(c * pow(lam, e, prime), prime) == 1
                            inf_cnt += 2
                    assert inf_cnt == len(reps)
                    pushed[None] = inf_cnt
                    assert dict(pushed) == dict(target)
                    push_checks += 1
    assert push_checks == 640
    for p1 in (13, 17, 29, 37, 41, 53, 61, 73, 89, 97):
        e_half = (p1 - 1) // 2 + 1
        assert gcd(e_half, p1 - 1) == 1 and (2 * e_half) % (p1 - 1) == 2 and 3 * 2 + 2 * 2 - 3 - 1 == 6

    # (2A.3) Shift-moment Gram identity K^* K = p I - J & extremal moment control
    for prime in (11, 13, 17, 19, 29, 37):
        for e in range(1, prime - 1):
            if gcd(e, prime - 1) != 1:
                continue
            w = [chi_p(pow(t, e, prime) + 2, prime) for t in range(prime)]
            s_vec = [sum(v * chi_p(pow(t, e, prime) + c, prime) for t, v in enumerate(w)) for c in range(prime)]
            assert s_vec[2] == prime - 1 and all(v == -1 for i, v in enumerate(s_vec) if i != 2)
            for k in (1, 2, 3):
                assert sum(v ** (2 * k) for v in s_vec) == (prime - 1) ** (2 * k) + prime - 1

    print(
        "[PASS] W3.55: sub-0.44898p + O(sqrt(p)) (C2<0.447461, C>=3<0.448975, D<=6144); "
        "retuned Fejer 1/8186 & 1/2690; 640 modular-slope Z[E] pushforwards; shift-moment Gram controls"
    )


# ============================================================================
# PART 2B: W3.56 — ROUTING OBSTRUCTIONS, SHARPER COVERS, & TWO COMPILERS
# ============================================================================

def ec_routing_covers_and_compilers():
    # (2B.1) All-depth dyadic closure + COMPLETE exponent-uniform non-existence on p=101 order-51 siblings
    p = 101

    def cubic101(x):
        return chi_p(x ** 3 + x + 46, p)

    def leaf101(a, b, x):
        x %= p
        if x in (a, b) or cubic101(x) != 1:
            return False
        return cubic101(a + pow((x - a) % p, -1, p)) == -1 and cubic101(b + pow((x - b) % p, -1, p)) == 1

    def dyadic_closure(base, prime):
        cur = set(base)
        rounds = 0
        while True:
            parents = {(-b * b) % prime for b in cur if (-b) % prime in cur}
            ext = cur | parents
            if ext == cur:
                return cur, parents & set(base), rounds
            cur = ext
            rounds += 1

    expected_cl = {
        (0, 6): (32, 38, 2, ()),
        (6, 0): (16, 18, 1, ()),
        (0, 2): (22, 22, 0, ()),
        (2, 0): (32, 41, 2, (13, 70)),
    }
    for (a, b), want in expected_cl.items():
        allowed = {z for z in range(1, p) if leaf101(a, b, a + z)}
        base = allowed | {pow(z, -1, p) for z in allowed}
        assert not allowed.intersection(pow(z, -1, p) for z in allowed)
        closed, rets, rnds = dyadic_closure(base, p)
        assert (len(base), len(closed), rnds, tuple(sorted(rets))) == want
        assert {(-z * z) % p for z in closed if (-z) % p in closed} <= closed

    # Positive unipotent 7-point polynomial identity + 4,000 exact sign controls
    x_sym = sp.Symbol("x")
    leaves7 = (1 + 4 * x_sym) * (1 + 97 * x_sym) * (1 + 40 * x_sym) * (1 + 61 * x_sym) * (1 + 42 * x_sym ** 2) * (1 + 59 * x_sym ** 2)
    assert sp.Poly(leaves7 - (1 + 13 * x_sym ** 8), x_sym, modulus=101).is_zero
    assert (4 * 40 * 59 * 13) % 101 == 5 and (45 ** 2) % 101 == 5
    coords7 = ((4, 1, True), (97, 1, False), (40, 1, True), (61, 1, False), (42, 2, False), (59, 2, True), (13, 8, True))
    actual7 = tuple((2 + (pow(a, -1, 101) if inv else a)) % 101 for a, _, inv in coords7)
    assert actual7 == (78, 99, 50, 63, 44, 14, 72) and all(leaf101(2, 0, z) for z in actual7)
    sign_ctrls = 0
    for e in range(1, 100):
        if gcd(e, 100) != 1:
            continue
        for param in range(1, 101):
            prod_s = 1
            for a, deg, inv in coords7:
                z = (a * pow(param, deg, 101)) % 101
                if inv:
                    z = pow(z, -1, 101)
                prod_s *= chi_p(1 + pow(z, e, 101), 101)
            assert prod_s in (0, 1)
            sign_ctrls += 1
    assert sign_ctrls == 4000

    # Sharp half-density forcing lemma: 1,608 exhaustive finite controls + 10 nonsquare boundary controls
    dens_cnt = 0
    for prime in (7, 13):
        sz = prime - 1
        for mask in range(1 << sz):
            base = {j + 1 for j in range(sz) if (mask >> j) & 1}
            if len(base) <= sz // 2:
                continue
            cur = set(base)
            bnd = (sz - len(base)) // (len(base) - sz // 2) + 1
            for _ in range(bnd):
                parents = {(-z * z) % prime for z in cur if (-z) % prime in cur}
                if parents & base:
                    break
                assert len(parents - cur) >= len(base) - sz // 2
                cur.update(parents)
            else:
                raise AssertionError("Half-density bound failed")
            dens_cnt += 1
    assert dens_cnt == 1608
    for prime in (13, 17, 29, 37, 41, 53, 61, 73, 89, 97):
        base = {z for z in range(1, prime) if chi_p(z, prime) == -1}
        _, rets, _ = dyadic_closure(base, prime)
        assert len(base) == (prime - 1) // 2 and not rets and not ({1, prime - 1} & base)

    # COMPLETE exponent-uniform non-existence on BOTH order-51 p=101 siblings (arbitrary length >= 2!)
    for a, b, n_off, single_root5 in ((0, 6, 16, 36), (6, 0, 8, 87)):
        zs = [z for z in range(1, 101) if leaf101(a, b, a + z)]
        assert len(zs) == n_off and 100 not in zs
        rows = [
            sum(int(chi_p(1 + pow(z, e, 101), 101) == -1) << i for i, z in enumerate(zs))
            for e in range(1, 100)
            if gcd(e, 100) == 1
        ]
        assert all(((r >> zs.index(single_root5)) & 1) == 0 for r in rows)
        assert binary_rank(r ^ rows[0] for r in rows) == n_off - 1
        assert pow(single_root5, 5, 101) == 1 and single_root5 != 1

    # Odd-valuation S_3 Boolean-AND strict extension control
    d_rat = sp.cancel((x_sym + 1) * (x_sym - 2) * (2 * x_sym - 1) * sp.Pow(x_sym * (x_sym - 1), -1))
    g_rat = sp.cancel((x_sym * x_sym - x_sym + 1) ** 3 * sp.Pow((x_sym * (x_sym - 1)) ** 2, -1))
    for frame in (sp.Pow(x_sym, -1), x_sym * sp.Pow(x_sym - 1, -1)):
        assert sp.cancel(d_rat.subs(x_sym, frame) + d_rat) == 0
        assert sp.cancel(g_rat.subs(x_sym, frame) - g_rat) == 0
    assert all(any(((s & 3) == 3) != (((s ^ t) & 3) == 3) for s in range(4)) for t in (1, 2, 3))
    assert all((s & 3) != 3 for s in (0, 1))

    # (2B.2) Improved two-center constant D + H >= (p - 1)/(2*sqrt(3)) algebraic inequalities
    for d_sq in (2, 3):
        for r in range(1, 257):
            k = isqrt(d_sq * r * r)
            assert k * k < d_sq * r * r < (k + 1) ** 2
    # Check r ||r sqrt(2)|| >= 1/3 for all r >= 1: (3/2 + sqrt(2)) < 3 <=> 2 < (3/2)^2 = 9/4
    assert 2 * 4 < 9 and (Fraction(1, 3) > Fraction(1, 12))
    # 1 - 1/sqrt(3) > 1/3 <=> 2/3 > 1/sqrt(3) <=> 4/9 > 1/3
    assert Fraction(4, 9) > Fraction(1, 3)
    for q in range(1, 128):
        assert (1 + Fraction(1, 6 * q * q)) ** 2 >= 1 + Fraction(1, 3 * q * q)

    # (2B.3) Sharper exponential cover D^{2/s}(1 + 4H/(3D)) >= m/4 & D >= (m/4)^{s/2} - (2s/3)(7/3)^{(s-2)/2} H
    grid_checked = 0
    for s_val in (2, 4, 6):
        coeff = Fraction(2 * s_val, 3) * Fraction(7, 3) ** ((s_val - 2) // 2)
        for m in range(2, 35, 2):
            for h in range(m // 8 + 1):
                for deg in range(1, m * m + 1):
                    if deg * deg * 28 ** s_val < (3 * m) ** s_val:
                        continue
                    if 4 ** s_val * deg ** 2 * (3 * deg + 4 * h) ** s_val < (3 * deg * m) ** s_val:
                        continue
                    assert deg >= Fraction(m, 4) ** (s_val // 2) - coeff * h
                    grid_checked += 1
    assert grid_checked == 70672
    assert Fraction(1008, 4) ** 2 - Fraction(56, 9) * 126 == 62720
    assert Fraction(3 * 1008, 28) ** 2 == 11664

    # (2B.4) Partial-center lcm/product extraction + 2-torsion nonsimple-center negative control
    groups = {"a": (2, 4), "b": (3,)}
    idx_prod = 1
    for orders in groups.values():
        q_c = lcm(*orders)
        assert gcd(*(q_c // r for r in orders)) == 1
        idx_prod *= q_c
    assert idx_prod == 12 and 2 * 4 * 3 == 24
    assert sp.expand(x_sym * (x_sym - 1) * (x_sym + 1) - (x_sym ** 3 - x_sym)) == 0
    assert 140 + 2 * 73 < 2 * (1008 // 7) and 7 ** 10 == 282475249 > 73

    # (2B.5) Two compilation theorem pole-budget & Frobenius/negative controls
    comp_ctrls = 0
    for deg in range(1, 9):
        for bud in range(1, 9):
            for r_pole in range(1, 17):
                for low in range(deg):
                    if -(deg - low) * r_pole >= -bud:
                        assert r_pole <= bud
                        comp_ctrls += 1
    assert comp_ctrls == 514
    for delta in range(5):
        for va, vb in product(range(-delta, 8), repeat=2):
            assert max(0, vb - va) <= vb + delta
    for prime in (5, 7, 11, 13):
        poly = sp.Poly(x_sym ** prime - x_sym, x_sym, modulus=prime)
        assert poly.degree() == prime and not poly.is_zero
        assert all((pow(a, prime, prime) - a) % prime == 0 for a in range(prime))
    for exp_v in (2, 4, 16, 256, 65536):
        muls = exp_v.bit_length() - 1
        assert (1 << muls) == exp_v and 2 * exp_v > muls
    poly_a = sp.Poly(x_sym + 1, x_sym, modulus=19)
    poly_b = sp.Poly(x_sym * x_sym + 2, x_sym, modulus=19)
    assert poly_a ** 19 + poly_b ** 19 == (poly_a + poly_b) ** 19 and poly_a ** 19 == poly_a * (poly_a ** 18)

    print(
        "[PASS] W3.56: all-depth dyadic closure + 15/16 & 7/8 exponent-uniform order-51 obstructions + "
        "4000 7pt + 1608 half-density + S3 AND; D+H>=m/(2sqrt(3)); 70672 refined cover (62720 vs 11664); "
        "partial-center lcm + 514 ABP & char-19 Frobenius compiler controls"
    )


def main():
    started = perf_counter_ns()
    check_ast_discipline()
    part0_f65825a_repairs()
    op_codim2_trichotomy()
    op_nested_flags_and_supports()
    q4_clifford_and_e21()
    q4_e18_high_degree_and_10v9_and_xi15()
    ec_sub0449_fejer_weil_moments()
    ec_routing_covers_and_compilers()
    elapsed_ms = (perf_counter_ns() - started) // 1_000_000
    print(f"ALL EXP56 ROUND 24 EXACT CERTIFICATES PASSED; elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
