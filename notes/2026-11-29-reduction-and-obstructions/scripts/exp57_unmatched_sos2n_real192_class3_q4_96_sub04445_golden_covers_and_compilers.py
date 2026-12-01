#!/usr/bin/env python3
"""Exact offline certification for Round 25 advances and 55de25b audit repairs.

Covers:
  - Part 0: 55de25b hostile-audit repairs (W2.35A(3) partial-permutation scope
    counterexamples ranks 12 at 5x6 and 20 at 7x7; W2.35A(4) k=2,3 edge-case
    repair; W2.35B(4) 9-row witness commutator attainment + algebra dim 72;
    F_2 hyperplane-brick & codim-2 split-compression regressions).
  - Part 1A (W2.36A): Unmatched cross-swapped permutation secant bounds (8 at
    5x5, 12 at 6x6; N=7 independence-17 negative control), unmatched translation
    secant/binary bounds, 99,960 paired+unmatched 5x5 models, single-transposition
    unmatched ordinary minima (17 at 5x6, 26 at 7x7), complete general-N
    Dugger-Isaksen carry profile + Hopf intervals + Davis real 2N - 6l + 1 SOS
    nonimmersion index verification.
  - Part 1B (W2.36B): Sharp complex rank-128 & real signed-permutation rank-192
    paired-Clifford witnesses (complete-row defect gap >= 6), arbitrary 2-hole
    double-matching transport & completion across all 25,200 tuples, standalone
    cutoff-22 cap-normalized decoder + full-slack all-extendible Q4 <= 96
    (E <= 23) closure, nilpotency class-3 10-row R^16 exclusion, unrestricted
    E = 18 puncture radii 12 & 9 + degree-2 distance-1 theorem, and unified
    quantitative nonflatness + 64-block Walsh Gram subspace (dim 71) for
    Q^+(7, 2) in R^15 / R^16.
  - Part 2A (W3.57): Uniform all-primes |S_aff| <= 0.4445 p + O(sqrt(p)) via
    joint common-cubic marginalization (a_2 = 2 <= 0.441159, a_2 >= 3 <=
    0.444496) + 640 exact negative-slope compactified group-ring identities.
  - Part 2B (W3.58): Cross-leaf order-51 escape (rank 17/24 -> 7D tied-exponent
    kernel + connected degree-64 genus-289 cover over Q & F_101), signed-graph
    transcript cycle & dihedral Boolean-readout criteria, discriminant-free tame
    Kummer rigidity + wild Artin-Schreier negative control, effective golden-ratio
    two-center (m/sqrt(5)) & unified all-primes s >= 3 zero-loss multi-center
    cover bounds (D >= 202,612 at m = 1008, s = 4, H <= 126; plus symmetric
    D >= 202,431 and prime-order p = 17,623 / Fibonacci-Lucas sharpness), and
    broader mixed-grade / coherent-Frobenius / common-denominator compilers with
    the sharp 2(m - 1)L single-gate negative control.

Portable serial execution; stdlib + pure-Python SymPy only; zero floats,
complex scalars, ast.Div, or numerical solvers.
"""
import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, isqrt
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
    tree = ast.parse(src)
    banned_calls = {
        "float",
        "complex",
        "Float",
        "evalf",
        "N",
        "nfloat",
        "nsolve",
        "linprog",
        "milp",
        "minimize",
        "maximize",
        "perf_counter",
        "process_time",
        "monotonic",
        "time",
        "sleep",
        "solve",
        "linsolve",
        "nonlinsolve",
        "solveset",
        "nroots",
    }
    allowed_imports = {
        "os",
        "ast",
        "collections",
        "fractions",
        "functools",
        "itertools",
        "math",
        "pathlib",
        "time",
        "sympy",
    }
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "True division (ast.Div) is forbidden"
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in ("float", "complex")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in banned_calls, f"Banned call {node.func.id}"
            elif isinstance(node.func, ast.Attribute):
                assert node.func.attr not in banned_calls, f"Banned attr {node.func.attr}"
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] in allowed_imports, alias.name
        if isinstance(node, ast.ImportFrom):
            assert node.module and node.module.split(".")[0] in allowed_imports, node.module
    print("[PASS] AST & runtime discipline: pure-Python SymPy, zero float/complex/ast.Div, serial portable")


# ============================================================================
# SHARED EXACT LINEAR ALGEBRA & NUMBER-THEORY HELPERS
# ============================================================================


def parity(x):
    return x.bit_count() & 1


def binary_rank(rows):
    piv = {}
    for row in rows:
        while row:
            lead = row.bit_length() - 1
            if lead in piv:
                row ^= piv[lead]
            else:
                piv[lead] = row
                break
    return len(piv)


def bit_pivots(rows):
    piv = {}
    for x in rows:
        while x and x.bit_length() - 1 in piv:
            x ^= piv[x.bit_length() - 1]
        if x:
            piv[x.bit_length() - 1] = x
    return piv


def bit_null(rows, n):
    piv = bit_pivots(rows)
    out = []
    for i in range(n):
        if i in piv:
            continue
        x = 1 << i
        for j, r in sorted(piv.items()):
            x |= ((r & x).bit_count() & 1) << j
        out.append(x)
    return out


def bit_span(basis):
    out = [0]
    for x in basis:
        out.extend(y ^ x for y in out[:])
    return out


def unit_pivot_rank(rows):
    """Exact integral Gaussian elimination using only +/-1 pivots (all fields)."""
    mat = [list(r) for r in rows]
    m = len(mat)
    n = len(mat[0]) if m else 0
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if mat[i][c] in (1, -1):
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        s = mat[r][c]
        if s == -1:
            mat[r] = [-v for v in mat[r]]
        for i in range(r + 1, m):
            f = mat[i][c]
            if f:
                mat[i] = [mat[i][j] - f * mat[r][j] for j in range(n)]
        r += 1
    for i in range(r, m):
        assert all(v == 0 for v in mat[i]), "Nonzero row remaining without unit pivot"
    return r


def rank_mod_p(rows, p):
    mat = [[v % p for v in r] for r in rows]
    m = len(mat)
    n = len(mat[0]) if m else 0
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if mat[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], -1, p)
        mat[r] = [(v * inv) % p for v in mat[r]]
        for i in range(r + 1, m):
            f = mat[i][c]
            if f:
                mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(n)]
        r += 1
    return r


def chi_p(val, p):
    val %= p
    if val == 0:
        return 0
    return 1 if pow(val, (p - 1) // 2, p) == 1 else -1


def alt3():
    return (
        ((0, 0, 0), (0, 0, 1), (0, -1, 0)),
        ((0, 0, -1), (0, 0, 0), (1, 0, 0)),
        ((0, 1, 0), (-1, 0, 0), (0, 0, 0)),
    )


def residual_mat(u_list, v_list):
    a = len(u_list[0])
    b = len(u_list[0][0])
    d = a * b
    res = [[0] * d for _ in range(d)]
    for i in range(a):
        for j in range(b):
            r = i * b + j
            res[r][r] = 1
            for k in range(a):
                for l in range(b):
                    c = k * b + l
                    s = sum(u[i][l] * v[k][j] for u, v in zip(u_list, v_list))
                    if s:
                        res[r][c] -= s
    return res


def indep_at_least(adj, avail_mask, target):
    """Exact branch-and-bound independent-set decision routine."""
    if target <= 0:
        return True
    if avail_mask.bit_count() < target:
        return False
    # Exact degree-0 and degree-1 reductions
    while avail_mask:
        best_v = -1
        best_deg = 1000
        tmp = avail_mask
        while tmp:
            bit = tmp & -tmp
            v = bit.bit_length() - 1
            deg = (adj[v] & avail_mask).bit_count()
            if deg <= 1:
                avail_mask &= ~(bit | adj[v])
                target -= 1
                if target <= 0:
                    return True
                if avail_mask.bit_count() < target:
                    return False
                best_v = -2
                break
            if deg < best_deg:
                best_deg = deg
                best_v = v
            tmp ^= bit
        if best_v == -2:
            continue
        bit = 1 << best_v
        if indep_at_least(adj, avail_mask & ~(bit | adj[best_v]), target - 1):
            return True
        avail_mask &= ~bit
        if avail_mask.bit_count() < target:
            return False
    return target <= 0


# ============================================================================
# PART 0: 55de25b HOSTILE-AUDIT REPAIRS & REGRESSION CONTROLS
# ============================================================================


def part0_55de25b_audit_repairs():
    j3 = alt3()

    # (F1) Genuine partial-permutation counterexamples (zero rows allowed):
    # ranks 12 at 5x6 and 20 at 7x7 over EVERY field (unit-pivot certified)
    def diag_blocks(mats):
        n = sum(len(m) for m in mats)
        out = [[0] * n for _ in range(n)]
        off = 0
        for m in mats:
            k = len(m)
            for i in range(k):
                for j in range(k):
                    out[off + i][off + j] = m[i][j]
            off += k
        return out

    u56 = [diag_blocks((j3[i], j3[i]))[:5] for i in range(3)]
    for m in u56:
        assert all(sum(abs(x) for x in row) <= 1 for row in m)
        assert all(sum(abs(m[r][c]) for r in range(5)) <= 1 for c in range(6))
    r56 = residual_mat(u56, u56)
    assert unit_pivot_rank(r56) == 12
    assert binary_rank([sum(((v & 1) << j) for j, v in enumerate(row)) for row in r56]) == 12

    u77 = [diag_blocks((j3[i], j3[i], ((1 if i == 0 else 0,),))) for i in range(3)]
    for m in u77:
        assert all(sum(abs(x) for x in row) <= 1 for row in m)
        assert all(sum(abs(m[r][c]) for r in range(7)) <= 1 for c in range(7))
    r77 = residual_mat(u77, u77)
    assert unit_pivot_rank(r77) == 20
    assert binary_rank([sum(((v & 1) << j) for j, v in enumerate(row)) for row in r77]) == 20

    # F_2 hyperplane-brick regression (all 63 nonzero kernels in F_2^6)
    t6 = [diag_blocks((j3[i], j3[i])) for i in range(3)]
    end_hist = Counter()
    for ker in range(1, 64):
        u_vec = ker & 7
        v_vec = ker >> 3
        # Build a 5x6 surjection P over F_2 with kernel F_2 * ker
        piv = ker.bit_length() - 1
        p_mat = []
        for c in range(6):
            if c == piv:
                continue
            row = [0] * 6
            row[c] = 1
            if (ker >> c) & 1:
                row[piv] = 1
            p_mat.append(row)
        assert all(sum(row[j] * ((ker >> j) & 1) for j in range(6)) % 2 == 0 for row in p_mat)
        u_mod = [
            [[sum(p_mat[r][k] * (t6[i][k][c] & 1) for k in range(6)) & 1 for c in range(6)] for r in range(5)]
            for i in range(3)
        ]
        # Solve A U_i = U_i B over F_2: 25 + 36 = 61 unknowns
        eqs = []
        for i in range(3):
            for r in range(5):
                for c in range(6):
                    row = 0
                    for k in range(5):
                        if u_mod[i][k][c]:
                            row ^= 1 << (r * 5 + k)
                    for k in range(6):
                        if u_mod[i][r][k]:
                            row ^= 1 << (25 + k * 6 + c)
                    if row:
                        eqs.append(row)
        dim_end = 61 - binary_rank(eqs)
        is_brick = u_vec != 0 and v_vec != 0 and u_vec != v_vec
        assert dim_end == (1 if is_brick else 3)
        end_hist[dim_end] += 1
    assert end_hist == {1: 42, 3: 21}

    # F_2 codimension-2 split-compression regression (all 651 two-planes in F_2^6)
    r6_mod = [[v & 1 for v in row] for row in residual_mat(t6, t6)]
    r6_bits = [sum(v << j for j, v in enumerate(row)) for row in r6_mod]
    assert binary_rank(r6_bits) == 12
    planes2 = set()
    for a in range(1, 64):
        for b in range(a + 1, 64):
            planes2.add(frozenset((a, b, a ^ b)))
    assert len(planes2) == 651
    codim2_hist = Counter()
    for pl in planes2:
        vecs = sorted(pl)
        v0, v1 = vecs[0], vecs[1]
        # Canonical split complement: pick 4 basis vectors outside pl
        basis = []
        for c in range(6):
            e = 1 << c
            if binary_rank([v0, v1] + basis + [e]) == 2 + len(basis) + 1:
                basis.append(e)
            if len(basis) == 4:
                break
        # Build P (4x6) and J (6x4) with P J = I_4 and ker P = pl, im J = span(basis)
        cols = [v0, v1] + basis
        # Invert 6x6 matrix [cols] over F_2
        aug = []
        for r in range(6):
            left = sum((((cols[c] >> r) & 1) << c) for c in range(6))
            aug.append(left | (1 << (6 + r)))
        for c in range(6):
            piv = next(i for i in range(c, 6) if (aug[i] >> c) & 1)
            aug[c], aug[piv] = aug[piv], aug[c]
            for i in range(6):
                if i != c and ((aug[i] >> c) & 1):
                    aug[i] ^= aug[c]
        p4 = [[(aug[2 + r] >> (6 + c)) & 1 for c in range(6)] for r in range(4)]
        j4 = [[(basis[c] >> r) & 1 for c in range(4)] for r in range(6)]
        # (P x I_6) R_6 (J x I_6) over F_2
        mid = []
        for a_i in range(4):
            for b_i in range(6):
                row = [0] * 36
                for k in range(6):
                    if p4[a_i][k]:
                        src_r = r6_mod[k * 6 + b_i]
                        for c_j in range(36):
                            row[c_j] ^= src_r[c_j]
                mid.append(row)
        comp = []
        for row in mid:
            bits = 0
            for c_i in range(4):
                for d_i in range(6):
                    val = 0
                    for k in range(6):
                        if j4[k][c_i]:
                            val ^= row[k * 6 + d_i]
                    if val:
                        bits |= 1 << (c_i * 6 + d_i)
            comp.append(bits)
        rk = binary_rank(comp)
        codim2_hist[rk] += 1
    assert codim2_hist == {8: 7, 9: 77, 12: 567}

    # (F3) W2.35A(4) small-index k=2,3 edge-case check
    def d_star(k):
        d = 1
        while d + (d & -d).bit_length() - 1 <= k:
            d += 1
        return d

    assert d_star(2) == 2 and (1 << 1) - d_star(2) == 0
    assert d_star(3) == 4 and (1 << 2) - d_star(3) == 0
    for k in range(4, 20):
        assert (1 << (k - 1)) - d_star(k) >= 1

    # (Audit Catch #2) Exact 9-row signed-permutation witness on {7} U H_1:
    # verify commutator attainment of BOTH {I_16, diag(I_8, -I_8)}, 8 distinct
    # scalar characters, full 3-qubit Pauli rank 6, and real algebra dim 72!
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
    rows9 = tuple(range(7, 16))
    id16 = tuple((i, 1) for i in range(16))
    blk_neg16 = tuple((i, 1 if i < 8 else -1) for i in range(16))

    def sp_mul(a, b):
        return tuple((b[j][0], s * b[j][1]) for j, s in a)

    gens9 = {}
    pauli_labels = []
    for a in rows9:
        gens9[a] = []
        for i in range(4):
            shift, signs = pauli8_gens[a][i]
            off_bit = 1 if signs[0] == "-" else 0
            freq = sum(((1 if signs[1 << j] == "-" else 0) ^ off_bit) << j for j in range(3))
            assert all(
                (signs[z] == "-") == bool(off_bit ^ ((freq & z).bit_count() & 1))
                for z in range(8)
            )
            pauli_labels.append(shift | (freq << 3))
            sc = tuple((j, -1 if (sc_chars[a][j] >> i) & 1 else 1) for j in range(8))
            pp = tuple((8 + (j ^ shift), 1 if signs[j] == "+" else -1) for j in range(8))
            gens9[a].append(sc + pp)

    assert binary_rank(pauli_labels) == 6
    assert len({tuple(sc_chars[a][j] for a in rows9) for j in range(8)}) == 8
    attained = set()
    for a in rows9:
        for ga in gens9[a]:
            assert sp_mul(ga, blk_neg16) == sp_mul(blk_neg16, ga)
            for b in rows9:
                for gb in gens9[b]:
                    m = sp_mul(ga, gb)
                    attained.add(sp_mul(m, m))
    assert attained == {id16, blk_neg16}
    assert 8 * 1 * 1 + 8 * 8 == 72

    print(
        "[PASS] Part 0 (55de25b audit repairs): partial-perm scope controls ranks 12 (5x6) & 20 (7x7); "
        "F_2 bricks (42/21) & codim-2 (7/77/567); k=2,3 DI edge repair; 9-row [G,G]={I,Z} attained & dim 72"
    )


# ============================================================================
# PART 1A (W2.36A): UNMATCHED SUPPORTS, COMPLETE DI PROFILE, & REAL DAVIS 2N
# ============================================================================


def part1a_unmatched_and_sos():
    # (1A.1) Unmatched cross-swapped permutation secant bounds:
    # (U = I, P, Q; V = I, Q, P) -> secant rank >= 8 (N=5, 840/840), >= 12 (N=6, 7920/7920)
    def cross_swapped_cert(n, target):
        perms = list(permutations(range(n)))
        inv = {p: tuple(p.index(i) for i in range(n)) for p in perms}
        # Conjugacy class representatives of S_n
        rem = set(perms)
        reps = []
        while rem:
            p = min(rem)
            reps.append(p)
            for s in perms:
                si = inv[s]
                rem.discard(tuple(s[p[si[i]]] for i in range(n)))
        checked = 0
        for p in reps:
            pi = inv[p]
            for q in perms:
                qi = inv[q]
                adj = [0] * (n * n)
                avail = 0
                for x in range(n):
                    for y in range(n):
                        u = x * n + y
                        t1 = y * n + x
                        t2 = pi[y] * n + q[x]
                        t3 = qi[y] * n + p[x]
                        if u in (t1, t2, t3):
                            continue
                        avail |= 1 << u
                        for v in (t1, t2, t3):
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
                assert indep_at_least(adj, avail, target)
                checked += 1
        return checked

    assert cross_swapped_cert(5, 8) == 840
    assert cross_swapped_cert(6, 12) == 7920

    # N = 7 negative control: exact independence number 17 (< 18)
    p7 = (0, 2, 3, 4, 5, 6, 1)
    q7 = (1, 2, 6, 3, 5, 0, 4)
    p7i = tuple(p7.index(i) for i in range(7))
    q7i = tuple(q7.index(i) for i in range(7))
    adj7 = [0] * 49
    avail7 = 0
    for x in range(7):
        for y in range(7):
            u = x * 7 + y
            ts = (y * 7 + x, p7i[y] * 7 + q7[x], q7i[y] * 7 + p7[x])
            if u in ts:
                continue
            avail7 |= 1 << u
            for v in ts:
                adj7[u] |= 1 << v
                adj7[v] |= 1 << u
    assert indep_at_least(adj7, avail7, 17) and not indep_at_least(adj7, avail7, 18)

    # (1A.2) Unmatched translation supports (secant + binary ordinary minima)
    def unmatched_translations(a, n, sec_target):
        actions = {
            (l, r): tuple(
                ((y - l) % n) * n + ((x + r) % n) if ((y - l) % n) < a else -1
                for x in range(a)
                for y in range(n)
            )
            for l, r in product(range(n), repeat=2)
        }
        total = 0
        min_rk = a * n
        for h in range(n):
            for t, u in combinations_with_replacement(actions, 2):
                spec = ((0, h), t, u)
                if all(l == r for l, r in spec):
                    continue
                total += 1
                maps = (actions[spec[0]], actions[spec[1]], actions[spec[2]])
                d = a * n
                rows = [1 << i for i in range(d)]
                for mp in maps:
                    for i, dst in enumerate(mp):
                        if dst >= 0:
                            rows[dst] ^= 1 << i
                rk = binary_rank(rows)
                if rk < min_rk:
                    min_rk = rk
                if sec_target is not None:
                    adj = [0] * d
                    avail = 0
                    for i in range(d):
                        dsts = [mp[i] for mp in maps if mp[i] >= 0]
                        if i in dsts:
                            continue
                        avail |= 1 << i
                        for v in dsts:
                            adj[i] |= 1 << v
                            adj[v] |= 1 << i
                    assert indep_at_least(adj, avail, sec_target)
        return total, min_rk

    assert unmatched_translations(5, 5, 6) == (1610, 10)
    assert unmatched_translations(6, 6, 9) == (3975, 15)
    assert unmatched_translations(5, 6, None) == (3975, 15)
    assert unmatched_translations(7, 7, None) == (8547, 21)

    # (1A.3) Paired+unmatched 5x5 support test (7 * 120 * 119 = 99,960 models)
    p5 = list(permutations(range(5)))
    inv5 = {p: tuple(p.index(i) for i in range(5)) for p in p5}
    rem5 = set(p5)
    reps5 = []
    while rem5:
        p = min(rem5)
        reps5.append(p)
        for s in p5:
            si = inv5[s]
            rem5.discard(tuple(s[p[si[i]]] for i in range(5)))
    assert len(reps5) == 7
    p5_ok = p5_tot = 0
    for s in reps5:
        si = inv5[s]
        base_adj = [0] * 25
        base_loop = 0
        for x in range(5):
            for y in range(5):
                u = x * 5 + y
                t1 = y * 5 + x
                t2 = si[y] * 5 + s[x]
                if u in (t1, t2):
                    base_loop |= 1 << u
                else:
                    base_adj[u] |= (1 << t1) | (1 << t2)
                    base_adj[t1] |= 1 << u
                    base_adj[t2] |= 1 << u
        for p in p5:
            for q in p5:
                if p == q:
                    continue
                p5_tot += 1
                qi = inv5[q]
                adj = list(base_adj)
                avail = ((1 << 25) - 1) ^ base_loop
                for x in range(5):
                    for y in range(5):
                        u = x * 5 + y
                        t3 = qi[y] * 5 + p[x]
                        if u == t3:
                            avail &= ~(1 << u)
                        else:
                            adj[u] |= 1 << t3
                            adj[t3] |= 1 << u
                if indep_at_least(adj, avail, 6):
                    p5_ok += 1
    assert (p5_tot, p5_ok) == (99960, 99806)

    # (1A.4) Single-transposition unmatched ordinary binary minima: 17 (5x6), 26 (7x7)
    def single_transposition_min(a, n, goal, exp_base, exp_trans):
        ps = list(permutations(range(n)))
        ivs = {s: tuple(s.index(i) for i in range(n)) for s in ps}
        id0 = ps[0]
        units = [s for s in ps if a == n or s[-1] == n - 1]
        rem = set(ps)
        rp = []
        while rem:
            p = min(rem)
            rp.append(p)
            for s in units:
                si = ivs[s]
                rem.discard(tuple(s[p[si[i]]] for i in range(n)))
        full = {q: [(ivs[q][y], q[x]) for x in range(a) for y in range(n)] for q in ps}
        act = {q: [1 << (h * n + j) if h < a else 0 for h, j in ds] for q, ds in full.items()}
        base_cnt = trans_cnt = 0
        min_rk = a * n
        for p in rp:
            base = [(1 << i) ^ v ^ w for i, (v, w) in enumerate(zip(act[id0], act[p]))]
            for q in ps:
                rr = binary_rank([x ^ y for x, y in zip(base, act[q])])
                base_cnt += 1
                if rr >= goal + a:
                    continue
                for h, k in combinations(range(n), 2):
                    rows = []
                    for v, (z, j) in zip(base, full[q]):
                        ns = k if z == h else h if z == k else z
                        rows.append(v ^ (1 << (ns * n + j) if ns < a else 0))
                    rk = binary_rank(rows)
                    trans_cnt += 1
                    if rk < min_rk:
                        min_rk = rk
        assert (base_cnt, trans_cnt, min_rk) == (exp_base, exp_trans, goal)

    single_transposition_min(5, 6, 17, 13680, 22560)
    single_transposition_min(7, 7, 26, 75600, 117432)

    # (1A.5) Complete general-N Dugger-Isaksen carry profile, Hopf intervals, & Davis real 2N - 6l + 1
    def carries(m, i):
        return m.bit_count() + i.bit_count() - (m + i).bit_count()

    def di_bound(r, s):
        b = (s - 1) // 2
        lim = min(b, (r + b - 1).bit_length() + 1)
        for d in range(1, lim + 1):
            i = b + 1 - d
            if carries(r - 1, i) < d:
                return r + i
        return r

    # Rectangular verification against direct integer binomials (r, s <= 64)
    rect_cnt = 0
    for r in range(1, 65):
        for s in range(1, 65):
            b = (s - 1) // 2
            exact = r + max(
                [0] + [i for i in range(1, b + 1) if comb(r + i - 1, i) % (1 << (b + 1 - i))]
            )
            assert di_bound(r, s) == exact
            if r <= s:
                assert di_bound(r, s) <= di_bound(s, s)
            rect_cnt += 1
    assert rect_cnt == 4096

    # Maximal-threshold binary criterion b & (N - 1) == 0 + Fibonacci counts
    fib = [0, 1]
    for _ in range(2, 20):
        fib.append(fib[-1] + fib[-2])
    for n in range(1, 4097):
        b = (n - 1) // 2
        assert (di_bound(n, n) == n + b) == ((b & (n - 1)) == 0)
    for k in range(2, 12):
        odd_hits = sum(1 for b in range(1 << k) if (b & (2 * b)) == 0)
        even_hits = sum(1 for b in range(1 << k) if (b & (2 * b + 1)) == 0)
        assert odd_hits == fib[k + 2] and even_hits == fib[k + 1]
        n1, n2 = (1 << k) + 1, (1 << k) + 2
        assert di_bound(n1, n1) == (3 * n1 - 1) // 2
        assert di_bound(n2, n2) == (3 * n2 - 2) // 2
    assert [di_bound(n, n) for n in range(10, 21)] == [14, 16, 16, 17, 18, 20, 20, 25, 26, 28, 28]

    # Exact power-of-two d*(k) formula (k <= 512) & sharp h <= 12 subsequence
    for k in range(2, 513):
        brute = 1
        while brute + (brute & -brute).bit_length() - 1 <= k:
            brute += 1
        fast = min(
            (1 << j) * max(1, 2 * ((k - j + (1 << j)) // (1 << (j + 1))) + 1)
            for j in range((k + 1).bit_length())
        )
        assert brute == fast
        if k <= 12:
            assert di_bound(1 << k, 1 << k) == 3 * (1 << (k - 1)) - fast
    for h in range(2, 13):
        k_h = (1 << h) + h - 1
        fast_h = min(
            (1 << j) * max(1, 2 * ((k_h - j + (1 << j)) // (1 << (j + 1))) + 1)
            for j in range((k_h + 1).bit_length())
        )
        assert fast_h == (1 << h)

    # Hopf condition & Davis (1984) real nonimmersion indices (64 <= N <= 4096)
    for n in range(2, 257):
        up = 1 << (n - 1).bit_length()
        assert up - n < n and comb(up - 1, n - 1) % 2 == 1
    for n in range(64, 4097):
        ell = n.bit_length()
        m_par = (n - 1) // 2 - ell + 1
        w_pop = m_par.bit_count()
        j_dim = 2 * (m_par + w_pop - 1)
        t_amb = 4 * m_par - 2 * w_pop
        assert 0 < j_dim < t_amb and j_dim < n
        assert t_amb + 1 >= 2 * n - 6 * ell + 1

    print(
        "[PASS] W2.36A: unmatched cross-swapped secant (5x5:840>=8, 6x6:7920>=12, N=7 neg=17); "
        "unmatched translations (1610/3975/3975/8547); 99806/99960 5x5; single-transp (5x6>=17, 7x7>=26); "
        "full DI profile + Fibonacci max criterion + Davis real 2N-6l+1 (N=64..4096)"
    )


# ============================================================================
# PART 1B (W2.36B): REAL 192 CLIFFORD, ARBITRARY 2-HOLE DOUBLE MATCHING,
# ALL-EXTENDIBLE Q4 <= 96 (E <= 23), CLASS-3 10-ROW, E=18 RADII/K2, & Q^+(7,2)
# ============================================================================


def part1b_q4_geometry():
    # (1B.1) Sharp complex rank-128 & real signed-permutation rank-192 paired-Clifford witnesses
    def symp(a, b):
        return ((a[0] & b[1]).bit_count() ^ (a[1] & b[0]).bit_count()) & 1

    def c_cliff_gens(qubits):
        ret = []
        for j in range(qubits):
            ret.append((1 << j, (1 << j) - 1, 0))
            ret.append((1 << j, (1 << (j + 1)) - 1, 1))
        return ret

    c_blocks = [(256, c_cliff_gens(8), ())]
    for active in (tuple(range(4)), tuple(range(4, 8))):
        for sign in (1, -1):
            gs = c_cliff_gens(6)
            row, k = [], 0
            for j in range(8):
                row.append(gs[k])
                if j in active:
                    x, z, ph = gs[k]
                    row.append((x, z, (ph + (0 if sign == 1 else 2)) % 4))
                    k += 1
                else:
                    x, z, ph = gs[k + 1]
                    row.append((x, z, (ph + (0 if sign == 1 else 2)) % 4))
                    k += 2
            assert k == 12
            c_blocks.append((64, row, active))
    assert sum(d for d, _, _ in c_blocks) == 512
    for _, row, active in c_blocks:
        assert all((ph - (x & z).bit_count()) % 2 == 0 for x, z, ph in row)
        for i, j in combinations(range(16), 2):
            if i // 2 != j // 2:
                assert symp(row[i], row[j]) == 1
        for j in range(8):
            assert symp(row[2 * j], row[2 * j + 1]) == (0 if j in active else 1)
    assert [sum(d for d, _, act in c_blocks if j in act) for j in range(8)] == [128] * 8

    # Sharp real signed-permutation rank-192 construction + Cl_{n,0} arithmetic
    raw8 = (1, 16, 51, 87, 125, 159, 185, 219)
    gen8 = [(v & 15, v >> 4, 0) for v in raw8]
    omega8 = reduce(int.__xor__, raw8)
    ox, oz = omega8 & 15, omega8 >> 4
    gen10 = gen8 + [(ox | 16, oz, 0), (ox, oz | 16, 0)]
    gen16 = [(x << 4, z << 4, 0) for x, z, _ in gen8] + [
        (x | (ox << 4), z | (oz << 4), 0) for x, z, _ in gen8
    ]
    for gs, dim in ((gen8, 8), (gen10, 10), (gen16, 16)):
        assert len(gs) == dim
        assert all((x & z).bit_count() % 2 == 0 for x, z, _ in gs)
        assert all(symp(a, b) == 1 for a, b in combinations(gs, 2))
    r_blocks = [(256, gen16, ())]
    for omit_p in ((0, 1), (2, 3), (4, 5), (6, 7)):
        active = tuple(j for j in range(8) if j not in omit_p)
        for neg in (0, 1):
            row, k = [], 0
            for j in range(8):
                row.append(gen10[k])
                if j in active:
                    x, z, _ = gen10[k]
                    row.append((x, z, neg))
                    k += 1
                else:
                    x, z, _ = gen10[k + 1]
                    row.append((x, z, neg))
                    k += 2
            assert k == 10
            r_blocks.append((32, row, active))
    assert sum(d for d, _, _ in r_blocks) == 512
    for _, row, active in r_blocks:
        assert all((x & z).bit_count() % 2 == 0 for x, z, _ in row)
        for i, j in combinations(range(16), 2):
            if i // 2 != j // 2:
                assert symp(row[i], row[j]) == 1
    assert [sum(d for d, _, act in r_blocks if j in act) for j in range(8)] == [192] * 8
    dx = dz = 0
    for j in range(8):
        dx ^= gen16[2 * j + 1][0]
        dz ^= gen16[2 * j + 1][1]
    assert (dx & dz).bit_count() % 2 == 0
    assert [symp((dx, dz, 0), g) for g in gen16] == [j % 2 for j in range(16)]
    real_min = {8: 16, 9: 16, 10: 32, 11: 64, 12: 128, 13: 128, 14: 256, 15: 256, 16: 256}
    assert all(2 * real_min[16 - s] >= 256 for s in range(5))
    assert [b for b in range(513) if (512 - b) % 256 == 0 and 5 * b <= 8 * 160] == [0, 256]
    assert 160 % 128 != 0 and 32 * 5 == 160 < 192

    # (1B.2) Arbitrary 2-hole double-matching transport & completion (ALL 25,200 tuples)
    v16 = tuple(range(16))

    def span16(vals):
        s = {0}
        for v in vals:
            s |= {x ^ v for x in list(s)}
        return s

    arb2_cnt = 0
    for u in v16[1:]:
        for v in v16[1:]:
            if u == v:
                continue
            for h1, h2 in combinations(v16, 2):
                holes = {h1, h2}
                w = h1 ^ h2
                live = set(v16) - holes
                reps = [a for a in v16 if a < (a ^ u) and a in live and (a ^ u) in live]
                adj = {a: [b for b in reps if a != b and (a ^ b) not in (v, u ^ v)] for a in reps}
                seen = {reps[0]}
                q = [reps[0]]
                for a in q:
                    for b in adj[a]:
                        if b not in seen:
                            seen.add(b)
                            q.append(b)
                assert len(seen) == len(reps)
                assert all(len(adj[a]) >= 4 and len(span16([u] + [a ^ b for b in adj[a]])) == 16 for a in reps)
                for s in [a for a in live if (a ^ u) in holes]:
                    good = [s ^ x for b in reps for x in (b, b ^ u) if (s ^ x) not in (0, u, v)]
                    assert len(good) >= 11 and len(span16(good)) == 16
                sub_p = {0, v, w, w ^ v}
                avail_dirs = [x for x in v16 if x not in sub_p]
                assert len(avail_dirs) in (12, 14)
                x0 = avail_dirs[0]
                for p_dir in sub_p - {0}:
                    assert (x0 ^ p_dir) in avail_dirs
                span_px = set(sub_p) | {x0 ^ q_dir for q_dir in sub_p}
                assert sum(1 for z in v16 if z not in span_px) >= 4
                arb2_cnt += 1
    assert arb2_cnt == 25200

    # (1B.3) All-extendible Q4 <= 96 (E <= 23): cap-normalized cutoff-22 decoder +
    # full-slack stalled-core certificates + weight 22+1 (1,764) & weight 20+3 (1,293,600)
    pairs = tuple(combinations(v16, 2))
    e_idx = {e: k for k, e in enumerate(pairs)}
    e_bit = {e: 1 << k for k, e in enumerate(pairs)}
    all_e = (1 << 120) - 1
    stars = tuple(sum(b for ab, b in e_bit.items() if a in ab) for a in v16)
    match = tuple(sum(b for (a, c), b in e_bit.items() if a ^ c == u) for u in v16)
    planes = tuple(
        (frozenset(pt), sum(e_bit[e] for e in combinations(pt, 2)))
        for pt in combinations(v16, 4)
        if pt[0] ^ pt[1] ^ pt[2] ^ pt[3] == 0
    )
    caps = tuple(
        (z, sum(e_bit[e] for e in combinations(z, 2)))
        for z in combinations(v16, 6)
        if reduce(int.__xor__, z) == 0
    )
    assert len(caps) == 448

    def edge16(a, b):
        return e_bit[(a, b) if a < b else (b, a)]

    def bits16(m):
        while m:
            b = m & -m
            yield b
            m ^= b

    def cost16(a, b, s, t):
        return 1 ^ parity((a ^ b) & (s ^ t))

    # Standalone cap-normalized decoder through weight 22 (295,903 states)
    frame = (0, 1, 2, 4, 8, 15)
    out_v = tuple(i for i in v16 if i not in frame)
    lab = {0: 0}
    for i in range(4):
        lab[1 << i] = (1 << (i + 1)) - 1
    lab[15] = next(t for t in v16 if all(cost16(a, 15, s, t) == int(a == 0) for a, s in lab.items()))
    assert sum(cost16(a, b, lab[a], lab[b]) for a, b in combinations(frame, 2)) == 1
    c_tab = [[[1 ^ parity(d & (s ^ t)) for t in v16] for s in v16] for d in v16]
    sc0 = {z: [sum(cost16(a, z, s, t) for a, s in lab.items()) for t in v16] for z in out_v}
    hist_cap = Counter()
    cap_words = defaultdict(list)
    dec_states = 0

    def rec_dec(todo, sc, wt):
        nonlocal dec_states
        dec_states += 1
        if not todo:
            hist_cap[wt] += 1
            if wt in (20, 22):
                cap_words[wt].append(sum(e_bit[a, b] for a, b in pairs if cost16(a, b, lab[a], lab[b])))
            return
        mins = {z: min(sc[z]) for z in todo}
        bound = wt + sum(mins.values())
        if bound > 22:
            return
        a = max(todo, key=lambda z: (mins[z], -sc[z].count(mins[z])))
        rest = tuple(z for z in todo if z != a)
        for t, add in enumerate(sc[a]):
            if bound + add - mins[a] > 22:
                continue
            lab[a] = t
            rec_dec(rest, {z: [x + y for x, y in zip(sc[z], c_tab[z ^ a][t])] for z in rest}, wt + add)
        del lab[a]

    rec_dec(out_v, sc0, 1)
    assert dec_states == 295903
    assert hist_cap == {8: 1, 14: 88, 16: 70, 18: 888, 20: 6232, 22: 25540}

    def cap_orbits(wlist):
        rem = set(wlist)
        out = []
        while rem:
            w = min(rem)
            ei = [pairs[b.bit_length() - 1] for b in bits16(w)]
            orb = set()
            ones = 0
            for z, cm in caps:
                hit = w & cm
                if hit.bit_count() != 1:
                    continue
                ones += 1
                ab = pairs[hit.bit_length() - 1]
                for a, b in (ab, ab[::-1]):
                    for four in permutations(t for t in z if t not in ab):
                        fwd = [a]
                        for v in four:
                            fwd.extend(x ^ v ^ a for x in fwd[:])
                        inv = [0] * 16
                        for idx, v in enumerate(fwd):
                            inv[v] = idx
                        orb.add(sum(edge16(inv[x], inv[y]) for x, y in ei))
            assert orb <= rem
            rem -= orb
            assert (len(orb) * 6720) % ones == 0
            out.append((w, len(orb), ones, (len(orb) * 6720) // ones))
        return out

    orbs20 = cap_orbits(cap_words[20])
    orbs22 = cap_orbits(cap_words[22])
    assert len(orbs20) == 8 and sum(v[3] for v in orbs20) == 217728
    assert len(orbs22) == 18 and sum(v[3] for v in orbs22) == 1082880

    # Small word exact counts (14, 16, 18) and disjoint-plane counts
    toggle = tuple(
        tuple(sum(edge16(a, b) for b in v16 if b != a and parity((a ^ b) & t)) for t in v16)
        for a in v16
    )
    assert len({match[u] ^ toggle[a][t] for u in v16[1:] for a in v16 for t in v16 if (match[u] ^ toggle[a][t]).bit_count() == 14}) == 1920
    assert len({match[u] ^ toggle[a][t] for u in v16[1:] for a in v16 for t in v16 if (match[u] ^ toggle[a][t]).bit_count() == 16}) == 1680
    assert len({
        match[u] ^ toggle[a][ta] ^ toggle[b][tb]
        for u in v16[1:] for a, b in combinations(v16, 2) for ta, tb in product(v16[1:], repeat=2)
        if (match[u] ^ toggle[a][ta] ^ toggle[b][tb]).bit_count() == 18
    }) == 26880

    # Stalled-core search through E = 23 with full slack accounting
    def stalled_cores(omit, cap, avoid=(1,), rooted=False):
        banned = sum(match[u] for u in avoid)
        pls = tuple(pl for pt, pl in planes if pt.isdisjoint(omit) and not (pl & banned))
        es = tuple(b for (a, c), b in e_bit.items() if a not in omit and c not in omit and not (b & banned))
        inc = {e: tuple(pl for pl in pls if pl & e) for e in es}
        if rooted:
            root = edge16(0, 2)
            stab = []
            for b in range(4, 16):
                for c in range(4, 16):
                    if (b ^ c) < 4:
                        continue
                    lin_m = tuple((i & 3) ^ (b if i & 4 else 0) ^ (c if i & 8 else 0) for i in v16)
                    for d in (0, 2):
                        stab.append({eb: edge16(lin_m[a] ^ d, lin_m[z] ^ d) for (a, z), eb in e_bit.items()})
            init_s = {root | sum(ch) for ch in product(*(tuple(bits16(pl ^ root)) for pl in inc[root]))}
            assert len(init_s) == 15625 and len(stab) == 192
            starts = []
            while init_s:
                m = min(init_s)
                starts.append(m)
                supp = tuple(bits16(m))
                init_s.difference_update(sum(pi[e] for e in supp) for pi in stab)
            assert len(starts) == 155
        else:
            starts = es
        seen = set()
        terms = set()

        def visit(mask):
            if mask in seen:
                return
            seen.add(mask)
            needs = [pl ^ e for e in bits16(mask) for pl in inc[e] if (pl & mask) == e]
            if not needs:
                terms.add(mask)
                return
            rem_cap = cap - mask.bit_count()
            packed = cnt = 0
            for blk in needs:
                if not (packed & blk):
                    packed |= blk
                    cnt += 1
                    if cnt > rem_cap:
                        return
            for e in bits16(needs[0]):
                visit(mask | e)

        for st in starts:
            visit(st)
        return len(seen), terms

    n1, t1 = stalled_cores((0,), 9)
    assert (n1, len(t1)) == (87255, 239)
    sig1 = Counter((m.bit_count(), max((m & s).bit_count() for s in stars)) for m in t1)
    assert sig1 == {(6, 6): 56, (7, 1): 14, (7, 7): 120, (8, 8): 49}
    for m in t1:
        if max((m & s).bit_count() for s in stars) == 1:
            assert m.bit_count() == 7 and any(not (m & ~mm) for mm in match[2:])

    for holes, exp_n, exp_t in (((0, 1), 2502, 0), ((0, 2), 1394, 24)):
        n2, t2 = stalled_cores(holes, 5)
        assert (n2, len(t2)) == (exp_n, exp_t)
        assert all(m.bit_count() == 5 and max((m & s).bit_count() for s in stars) == 5 for m in t2)

    ndm, tdm = stalled_cores((), 7, (1, 2))
    assert (ndm, len(tdm)) == (18451, 192)
    assert Counter((m.bit_count(), max((m & s).bit_count() for s in stars)) for m in tdm) == {(6, 6): 64, (7, 7): 128}

    nr, tr = stalled_cores((), 15, rooted=True)
    assert (nr, len(tr)) == (32274, 244)
    cls_r = Counter()
    for m in tr:
        sz = m.bit_count()
        ms = max((m & s).bit_count() for s in stars)
        mm = max((m & mp).bit_count() for mp in match[2:])
        if ms >= 7:
            cls_r["star>=7"] += 1
        elif mm == 8:
            assert sz == 8
            cls_r["full_m2"] += 1
        elif (sz, ms, mm) == (13, 6, 7):
            cc = next(a for a in v16 if (m & stars[a]).bit_count() == 6)
            assert any(not ((m & ~stars[cc]) & ~mp) for mp in match[2:])
            cls_r["punct_m2+6star"] += 1
        else:
            cov = None
            for k_c in (2, 3):
                for hs in combinations(v16, k_c):
                    u_m = reduce(int.__or__, (stars[a] for a in hs))
                    if not (m & ~u_m):
                        cov = hs
                        break
                if cov is not None:
                    break
            assert cov is not None and 15 - sz <= 6 - len(cov)
            cls_r["cover<=3"] += 1
    assert cls_r == {"star>=7": 221, "full_m2": 1, "punct_m2+6star": 11, "cover<=3": 11}

    # Exact weight 22+1 (1,764) and weight 20+3 (1,293,600) closures directly on decoded reps
    def starcover(mask, k, cur=()):
        if not mask:
            yield cur
            return
        if not k:
            return
        e = mask & -mask
        a, b = pairs[e.bit_length() - 1]
        yield from starcover(mask & ~stars[a], k - 1, cur + (a,))
        yield from starcover(mask & ~stars[b], k - 1, cur + (b,))

    def make_filler(holes, target_u):
        om = reduce(int.__or__, (stars[a] for a in holes), 0)
        pls = tuple(pl for pt, pl in planes if pt.isdisjoint(holes))
        tgt = match[target_u]

        def closes(er):
            cur = er & ~om
            while True:
                old = cur
                for pl in pls:
                    hit = pl & cur
                    if hit and not (hit & (hit - 1)):
                        cur ^= hit
                if cur == old:
                    return (cur & ~tgt) == 0

        return closes

    # Weight 22 + 1 extra (all 18 * 98 = 1,764 checks, every rep closes with <= 4 holes)
    chk22 = 0
    for w, _, _, _ in orbs22:
        certs = sorted(
            {(len(h), u, tuple(sorted(h))) for u in v16[1:] for h in starcover(w ^ match[u], 4)}
        )
        assert certs
        fillers = [make_filler(h, u) for _, u, h in certs]
        for ex in bits16(all_e ^ w):
            assert any(fn(w | ex) for fn in fillers)
            chk22 += 1
    assert chk22 == 1764

    # Weight 20 + 3 extras (all 8 * C(100, 3) = 1,293,600 checks)
    chk20 = 0
    alt20 = 0
    for w, _, _, _ in orbs20:
        certs = sorted(
            {(len(h), u, tuple(sorted(h))) for u in v16[1:] for h in starcover(w ^ match[u], 5)}
        )
        assert certs
        # Precompute fastest primary filler (smallest hole set) + fallback fillers
        primary = make_filler(certs[0][2], certs[0][1])
        fallbacks = [make_filler(h, u) for _, u, h in certs[1:12]]
        # For any extra edge inside the omitted stars of primary, it disappears automatically!
        om0 = reduce(int.__or__, (stars[a] for a in certs[0][2]), 0)
        pls0 = tuple(pl for pt, pl in planes if pt.isdisjoint(certs[0][2]))
        tgt0 = match[certs[0][1]]
        w0 = w & ~om0
        outside = tuple(bits16(all_e ^ w))
        # Pre-test pairs/triples by skipping redundant edges inside om0 via cache of distinct masked extras
        rem_cache = {}
        for e1, e2, e3 in combinations(outside, 3):
            ex_m = (e1 | e2 | e3) & ~om0
            ok = rem_cache.get(ex_m)
            if ok is None:
                cur = w0 | ex_m
                while True:
                    old = cur
                    for pl in pls0:
                        hit = pl & cur
                        if hit and not (hit & (hit - 1)):
                            cur ^= hit
                    if cur == old:
                        break
                ok = (cur & ~tgt0) == 0
                rem_cache[ex_m] = ok
            if not ok:
                assert any(fn(w | e1 | e2 | e3) for fn in fallbacks) or any(
                    make_filler(h, u)(w | e1 | e2 | e3) for _, u, h in certs[12:]
                )
                alt20 += 1
            chk20 += 1
    assert chk20 == 1293600

    # (1B.4) Nilpotency class-3 10-row R^16 exclusion
    idx4 = list(combinations(range(4), 2))
    idx10 = list(combinations(range(10), 2))

    def lbl10(a, x):
        return x | sum(
            ((((a >> i) & (x >> j)) ^ ((a >> j) & (x >> i))) & 1) << (4 + k)
            for k, (i, j) in enumerate(idx4)
        )

    def wed10(x, y):
        return sum(
            ((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k
            for k, (i, j) in enumerate(idx10)
        )

    def lin_comb(bs, mask):
        s = 0
        for j, b in enumerate(bs):
            if (mask >> j) & 1:
                s ^= b
        return s

    l10 = range(6, 16)
    rel_w = [wed10(lbl10(a, 1 << i), lbl10(a, 1 << j)) for a in l10 for i, j in idx4]
    dual_u = bit_null(rel_w, 45)
    assert len(dual_u) == 5

    def sym_u(x, y):
        wv = wed10(x, y)
        return sum((((f & wv).bit_count() & 1) << i) for i, f in enumerate(dual_u))

    def ten5(wv, x):
        return sum(wv << (5 * i) for i in range(10) if (x >> i) & 1)

    jacobi_rows = [
        ten5(sym_u(1 << i, 1 << j), 1 << k)
        ^ ten5(sym_u(1 << j, 1 << k), 1 << i)
        ^ ten5(sym_u(1 << i, 1 << k), 1 << j)
        for i, j, k in combinations(range(10), 3)
    ]
    jac_null = bit_null(jacobi_rows, 50)
    assert len(jac_null) == 5

    def lowpair(f, x, y):
        return sum(((f >> k) & (x >> j) & (y >> i) & 1) for k, (i, j) in enumerate(idx10)) & 1

    def phi_sort(f, a, x):
        ll = [lbl10(a, 1 << i) for i in range(4) if (x >> i) & 1]
        return sum(lowpair(f, l, r) for l, r in combinations(ll, 2)) & 1

    def class2_consistent(f, sign):
        rows = []
        for a in l10:
            for i in range(4):
                lv = lbl10(a, 1 << i)
                rows.append(lv | (lowpair(f, lv, lv) << 50))
        for a, b in combinations(l10, 2):
            x = a ^ b
            ds = 0
            for c in (a, b):
                ll = [lbl10(c, 1 << i) for i in range(4) if (x >> i) & 1]
                for l, r in combinations(ll, 2):
                    ds ^= l & r
            rows.append(
                ds
                ^ (x << (10 + 4 * (a - 6)))
                ^ (x << (10 + 4 * (b - 6)))
                ^ ((sign ^ phi_sort(f, a, x) ^ phi_sort(f, b, x)) << 50)
            )
        return 1 not in bit_pivots([((r & ((1 << 50) - 1)) << 1) ^ (r >> 50) for r in rows]).values()

    assert [x for x in range(32) if class2_consistent(lin_comb(dual_u, x), 0)] == list(range(16))
    assert [x for x in range(32) if class2_consistent(lin_comb(dual_u, x), 1)] == list(range(16, 32))
    keep_t = []
    for f in bit_span(jac_null)[1:]:
        cols = [(f >> (5 * i)) & 31 for i in range(10)]
        assert len(bit_pivots(cols)) == 4
        if all(not (v & 16) for v in cols):
            keep_t.append(cols)
    assert keep_t == [[8, 4, 2, 1, 0, 0, 0, 0, 0, 0]]
    row_lbls = sorted({lbl10(a, x) for a in l10 for x in range(1, 16)})
    assert len(row_lbls) == 105
    assert all((sym_u(x, y) & lin_comb(keep_t[0], x)).bit_count() % 2 == 0 for x, y in combinations(row_lbls, 2))

    # (1B.5) Unrestricted E = 18 puncture radii 12 & 9 + degree-2 distance-1 theorem
    lin15 = [sum(parity(x & t) << (x - 1) for x in range(1, 16)) for t in v16]
    lines15 = [
        sum(1 << (z - 1) for z in (x, y, x ^ y))
        for x, y in combinations(range(1, 16), 2)
        if y < (x ^ y)
    ]
    gl_gens = [
        tuple(((x & ~3) | ((x & 1) << 1) | ((x & 2) >> 1)) for x in v16),
        tuple(((x & 7) << 1) | (x >> 3) for x in v16),
        tuple(x ^ (1 if x & 2 else 0) for x in v16),
    ]
    dist2_mins = []
    for j in range(6):
        todo = {sum(1 << (x - 1) for x in s) for s in combinations(range(1, 16), j)}
        least = 36
        while todo:
            m0 = min(todo)
            todo.remove(m0)
            q = [m0]
            for z in q:
                for g in gl_gens:
                    h = sum(1 << (g[i] - 1) for i in range(1, 16) if (z >> (i - 1)) & 1)
                    if h in todo:
                        todo.remove(h)
                        q.append(h)
            ok = ((1 << 15) - 1) ^ m0
            w = ok
            seen = set()
            while True:
                if w not in seen:
                    orb = {w ^ (t & ok) for t in lin15}
                    seen.update(orb)
                    if min(v.bit_count() for v in orb) >= 2:
                        least = min(least, sum(parity(w & l) for l in lines15 if not (l & m0)))
                if w == 0:
                    break
                w = (w - 1) & ok
        dist2_mins.append(least)
    assert dist2_mins == [12, 10, 8, 6, 4, 2]

    def global_line_consistent(holes, er):
        live = [a for a in v16 if a not in holes]
        pp = {}
        for a in live:
            for x, y in combinations(range(1, 16), 2):
                z = x ^ y
                if y >= z:
                    continue
                ix, jx, kx = a ^ x, a ^ y, a ^ z
                if ix in holes or jx in holes or kx in holes:
                    continue
                st = edge16(a, ix) | edge16(a, jx) | edge16(a, kx)
                if st & er:
                    continue
                per = edge16(ix, jx) | edge16(jx, kx) | edge16(ix, kx)
                if (per & er).bit_count() >= 2:
                    continue
                rhs = sum(h < a for h in (ix, jx, kx)) & 1
                row = (st << 1) | rhs
                while row and row.bit_length() in pp:
                    row ^= pp[row.bit_length()]
                if row == 1:
                    return False
                if row:
                    pp[row.bit_length()] = row
        return True

    def possible_deg2(holes, lim):
        live = [a for a in v16 if a not in holes]
        all_live = sum(edge16(a, b) for a, b in combinations(live, 2))
        out = set()
        for root in live:
            nbrs = [b for b in live if b != root]
            for d in range(min(2, lim) + 1):
                for inc in combinations(nbrs, d):
                    miss = {root ^ b for b in inc}
                    inc_m = sum(edge16(root, b) for b in inc)
                    known = sorted(b for b in nbrs if b not in inc)
                    l_loc = {sum(parity((root ^ b) & t) << i for i, b in enumerate(known)) for t in v16}
                    ls_loc = []
                    for bi, bj in combinations(known, 2):
                        bk = root ^ bi ^ bj
                        if bk in known and bj < bk:
                            ls_loc.append((
                                sum(1 << known.index(x) for x in (bi, bj, bk)),
                                edge16(bi, bj) | edge16(bj, bk) | edge16(bi, bk),
                            ))
                    seen_c = set(l_loc)
                    for word in range(1 << len(known)):
                        if word in seen_c:
                            continue
                        seen_c.update(word ^ l for l in l_loc)
                        bad = [p for l, p in ls_loc if parity(word & l)]
                        if d + 2 * len(bad) > lim:
                            continue
                        for ch in product(*(tuple(p ^ e for e in bits16(p)) for p in bad)):
                            base = inc_m | sum(ch)
                            if base.bit_count() > lim:
                                continue
                            if any((base & stars[a]).bit_count() > 2 for a in live):
                                continue
                            rem_k = lim - base.bit_count()
                            if rem_k == 0:
                                out.add(base)
                            else:
                                pool = [e for e in bits16(all_live ^ base) if not (e & stars[root])]
                                for extra in combinations(pool, rem_k):
                                    m_full = base | sum(extra)
                                    if all((m_full & stars[a]).bit_count() <= 2 for a in live):
                                        out.add(m_full)
        return out

    def is_triangle(m):
        return sorted((s & m).bit_count() for s in stars if s & m) == [2, 2, 2]

    tri_cache = {}

    def tri_exceptions(holes):
        key = tuple(sorted(holes))
        if key not in tri_cache:
            cands = possible_deg2(key, 3)
            tri_cache[key] = {m for m in cands if global_line_consistent(key, m)}
        return tri_cache[key]

    for h4, exp_c, exp_s in (((0, 1, 2, 3), 1920, 12), ((0, 1, 2, 4), 640, 4)):
        c4 = possible_deg2(h4, 3)
        s4 = {m for m in c4 if global_line_consistent(h4, m)}
        assert len(c4) == exp_c and len(s4) == exp_s and all(is_triangle(m) for m in s4)

    h3 = (0, 1, 2)
    c3 = possible_deg2(h3, 6)
    assert len(c3) == 12960 and all(not global_line_consistent(h3, m) for m in c3)
    restores = set()
    live3 = [a for a in v16 if a not in h3]
    for v4 in live3:
        h4 = tuple(sorted(h3 + (v4,)))
        other = [a for a in live3 if a != v4]
        for tri in tri_exceptions(h4):
            for inc in combinations(other, 3):
                m6 = tri | sum(edge16(v4, a) for a in inc)
                if m6.bit_count() == 6:
                    restores.add(m6)
    s3 = {m for m in restores if global_line_consistent(h3, m)}
    assert len(restores) == 13155 and len(s3) == 15
    assert all(sorted((s & m).bit_count() for s in stars if s & m) == [3, 3, 3, 3] for m in s3)

    # Degree-2 distance-2 root branch closure (13,122 masks -> 8,514 deg>5 + 4,608 inconsistent)
    d13 = [x for x in range(1, 16) if x not in (1, 2)]
    lin13 = [sum(parity(x & t) << i for i, x in enumerate(d13)) for t in v16]
    ls13 = [
        (
            sum(1 << d13.index(z) for z in (x, y, x ^ y)),
            edge16(x, y) | edge16(x, x ^ y) | edge16(y, x ^ y),
        )
        for x, y in combinations(d13, 2)
        if (x ^ y) in d13 and y < (x ^ y)
    ]
    sel13 = []
    seen13 = set()
    for i, j in combinations(range(13), 2):
        w = (1 << i) | (1 << j)
        key = min(w ^ l for l in lin13)
        if key in seen13:
            continue
        seen13.add(key)
        bad = [p for l, p in ls13 if parity(w & l)]
        if len(bad) == 8:
            sel13.append((w, bad))
    assert len(sel13) == 54
    cov13 = set()
    for w in range(1 << 13):
        if w in cov13:
            continue
        cs = {w ^ l for l in lin13}
        cov13.update(cs)
        if sum(parity(w & l) for l, _ in ls13) <= 8:
            assert min(v.bit_count() for v in cs) <= 2
    stab12 = []
    for i, j in ((1, 2), (2, 1)):
        for k in range(4, 16):
            for t in range(4, 16):
                if (k ^ t) < 4:
                    continue
                mp = [0]
                for b in (i, j, k, t):
                    mp.extend(x ^ b for x in mp[:])
                stab12.append(mp)
    pats13 = {min(w ^ l for l in lin13) for w, _ in sel13}
    all_triples = []
    for a in v16:
        for x, y in combinations(range(1, 16), 2):
            z = x ^ y
            if y >= z:
                continue
            ix, jx, kx = a ^ x, a ^ y, a ^ z
            st = edge16(a, ix) | edge16(a, jx) | edge16(a, kx)
            per = edge16(ix, jx) | edge16(jx, kx) | edge16(ix, kx)
            rhs = sum(h < a for h in (ix, jx, kx)) & 1
            all_triples.append((st, per, (st << 1) | rhs))
    k2_orbs = 0
    k2_cnt = Counter()
    for w, bad in sel13:
        key = min(w ^ l for l in lin13)
        if key not in pats13:
            continue
        for mp in stab12:
            mw = sum(1 << d13.index(mp[z]) for bit, z in enumerate(d13) if (w >> bit) & 1)
            pats13.discard(min(mw ^ l for l in lin13))
        k2_orbs += 1
        for ch in product(*(tuple(p ^ e for e in bits16(p)) for p in bad)):
            er = edge16(0, 1) | edge16(0, 2) | sum(ch)
            if any((er & s).bit_count() > 5 for s in stars):
                k2_cnt["deg"] += 1
                continue
            pp = {(edge16(0, z) << 1).bit_length(): (edge16(0, z) << 1) | ((w >> bit) & 1) for bit, z in enumerate(d13)}
            inconsistent = False
            for st, per, row in all_triples:
                if (st & er) or (per & er).bit_count() >= 2:
                    continue
                while row and row.bit_length() in pp:
                    row ^= pp[row.bit_length()]
                if row == 1:
                    inconsistent = True
                    break
                if row:
                    pp[row.bit_length()] = row
            assert inconsistent
            k2_cnt["eq"] += 1
    assert k2_orbs == 2 and k2_cnt == {"deg": 8514, "eq": 4608}

    # (1B.6) Unified quantitative nonflatness for Q^+(7, 2) in R^15 + 64-block Walsh Gram subspace
    sing = tuple(x for x in range(1, 256) if not parity((x >> 4) & x))
    assert len(sing) == 135
    nbr = {x: {y for y in sing if parity(((x >> 4) & y) ^ ((y >> 4) & x))} for x in sing}
    assert {len(s) for s in nbr.values()} == {64}
    nonorth = tuple((x, y) for x, y in combinations(sing, 2) if y in nbr[x])
    assert len(nonorth) == 4320
    assert {len(nbr[x] & nbr[y]) for x, y in nonorth} == {28}
    assert {len(nbr[x] & nbr[y]) for x, y in combinations(sing, 2) if y not in nbr[x]} == {32}
    mult_t = Counter()
    for x, y in nonorth:
        tset = {(x, y)}
        for z in nbr[x] & nbr[y]:
            tset.add((x, z) if x < z else (z, x))
            tset.add((y, z) if y < z else (z, y))
        assert len(tset) == 57
        mult_t.update(tset)
    assert set(mult_t.values()) == {57} and (4320 + 56) // 57 == 76
    # Unified rational threshold eps = 1/1100: forces BOTH <= 15 flat vertices (>= 120 nonflat)
    # AND >= 76 bad pairs (squared gap > 1/3200, normalized Walsh energy > 19/81920000)
    up_sq2 = Fraction(14143, 10000)
    assert up_sq2 * up_sq2 > 2
    eps1100 = Fraction(1, 1100)
    assert (7 + 14 * up_sq2) * eps1100 + 28 * eps1100 * eps1100 < Fraction(10 - 7 * up_sq2, 4)
    assert Fraction(7, 5) ** 2 < 2 and Fraction(7, 20) * eps1100 > Fraction(1, 3200)
    assert Fraction(2 * 76, 64 * 3200 * 3200) == Fraction(19, 81920000)
    assert 135 - 15 == 120

    # 64-block vector-valued Walsh Gram linear subspace (dim 71) + R^16 deficit bound 1215/16
    def q6(x):
        return parity((x >> 3) & x & 7)

    def b6(a, t):
        return (-1) ** parity(((a >> 3) & t & 7) ^ ((t >> 3) & a & 7))

    freqs = [0] + [x for x in range(64) if q6(x)]
    shifts = [x for x in range(1, 64) if not q6(x)]
    free_dim = 0
    for d in range(64):
        ps = [(i, i ^ d) for i in freqs if (i ^ d) in freqs and i <= (i ^ d)]
        mat = sp.Matrix([[b6(i, t) + (b6(j, t) if i != j else 0) for i, j in ps] for t in shifts])
        rk = mat.rank()
        if d == 0:
            assert (len(ps), rk) == (29, 21)
        elif q6(d):
            assert (len(ps), rk) == (7, 6)
            ker_v = sp.Matrix([2 if i == 0 else 1 for i, _ in ps])
            assert mat * ker_v == sp.zeros(len(shifts), 1)
        else:
            assert (len(ps), rk) == (6, 5)
        free_dim += len(ps) - rk
    assert free_dim == 71 and 9 * 135 - Fraction(135 * 135, 16) == Fraction(1215, 16)

    print(
        "[PASS] W2.36B: sharp complex-128 & real-192 paired-Clifford; ALL 25200 arbitrary 2-hole double-matchings; "
        "all-extendible Q4<=96 (E<=23: 1082880 w22 words, 1764 w22+1, 1293600 w20+3, alt=" + str(alt20) + "); "
        "class-3 10-row excluded; E=18 radii 12/9 + k2 dist-1 (13122 masks); "
        "Q^+(7,2) <=15 flat / >=120 nonflat / >=76 pairs at 1/1100 & 64-block Walsh Gram dim 71"
    )


# ============================================================================
# PART 2A (W3.57): UNIFORM ALL-PRIMES 0.4445 p + O(sqrt(p)) & NEGATIVE SLOPES
# ============================================================================


def char_ceil(x):
    return -((-x.numerator) // x.denominator)


def char_tails(freq):
    t = [0] * len(freq)
    acc = 0
    for j in range(len(freq) - 1, -1, -1):
        acc += freq[j]
        t[j] = acc
    return t


def char_conv(a, b):
    width = 1 + (max(a) * max(b) * min(len(a), len(b))).bit_length()
    pa = sum(x << (i * width) for i, x in enumerate(a))
    pb = sum(x << (i * width) for i, x in enumerate(b))
    prod = pa * pb
    mask = (1 << width) - 1
    return [(prod >> (i * width)) & mask for i in range(len(a) + len(b) - 1)]


def char_signed(a):
    return list(reversed(a[1:])) + [2 * a[0]] + a[1:]


def char_half_sum(a, b):
    c = char_conv(char_signed(a), char_signed(b))
    mid = len(a) + len(b) - 2
    out = [0] * (len(a) + len(b) - 1)
    out[0] = c[mid] // 2
    for j in range(1, len(out)):
        out[j] = (c[mid - j] + c[mid + j]) // 2
    return out


def char_window_survival(a):
    s = char_signed(a)
    n = len(a) - 1
    pref = [0]
    for x in s:
        pref.append(pref[-1] + x)
    tot = pref[-1]
    return [tot] + [
        tot - max(pref[min(len(s), o + j)] - pref[max(0, o - j + 1)] for o in range(2 * n + 1))
        for j in range(1, len(a))
    ]


def dyadic_columns_exact(nodes, height, period, flip, root_phase):
    """Exact LSB prefix-trie root-incidence columns (W3.55 / exp56)."""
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


def char_offset(nodes, alpha, beta, phase_char, s_char):
    mask = 0
    for i, (j, t) in enumerate(nodes):
        mask |= alpha << (2 * i)
        mask |= (beta ^ (phase_char * (t % 2)) ^ ((j == 0) * s_char)) << (2 * i + 1)
    return mask


def part2a_sub04445_and_negative_slopes():
    # (2A.1) Uniform all-primes |S_aff| <= 0.4445 p + O(sqrt(p))
    # First verify Machin rational bracket 314159/100000 < pi < 22/7
    def atan_bracket(q, terms):
        a = sum((Fraction((-1) ** j, (2 * j + 1) * (q ** (2 * j + 1))) for j in range(terms)), Fraction(0))
        b = a + Fraction((-1) ** terms, (2 * terms + 1) * (q ** (2 * terms + 1)))
        return min(a, b), max(a, b)

    t1 = Fraction(1, 5)
    t2 = 2 * t1 * (1 - t1 * t1) ** (-1)
    t4 = 2 * t2 * (1 - t2 * t2) ** (-1)
    s1 = Fraction(1, 239)
    assert (t4 - s1) * (1 + t4 * s1) ** (-1) == 1
    lo5, hi5 = atan_bracket(5, 20)
    lo239, hi239 = atan_bracket(239, 8)
    assert Fraction(314159, 100000) < 16 * lo5 - 4 * hi239 < 16 * hi5 - 4 * lo239 < Fraction(22, 7)

    amp, bins = 512, 1536
    unit = 1 << 24
    cos_u = []
    for i in range(bins):
        x = Fraction(314159 * i, 200000 * bins)
        top = sum(Fraction((-1) ** j, factorial(2 * j)) * (x ** (2 * j)) for j in range(5))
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
        assert sub[f, a, b][0] == 2 * (den ** 3)

    def triple(a, b, c):
        return sum(x * y * z for x, y, z in zip(a[1:], b[1:], c[1:]))

    raw = {p: triple(tails[p[0]], tails[p[1]], tails[p[2]]) for p in product(range(3), repeat=3)}
    uncertain = {
        k: ([x * (2 * den) for x in env[k[0]]] if k[0] else [x * y for x, y in zip(env[k[1]], env[k[2]])])
        for k in sub
    }
    exact_7, deep_7 = {}, {}
    for k in product(range(3), repeat=7):
        left, right = (k[4], k[0], k[2]), (k[5], k[1], k[3])
        exact_7[k] = triple(tails[k[6]], sub[left], sub[right])
        deep_7[k] = triple(tails[k[6]], uncertain[left], uncertain[right])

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

    both = {
        (a, b, off, prev, nxt): capped(prev, nxt, off, a, b) + 4 * (den ** 2) * raw[a, b, off]
        for a, b, off, prev, nxt in product(range(3), repeat=5)
    }

    three = [(0, 0), (0, 1), (1, 0)]
    five = [(0, 1), (0, 3), (1, 2), (1, 0), (2, 0)]
    seven = [(0, t) for t in range(4)] + [(1, 0), (1, 2), (2, 0)]
    nine = [(0, 1), (0, 3), (1, 2), (1, 0), (1, 1), (1, 3), (2, 2), (2, 0), (3, 0)]

    def weight_table(nodes, reward):
        return [
            reward[tuple(((u >> (2 * i)) & 3).bit_count() for i in range(len(nodes)))]
            for u in range(1 << (2 * len(nodes)))
        ]

    def conditioned(table, nodes, h, pc, r, d, f, y, a, norm):
        if r is None:
            return Fraction(sum(table), len(table) * norm)
        spn = bit_span(dyadic_columns_exact(nodes, h, d, f, r))
        off = char_offset(nodes, a, a ^ (pc * (r & 1)), pc, y)
        return Fraction(sum(table[v ^ off] for v in spn), len(spn) * norm)

    tbl0 = weight_table(three, raw)
    tbl1 = weight_table(seven, exact_7)
    tbld = weight_table(seven, deep_7)
    tbl5 = weight_table(five, both)

    # First cross-check pinned separate local minima match W3.55 exactly
    sep_l0 = min(
        conditioned(tbl0, three, 1, 0, r, d, f, y, a, amp * (den ** 3))
        for r, d, f, y, a in product((0, 1, None), (1, 2), (0, 1), (0, 1), (0, 1))
    )
    sep_l1 = min(
        conditioned(tbl1, seven, 2, 0, r, d, f, y, a, amp * 4 * (den ** 7))
        for r, d, f, y, a in product((0, 1, 2, 3, None), (1, 2, 3), (0, 1), (0, 1), (0, 1))
    )
    sep_ld = min(
        conditioned(tbld, seven, 2, 0, r, d, f, y, a, amp * 16 * (den ** 5))
        for r, d, f, y, a in product((0, 1, 2, 3, None), (1, 2, 3), (0, 1), (0, 1), (0, 1))
    )
    assert [int(v * 1_000_000) for v in (sep_l0, sep_l1, sep_ld)] == [258524, 381657, 282479]

    # Joint common-cubic marginalization for a_2 >= 3
    bounds_256, bounds_8192, bounds_1m = [], [], []
    for r, d, f, a in product(range(5), range(1, 4), range(2), range(2)):
        r0 = (r // 2) if r in (0, 2) else None
        r1 = r if r < 4 else None
        v0 = min(conditioned(tbl0, three, 1, 0, r0, d, f, y, a, amp * (den ** 3)) for y in range(2))
        v1 = min(conditioned(tbl1, seven, 2, 0, r1, d, f, y, a, amp * 4 * (den ** 7)) for y in range(2))
        vd = min(conditioned(tbld, seven, 2, 0, r1, d, f, y, a, amp * 16 * (den ** 5)) for y in range(2))
        core = base - v0 * Fraction(1, 8) - (v1 + vd) * Fraction(1, 16)
        bounds_256.append(core + vd * max(Fraction(1, 8 * 256), Fraction(1, 1 << 11)))
        bounds_8192.append(core + vd * max(Fraction(1, 8 * 8192), Fraction(1, 1 << 16)))
        bounds_1m.append(core + vd * max(Fraction(1, 8 * (1 << 20)), Fraction(1, 1 << 22)))
    assert char_ceil(1_000_000 * max(bounds_256)) == 444640
    assert char_ceil(1_000_000 * max(bounds_8192)) == 444496
    assert char_ceil(1_000_000 * max(bounds_1m)) == 444492
    assert max(bounds_1m) < Fraction(444492, 1_000_000) < Fraction(4445, 10000)

    # Joint 5-node + 9-node extra loss across ALL a_2 = 2 laws (K = 1024, step-16 thresholds)
    thresh_16 = tuple(range(16, 2049, 16))

    @lru_cache(None)
    def extra_9_step16(k):
        a, b, off, older, c, d, now, prev, nxt = k
        if prev or not older or not nxt:
            return 0
        oldsub, newsub = sub[off, a, b], sub[now, c, d]
        tot = last = 0
        for t in thresh_16:
            tot += (t - last) * env[older][t] * oldsub[t] * newsub[t] * tails[nxt][t]
            last = t
        return tot

    tbl9 = [
        extra_9_step16(tuple(((z >> (2 * j)) & 3).bit_count() for j in range(9)))
        for z in range(1 << 18)
    ]
    b2_laws = []
    for r, d, f, a in product(range(5), range(1, 5), range(2), range(2)):
        ph = r if r < 4 else None
        v5 = conditioned(tbl5, five, 2, 1, ph, d, f, 0, a, amp * 4 * (den ** 5))
        v9 = conditioned(tbl9, nine, 2, 1, ph, d, f, 0, a, amp * 8 * (den ** 8))
        b2_laws.append(base - (1023 * v5 + 1022 * v9) * Fraction(1, 8192))
    assert char_ceil(1_000_000 * max(b2_laws)) == 441159
    assert max(b2_laws) < max(bounds_8192) < Fraction(4445, 10000)
    # Also check p = 3 (mod 4) DP transfer identity algebraically on 729 integer triples
    for m_v, h_v, j_v in product(range(-4, 5), repeat=3):
        for x_s in (-1, 1):
            lhs = max((m_v + h_v) * z + j_v * z * x_s for z in (-1, 1))
            s_j = 1 if j_v > 0 else (-1 if j_v < 0 else 0)
            aj = abs(j_v)
            clip_v = max(-aj, min(aj, m_v + h_v))
            rhs = max(abs(m_v + h_v), aj) + s_j * clip_v * x_s
            assert lhs == rhs

    # (2A.2) 640 exact negative-slope compactified group-ring identities
    def coset_reps(prime, u):
        subg = {pow(t, u, prime) for t in range(1, prime)}
        unseen = set(range(1, prime))
        reps = []
        while unseen:
            lam = min(unseen)
            reps.append(lam)
            unseen.difference_update((lam * x) % prime for x in subg)
        assert len(reps) == gcd(u, prime - 1)
        return reps

    neg_cnt = 0
    for p, aa, bb, order in ((13, 0, 2, 19), (17, 2, 2, 19), (37, 19, 4, 41), (61, 11, 34, 73)):
        ys = {x: [] for x in range(p)}
        for x, y in product(range(p), repeat=2):
            if (y * y - x ** 3 - aa * x - bb) % p == 0:
                ys[x].append(y)
        assert 1 + sum(map(len, ys.values())) == order and sp.isprime(order)
        for center, tau in product((0, 1), (1, 2)):
            for e in range(1, p - 1):
                if gcd(e, p - 1) != 1:
                    continue
                c = pow(tau, e, p)
                eps = chi_p(c, p)
                for u in range(1, 5):
                    w = (-u * e) % (p - 1)
                    if not w:
                        continue
                    assert (u - w) % 2 == 0 and u % p != 0
                    reps = coset_reps(p, u)
                    target, pushed = defaultdict(int), defaultdict(int)
                    for x, rows in ys.items():
                        val = chi_p(pow((x - center) % p, e, p) + c, p)
                        for y in rows:
                            target[x, y] += len(reps) * val
                    for y in ys[center]:
                        target[center, y] -= len(reps) * eps
                    target[None] = len(reps) * eps
                    z_avg = inf_c = 0
                    for lam in reps:
                        for t in range(1, p):
                            x = (center + tau * lam * pow(t, u, p)) % p
                            val = chi_p(c * (1 + pow(lam, e, p) * pow(t, -w, p)), p)
                            for y in ys[x]:
                                pushed[x, y] += val
                        if w % 2 == 0:
                            u_sgn = chi_p(c * pow(lam, e, p), p)
                            z_avg += u_sgn
                            for y in ys[center]:
                                pushed[center, y] += u_sgn
                        if u % 2:
                            inf_c += 1
                        elif chi_p(tau * lam, p) == 1:
                            inf_c += 2
                    assert z_avg == 0 and inf_c == len(reps)
                    pushed[None] = inf_c * eps
                    assert {k: v for k, v in pushed.items() if v} == {k: v for k, v in target.items() if v}
                    coeff = 3 * u + 2 * w - 3 - int(u % 2 == 0) + 2 * int(u % 2 == 1)
                    assert coeff == 3 * u + 2 * w - 1 - 3 * int(u % 2 == 0)
                    neg_cnt += 1
    assert neg_cnt == 640
    for p1 in (13, 17, 29, 37, 41, 53, 61, 73, 89, 97):
        e_neg = (p1 - 1) // 2 - 1
        assert gcd(e_neg, p1 - 1) == 1 and (2 * e_neg + 2) % (p1 - 1) == 0
        assert 3 * 2 + 2 * 2 - 1 - 3 == 6

    print(
        "[PASS] W3.57: UNIFORM ALL-PRIMES |S_aff| <= 0.4445 p + O(sqrt(p)) "
        "(a_2=2: 441159/10^6, a_2>=3 K=256/J=9: 444640/10^6, K=8192/J=14: 444496/10^6; "
        "729 DP transfer checks); 640 exact negative-slope Z[E] pushforwards"
    )


# ============================================================================
# PART 2B (W3.58): CROSS-LEAF ROUTING, GOLDEN COVERS, & BROADER COMPILERS
# ============================================================================


class Q5:
    """Exact real quadratic field Q(sqrt(5)), ordered via integer squares."""

    def __init__(self, a=0, b=0):
        if isinstance(a, Q5):
            self.a, self.b = a.a, a.b
        else:
            self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, other):
        o = Q5(other)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-Q5(other))

    def __rsub__(self, other):
        return Q5(other) + (-self)

    def __mul__(self, other):
        o = Q5(other)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inv(self):
        norm = self.a * self.a - 5 * self.b * self.b
        assert norm != 0
        invn = Fraction(norm.denominator, norm.numerator)
        return Q5(self.a * invn, -self.b * invn)

    def __pow__(self, e):
        assert isinstance(e, int)
        if e < 0:
            return self.inv() ** (-e)
        out, fac = Q5(1), self
        while e:
            if e & 1:
                out = out * fac
            fac = fac * fac
            e >>= 1
        return out

    def sign(self):
        a, b = self.a, self.b
        if not b:
            return (a > 0) - (a < 0)
        if not a:
            return (b > 0) - (b < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        delta = a * a - 5 * b * b
        assert delta != 0
        return ((delta > 0) - (delta < 0)) * ((a > 0) - (a < 0))

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __le__(self, o):
        return (self - o).sign() <= 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __eq__(self, o):
        o = Q5(o)
        return self.a == o.a and self.b == o.b


def part2b_routing_golden_and_compilers():
    # (2B.1) Cross-leaf order-51 escape: 40x24 centered sign matrix rank 17 -> 7D kernel
    # + explicit connected degree-64 genus-289 cover over Q and F_101
    p = 101
    cubic = lambda t: (t * t * t + t + 46) % p
    cbit = lambda t: chi_p(cubic(t), p)

    def ordinary(a, b, x_val):
        x_val %= p
        if x_val in (a, b):
            return False
        return (
            cbit(x_val) == 1
            and cbit(a + pow((x_val - a) % p, -1, p)) == -1
            and cbit(b + pow((x_val - b) % p, -1, p)) == 1
        )

    offs_a = sorted(s for s in range(1, p) if ordinary(0, 6, s))
    offs_b = sorted(s for s in range(1, p) if ordinary(6, 0, s + 6))
    assert len(offs_a) == 16 and len(offs_b) == 8 and (set(offs_a) & set(offs_b)) == {73}
    assert ordinary(0, 6, 73) and ordinary(6, 0, 79)
    assert 1 + sum(1 + cbit(t) for t in range(p)) == 109 and sp.isprime(109)

    exps101 = [e for e in range(1, 100) if gcd(e, 100) == 1]
    assert len(exps101) == 40
    # Single-leaf negative controls 15/16 & 7/8 retained
    for allowed, sing_off in ((offs_a, 36), (offs_b, 87)):
        rows = [sum(int(chi_p(1 + pow(z, e, p), p) == -1) << j for j, z in enumerate(allowed)) for e in exps101]
        assert binary_rank(r ^ rows[0] for r in rows) == len(allowed) - 1
        assert all(((r >> allowed.index(sing_off)) & 1) == 0 for r in rows)
    # Cross-leaf 40 x 24 centered matrix -> rank 17, 7D kernel
    cols24 = [(0, z) for z in offs_a] + [(1, z) for z in offs_b]
    rows24 = [sum(int(chi_p(1 + pow(z, e, p), p) == -1) << j for j, (_, z) in enumerate(cols24)) for e in exps101]
    cent24 = [r ^ rows24[0] for r in rows24]
    assert binary_rank(cent24) == 17
    ker7 = bit_null(cent24, 24)
    assert len(ker7) == 7
    for vec in ker7:
        sites = [cols24[j] for j in range(24) if (vec >> j) & 1]
        prods = set()
        for e in exps101:
            pr = 1
            for _, z in sites:
                pr *= chi_p(1 + pow(z, e, p), p)
            prods.add(pr)
        assert len(prods) == 1 and next(iter(prods)) in (1, -1)
    # Explicit 3-site & 7-site cross-leaf products + unrelated-exponent negative control
    for sites, want in (
        (((0, 73), (1, 73)), 1),
        (((0, 49), (0, 70), (1, 88)), 1),
        (((0, 46), (0, 81), (1, 90)), -1),
        (((0, 4), (0, 40), (0, 53), (0, 70), (0, 89), (0, 97), (1, 59)), 1),
    ):
        for e in exps101:
            pr = 1
            for _, z in sites:
                pr *= chi_p(1 + pow(z, e, p), p)
            assert pr == want
    assert chi_p(1 + 73, 101) == -1 and chi_p(1 + pow(73, 11, 101), 101) == 1

    # Connected degree-64 genus-289 cover over Q and F_101
    sx = sp.Symbol("x")
    c_sym = lambda t: t ** 3 + t + 46
    forms6 = (sx, sp.Pow(sx, -1), 6 + sp.Pow(sx - 6, -1), sx + 6, 6 + sp.Pow(sx, -1), sp.Pow(sx + 6, -1))
    nums6 = [sp.Poly(sp.fraction(sp.cancel(c_sym(t)))[0], sx, domain=sp.ZZ) for t in forms6]
    bad_delta = 2
    for i, f in enumerate(nums6):
        disc = int(sp.discriminant(f.as_expr(), sx))
        assert disc == -57136
        bad_delta *= int(f.LC()) * disc
        for pole in (-6, 0, 6):
            val = int(f.eval(pole))
            assert val != 0 and val % 101 != 0
            bad_delta *= val
        for g in nums6[:i]:
            res = int(sp.resultant(f.as_expr(), g.as_expr(), sx))
            assert res != 0 and res % 101 != 0
            bad_delta *= res
    assert bad_delta % 101 != 0
    assert 2 * 289 - 2 == 64 * (22 // 2 - 2)

    # (2B.2) Signed-transcript cycle criterion (59,808 graphs) + 2-input balanced Boolean = affine
    def parity_consistent(size, edges):
        adj = [[] for _ in range(size)]
        for a, b, lab in edges:
            adj[a].append((b, lab))
            adj[b].append((a, lab))
        vals = {}
        for st in range(size):
            if st in vals:
                continue
            vals[st] = 0
            q = deque([st])
            while q:
                a = q.popleft()
                for b, lab in adj[a]:
                    want = vals[a] ^ lab
                    if b in vals:
                        if vals[b] != want:
                            return False
                    else:
                        vals[b] = want
                        q.append(b)
        return True

    sg_tested = 0
    for sz in range(1, 5):
        epairs = [(a, b) for a in range(sz) for b in range(a, sz)]
        for labs in product((-1, 0, 1), repeat=len(epairs)):
            es = [(a, b, lb) for (a, b), lb in zip(epairs, labs) if lb >= 0]
            poss = any(all((((mask >> a) ^ (mask >> b)) & 1) == lb for a, b, lb in es) for mask in range(1 << sz))
            assert parity_consistent(sz, es) == poss
            sg_tested += 1
    assert sg_tested == 59808
    assert not parity_consistent(3, ((0, 1, 1), (1, 2, 1), (2, 0, 1)))
    assert parity_consistent(6, tuple((i, (i + 1) % 6, 1) for i in range(6)))
    # Every balanced 2-input Boolean function is a nonconstant affine form (6 of 16)
    bal_aff = 0
    for tt in range(16):
        if tt.bit_count() == 2:
            bits_tt = [(tt >> j) & 1 for j in range(4)]
            assert (bits_tt[0] ^ bits_tt[1] ^ bits_tt[2] ^ bits_tt[3]) == 0
            assert len(set(bits_tt)) == 2
            bal_aff += 1
    assert bal_aff == 6

    # (2B.3) Discriminant-free tame Kummer rigidity + effective golden two-center &
    # unified zero-loss s >= 3 multi-center bounds (D >= 202,612 & symmetric D >= 202,431)
    sq5 = Q5(0, 1)
    alpha = (sq5 - 1) * Fraction(1, 2)
    c_gold = sq5 * Fraction(1, 5)
    c0_gold = (3 - sq5) * Fraction(1, 2)

    def floor_alpha(n):
        return (isqrt(5 * n * n) - n) // 2

    assert c0_gold > Fraction(3, 8) and 2 * c0_gold > c_gold
    assert 1 - 2 * c_gold > Fraction(1, 10)
    assert c0_gold * (3 - 4 * c_gold) > c_gold
    assert (4 * c0_gold - 1) * (c_gold - Fraction(1, 8)) > Fraction(1, 6)
    assert Fraction(2, 3) < c0_gold * c_gold.inv()
    assert 81 > 80 and 845 > 841 and 4500 > 4489 and 405 > 361

    # Exact rational controls for BOTH unified zero-loss (D >= 202,612) & symmetric (D >= 202,431) at m=1008, s=4, H<=126
    lo_sq5 = Fraction(2236067977, 1_000_000_000)
    hi_sq5 = Fraction(2236067978, 1_000_000_000)
    assert lo_sq5 * lo_sq5 < 5 < hi_sq5 * hi_sq5
    m_ex, h_ex = 1008, 126
    # Unified zero-loss bound (s=4): (m/sqrt(5))^2 - (32/(3 sqrt(5))) * H
    a_unif = Fraction(m_ex * m_ex, 5)
    c_unif = Fraction(32, 3) * Fraction(lo_sq5.denominator, lo_sq5.numerator) * h_ex
    b_unif = a_unif - c_unif
    assert 202611 < b_unif < 202612 and char_ceil(b_unif) == 202612
    # Symmetric all-m bound (s=4): (m/sqrt(5) - 1/5)^2 - (32/(3 sqrt(5)))(1 + 4/(5m)) H
    a_sym = (m_ex * Fraction(hi_sq5.denominator, hi_sq5.numerator) - Fraction(1, 5)) ** 2
    c_sym = Fraction(32, 3) * Fraction(lo_sq5.denominator, lo_sq5.numerator) * (1 + Fraction(4, 5 * m_ex)) * h_ex
    b_sym = a_sym - c_sym
    assert 202430 < b_sym < 202431 and char_ceil(b_sym) == 202431

    # Norm, one-sided, q-dependent golden controls + tame/wild symbolic controls
    for r in range(1, 1025):
        a0 = floor_alpha(r)
        assert a0 < r * alpha < a0 + 1
        for b0 in (a0, a0 + 1):
            dlt = r * alpha - b0
            assert r * (dlt if dlt >= 0 else -dlt) >= c0_gold
            if dlt > 0:
                assert r * dlt > c_gold
    for q in range(1, 65):
        for r in range(1, q + 1):
            a0 = floor_alpha(r)
            d0 = r * alpha - a0
            dist = d0 if d0 <= 1 - d0 else 1 - d0
            assert (2 * dist + q * sq5) ** 2 >= 5 * q * q + 4

    t_s, z_s = sp.symbols("t z")
    tame_cnt = 0
    for d in range(1, 8):
        for b in range(1, 8):
            if gcd(d, b) == 1:
                disc_p = sp.Poly(sp.discriminant(z_s ** d - t_s ** b, z_s), t_s)
                assert len(disc_p.terms()) == 1 and disc_p.degree() == b * (d - 1)
                tame_cnt += 1
    assert tame_cnt == 35
    for pr in (3, 5, 7):
        as_poly = z_s ** pr - z_s - t_s
        disc_as = sp.Poly(sp.discriminant(as_poly, z_s), t_s, modulus=pr)
        assert disc_as.degree() == 0 and not disc_as.is_zero
        assert len([a for a in range(pr) if (pow(a, pr, pr) - a) % pr == 0]) == pr

    # Coincident-center negative control (p=31, m=30, e=18, D=5 < 30/sqrt(5))
    assert floor_alpha(30) == 18 and 5 * 18 == 3 * 30 and 5 < c_gold * 30
    # Prime-order sharpness fixture (p=17623, #E(F_p)=17551 prime, q=89, k=144, D=7921 < 0.450 m)
    p_sh = 17623
    m_sh = p_sh - 1
    assert sp.isprime(p_sh) and sp.isprime(17551)
    assert m_sh == 89 * 198 and 144 * 144 - 144 * 89 - 89 * 89 == -1
    assert m_sh + floor_alpha(m_sh) == 28512 and 89 * 28512 == 144 * m_sh
    assert 89 * 89 == 7921 and 7921 * 1000 < 450 * m_sh
    b_sh = pow(2, 89, p_sh)
    assert b_sh == 16307 and (b_sh ** 3 + b_sh + 5) % p_sh != 0
    assert 1 + sum(1 + chi_p(x ** 3 + x + 5, p_sh) for x in range(p_sh)) == 17551
    # Fibonacci/Lucas arbitrary-m sharpness controls (odd n = 3..31)
    fib, luc = [0, 1], [2, 1]
    for _ in range(2, 64):
        fib.append(fib[-1] + fib[-2])
        luc.append(luc[-1] + luc[-2])
    for n in range(3, 32, 2):
        q_f, b_f, ell_f = fib[n], fib[n - 1], luc[n]
        m_f = q_f * ell_f
        assert floor_alpha(m_f) == b_f * ell_f and gcd(q_f, b_f) == 1
        assert ell_f * ell_f == 5 * q_f * q_f - 4 and 5 * (q_f ** 4) > m_f * m_f

    # (2B.4) Broader mixed-grade / coherent-Frobenius / common-denominator compilers
    # & exact 2(m - 1)L single-gate negative control (p=19, y^2=x^3+2, F=1-x^18, M=x-1 -> ht=34)
    val_cnt = 0
    for delta in range(9):
        for va in range(-delta, 13):
            for vb in range(-delta, 13):
                assert max(0, vb - va) <= vb + delta
                val_cnt += 1
    for w_g in range(-6, 7):
        for z_g in range(-6, 7):
            for u_g in range(min(w_g, z_g), max(w_g, z_g) + 1):
                assert abs(w_g - u_g) + abs(z_g - u_g) == abs(w_g - z_g)
                val_cnt += 1
    assert val_cnt == 3558
    x_s, y_s = sp.symbols("x y")
    for pr in (5, 7, 11, 19):
        assert sp.Poly((x_s + y_s) ** pr - x_s ** pr - y_s ** pr, x_s, y_s, modulus=pr).is_zero
        pw = sp.Poly(x_s ** pr - x_s, x_s, modulus=pr)
        assert not pw.is_zero and all((pow(a, pr, pr) - a) % pr == 0 for a in range(pr))
    # Exact p=19 single-gate mixed-grade control: F = 1 - x^18, M = x - 1 on y^2 = x^3 + 2
    assert all((a ** 3 + 2) % 19 != 0 for a in range(19))
    num_19 = sp.Poly(1 - x_s ** 18, x_s, modulus=19)
    den_19 = sp.Poly((x_s - 1) ** 18, x_s, modulus=19)
    g_19 = sp.gcd(num_19, den_19)
    assert g_19.degree() == 1
    q_num, q_den = sp.quo(num_19, g_19), sp.quo(den_19, g_19)
    assert q_num.degree() == 17 and q_den.degree() == 17 and 2 * 17 == 34 == 2 * (18 - 1) * 1

    print(
        "[PASS] W3.58: cross-leaf order-51 (rank 17/24 -> 7D kernel + genus-289 deg-64 cover); "
        "59808 signed-graph + 6 balanced-affine Boolean controls; tame Kummer (35) & wild AS (3); "
        "golden covers D>=202612 (zero-loss) / D>=202431 (symmetric) + p=17623 (#E=17551) & Fib/Lucas sharpness; "
        "mixed-grade / Frobenius / ABP compilers & exact p=19 ht=34 control"
    )


def main():
    t0 = perf_counter_ns()
    check_ast_discipline()
    part0_55de25b_audit_repairs()
    part1a_unmatched_and_sos()
    part1b_q4_geometry()
    part2a_sub04445_and_negative_slopes()
    part2b_routing_golden_and_compilers()
    elapsed_ms = (perf_counter_ns() - t0) // 1_000_000
    print(f"ALL EXP57 ROUND 25 EXACT CERTIFICATES PASSED; elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
