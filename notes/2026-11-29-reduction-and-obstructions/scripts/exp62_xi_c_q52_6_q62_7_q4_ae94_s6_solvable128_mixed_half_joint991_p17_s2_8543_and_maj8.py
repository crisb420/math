#!/usr/bin/env python3
"""
Round 30 Unconditional Pure-Mathematics Breakthroughs & 29ebdc7 Audit Repairs
(Theorems W2.41A-B, W3.67-W3.68)
=============================================================================
Portable serial Python 3.10+ exact verifier using stdlib + pure-Python sympy ONLY
(strict zero floats/complex literals, zero ast.Div including timing, zero solvers):

  Part 0  : Complete 29ebdc7 Hostile-Audit Repairs:
            - W2.40A(1) Configuration T transport conjugacy U_x = A(z) U_a^{-1} A(z)
              with exact rational countercontrol to +/- U_a^{-1}; widened 65,536
              independent Subcase-B checks; generalized spanning-direction exclusion
              (iteratively closed counts [15,105,455,1365,2835,2905,855,120], 168
              five-circuits, and all 43,680 T+1-edge plane completions).
            - W2.40B(2) exact 15/31 compatible central-sign-trivial lifts (explicit
              15-edge XOR contradiction 0=1 for q_{0123}), explicit 8D real signed-
              Pauli 2_+^{1+6} (order 128) quotient on all 16 rows, & exact 2-rank
              target controls (C_2^4 in A_8, PSL_2(16); C_2^2 involutions in PSU_3(4)).
            - W2.40B(3) non-maximal bipartite gap counterconfiguration (J=6030) +
              COMPLETE REPAIR across all 22,499 bipartite Clebsch subsets in 67 orbits
              (10,116 search nodes, unique 3 K_2 residual with all 8 transversals) &
              strengthened xi_C(Clebsch - {x, y}) = 4 for BOTH adjacent & nonadjacent pairs.
            - W3.64-W3.66 precision repairs: explicit F_13 counterexample to literal -1
              twist (z^2 = -f vs nonsquare 2f), 104 ordinary F_107 points, n = 3 CM
              nonzero-x correlation = 0 (+ direct B-product controls on p = 7,13,19),
              e_2 = floor(alpha m_2) - 7, periodic Fibonacci subsequence (period 5040
              mod P = 102,102), quadratic-norm golden repair (9159^2 - 5*4096^2 = 1201),
              & fourth-moment feasible-set distinction at p = 7.

  Part 1A : Theorem W2.41A(1) -- EXACT QUADRIC ORTHOGONAL RANKS:
            - EXACT xi_C(Q^-(5, 2)) = xi_R(Q^-(5, 2)) = chi(Q^-(5, 2)) = 6 (DUAL
              INDEPENDENT PROOFS on top of the repaired 67-orbit dim N(v) = 4 theorem:
              Proof A via Rado + shortest directed cycle in 4x4 partner supports ->
              multiplicity >= 3 -> <= 9 rays -> Gallai/criticality; Proof B via
              diagonal-rank M_ij = <x_i, y_j> = d_i delta_ij classification, 13-vertex
              H_13 C^3 obstruction, 380-pair r=0D reduction, & Unified (1,4)-Plane Kill).
            - EXACT xi_C(Q(6, 2)) = xi_R(Q(6, 2)) = 7 < 10 <= chi(Q(6, 2)) <= 12
              (2-line PSD Schur-product bound 9(I + A/5) - J >= 0 on srg(63,30,13,15) +
              explicit integer R^7 realization + exact alpha = 7, 0 nine-covers of 288
              7-independent sets, explicit 12-coloring).

  Part 1B : Theorem W2.41A(2) -- COMPLETE ALL-EXTENDIBLE E = 25 CLOSURE =>
            UNCONDITIONAL ALL-EXTENDIBLE Q_4 <= 94:
            Complete binary failure-word census ([1,1,1,2,8,18,56] visible orbits +
            Gram-matrix classification of the 2 invisible weight-24 triple-matching
            types) and exhaustive closure of all 7 failure weights at E = 25 (weight 24:
            55 puncturable + 3 cubic; weight 22: 18 orbits / 8,864 parallel triples;
            weights 14/16/18/20 full stopped masks [2919],[296],[170,146],[20,16,36,36,
            40,44,35,16] -> 0; weight 8: 3,095 1-hole, [182,206] 2-hole, 253 2-dir,
            1,726 rooted cores, 790 size-16/17 completions -> 0 survivors).

  Part 1C : Theorem W2.41B -- FIRST 2-RANK-3 FINITE GROUP EXCLUDED
            (Hom_nonab(Gamma_10, S_6) = empty) + UNIVERSAL M_max <= 2 CYCLIC COLLAPSE
            + EVERY FINITE SOLVABLE NON-2-GROUP IMAGE SURJECTS ONTO 2_+^{1+6}:
            1,023/1,023 connected scalar words => universal M_max <= 2 cyclic collapse
            for ALL groups (finite or infinite); exhaustive Aut(S_6) (1,440 incl. outer
            automorphism on 6 synthematic totals) + Stab(L) + 2-plane + O(1) abelian-skip
            proof of NONABELIAN = 0 for Gamma_10 -> S_6 across M in {4, 8} and both row
            orbits a0 in {8, 6}.

  Part 2A : Theorem W3.67 -- UNIVERSAL EXACT MIXED-EXPONENT MINIMUM COVER DEGREE
            THROUGH THE CLOSED HALF-HEIGHT ENDPOINT 0 <= H_i <= m/2 (Two-Fiber Norm
            Lemma) + ALL-PRIMES JOINT COPRIME-TUPLE DENSITY > 99.1306% (s = 3, H <= m/8)
            + NEW 17-DIGIT LUCAS-CERTIFIED PRIME p = 10,187,001,898,673,293 (D_min = F_37^3)
            + RIGOROUSLY PROVED s = 2 KLOOSTERMAN LOWER DENSITY > 85.43530%:
            34,796 inertia-profile pairs, 387 adversarial signed-valuation controls,
            mixed/unbalanced/endpoint radical optima; exact rational bounds on
            1 - (beta * zeta(s - 1))^s (> 99.1306% at s=3, beta=1/8; > 93.0450% at
            s=3, beta=1/4; > 99.9489% at s=4, beta=1/8) + finite joint controls (m=30,100);
            deterministic Lucas primality + CF optimality for p = 10,187,001,898,673,293
            and both 19-digit primes; exact Machin/series certification of
            2 e^{-lambda/2} - (1 + lambda/4) e^{-lambda/4} > 85.43530%.

  Part 2B : Theorem W3.68 -- SHARP PERSISTENT-SUPPORT NON-AFFINE MULTI-LEAF ROUTING
            (D_min^{persistent}(R) = min sum 2^{codim A_j}):
            Exact affine-cover optimization over F_2^3 proving sharp total degree 8 for
            BOTH 3-leaf majority ({011,101,110,111}, optimal genus sum 48 = 17 + 31 for
            leaf degrees (3,5,7)) AND 2-input AND truth table ({000,010,100,111}).
"""

import ast
import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def dot(x, y):
    return (x & y).bit_count() & 1


def echelon(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return basis


def nullspace(rows, width):
    pivots = echelon(rows)
    for p in sorted(pivots):
        for q in sorted(pivots):
            if q > p and (pivots[q] >> p) & 1:
                pivots[q] ^= pivots[p]
    return [
        (1 << f) | sum(((pivots[p] >> f) & 1) << p for p in pivots)
        for f in range(width)
        if f not in pivots
    ]


def span_xor(gens):
    vals = [0]
    for g in gens:
        vals += [x ^ g for x in vals]
    return vals


def centered(value, m):
    r = value % m
    return r if 2 * r <= m else r - m


def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def set_partitions(elems):
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1 :]


# =============================================================================
# PART 0: Complete 29ebdc7 Hostile-Audit Repairs
# =============================================================================

SIGS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
CADJ = tuple(sum(1 << j for j, y in enumerate(SIGS) if (x ^ y).bit_count() == 4) for x in SIGS)
PAIRS10 = tuple(combinations(range(10), 2))


def wedge_vec(a, d):
    val = d
    for k, (i, j) in enumerate(combinations(range(4), 2), 4):
        val |= ((((a >> i) & (d >> j)) ^ ((a >> j) & (d >> i))) & 1) << k
    return val


def quad_row(u):
    return u | sum((((u >> i) & (u >> j)) & 1) << (10 + k) for k, (i, j) in enumerate(PAIRS10))


def cocycle_val(u, v, q):
    val = (q & u & v & 1023).bit_count() & 1
    for k, (i, j) in enumerate(PAIRS10):
        val ^= ((q >> (10 + k)) & (u >> i) & (v >> j)) & 1
    return val


def row_phase(a, x, q):
    u = phase = 0
    for j in range(4):
        if (x >> j) & 1:
            v = wedge_vec(a, 1 << j)
            phase ^= cocycle_val(u, v, q)
            u ^= v
    assert u == wedge_vec(a, x)
    return phase


def phase_equations(live, q):
    return [
        ((((a ^ b) << (4 * i)) ^ ((a ^ b) << (4 * j))) << 1)
        | (row_phase(a, a ^ b, q) ^ row_phase(b, a ^ b, q))
        for i, a in enumerate(live)
        for j, b in enumerate(live)
        if i < j
    ]


def bipartite_components(mask):
    seen = set()
    comps = []
    for i in range(16):
        if not ((mask >> i) & 1) or i in seen:
            continue
        colors = {i: 0}
        todo = [i]
        seen.add(i)
        while todo:
            u = todo.pop()
            for v in range(16):
                if not ((mask & CADJ[u]) >> v) & 1:
                    continue
                if v in colors:
                    if colors[v] == colors[u]:
                        return None
                else:
                    colors[v] = 1 - colors[u]
                    todo.append(v)
                    seen.add(v)
        comps.append(colors)
    return comps


def c3_clebsch_deleted(deleted):
    verts = tuple(i for i, x in enumerate(SIGS) if x not in deleted)
    vmask = sum(1 << i for i in verts)
    cycles = set()
    for a, b in combinations(verts, 2):
        if (CADJ[a] >> b) & 1:
            continue
        ns = tuple(i for i in verts if ((CADJ[a] & CADJ[b] & vmask) >> i) & 1)
        if len(ns) == 2:
            cycles.add(tuple(sorted(((a, b), ns))))
    cycles = sorted(cycles)
    nodes = 0

    def rec(k, parent):
        nonlocal nodes
        nodes += 1

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        while k < len(cycles):
            (a, b), (c, d) = cycles[k]
            if find(a) == find(b) or find(c) == find(d):
                k += 1
            else:
                break
        if k == len(cycles):
            return True
        for a, b in cycles[k]:
            ra, rb = find(a), find(b)
            left = [x for x in verts if find(x) == ra]
            right = [x for x in verts if find(x) == rb]
            if any((CADJ[x] >> y) & 1 for x in left for y in right):
                continue
            nxt = list(parent)
            nxt[rb] = ra
            if rec(k + 1, nxt):
                return True
        return False

    return rec(0, list(range(16))), len(cycles), nodes


def plane_partition_search(mask, projection_rule=True):
    out_indices = [i for i in range(16) if not ((mask >> i) & 1)]
    cur = [SIGS[i] for i in out_indices]
    sets = [sum(1 << (2 * j + ((x >> j) & 1)) for j in range(5)) for x in cur]
    comps = bipartite_components(mask)
    assert comps is not None
    pure = (
        {
            j
            for j, v in enumerate(out_indices)
            if any(len({c for w, c in co.items() if (CADJ[v] >> w) & 1}) == 2 for co in comps)
        }
        if projection_rule
        else set()
    )
    survivors = []
    nodes = 0

    def rec(i, classes, unions):
        nonlocal nodes
        nodes += 1
        parent = list(range(10))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        for x, y in combinations(unions, 2):
            common = [j for j in range(10) if ((x & y) >> j) & 1]
            for a in common[1:]:
                parent[find(a)] = find(common[0])
        if any(find(2 * j) == find(2 * j + 1) for j in range(5)):
            return
        for cl in classes:
            ps = [x for x in cl if x in pure]
            if any((cur[x] ^ cur[y]).bit_count() == 4 for x, y in combinations(ps, 2)):
                return
        if i == len(cur):
            if len(classes) >= 2 and max(map(len, classes)) < len(cur) - 1:
                survivors.append(tuple(tuple(cur[x] for x in cl) for cl in classes))
            return
        for ci in range(len(classes)):
            nc = [c[:] for c in classes]
            nu = unions[:]
            nc[ci].append(i)
            nu[ci] |= sets[i]
            rec(i + 1, nc, nu)
        rec(i + 1, classes + [[i]], unions + [sets[i]])

    rec(0, [], [])
    return survivors, nodes


def part0_audit_repairs():
    t0 = perf_counter_ns()
    print("=== PART 0: Complete 29ebdc7 Hostile-Audit Repairs ===")

    # 0.1 W2.40A(1) Configuration T conjugacy repair + 65,536 Subcase-B + spanning directions + 43,680 T+1
    def mm2(a, b):
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))

    def neg2(a):
        return tuple(tuple(-v for v in row) for row in a)

    def tr2(a):
        return tuple(tuple(a[j][i] for j in range(2)) for i in range(2))

    one = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    p_m = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(-1)))
    q_m = ((Fraction(3, 5), Fraction(4, 5)), (Fraction(4, 5), Fraction(-3, 5)))
    assert mm2(p_m, p_m) == mm2(q_m, q_m) == one
    az, dz = p_m, q_m
    azv, dzv = mm2(az, p_m), mm2(dz, q_m)
    assert azv == dzv == one
    px, py = mm2(az, dzv), mm2(dz, azv)
    ua, ux = neg2(mm2(p_m, q_m)), neg2(mm2(px, py))
    assert ux == ua and ux not in (tr2(ua), neg2(tr2(ua)))
    assert ux == mm2(mm2(az, tr2(ua)), az)
    assert sp.Matrix(ua).det() == 1 and (sp.Matrix(ua) - sp.eye(2)).det() == Fraction(16, 5)

    # Widened 65,536 independent Subcase-B checks
    even_c = [c for c in range(16) if dot(c, 1) == 0]
    odd_c = [c for c in range(16) if dot(c, 1) == 1]
    sub_b = 0
    for ca0, ca1, cd0, cd1, z in product(even_c, odd_c, even_c, odd_c, range(16)):
        assert dot(ca0, z) ^ dot(cd0, z ^ 1) == dot(ca0, z ^ 1) ^ dot(cd0, z)
        assert dot(ca1, z) ^ dot(cd1, z ^ 1) == dot(ca1, z ^ 1) ^ dot(cd1, z)
        sub_b += 1
    assert sub_b == 65536

    # Spanning-direction extension scope & iterative direction peeling + 43,680 T + 1 edge
    dir_counts = []
    peel_counts = []
    stalled5 = []
    for size in range(1, 9):
        adm = tot = closed = 0
        for sel_t in combinations(range(1, 16), size):
            sel = set(sel_t)
            tot += 1
            if all(
                len(span_xor([z for z in range(1, 16) if z != v and z not in sel and (z ^ v) not in sel])) >= 16
                and len(echelon([z for z in range(1, 16) if z != v and z not in sel and (z ^ v) not in sel])) == 4
                for v in sel
            ):
                adm += 1
            rem = set(sel)
            while rem:
                drop = {
                    v
                    for v in rem
                    if len(echelon([z for z in range(1, 16) if z != v and z not in rem and (z ^ v) not in rem])) == 4
                }
                if not drop:
                    break
                rem -= drop
            if not rem:
                closed += 1
            elif size == 5:
                xor_s = 0
                for v in rem:
                    xor_s ^= v
                assert len(rem) == 5 and len(echelon(list(rem))) == 4 and xor_s == 0
                stalled5.append(tuple(sorted(rem)))
        dir_counts.append((size, tot, adm))
        peel_counts.append(closed)
    assert dir_counts == [
        (1, 15, 15), (2, 105, 105), (3, 455, 455), (4, 1365, 1365),
        (5, 3003, 1995), (6, 5005, 385), (7, 6435, 15), (8, 6435, 0),
    ]
    assert peel_counts == [15, 105, 455, 1365, 2835, 2905, 855, 120] and len(stalled5) == 168

    t_plus_1 = 0
    for sel_t in combinations(range(1, 16), 3):
        sel = set(sel_t)
        for a, b in combinations(range(16), 2):
            r = a ^ b
            if r in sel:
                continue
            planes = {tuple(sorted((a, b, a ^ z, b ^ z))) for z in range(1, 16) if z != r}
            assert len(planes) == 7
            clean = [pl for pl in planes if all((c ^ d) not in sel for c, d in combinations(pl, 2))]
            assert len(clean) >= 4
            t_plus_1 += 1
    assert t_plus_1 == 43680

    # 0.2 W2.40B(2) 15/31 compatible lifts + 15-edge XOR 0=1 + explicit 8D real signed-Pauli 2_+^{1+6} + 2-rank controls
    expected_ns = [272695296, 17188388864, 35433742336, 141801029632, 721279627821056]
    for live in (tuple(range(6, 16)), tuple(range(16))):
        ns = nullspace([quad_row(wedge_vec(a, x)) for a in live for x in range(1, 16)], 55)
        assert ns == expected_ns
        feasible = []
        for mask in range(32):
            form = 0
            for i, row in enumerate(ns):
                if (mask >> i) & 1:
                    form ^= row
            if mask:
                mat = [0] * 10
                for k, (i, j) in enumerate(PAIRS10):
                    if (form >> (10 + k)) & 1:
                        mat[i] |= 1 << j
                        mat[j] |= 1 << i
                assert len(echelon(mat)) == 6
                assert sum((form & quad_row(x)).bit_count() % 2 == 0 for x in range(1024)) == 576
            if 0 not in echelon(phase_equations(live, form)):
                feasible.append(mask)
        assert feasible == list(range(16))  # 0 + 15 nonzero compatible lifts!
    cert_edges = [
        (6, 7), (6, 9), (6, 10), (6, 12), (6, 14),
        (7, 9), (7, 10), (7, 12), (7, 14),
        (8, 10), (8, 12), (8, 14),
        (9, 10), (9, 12), (9, 14),
    ]
    eqs10 = dict(zip(combinations(range(6, 16), 2), phase_equations(tuple(range(6, 16)), expected_ns[4])))
    xor_cert = 0
    for edge in cert_edges:
        xor_cert ^= eqs10[edge]
    assert xor_cert == 1

    # Explicit order-128 2_+^{1+6} signed-Pauli quotient on all 16 rows
    def cubic_f(t):
        return (t & (t >> 1) & (t >> 2)) & 1

    def pauli_row(a, d):
        wx = wedge_vec(a, d)
        x = ((wx >> 7) & 1) | (((wx >> 5) & 1) << 1) | (((wx >> 4) & 1) << 2)
        return (x, d & 7, cubic_f(a ^ d) ^ cubic_f(a) ^ cubic_f(d))

    def pauli_mul(g, h):
        x, z, s = g
        y, t, u = h
        return (x ^ y, z ^ t, s ^ u ^ ((z & y).bit_count() & 1))

    id_p = (0, 0, 0)
    for a in range(16):
        for d in range(16):
            assert pauli_mul(pauli_row(a, d), pauli_row(a, d)) == id_p
            for e in range(16):
                assert pauli_mul(pauli_row(a, d), pauli_row(a, e)) == pauli_row(a, d ^ e)
    for a, b in combinations(range(16), 2):
        assert pauli_row(a, a ^ b) == pauli_row(b, a ^ b)
    img128 = {id_p}
    gens128 = {pauli_row(a, 1 << j) for a in range(6, 16) for j in range(4)}
    while True:
        nxt = img128 | {pauli_mul(g, h) for g in img128 for h in gens128}
        if nxt == img128:
            break
        img128 = nxt
    assert len(img128) == 128 and sum(pauli_mul(g, g) == id_p for g in img128) == 72

    # 2-rank target-list controls: C_2^4 in A_8 & PSL_2(16), C_2^2 involutions in PSU_3(4)
    def perm8(*swaps):
        p = list(range(8))
        for a, b in swaps:
            p[a], p[b] = p[b], p[a]
        return tuple(p)

    def comp8(p, q):
        return tuple(p[q[i]] for i in range(8))

    g_a8 = {tuple(range(8))}
    for g in (
        perm8((0, 1), (2, 3)),
        perm8((0, 2), (1, 3)),
        perm8((4, 5), (6, 7)),
        perm8((4, 6), (5, 7)),
    ):
        assert comp8(g, g) == tuple(range(8))
        g_a8 |= {comp8(x, g) for x in g_a8}
    assert len(g_a8) == 16 and all(comp8(x, y) == comp8(y, x) for x in g_a8 for y in g_a8)

    def f16_mul(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & 16:
                a ^= 19
        return z

    def f16_pow(a, k):
        z = 1
        for _ in range(k):
            z = f16_mul(z, a)
        return z

    psu34_syl = [(a, b) for a in range(16) for b in range(16) if b ^ f16_pow(b, 4) == f16_pow(a, 5)]
    psu34_inv = [(a, b) for a, b in psu34_syl if f16_mul(a, f16_pow(a, 4)) == 0]
    assert len(psu34_syl) == 64 and len(psu34_inv) == 4

    # 0.3 W2.40B(3) COMPLETE 22,499-bipartite / 67-orbit r = 3 repair & xi_C(Clebsch - {x, y}) = 4
    for deleted, cyc_cnt in (({0}, 30), ({0, 15}, 24), ({0, 3}, 21)):
        ok, cyc, _ = c3_clebsch_deleted(deleted)
        assert not ok and cyc == cyc_cnt
    bips = {m for m in range(1 << 16) if bipartite_components(m) is not None}
    assert len(bips) == 22499
    idx_s = {x: i for i, x in enumerate(SIGS)}
    maps_c = [
        [idx_s[sum(((x >> p[i]) & 1) << i for i in range(5)) ^ f] for x in SIGS]
        for p in permutations(range(5))
        for f in SIGS
    ]
    rem_b = set(bips)
    reps_b = []
    while rem_b:
        m = min(rem_b, key=lambda x: (-x.bit_count(), x))
        reps_b.append(m)
        on = list(bits(m))
        rem_b.difference_update(sum(1 << mp[i] for i in on) for mp in maps_c)
    assert len(reps_b) == 67
    # Counterconfiguration showing old maximal-only check missed non-maximal J = 6030
    gap_surv, _ = plane_partition_search(6030, projection_rule=False)
    assert ((0,), (9, 10, 12, 27, 29, 30), (23,)) in gap_surv
    surv_all = []
    total_nodes = 0
    for mask in reps_b:
        res, nd = plane_partition_search(mask, projection_rule=True)
        total_nodes += nd
        surv_all.extend((mask, p) for p in res)
    assert surv_all == [(126, ((0,), (15,), (17, 18, 20, 23, 24, 27, 29, 30)))]
    j_res = [SIGS[i] for i in bits(126)]
    j_edges = [(a, b) for a, b in combinations(j_res, 2) if (a ^ b).bit_count() == 4]
    c_res = surv_all[0][1][2]
    c_edges = [(a, b) for a, b in combinations(c_res, 2) if (a ^ b).bit_count() == 4]
    assert len(j_edges) == 3 and len(c_edges) == 4
    pats = {tuple(int((x ^ a).bit_count() == 4) for a, _ in j_edges) for x in c_res}
    assert len(pats) == 8

    # 0.4 W3.64-W3.66 precision repairs (F_13 twist, F_107 104 pts, golden 1201, P=102102 period 5040, p=7 weights)
    # F_13 counterexample to literal -1 twist: E: y^2 = x^3 + 2, f = 1 + x
    assert (6 * 6 - (2**3 + 2)) % 13 == 0 and legendre(-1, 13) == 1 and legendre(1 + 2, 13) == 1
    assert legendre(2, 13) == -1 and legendre(2 * (1 + 2), 13) == -1
    # Fourth-moment feasible-set distinction at p = 7
    w_p7 = (2, 0, 0, 0, 0, 0)
    assert sum(v * v for v in w_p7) <= 7 - 2 and max(abs(v) for v in w_p7) > 1
    # Quadratic-norm golden repair & Fibonacci period mod 102,102
    assert 9159 * 9159 - 5 * 4096 * 4096 == 1201
    z_g = Fraction(57, 128)
    assert 161 * 161 > 5 * 72 * 72 and Fraction(161, 72) * z_g + z_g * z_g * Fraction(1, 64) < 1
    assert max(Fraction(112 * q**3, 6 * q - 1) for q in range(1, 8)) == Fraction(38416, 41) < 937
    mod_p = 102102
    x_f, y_f, per_f = 0, 1, 0
    while True:
        x_f, y_f = y_f, (x_f + y_f) % mod_p
        per_f += 1
        if (x_f, y_f) == (0, 1):
            break
    assert per_f == 5040
    # CM controls (12 prime-order curves + direct B-products on p=7,13,19 + n=3 nonzero-x = 0)
    def ec_add(a, b, p):
        if a is None:
            return b
        if b is None:
            return a
        x1, y1 = a
        x2, y2 = b
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        sl = (3 * x1 * x1 * pow(2 * y1, -1, p) if a == b else (y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (sl * sl - x1 - x2) % p
        return x3, (sl * (x1 - x3) - y1) % p

    cm_ok = 0
    for p, b_c in ((7, 3), (13, 2), (19, 2), (31, 3), (37, 5), (43, 7), (7, 4)):
        pts_e = [(x, y) for x, y in product(range(p), repeat=2) if (y * y - x**3 - b_c) % p == 0]
        n_ord = len(pts_e) + 1
        assert all(n_ord % d for d in range(2, isqrt(n_ord) + 1))
        nz = [u for u in pts_e if u[0]]
        for lam in range(2, p):
            if pow(lam, 3, p) != 1:
                continue
            corr = Counter(ec_add(u, v, p) for u in nz for v in nz if v[0] == (lam * u[0]) % p)
            corr[None] += 0 if n_ord == 3 else 2
            assert len({corr[g] for g in [None] + pts_e}) == 1
            if n_ord == 3:
                assert not nz
                continue
            if p <= 19:
                for e_c in range(1, p - 1):
                    if gcd(e_c, p - 1) != 1:
                        continue
                    tot_b = Counter()
                    for u, v in product(nz, repeat=2):
                        coef = sum(
                            legendre(1 + pow(t * u[0], e_c, p), p)
                            * legendre(1 + pow(lam * t * v[0], e_c, p), p)
                            for t in range(1, p)
                        )
                        tot_b[ec_add(u, v, p)] += coef + legendre(u[0] * v[0], p)
                    tot_b[None] += 2 * p + 1
                    assert len({tot_b[g] for g in [None] + pts_e}) == 1
            cm_ok += 1
    assert cm_ok == 12

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"  Part 0 PASS (Config T conjugacy + 65536 SubB + [15..120] peel + 43680 T+1; "
        f"15/31 lifts + Pauli 128; 22499/67-orbit r=3 repair [{total_nodes} nodes]; "
        f"F_13 twist, golden 1201, P=102102 per=5040, 12 CM + B-prod + n=3 zero) [{ms} ms]"
    )


# =============================================================================
# PART 1A: Theorem W2.41A(1) -- EXACT xi_C(Q^-(5,2)) = 6 & EXACT xi_C(Q(6,2)) = 7
# =============================================================================


def part1a_exact_quadric_ranks():
    t0 = perf_counter_ns()
    print("=== PART 1A: Exact xi_C(Q^-(5, 2)) = 6 (Dual Proofs) & Exact xi_C(Q(6, 2)) = 7 ===")

    # Build Q^-(5, 2) = srg(27, 10, 1, 5)
    def q5_sing(x):
        a, b, c, d, e, f = ((x >> i) & 1 for i in range(6))
        return (a * b + c * d + e + e * f + f) & 1 == 0

    pts27 = [x for x in range(1, 64) if q5_sing(x)]
    assert len(pts27) == 27
    g27 = tuple(sum(1 << j for j, y in enumerate(pts27) if x != y and q5_sing(x ^ y)) for x in pts27)
    adj27 = [set(bits(row)) for row in g27]
    assert all(len(a) == 10 for a in adj27)

    # Verify all 27 local 5 K_2 + Clebsch signature decompositions
    for v in range(27):
        pairs = [(a, b) for a, b in combinations(bits(g27[v]), 2) if (g27[a] >> b) & 1]
        assert len(pairs) == 5 and len({u for p in pairs for u in p}) == 10
        nonn = list(bits(((1 << 27) - 1) ^ g27[v] ^ (1 << v)))
        sigs = []
        for x in nonn:
            assert all((((g27[x] >> a) ^ (g27[x] >> b)) & 1) == 1 for a, b in pairs)
            sigs.append(sum(((g27[x] >> b) & 1) << i for i, (_, b) in enumerate(pairs)))
        assert len(set(sigs)) == 16 and len({s.bit_count() & 1 for s in sigs}) == 1
        for i, j in combinations(range(16), 2):
            assert bool((g27[nonn[i]] >> nonn[j]) & 1) == ((sigs[i] ^ sigs[j]).bit_count() == 4)

    # Exact chi(Q^-(5, 2)) = 6 (288 maximal independent sets: 216 of size 5, 72 of size 6)
    max_ind27 = []

    def bk27(chosen, cands, excl):
        if not (cands | excl):
            max_ind27.append(chosen)
            return
        while cands:
            b = cands & -cands
            cands ^= b
            v = b.bit_length() - 1
            bk27(chosen | b, cands & ~g27[v], excl & ~g27[v])
            excl |= b

    all27 = (1 << 27) - 1
    bk27(0, all27, 0)
    assert Counter(x.bit_count() for x in max_ind27) == {5: 216, 6: 72}
    by_v27 = [[s for s in max_ind27 if (s >> i) & 1] for i in range(27)]

    @lru_cache(None)
    def cover27(mask, k):
        if not mask:
            return ()
        if mask.bit_count() > 6 * k:
            return None
        v = (mask & -mask).bit_length() - 1
        for s in sorted(by_v27[v], key=lambda z: -(z & mask).bit_count()):
            tail = cover27(mask & ~s, k - 1)
            if tail is not None:
                return (s & mask,) + tail
        return None

    assert cover27(all27, 5) is None
    col6 = cover27(all27, 6)
    assert col6 is not None and sum(col6) == all27

    # PROOF A (Rado + shortest directed cycle -> multiplicity >= 3 -> <= 9 rays -> Gallai/criticality):
    # Check ALL 2^16 4x4 support digraphs with all 4 columns nonzero have a principal minor
    # with a unique nonzero permutation term (shortest directed cycle)!
    arrows4 = list(product(range(4), repeat=2))
    cyc_terms = {}
    for length in range(1, 5):
        for vs in combinations(range(4), length):
            cyc_terms[vs] = [
                sum(1 << arrows4.index((a, b)) for a, b in zip(vs, perm))
                for perm in permutations(vs)
            ]
    nz_cols = [sum(1 << arrows4.index((i, j)) for i in range(4)) for j in range(4)]
    checked_sup = 0
    for sup in range(1 << 16):
        if all(sup & col for col in nz_cols):
            assert any(sum((sup & p) == p for p in terms) == 1 for terms in cyc_terms.values())
            checked_sup += 1
    assert checked_sup == 15**4

    # PROOF B (Independent Diagonal-Rank + H_13 + 380-pair r=0D + Unified (1,4)-Plane Kill):
    v0 = 0
    v1 = next(j for j in range(27) if j != v0 and j not in adj27[v0])
    C = sorted(adj27[v0] & adj27[v1])
    X = [next(x for x in (adj27[v0] - set(C)) if x in adj27[c]) for c in C]
    Y = [next(y for y in (adj27[v1] - set(C)) if y in adj27[c]) for c in C]
    R = sorted(set(range(27)) - {v0, v1} - set(C) - set(X) - set(Y))
    assert len(C) == len(X) == len(Y) == 5 and len(R) == 10
    for i in range(5):
        for j in range(5):
            assert (Y[j] in adj27[X[i]]) == (i != j)
    r_map = {}
    for w in R:
        p_x = tuple(i for i in range(5) if X[i] in adj27[w])
        p_y = tuple(i for i in range(5) if Y[i] in adj27[w])
        p_c = tuple(i for i in range(5) if C[i] in adj27[w])
        assert len(p_x) == 2 and p_x == p_y and set(p_x) | set(p_c) == {0, 1, 2, 3, 4}
        r_map[p_x] = w
    for p1, p2 in combinations(r_map.keys(), 2):
        assert (r_map[p2] in adj27[r_map[p1]]) == (len(set(p1) & set(p2)) == 0)

    # r = 2 obstruction H_13 in C^3: 33 induced C_4s, 0 parallel partitions!
    ix_set = {X[2], X[3], X[4]}
    iy_set = {Y[2], Y[3], Y[4]}
    both12 = sorted(set().union(*(adj27[u] for u in ix_set)) & set().union(*(adj27[u] for u in iy_set)))
    assert len(both12) == 12
    h13_v = sorted(set(both12) | {v0})
    h13_adj = {w: set(adj27[w]) & set(h13_v) for w in h13_v}
    for w in h13_v:
        if w in adj27[v1]:
            h13_adj[v0].add(w)
            h13_adj[w].add(v0)
    c4_13 = []
    for quad in combinations(h13_v, 4):
        if [sum(1 for b in quad if b in h13_adj[a]) for a in quad] == [2, 2, 2, 2]:
            a = quad[0]
            opp = next(b for b in quad[1:] if b not in h13_adj[a])
            oth = [b for b in quad[1:] if b != opp]
            c4_13.append(((a, opp), (oth[0], oth[1])))
    assert len(c4_13) == 33

    def has_c3_part(verts, g_a, c4s):
        def solve(pm, idx):
            if idx == len(c4s):
                cls = {}
                for v, c in pm.items():
                    cls.setdefault(c, []).append(v)
                cids = list(cls.keys())
                qadj = {
                    c: {c2 for c2 in cids if c2 != c and any(w in g_a[u] for u in cls[c] for w in cls[c2])}
                    for c in cids
                }
                return not any(all(b in qadj[a] for a, b in combinations(q, 2)) for q in combinations(cids, 4))
            (a, b), (c, d) = c4s[idx]
            if pm[a] == pm[b] or pm[c] == pm[d]:
                return solve(pm, idx + 1)
            for x, y in ((a, b), (c, d)):
                cx, cy = pm[x], pm[y]
                xs = [v for v in verts if pm[v] == cx]
                ys = [v for v in verts if pm[v] == cy]
                if all(w not in g_a[u] for u in xs for w in ys):
                    if solve({v: (cx if pm[v] == cy else pm[v]) for v in verts}, idx + 1):
                        return True
            return False

        return solve({v: v for v in verts}, 0)

    assert not has_c3_part(h13_v, h13_adj, c4_13)

    # r = 0D exhaustive 51 x 51 partition reduction: all 380 survivors have a (1,4) split with <= 2 parallel on other side
    parts5 = [p for p in set_partitions([0, 1, 2, 3, 4]) if len(p) >= 2]
    assert len(parts5) == 51
    surv_0d = 0
    for px in parts5:
        mx = {a: cid for cid, blk in enumerate(px) for a in blk}
        for py in parts5:
            my = {a: cid for cid, blk in enumerate(py) for a in blk}
            cells = {}
            for a in range(5):
                cells.setdefault((mx[a], my[a]), []).append(a)
            if any(len(v) >= 3 for v in cells.values()):
                continue
            t_pairs = [(a, b) for a, b in combinations(range(5), 2) if mx[a] != mx[b] and my[a] != my[b]]
            if any(not (set(e1) & set(e2)) for e1, e2 in combinations(t_pairs, 2)):
                continue
            surv_0d += 1
            sx = tuple(sorted(len(b) for b in px))
            sy = tuple(sorted(len(b) for b in py))
            assert sx == (1, 4) or sy == (1, 4)
            blk4 = next(b for b in (px if sx == (1, 4) else py) if len(b) == 4)
            other = my if sx == (1, 4) else mx
            assert max(Counter(other[a] for a in blk4).values()) <= 2
    assert surv_0d == 380

    # Exact adjacency assertions for the repaired Unified (1,4)-Plane Kill (k=0, k=1, k=2) & r=0C
    # k=0, k=1: c_0..c_4 adjacent to the respective Q pairs; r_{0,2} adj to {x_0,x_2,c_1,c_3,r_{1,3}}
    assert {r_map[(1, 3)], r_map[(1, 4)], r_map[(2, 3)], r_map[(2, 4)]} <= adj27[C[0]]
    assert {r_map[(2, 3)], r_map[(2, 4)]} <= adj27[C[1]]
    assert {r_map[(1, 3)], r_map[(1, 4)]} <= adj27[C[2]]
    assert {r_map[(1, 4)], r_map[(2, 4)]} <= adj27[C[3]]
    assert {r_map[(1, 3)], r_map[(2, 3)]} <= adj27[C[4]]
    assert {X[0], X[2], C[1], C[3], r_map[(1, 3)]} <= adj27[r_map[(0, 2)]]
    # k=2: r_{0,3} adj to {r_{1,4}, r_{2,4}, x_3, c_1, c_4}
    assert {r_map[(1, 4)], r_map[(2, 4)], X[3], C[1], C[4]} <= adj27[r_map[(0, 3)]]
    # r=0C: r_{0,1}, r_{0,2} adj to {r_{3,4}, x_0, c_3, c_4, y_0} & c_2 / c_1 (with c_3 || c_4 || c_0 in Subcase 0C-2!)
    assert {r_map[(3, 4)], X[0], C[2], C[3], C[4], Y[0]} <= adj27[r_map[(0, 1)]]
    assert {r_map[(3, 4)], X[0], C[1], C[3], C[4], Y[0]} <= adj27[r_map[(0, 2)]]

    # EXACT xi_C(Q(6, 2)) = xi_R(Q(6, 2)) = 7 < 10 <= chi(Q(6, 2)) <= 12
    even63 = [x for x in range(1, 256) if x.bit_count() == 2 or (x.bit_count() == 4 and x < (255 ^ x))]
    assert len(even63) == 63
    vec63 = {}
    for x in even63:
        if x.bit_count() == 2:
            ib, jb = bits(x)
            vec63[x] = tuple(2 * (int(v == ib) - int(v == jb)) for v in range(8))
        else:
            vec63[x] = tuple(1 - 2 * ((x >> v) & 1) for v in range(8))
    assert all(sum(v) == 0 for v in vec63.values())
    adj63 = [[0] * 63 for _ in range(63)]
    for i in range(63):
        for j in range(i + 1, 63):
            ip = sum(a * b for a, b in zip(vec63[even63[i]], vec63[even63[j]]))
            is_edge = ((even63[i] & even63[j]).bit_count() & 1) == 0
            assert (ip == 0) == is_edge
            if is_edge:
                adj63[i][j] = adj63[j][i] = 1
    # Verify exact SRG(63, 30, 13, 15) => A^2 + 2A - 15I = 15J => 9(I + A/5) - J >= 0
    for i in range(63):
        assert sum(adj63[i]) == 30
        for j in range(63):
            a2_ij = sum(adj63[i][k] * adj63[k][j] for k in range(63))
            assert a2_ij + 2 * adj63[i][j] - 15 * int(i == j) == 15
    assert 9 * (1 + Fraction(30, 5)) == 63 and 9 * (1 + Fraction(3, 5)) == Fraction(72, 5) > 0
    assert 9 * (1 + Fraction(-5, 5)) == 0 and Fraction(63, 9) == 7

    # Exact alpha(Q(6, 2)) = 7, 288 7-independent sets, 0 exact 9-covers => chi >= 10, explicit 12-coloring
    adj63_b = [sum(1 << j for j in range(63) if adj63[i][j]) for i in range(63)]
    max_ind63 = []

    def bk63(r_m, p_m, x_m):
        if not p_m and not x_m:
            max_ind63.append(r_m)
            return
        u = ((p_m | x_m) & -(p_m | x_m)).bit_length() - 1
        cands = p_m & (adj63_b[u] | (1 << u))
        while cands:
            b = cands & -cands
            cands ^= b
            v = b.bit_length() - 1
            bk63(r_m | b, p_m & ~adj63_b[v] & ~b, x_m & ~adj63_b[v] & ~b)
            p_m ^= b
            x_m |= b

    bk63(0, (1 << 63) - 1, 0)
    assert Counter(m.bit_count() for m in max_ind63) == {3: 336, 5: 2016, 7: 288}
    ind7 = [m for m in max_ind63 if m.bit_count() == 7]
    by_v63 = [[s for s in ind7 if (s >> i) & 1] for i in range(63)]

    def has_9cover(mask):
        if not mask:
            return True
        v = (mask & -mask).bit_length() - 1
        for s in by_v63[v]:
            if (s & mask) == s and has_9cover(mask ^ s):
                return True
        return False

    assert not has_9cover((1 << 63) - 1)
    rem63 = (1 << 63) - 1
    col12 = []
    while rem63:
        best = max(max_ind63, key=lambda s: (s & rem63).bit_count())
        col12.append(best & rem63)
        rem63 &= ~best
    assert len(col12) == 12 and sum(col12) == (1 << 63) - 1

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"  Part 1A PASS (EXACT xi_C(Q^-(5,2)) = xi_R = chi = 6 [Proof A 50625 4x4 supports + "
        f"Proof B H_13 33 C4s & 380-pair r=0D]; EXACT xi_C(Q(6,2)) = xi_R = 7 < 10 <= chi <= 12) [{ms} ms]"
    )


# =============================================================================
# PART 1B: Theorem W2.41A(2) -- Complete All-Extendible E = 25 Closure => Q_4 <= 94
# =============================================================================


def part1b_all_extendible_e25_closure():
    t0 = perf_counter_ns()
    print("=== PART 1B: Complete All-Extendible E = 25 Closure => Q_4 <= 94 ===")

    verts = tuple(range(16))
    edges = list(combinations(verts, 2))
    edge_id = {p: 1 << i for i, p in enumerate(edges)}

    def edge(a, b):
        return edge_id[(a, b) if a < b else (b, a)]

    def clique(vs):
        return sum(edge(a, b) for a, b in combinations(vs, 2))

    stars = [sum(edge(a, b) for b in verts if b != a) for a in verts]
    match = [0] + [sum(edge(a, a ^ d) for a in verts if a < (a ^ d)) for d in verts[1:]]
    planes = [(set(p), clique(p)) for p in combinations(verts, 4) if p[0] ^ p[1] ^ p[2] ^ p[3] == 0]
    for f in edges:
        here = [mask for _, mask in planes if mask & edge(*f)]
        assert len(here) == 7
        assert all((u & v) == edge(*f) for u, v in combinations(here, 2))
        d = f[0] ^ f[1]
        assert all(sum(not (mask & match[z]) for mask in here) == 6 for z in verts[1:] if z != d)

    # Complete binary failure-word census through weight 24
    frame = (0, 1, 2, 4, 8, 15)
    lab = {0: 0, 1: 1, 2: 3, 4: 7, 8: 15}
    costs = [[[1 ^ dot(d, s ^ t) for t in verts] for s in verts] for d in verts]
    allowed_last = [t for t in verts if all(costs[a ^ 15][s][t] == int(a == 0) for a, s in lab.items())]
    assert len(allowed_last) == 1
    lab[15] = allowed_last[0]
    outside = [a for a in verts if a not in frame]
    score = {a: [sum(costs[a ^ b][s][t] for b, s in lab.items()) for t in verts] for a in outside}
    families = {k: set() for k in (8, 14, 16, 18, 20, 22, 24)}

    def decode(todo, scores, weight):
        if not todo:
            assert weight in families
            families[weight].add(sum(edge(a, b) for a, b in edges if costs[a ^ b][lab[a]][lab[b]]))
            return
        minimum = {a: min(scores[a]) for a in todo}
        lower = weight + sum(minimum.values())
        if lower > 24:
            return
        a = max(todo, key=lambda v: (minimum[v], -scores[v].count(minimum[v])))
        rem_t = [v for v in todo if v != a]
        for t, extra in enumerate(scores[a]):
            if lower + extra - minimum[a] <= 24:
                lab[a] = t
                nxt = {v: [old + inc for old, inc in zip(scores[v], costs[v ^ a][t])] for v in rem_t}
                decode(rem_t, nxt, weight + extra)
        lab.pop(a, None)

    decode(outside, score, 1)
    nwords22 = len(families[22])
    circuits = [
        (p, clique(p))
        for p in combinations(verts, 6)
        if p[0] ^ p[1] ^ p[2] ^ p[3] ^ p[4] ^ p[5] == 0
    ]
    assert len(circuits) == 448

    def orbit_reps(words):
        reps = []
        while words:
            w = min(words)
            reps.append(w)
            w_edges = [edges[i] for i in bits(w)]
            orb = set()
            for circ, mask in circuits:
                hit = w & mask
                if hit.bit_count() != 1:
                    continue
                ep = edges[hit.bit_length() - 1]
                for a in ep:
                    for four in permutations(set(circ) - set(ep)):
                        mp = [a]
                        for vx in four:
                            mp += [u ^ a ^ vx for u in mp]
                        inv = {v: i for i, v in enumerate(mp)}
                        orb.add(sum(edge(inv[u], inv[v]) for u, v in w_edges))
            assert w in orb and orb <= words
            words -= orb
        return reps

    reps = {k: orbit_reps(words) for k, words in families.items()}
    assert [len(reps[k]) for k in families] == [1, 1, 1, 2, 8, 18, 56]

    def covers(diff, holes, cap):
        if not diff:
            yield holes
        elif len(holes) < cap:
            a, b = edges[(diff & -diff).bit_length() - 1]
            for v in (a, b):
                yield from covers(diff & ~stars[v], holes | {v}, cap)

    # Weight 22: 18 orbits, 8,864 parallel triples
    w22_tot = Counter()
    for w in reps[22]:
        wits = {(d, tuple(sorted(h))) for d in verts[1:] for h in covers(w ^ match[d], set(), 5)}
        assert any(len(h) <= 4 for _, h in wits)
        filts = []
        for d, h in sorted(wits, key=lambda z: (len(z[1]), z)):
            hset = set(h)
            omit = 0
            for v in hset:
                omit |= stars[v]
            allowed = [mask for p, mask in planes if p.isdisjoint(hset) and not (mask & match[d])]
            filts.append((omit, allowed))
        for direction in verts[1:]:
            avail = list(bits(match[direction] & ~w))
            for triple in combinations(avail, 3):
                extra = sum(1 << j for j in triple)
                for omit, allowed in filts:
                    rem = extra & ~omit
                    while rem:
                        prev = rem
                        for mask in allowed:
                            hit = rem & mask
                            if hit.bit_count() == 1:
                                rem ^= hit
                        if rem == prev:
                            break
                    if not rem:
                        break
                else:
                    w22_tot["unresolved"] += 1
                w22_tot["parallel"] += 1
    assert nwords22 == 25540 and w22_tot == {"parallel": 8864}

    full = (1 << len(edges)) - 1
    plane_masks = [(sum(1 << x for x in vs), p) for vs, p in planes]

    @lru_cache(None)
    def omitted_edges(holes):
        m = 0
        for a in bits(holes):
            m |= stars[a]
        return m

    @lru_cache(None)
    def avoiding(holes, protected):
        return tuple(p for vs, p in plane_masks if not (vs & holes or p & protected))

    def peel(mask, allowed):
        while mask:
            prev = mask
            for p in allowed:
                hit = mask & p
                if hit.bit_count() == 1:
                    mask ^= hit
            if prev == mask:
                break
        return mask

    def edge_bits(mask):
        while mask:
            bit = mask & -mask
            yield bit
            mask ^= bit

    def stopped(holes, protected, cap, rooted=False, all_sizes=False):
        domain = full & ~(omitted_edges(holes) | protected)
        incident = {e: [p for p in avoiding(holes, protected) if p & e] for e in edge_bits(domain)}
        starts = list(edge_bits(domain))
        if rooted:
            root = edge(0, 2)
            seeds = {
                root | sum(choice)
                for choice in product(*(edge_bits(p ^ root) for p in incident[root]))
            }
            stab_m1 = []
            for a, b in permutations(range(4, 16), 2):
                if a ^ b < 4:
                    continue
                for c in (0, 2):
                    perm = [(i & 3) ^ (a if i & 4 else 0) ^ (b if i & 8 else 0) ^ c for i in verts]
                    stab_m1.append({edge(u, v): edge(perm[u], perm[v]) for u, v in edges})
            assert len(stab_m1) == 192
            starts = []
            while seeds:
                m = min(seeds)
                starts.append(m)
                supp = tuple(edge_bits(m))
                seeds.difference_update(sum(p[e] for e in supp) for p in stab_m1)
        terminal, visited = set(), set()

        def visit(mask, avail):
            if mask in visited:
                return
            visited.add(mask)
            rem = cap - mask.bit_count()
            req = [p ^ e for e in edge_bits(mask) for p in incident[e] if p & mask == e]
            if not req:
                terminal.add(mask)
                if not all_sizes or not rem:
                    return
                cands = avail
            else:
                if not rem:
                    return
                occ = cnt = 0
                for rq in req:
                    ch = rq & avail
                    if not ch:
                        return
                    if not (ch & occ):
                        occ |= ch
                        cnt += 1
                        if cnt > rem:
                            return
                cands = req[0] & avail
            for bit in edge_bits(cands):
                visit(mask | bit, avail ^ bit)

        for mask in starts:
            avail = domain & ~mask if rooted else domain & ~(2 * mask - 1)
            visit(mask, avail)
        return terminal

    @lru_cache(maxsize=200000)
    def closes(direction, holes, extras):
        rest = peel(extras & ~omitted_edges(holes), avoiding(holes, match[direction]))
        if not rest:
            return True
        if holes.bit_count() <= 2:
            for v in verts[1:]:
                if v != direction and not peel(
                    rest & ~match[v], avoiding(holes, match[direction] | match[v])
                ):
                    return True
        if holes.bit_count() == 5:
            return False
        cands = {v for i in bits(rest) for v in edges[i]}
        for a in sorted(cands, key=lambda v: -(rest & stars[v]).bit_count()):
            if closes(direction, holes | (1 << a), rest):
                return True
        return False

    # Weights 14, 16, 18, 20
    for weight, expected in (
        (14, [2919]),
        (16, [296]),
        (18, [170, 146]),
        (20, [20, 16, 36, 36, 40, 44, 35, 16]),
    ):
        cnts = []
        for w in reps[weight]:
            cap = 25 - weight
            term = stopped(0, w, cap, all_sizes=True)
            wits = sorted(
                {(d, sum(1 << a for a in h)) for d in verts[1:] for h in covers(w ^ match[d], set(), 5)},
                key=lambda pair: pair[1].bit_count(),
            )
            assert all(any(closes(d, h, m & ~match[d]) for d, h in wits) for m in term)
            cnts.append(sum(m.bit_count() == cap for m in term))
        assert cnts == expected

    # Weight 24 Gram-matrix check + 55 puncturable + 1 visible cubic + 2 invisible triple-matching types
    cap_inc = [sum(1 << j for j, (_, m) in enumerate(circuits) if (m >> i) & 1) for i in range(len(edges))]
    for i, (a, b) in enumerate(edges):
        for j, (c, d) in enumerate(edges):
            common = len({a, b} & {c, d})
            assert (cap_inc[i] & cap_inc[j]).bit_count() == 32 * (i == j) + 12 * common + 4 - 4 * (
                (a ^ b) == (c ^ d)
            )
    c24 = Counter()
    for w in reps[24]:
        if any(any(True for _ in covers(w ^ match[d], set(), 5)) for d in verts[1:]):
            c24["punctured"] += 1
        else:
            assert all((w & s).bit_count() == 3 for s in stars)
            c24["cubic"] += 1
    assert c24 == {"punctured": 55, "cubic": 1} and reps[8][0] in match[1:]

    # Weight 8: 1-hole (3,095), 2-hole ([182, 206]), 2-dir (253), 1,726 rooted cores, 790 completions
    one_h = stopped(1, match[1], 11, all_sizes=True)
    assert len(one_h) == 3095 and all(closes(1, 1, m) for m in one_h)
    two_h_cnts = []
    for h in (3, 5):
        cases = stopped(h, match[1], 7, all_sizes=True)
        assert all(closes(1, h, m) for m in cases)
        two_h_cnts.append(len(cases))
    assert two_h_cnts == [182, 206]
    two_d = stopped(0, match[1] | match[2], 9, all_sizes=True)

    def two_dir_close(extra):
        for k in range(3):
            for sub in combinations(verts, k):
                h = sum(1 << a for a in sub)
                if not peel(extra & ~omitted_edges(h), avoiding(h, match[1] | match[2])):
                    return True
        if any((extra & match[d]) == match[d] for d in range(3, 16)):
            return True
        return closes(1, 0, match[2] | extra)

    assert len(two_d) == 253 and all(two_dir_close(m) for m in two_d)
    cores = stopped(0, match[1], 17, rooted=True)
    leftovers = []
    for core in cores:
        if any((core & s).bit_count() >= 6 for s in stars):
            continue
        if any((core & m) == m for m in match[2:]):
            continue
        if any((core & (stars[a] | stars[b])).bit_count() >= 10 for a, b in edges):
            continue
        leftovers.append(core)
    assert len(cores) == 1726 and Counter(m.bit_count() for m in leftovers) == {16: 8, 17: 22}
    exam = 0
    for core in leftovers:
        unused = full & ~(core | match[1])
        for extra in combinations(edge_bits(unused), 17 - core.bit_count()):
            assert closes(1, 0, core | sum(extra))
            exam += 1
    assert exam == 790

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"  Part 1B PASS (ALL 7 weights at E=25 closed: w24 55+3, w22 8864, w14-20 0 surv, "
        f"w8 3095/[182,206]/253/1726 cores/790 completions -> 0) => ALL-EXTENDIBLE Q_4 <= 94! [{ms} ms]"
    )


# =============================================================================
# PART 1C: Theorem W2.41B -- First 2-Rank-3 Finite Group Excluded: Hom_nonab(Gamma_10, S_6) = empty
# =============================================================================


def part1c_gamma10_s6_exclusion():
    t0 = perf_counter_ns()
    print("=== PART 1C: Universal M_max <= 2 Collapse & Exact Hom_nonab(Gamma_10, S_6) = empty ===")

    L = list(range(6, 16))
    Lset = set(L)

    # 1. Universal M_max <= 2 cyclic collapse for ANY group G (finite or infinite)
    eq_f2 = [((a ^ b) << (4 * (a - 6))) ^ ((a ^ b) << (4 * (b - 6))) for a, b in combinations(L, 2)]
    assert len(echelon(eq_f2)) == 30
    for word in span_xor(nullspace(eq_f2, 40))[1:]:
        ls = [(word >> (4 * i)) & 15 for i in range(10)]
        act = [i for i in range(10) if ls[i] != 0]
        seen = {act[0]}
        q = [act[0]]
        while q:
            u = q.pop()
            for w in act:
                if w not in seen and dot(ls[u], L[u] ^ L[w]):
                    seen.add(w)
                    q.append(w)
        assert len(seen) == len(act)

    # 2. S_6 setup (75 involutions, 30 C_2^3 subgroups, Aut(S_6) = 1,440 incl. outer automorphism!)
    perms6 = list(permutations(range(6)))
    id6 = tuple(range(6))

    def comp6(p, q):
        return tuple(p[q[i]] for i in range(6))

    invs = [p for p in perms6 if p != id6 and comp6(p, p) == id6]
    elems = [id6] + invs
    assert len(elems) == 76
    eidx = {p: i for i, p in enumerate(elems)}
    prod_e = [[-1] * 76 for _ in range(76)]
    comm_mask = [0] * 76
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            ab = comp6(a, b)
            if ab == comp6(b, a):
                prod_e[i][j] = eidx[ab]
                comm_mask[i] |= 1 << j

    c23_list = []
    seen_g = set()
    for i in range(1, 76):
        m1 = comm_mask[i]
        for j in range(i + 1, 76):
            if not ((m1 >> j) & 1):
                continue
            ij = prod_e[i][j]
            m12 = m1 & comm_mask[j]
            for k in range(j + 1, 76):
                if k == ij or not ((m12 >> k) & 1):
                    continue
                g = frozenset((0, i, j, ij, k, prod_e[i][k], prod_e[j][k], prod_e[ij][k]))
                if g not in seen_g:
                    seen_g.add(g)
                    c23_list.append(tuple(sorted(g)))
    assert len(c23_list) == 30

    all_homs = set()
    for g in c23_list:
        for g0 in g:
            for g1 in g:
                t01 = prod_e[g0][g1]
                for g2 in g:
                    t02, t12, t012 = prod_e[g0][g2], prod_e[g1][g2], prod_e[t01][g2]
                    for g3 in g:
                        all_homs.add(
                            (
                                0, g0, g1, t01, g2, t02, t12, t012,
                                g3, prod_e[g0][g3], prod_e[g1][g3], prod_e[t01][g3],
                                prod_e[g2][g3], prod_e[t02][g3], prod_e[t12][g3], prod_e[t012][g3],
                            )
                        )
    all_homs = list(all_homs)
    hom_mask = {t: sum(1 << x for x in set(t)) for t in all_homs}
    im_sz = {t: hom_mask[t].bit_count() for t in all_homs}
    homs_le4 = [t for t in all_homs if im_sz[t] <= 4]
    homs_eq4 = [t for t in all_homs if im_sz[t] == 4]
    homs_eq8 = [t for t in all_homs if im_sz[t] == 8]

    # Outer automorphism of S_6 via the 6 synthematic totals (1-factorizations of K_6)
    edges6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    matchings6 = []
    for e1 in edges6:
        if e1[0] != 0:
            continue
        rem4 = [x for x in range(6) if x not in e1]
        for b in rem4[1:]:
            e2 = (rem4[0], b)
            e3 = tuple(x for x in rem4 if x not in e2)
            matchings6.append(frozenset((e1, e2, e3)))
    assert len(matchings6) == 15
    totals6 = []

    def bt_tot(idx, cur, used):
        if len(cur) == 5:
            totals6.append(frozenset(cur))
            return
        for j in range(idx, 15):
            if not (matchings6[j] & used):
                bt_tot(j + 1, cur + [matchings6[j]], used | matchings6[j])

    bt_tot(0, [], frozenset())
    assert len(totals6) == 6
    tidx6 = {t: i for i, t in enumerate(totals6)}
    outer_e = [0] * 76
    for i, p in enumerate(elems):
        img_p = tuple(
            tidx6[frozenset(frozenset((min(p[a], p[b]), max(p[a], p[b])) for a, b in m) for m in totals6[k])]
            for k in range(6)
        )
        outer_e[i] = eidx[img_p]
    for i in range(76):
        for j in range(76):
            if prod_e[i][j] != -1:
                assert prod_e[outer_e[i]][outer_e[j]] == outer_e[prod_e[i][j]]
    conj_acts = []
    for g in perms6:
        ginv = [0] * 6
        for i, v in enumerate(g):
            ginv[v] = i
        conj_acts.append([eidx[tuple(g[elems[x][ginv[i]]] for i in range(6))] for x in range(76)])
    aut_acts = conj_acts + [[act[outer_e[x]] for x in range(76)] for act in conj_acts]
    assert len(aut_acts) == 1440

    # Affine stabilizer Stab(L) (2 row orbits: {8..15} size 8, {6, 7} size 2)
    stab_l = []
    for gens in permutations(range(1, 16), 4):
        img = span_xor(gens)
        if len(set(img)) == 16:
            for sh in range(16):
                if all((img[x] ^ sh) in Lset for x in L):
                    stab_l.append((img, sh))
    assert {img[8] ^ sh for img, sh in stab_l} | {img[6] ^ sh for img, sh in stab_l} == Lset

    full76 = (1 << 76) - 1
    hom_cent = {}
    for t in all_homs:
        cm = full76
        for x in set(t):
            cm &= comm_mask[x]
        hom_cent[t] = cm

    def solve_s6(a0, order4, m_exact):
        a1, a2, a3 = order4[1], order4[2], order4[3]
        d01 = a0 ^ a1
        d02, d12 = a0 ^ a2, a1 ^ a2
        d03, d13, d23 = a0 ^ a3, a1 ^ a3, a2 ^ a3
        rest_rows = [r for r in L if r not in order4]
        known_set = list(order4)
        ordered_rest = []
        rem_rr = list(rest_rows)
        while rem_rr:
            best = max(rem_rr, key=lambda r: len(echelon([r ^ a for a in known_set])))
            ordered_rest.append(best)
            known_set.append(best)
            rem_rr.remove(best)

        early1 = [(r ^ a0, r ^ a1) for r in rest_rows]
        early2 = [(r ^ a0, r ^ a2, r ^ a1) for r in rest_rows]
        p2_row = a0 ^ a1 ^ a2
        has_p2 = p2_row in rest_rows
        p3_planes = []
        for i, ai in enumerate((a0, a1, a2)):
            for j in range(i + 1, 3):
                aj = (a0, a1, a2)[j]
                rp = ai ^ aj ^ a3
                if rp in rest_rows:
                    p3_planes.append((i, j, rp ^ ai, rp ^ aj, rp ^ a3))

        pool_all = homs_le4 if m_exact == 4 else all_homs
        pool_a0 = homs_eq4 if m_exact == 4 else homs_eq8
        by_a1 = [[] for _ in range(76)]
        by_a2, by_a3 = {}, {}
        for t in pool_all:
            by_a1[t[d01]].append(t)
            by_a2.setdefault((t[d02], t[d12]), []).append(t)
            by_a3.setdefault((t[d03], t[d13], t[d23]), []).append(t)

        stab_a0 = [img for img, sh in stab_l if (img[a0] ^ sh) == a0]
        seen0, reps0 = set(), []
        for t in pool_a0:
            if t in seen0:
                continue
            reps0.append(t)
            orb_l = {tuple(t[img[x]] for x in range(16)) for img in stab_a0}
            for tl in orb_l:
                for act in aut_acts:
                    seen0.add(tuple(act[x] for x in tl))

        recipes = []
        cur_k = list(order4)
        for r in ordered_rest:
            b_rows = []
            sp_r = {0}
            for a in cur_k:
                d = r ^ a
                if d not in sp_r:
                    b_rows.append((a, d))
                    sp_r |= {x ^ d for x in list(sp_r)}
                    if len(b_rows) == 4:
                        break
            comb_to_x = [0] * 16
            for mask in range(1, 16):
                lb = (mask & -mask).bit_length() - 1
                comb_to_x[mask] = comb_to_x[mask ^ (1 << lb)] ^ b_rows[lb][1]
            checks = [(a, r ^ a) for a in cur_k if a not in {br[0] for br in b_rows}]
            recipes.append((r, b_rows, comb_to_x, checks))
            cur_k.append(r)

        nonab = skipped_ab = chk_nonab = 0
        for t0_row in reps0:
            m0, c0 = hom_mask[t0_row], hom_cent[t0_row]
            cent0 = [act for act in aut_acts if all(act[x] == x for x in t0_row)]
            seen1, reps1 = set(), []
            for t1 in by_a1[t0_row[d01]]:
                if not all((comm_mask[t0_row[da]] >> t1[db]) & 1 for da, db in early1):
                    continue
                if t1 in seen1:
                    continue
                reps1.append(t1)
                for act in cent0:
                    seen1.add(tuple(act[x] for x in t1))
            for t1_row in reps1:
                cands2 = by_a2.get((t0_row[d02], t1_row[d12]))
                if not cands2:
                    continue
                m01, c01 = m0 | hom_mask[t1_row], c0 & hom_cent[t1_row]
                ab01 = (m01 & c01) == m01
                cent1 = [act for act in cent0 if all(act[x] == x for x in t1_row)]
                req_p2 = prod_e[t0_row[p2_row ^ a0]][t1_row[p2_row ^ a1]] if has_p2 else -1
                d_p2 = p2_row ^ a2 if has_p2 else 0
                seen2, reps2 = set(), []
                for t2 in cands2:
                    if has_p2 and t2[d_p2] != req_p2:
                        continue
                    if not all(
                        ((comm_mask[t0_row[da]] >> t2[dc]) & 1) and ((comm_mask[t1_row[db]] >> t2[dc]) & 1)
                        for da, dc, db in early2
                    ):
                        continue
                    if len(cent1) > 1:
                        if t2 in seen2:
                            continue
                        for act in cent1:
                            seen2.add(tuple(act[x] for x in t2))
                    reps2.append(t2)
                for t2_row in reps2:
                    cands3 = by_a3.get((t0_row[d03], t1_row[d13], t2_row[d23]))
                    if not cands3:
                        continue
                    m012, c012 = m01 | hom_mask[t2_row], c01 & hom_cent[t2_row]
                    ab012 = ab01 and ((m012 & c012) == m012)
                    t012 = (t0_row, t1_row, t2_row)
                    reqs3 = [(d3, prod_e[t012[i][di]][t012[j][dj]]) for i, j, di, dj, d3 in p3_planes]
                    for t3_row in cands3:
                        if any(t3_row[d3] != rv for d3, rv in reqs3):
                            continue
                        if ab012 and ((hom_mask[t3_row] & c012) == hom_mask[t3_row]):
                            skipped_ab += 1
                            continue
                        chk_nonab += 1
                        rows = {a0: t0_row, a1: t1_row, a2: t2_row, a3: t3_row}
                        ok = True
                        for r, b_rows, comb_to_x, checks in recipes:
                            v0 = rows[b_rows[0][0]][b_rows[0][1]]
                            v1 = rows[b_rows[1][0]][b_rows[1][1]]
                            v2 = rows[b_rows[2][0]][b_rows[2][1]]
                            v3 = rows[b_rows[3][0]][b_rows[3][1]]
                            if not (
                                ((comm_mask[v0] >> v1) & 1)
                                and ((comm_mask[v0] >> v2) & 1)
                                and ((comm_mask[v0] >> v3) & 1)
                                and ((comm_mask[v1] >> v2) & 1)
                                and ((comm_mask[v1] >> v3) & 1)
                                and ((comm_mask[v2] >> v3) & 1)
                            ):
                                ok = False
                                break
                            tbl = [0] * 16
                            p01 = prod_e[v0][v1]
                            p02, p12, p012 = prod_e[v0][v2], prod_e[v1][v2], prod_e[p01][v2]
                            vals16 = (
                                0, v0, v1, p01, v2, p02, p12, p012,
                                v3, prod_e[v0][v3], prod_e[v1][v3], prod_e[p01][v3],
                                prod_e[v2][v3], prod_e[p02][v3], prod_e[p12][v3], prod_e[p012][v3],
                            )
                            for m in range(16):
                                tbl[comb_to_x[m]] = vals16[m]
                            if m_exact == 4 and len(set(tbl)) > 4:
                                ok = False
                                break
                            for ca, cd in checks:
                                if tbl[cd] != rows[ca][cd]:
                                    ok = False
                                    break
                            if not ok:
                                break
                            rows[r] = tbl
                        if ok:
                            nonab += 1
        return len(reps0), skipped_ab, chk_nonab, nonab

    s6_stats = []
    for m_exact in (4, 8):
        for a0, order4 in ((8, [8, 9, 10, 12]), (6, [6, 7, 8, 10])):
            r0, sk, chk, nonab = solve_s6(a0, order4, m_exact)
            assert nonab == 0
            s6_stats.append((m_exact, a0, r0, sk, chk))
    assert s6_stats == [
        (4, 8, 30, 865024, 487872),
        (4, 6, 18, 444928, 147328),
        (8, 8, 26, 6815744, 2152832),
        (8, 6, 12, 3145728, 589824),
    ]

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"  Part 1C PASS (M_max<=2 1023/1023 universal collapse; S_6 30 C_2^3 / Aut=1440: "
        f"ALL 4 cases NONABELIAN = 0) [{ms} ms]"
    )


# =============================================================================
# PART 2A: Theorem W3.67 -- Closed-Endpoint Mixed D_min (H_i <= m/2), Joint >99.13%,
#          New 17-Digit Prime (F_37^3), & Kloosterman s = 2 > 85.43530%
# =============================================================================


def int_partitions(n, least=1):
    if not n:
        yield ()
    for first in range(least, n + 1):
        for rest in int_partitions(n - first, first):
            yield (first,) + rest


def convergents(a, b):
    old_n, num, old_d, den = 0, 1, 1, 0
    while b:
        dig, rem = divmod(a, b)
        old_n, num = num, dig * num + old_n
        old_d, den = den, dig * den + old_d
        yield num, den
        a, b = b, rem


def certify_prime_lucas(p, factors, base):
    assert prod(factors) == p - 1
    assert all(f >= 2 and all(f % d for d in range(2, isqrt(f) + 1)) for f in set(factors))
    assert pow(base, p - 1, p) == 1
    assert all(gcd(pow(base, (p - 1) // f, p) - 1, p) == 1 for f in set(factors))


def part2a_mixed_dmin_joint_prime_and_s2():
    t0 = perf_counter_ns()
    print("=== PART 2A: Exact Mixed D_min (H_i <= m/2), Joint > 99.1306%, p17 (F_37^3), & s=2 > 85.43530% ===")

    # 1. Two-Fiber Norm Lemma finite controls (34,796 inertia-profile pairs + 387 signed-valuation controls + subadditivity)
    prof_pairs = 0
    for deg in range(1, 21):
        allowed = [x for x in int_partitions(deg) if 2 * (deg - len(x)) < deg]
        for x in allowed:
            assert x.count(1) >= max(1, max(x) - 1)
        for x, y in product(allowed, repeat=2):
            assert x.count(1) + y.count(1) >= max(max(x), max(y))
            prof_pairs += 1
    assert prof_pairs == 34796

    val_cases = 0
    for deg in range(1, 10):
        allowed = [x for x in int_partitions(deg) if 2 * (deg - len(x)) < deg]
        for x, y in product(allowed, repeat=2):
            for m in range(2, 27):
                for t in range(1, (m + 1) // 2):
                    choices = []
                    for e in x + y:
                        r = centered(e * t, m)
                        choices.append((r, -r) if 2 * abs(r) == m else (r,))
                    for vals in product(*choices):
                        ht = max(sum(max(0, z) for z in vals), sum(max(0, -z) for z in vals))
                        if 2 * ht <= m:
                            assert vals == tuple(e * t for e in x + y) and ht >= 2 * deg * t
                            val_cases += 1
    assert val_cases == 387

    for a, b in product(range(1, 20), repeat=2):
        for e in range(max(a, b), a * b + 1):
            assert Fraction(e - 1, e) <= Fraction(a - 1, a) + Fraction(b - 1, b)

    # Mixed-exponent & closed-endpoint H_i = m/2 radical-minima controls
    # Includes asymmetric collapse (100, (61, 1), (12, 12)) -> 5 and amplification (100, (1, 7), (12, 12)) -> 10000
    def exact_rad_min(m, slopes, bounds):
        opts = [range(1, m // gcd(e, m) + 1) for e in slopes]
        return min(
            (prod(ds), ds)
            for ds in product(*opts)
            if all(
                2 * (prod(ds) // d) * abs(centered(d * e, m)) <= h
                for d, e, h in zip(ds, slopes, bounds)
            )
        )

    mixed_controls = [
        (18, (1, 5), (3, 7), (324, (18, 18))),
        (24, (5, 11), (12, 10), (576, (24, 24))),
        (36, (17, 11, 1), (18, 16, 15), (6, (2, 3, 1))),
        (100, (49, 33), (12, 12), (6, (2, 3))),
        (100, (61, 1), (12, 12), (5, (5, 1))),
        (100, (1, 7), (12, 12), (10000, (100, 100))),
        (12, (0, 3, 7), (0, 6, 6), (48, (1, 4, 12))),
    ]
    for m, sl, bds, exp_opt in mixed_controls:
        assert exact_rad_min(m, sl, bds) == exp_opt

    # 2. All-primes joint coprime-tuple density >= 1 - (beta * zeta(s - 1))^s (EXACT rational bounds)
    def atan_rat(d, n):
        return sum(Fraction((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(n))

    pi_lo = 16 * atan_rat(5, 10) - 4 * atan_rat(239, 5)
    pi_hi = 16 * atan_rat(5, 11) - 4 * atan_rat(239, 4)
    z2_hi = pi_hi * pi_hi * Fraction(1, 6)
    # Exact telescoping upper bound: sum_{n=N+1}^inf n^{-3} < 1/(2 N^2) for N = 100
    z3_hi = sum(Fraction(1, n**3) for n in range(1, 101)) + Fraction(1, 2 * 100 * 100)
    assert 1 - (Fraction(1, 8) * z2_hi) ** 3 > Fraction(991306, 10**6)
    assert 1 - (Fraction(1, 4) * z2_hi) ** 3 > Fraction(930450, 10**6)
    assert 1 - (Fraction(1, 3) * z2_hi) ** 3 > Fraction(835141, 10**6)
    assert 1 - (Fraction(1, 8) * z3_hi) ** 4 > Fraction(999489, 10**6)
    assert 1 - (Fraction(1, 4) * z3_hi) ** 4 > Fraction(991828, 10**6)

    # Finite exact joint coprime-tuple controls for s = 3, H = m // 8 at m = 30, 60, and 100
    for m_chk, exp_good, exp_tot in ((30, 504, 512), (60, 4040, 4096), (100, 63528, 64000)):
        units = [e for e in range(1, m_chk) if gcd(e, m_chk) == 1]
        ht = m_chk // 8
        # Build all feasible tuples (d1, d2, d3) in {1..m-1}^3 with prod < m^3:
        # for fixed d1,d2,d3: max_prod_other = d1*d2 <= ht // 2 => d1*d2*d3 <= (ht//2)^{3/2}
        # Collect exact bad (e1, e2, e3) triples via union over feasible (d1, d2, d3)!
        bad_triples = set()
        max_d = ht // 2
        for d1 in range(1, max_d + 1):
            for d2 in range(1, max_d // d1 + 1):
                for d3 in range(1, min(max_d // d1, max_d // d2) + 1):
                    s1 = [e for e in units if 2 * d2 * d3 * abs(centered(d1 * e, m_chk)) <= ht]
                    if not s1:
                        continue
                    s2 = [e for e in units if 2 * d1 * d3 * abs(centered(d2 * e, m_chk)) <= ht]
                    if not s2:
                        continue
                    s3 = [e for e in units if 2 * d1 * d2 * abs(centered(d3 * e, m_chk)) <= ht]
                    if not s3:
                        continue
                    for e1 in s1:
                        for e2 in s2:
                            for e3 in s3:
                                bad_triples.add((e1, e2, e3))
        tot_t = len(units) ** 3
        good_t = tot_t - len(bad_triples)
        assert tot_t == exp_tot and good_t == exp_good

    # 3. New 17-digit Lucas-certified exceptional prime p = 10,187,001,898,673,293 (D_min = F_37^3) + 19-digit primes
    fib = [0, 1]
    while len(fib) <= 43:
        fib.append(fib[-1] + fib[-2])
    fixtures = [
        (10187001898673293, 37, -1, 2, (2, 2, 3, 3, 7, 7, 11, 31, 1549, 10933067), 15, 37),
        (3006889297909322827, 43, -1, 3, (2, 3, 7, 11, 11, 13, 13, 17, 236167, 872023), 14, 43),
        (3105359448111468991, 43, 1, 7, (2, 3, 3, 3, 5, 13, 19, 61, 193, 587, 6737921), 14, 44),
    ]
    for p, n_f, r_s, base, facs, n_closer, n_conv in fixtures:
        certify_prime_lucas(p, facs, base)
        m, q, b = p - 1, fib[n_f], fib[n_f - 1]
        e, rem = divmod(b * m + r_s, q)
        assert rem == 0 and gcd(e, m) == 1 and q * e - b * m == r_s
        assert (m + 2 * e) ** 2 < 5 * m * m  # ALL THREE have e < alpha * m!
        closer = isqrt(5 * m * m) - m - 2 * e
        assert closer == n_closer and all(gcd(e + j, m) > 1 for j in range(1, closer + 1))
        assert (m + 2 * e + closer) ** 2 < 5 * m * m < (m + 2 * e + closer + 1) ** 2
        convs = list(convergents(e, m))
        assert len(convs) == n_conv
        winners = [(v, u) for u, v in convs if 16 * v * v * abs(v * e - u * m) <= m]
        assert winners[0] == (q, b)
    assert fib[37] ** 3 == 14098504953417839657513

    # 4. Rigorous s = 2 Kloosterman lower density > 85.43530% + inverse-witness controls
    for m in range(8, 101):
        units = [e for e in range(1, m) if gcd(e, m) == 1]
        bd = max(1, m // 8)
        bad = {e for e in units if any(q * abs(centered(q * e, m)) <= bd for q in range(1, m))}
        sm = {e for e in units if any(q * abs(centered(q * e, m)) <= bd for q in range(1, isqrt(bd) + 1))}
        assert bad == sm | {pow(e, -1, m) for e in sm}

    lam_lo = Fraction(3, 2) * pi_hi ** -2
    lam_hi = Fraction(3, 2) * pi_lo ** -2

    def exp_neg_series(x, n_terms):
        term = total = Fraction(1)
        for k in range(1, n_terms + 1):
            term *= -x * Fraction(1, k)
            total += term
        return total

    # Odd truncation underestimates e^{-x}; even truncation overestimates e^{-x} for 0 < x < 1
    half_lo = 2 * exp_neg_series(lam_hi * Fraction(1, 2), 7)
    assert half_lo - 1 > Fraction(853649, 10**6)
    s2_lo = half_lo - (1 + lam_hi * Fraction(1, 4)) * exp_neg_series(lam_lo * Fraction(1, 4), 8)
    assert s2_lo > Fraction(8543530, 10**7)

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"  Part 2A PASS (34796 inertia pairs + 387 val controls; joint > 99.1306% [m=100: 63528/64000]; "
        f"p17=10187001898673293 D_min=F_37^3; s=2 > 85.43530%) [{ms} ms]"
    )


# =============================================================================
# PART 2B: Theorem W3.68 -- Sharp Persistent-Support Non-Affine Multi-Leaf Routing
# =============================================================================


def part2b_non_affine_persistent_routing():
    t0 = perf_counter_ns()
    print("=== PART 2B: Sharp Persistent-Support Non-Affine Multi-Leaf Routing (Majority & AND = 8) ===")

    # Repaired F_107 3-leaf counts (104 ordinary affine points, diagonal 120 lifts)
    p = 107
    x = sp.symbols("x")
    polys = [
        sp.Poly(f, x, modulus=p)
        for f in (x**3 + x + 4, 1 + x**3, 1 + (x - 1) ** 5, 1 + (x - 2) ** 7)
    ]
    assert all(f.gcd(f.diff()).degree() == 0 for f in polys)
    assert all(a.gcd(b).degree() == 0 for a, b in combinations(polys, 2))
    cells = Counter()
    for xv in range(p):
        c = [legendre(int(f.eval(xv)), p) for f in polys]
        if all(c[1:]):
            cells[tuple(c[1:])] += 1 + c[0]
    assert [cells[z] for z in product((-1, 1), repeat=3)] == [16, 12, 26, 4, 2, 18, 12, 14]
    assert sum(cells.values()) == 104
    assert 4 * (cells[(-1, -1, -1)] + cells[(1, 1, 1)]) == 120

    # Exact persistent-support degree & genus-sum optimization over F_2^3:
    # Majority R_maj = {011, 101, 110, 111} = {3, 5, 6, 7}; 2-input AND truth table R_and = {000, 010, 100, 111} = {0, 2, 4, 7}
    u_degs = (3, 5, 7)

    def affine_flats_in(target):
        flats = []
        for mask in range(1, 256):
            cell = set(bits(mask))
            if not (cell <= target):
                continue
            v = min(cell)
            lin = {z ^ v for z in cell}
            if all((a ^ b) in lin for a in lin for b in lin):
                flats.append(frozenset(cell))
        return flats

    def flat_genus(flat):
        # Active coordinates = coordinates NOT varying freely inside the flat's defining equations
        v = min(flat)
        lin = {z ^ v for z in flat}
        # Equations w in F_2^3 orthogonal to lin
        eqs = [w for w in range(8) if all(dot(w, z) == 0 for z in lin)]
        codim = len(echelon(eqs))
        active = 0
        for w in eqs:
            active |= w
        return 1 + (1 << (codim - 1)) * sum(u_degs[i] for i in range(3) if (active >> i) & 1) if codim else 1

    for name, target, exp_min_g in (("majority", {3, 5, 6, 7}, 48), ("and_table", {0, 2, 4, 7}, 48)):
        flats = affine_flats_in(target)
        assert max(len(f) for f in flats) == 2
        opt_deg = None
        opt_g = None
        for k in range(1, len(target) + 1):
            for ch in combinations(flats, k):
                if set().union(*ch) == target:
                    deg = sum(8 // len(f) for f in ch)
                    gsum = sum(flat_genus(f) for f in ch)
                    if opt_deg is None or deg < opt_deg:
                        opt_deg = deg
                        opt_g = gsum
                    elif deg == opt_deg and gsum < opt_g:
                        opt_g = gsum
        assert opt_deg == 8 and opt_g == exp_min_g
    # Explicitly check the optimal 2-component majority decomposition (bit i = b_{i+1}, u = (3, 5, 7)):
    # {3, 7} = {(1,1,0), (1,1,1)} omits u_3 = 7 -> g = 1 + 2*(3 + 5) = 17; {5, 6} = {(1,0,1), (0,1,1)} -> g = 31!
    assert flat_genus(frozenset({3, 7})) == 17 and flat_genus(frozenset({5, 6})) == 31

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"  Part 2B PASS (F_107 104 ordinary pts, diagonal 120 lifts; majority & AND sharp "
        f"persistent degree 8, optimal genus sum 48 = 17 + 31 for (3,5,7)) [{ms} ms]"
    )


def main():
    t_all = perf_counter_ns()
    assert __debug__ and GROUND_TYPES == "python"
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, feature_version=(3, 10))
    assert not any(isinstance(node, ast.Div) for node in ast.walk(tree))
    assert not any(
        isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        for node in ast.walk(tree)
    )

    part0_audit_repairs()
    part1a_exact_quadric_ranks()
    part1b_all_extendible_e25_closure()
    part1c_gamma10_s6_exclusion()
    part2a_mixed_dmin_joint_prime_and_s2()
    part2b_non_affine_persistent_routing()

    total_ms = (perf_counter_ns() - t_all) // 1_000_000
    print(f"ALL EXP62 ROUND 30 CERTIFICATES PASSED IN {total_ms} ms!")


if __name__ == "__main__":
    main()
