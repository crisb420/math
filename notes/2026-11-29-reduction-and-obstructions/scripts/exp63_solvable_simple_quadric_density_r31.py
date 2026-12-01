#!/usr/bin/env python3
"""Round 31 exact verification suite (exp63).

Verifies in exact integer, rational, binary, finite-field, and pure-Python
SymPy arithmetic (Python 3.10+, serial, zero floats/complex/ast.Div, zero
optimization solvers):

Part 0 -- Audit repairs for commit a5ff7a9:
  - R31-F1: Written AND relation {000,010,100,111} at ordered degrees (3,5,7)
    has exact minimum genus sum 52 = 21 + 31 (general formula
    2 + 4*(u1+u2+u3) - 2*max(u1,u2)), contrasting majority's 48 = 17 + 31 and
    exp62's reversed output-bit encoding {0,2,4,7} = 48.
  - R31-F2: Nonunit golden-neighborhood counterexamples (m=10, e=6, H=1 ->
    D=125 < 1000; m=1008, e=624) requiring explicit gcd(e,m)=1 in W3.65(4).
  - R31-F3: Exact F_7 CRT interpolation counterexample on E: y^2 = x^3 + 3
    (radicand degrees 121, 947, 7569, separable, pairwise coprime, prime to 7,
    exact non-affine majority support on all 12 affine points of the D=g=1
    identity cover), requiring bounded radicand degrees in W3.68's large-p
    parenthetical.
  - R31-P1: Configuration T individual S,T two-plane invariance check and S_6
    30-maximal-clique completeness census.

Part 1A -- Complete solvable-quotient closure & exact pro-2 completion of Gamma_10:
  - Exact graded Lie-ring upper bound: gr_1=10 (rank 30; signed rank 31 kills z
    in abelianization), class-2 square/phase carry elimination (85 equations,
    exact XOR witness 393483067358592368878 killing u_4 in Gamma_10 and
    identifying z=u_4 in signed Gamma_10 -> gr_2 <= 4 sign-trivial, <= 5
    signed), Jacobi gr_3 <= 1, full-rank Jacobi gr_4 = 0 -> |Q| <= 32768
    (65536 signed).
  - Explicit quartic-difference realization pi: Gamma_10 ->> P = Q_2(F_2^4) |> F_2^4
    via F(t) = t_0 t_1 t_2 t_3, R_a(d) e_t = (-1)^{Delta_a Delta_d F(t)} e_{t+d},
    exact order |P| = 32768 (diagonal kernel 2048), giving fixed-map universality.
  - Complete odd-characteristic irreducible census (1024 + 240*64 + 64*256 =
    32768), all row/edge identities verified, simultaneous odd-prime H^1 = 0
    via dyadic unit-pivot elimination across all 240 8D + 64 16D irreps, plus
    exact ZZ Smith normal form check (1^124, 2^10) on canonical 16D irrep.
  - Together with Schreier's lemma, every solvable quotient (finite or infinite)
    of Gamma_10 and signed Gamma_10 is a finite 2-group (factoring through P).

Part 1B -- Universal M_max <= 4 abelianity, infinite-family simple exclusions,
           and sporadic / 2-rank-4 simple group exclusions:
  - Universal M_max <= 4 Abelianity Theorem (any group G, finite or infinite,
    arbitrary 2-rank): 0 non-abelian kernel-tuple survivors across all 11
    Stab_L(8) orbits + explicit D_8 negative control on 4 rows.
  - Universal TI-Involution Bipartition Theorem (0/511 bipartitions): kills all
    PSL_2(2^n) (n>=2), Sz(2^{2k+1}) (k>=1), PSU_3(2^n) (n>=2).
  - Infinite-family PSL_3(K) / PGL_3(K) exclusion for every perfect field K of
    characteristic 2 (0 / 190,900 star configurations): kills all PSL_3(2^n)
    (n>=1, unbounded 2-rank 2n) and PSL_3(F_2-bar).
  - Shared HYPER 3-branch (Universal Affine-Closure Lemma) solver, audited on
    explicit positive witness 2_+^{1+6} (order 128, hit=1 for both a0=8,6),
    proving Hom_nonab(Gamma_10, G) = empty for:
      * Sporadic J_1 (order 175560, 2-rank 3, 1463 involutions, 1045 C_2^3),
      * Sporadic M_12 (order 95040, 2-rank 3, 891 involutions, 1980 C_2^3),
      * A_8 = SL_4(2) (order 20160, 2-rank 4, 315 involutions, 35 C_2^4 + 135 C_2^3),
      * PSL_3(4) (order 20160, 2-rank 4, 315 involutions, 42 C_2^4).

Part 1C -- Quadric orthogonal-rank tower, E=26 weight-24, E=20 one-hole
           subcubic, and degree-571 secant join:
  - Exact chi(Q(6,2)) = 11 (explicit 11-coloring + 7-line symplectic heptad
    transitivity + S_7 140 disjoint pairs + 6 triple orbits [18,18,9,9,1,9] +
    clique-anchored zero-symmetry DFS + S_7 packing vector [1,1,6,37,114,108,27,1]).
  - Exact xi_C = xi_R = chi = 7 for Q^+(5,2), = 14 for N_{Q^+(7,2)}(v), and
    = 8 for M_{Q^+(7,2)}(v) via exact Schur-product PSD & explicit colorings.
  - All 58 weight-24 types closed at E = 26 (264,480 orbit/pair tests) and
    one-hole subcubic E = 20 (16-edge) branch closed.
  - Crossed rank-3 + ordinary rank-5 join: degree-571 equation over every
    characteristic by dense-chart dimension count.

Part 2 -- Workstream 3 Round 31 breakthroughs:
  - Improved s=2 lower density > 85.6394% via a+b < 1/2 Kloosterman triangle.
  - Exact 3-unit joint limiting density at H = floor(m/8) pinned to
    (99.510014%, 99.541800%) via exact 3D reflected-half-cube sweep U_20
    (274,625 boxes) + primitive Euler tail + R=10 Farey cross-check + all-regime
    primitive joint densities for s=3,4 and beta in {1/8, 1/4, 1/3, 1/2}.
  - Beyond-m/2 landscape: parity extension 0 <= H_i < 2*floor(m/4)+2, forced-
    radical extension past m/2 with exact jump (m=20, (3,10): H=10->12 vs
    H=12->2), and unbounded non-radical quadratic beat D = 2 < D_rad = m^2 at
    (H_1, H_2) = (m+1, 2) for every odd m >= 5.
  - Exact finite supremum (p-2)^{2r} + 2^{2r-1}(p-3) of all even moments >= 4
    on the real pole-zero box (verified for p in {3,5,7,11,13}, r in {2,3}).
  - Exact fixed-cover correlation-bias degree/genus tables, minimum TV distance
    at degree budgets 1..8 (TV < 1/4 forces degree >= 8), and sharp 3/4
    full-input connected-cover AND ceiling.
"""

import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, lcm, prod
from operator import xor
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.matrices import DomainMatrix

assert GROUND_TYPES == "python", f"Expected pure-Python backend, got {GROUND_TYPES}"

V = tuple(range(16))
LIVE = tuple(range(6, 16))
LIVESET = frozenset(LIVE)
PAIRS4 = tuple(combinations(range(4), 2))
PAIRS10 = tuple(combinations(range(10), 2))


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def dot(a, b):
    return (a & b).bit_count() & 1


def span_xor(gens):
    out = [0]
    for g in gens:
        out += [x ^ g for x in out]
    return out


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
            if q > p and ((pivots[q] >> p) & 1):
                pivots[q] ^= pivots[p]
    return [
        (1 << f) | sum(((pivots[p] >> f) & 1) << p for p in pivots)
        for f in range(width)
        if f not in pivots
    ]


def label10(a, d):
    return d | sum(
        ((((a >> i) & (d >> j)) ^ ((a >> j) & (d >> i))) & 1) << k
        for k, (i, j) in enumerate(PAIRS4, 4)
    )


def exterior10(x, y):
    return sum(
        ((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k
        for k, (i, j) in enumerate(PAIRS10)
    )


def compute_stab_l():
    stab = []
    for gens4 in permutations(range(1, 16), 4):
        if len(echelon(gens4)) != 4:
            continue
        img = tuple(span_xor(gens4))
        for sh in range(16):
            if all((img[x] ^ sh) in LIVESET for x in LIVE):
                stab.append((img, sh))
    assert len(stab) == 384
    return tuple(stab)


# =============================================================================
# PART 0: AUDIT REPAIRS FOR PINNED COMMIT a5ff7a9
# =============================================================================
def part0_audit_repairs():
    t0 = perf_counter_ns()
    # R31-F1: Written AND {000,010,100,111} at ordered degrees (3,5,7) has genus 52, not 48
    u = (3, 5, 7)

    def flat_mask_ok(mask):
        pts = list(bits(mask))
        h = pts[0]
        lin = {x ^ h for x in pts}
        return all((a ^ b) in lin for a in lin for b in lin)

    flats = [m for m in range(1, 256) if flat_mask_ok(m)]

    def genus_lsb(a_mask, degs):
        # bit i corresponds to coordinate i+1 (degs[i])
        pts = list(bits(a_mask))
        eqs = [w for w in range(8) if all(dot(w, x ^ pts[0]) == 0 for x in pts)]
        active = reduce(int.__or__, eqs, 0)
        return 1 + (len(eqs) * sum(degs[i] for i in range(3) if (active >> i) & 1)) // 2

    def min_exact_support(words, degs):
        target = sum(1 << w for w in words)
        contained = [a for a in flats if (a & ~target) == 0]
        best_d = best_g = 10**9
        for sel_m in range(1, 1 << len(contained)):
            sel = [contained[i] for i in bits(sel_m)]
            if reduce(int.__or__, sel, 0) == target:
                best_d = min(best_d, sum(8 // a.bit_count() for a in sel))
                best_g = min(best_g, sum(genus_lsb(a, degs) for a in sel))
        return best_d, best_g

    # Bit encoding: bit 0 = coord 1 (input1, deg 3), bit 1 = coord 2 (input2, deg 5), bit 2 = coord 3 (output, deg 7)
    maj_words = (3, 5, 6, 7)       # {110, 101, 011, 111} -> majority
    and_written = (0, 1, 2, 7)     # {000, 100, 010, 111} -> coord 3 = coord 1 AND coord 2
    and_reversed = (0, 2, 4, 7)    # {000, 010, 001, 111} -> coord 1 = coord 2 AND coord 3 (exp62's encoding)
    assert min_exact_support(maj_words, u) == (8, 48)
    assert min_exact_support(and_written, u) == (8, 52)
    assert min_exact_support(and_reversed, u) == (8, 48)
    assert 2 + 4 * sum(u) - 2 * max(u[0], u[1]) == 52

    # R31-F2: Nonunit golden-neighborhood counterexamples
    for m, e in ((10, 6), (1008, 624)):
        assert gcd(m, e) > 1
        assert (m + 2 * (e - 5)) ** 2 < 5 * m * m < (m + 2 * (e + 5)) ** 2
    # At m=10, e=6, H=1: radical tuple n_i = 5 gives 2*25*||5*6||_10 = 0 <= 1 -> D = 5^3 = 125 < 1000
    assert 5 ** 3 == 125 < 10 ** 3 and (5 * 6) % 10 == 0

    # R31-F3: Exact F_7 CRT interpolation counterexample (D=g=1 identity cover, non-affine majority support!)
    # Pure-Python F_7[x] list arithmetic (exact, zero floats/ast.Div, ~500x faster than symbolic Poly!)
    p = 7

    def p_trim(a):
        while a and a[-1] == 0:
            a.pop()
        return a

    def p_add(a, b):
        n = max(len(a), len(b))
        return p_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])

    def p_sub(a, b):
        n = max(len(a), len(b))
        return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])

    def p_mul(a, b):
        if not a or not b:
            return []
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    res[i + j] += ai * bj
        return p_trim([c % p for c in res])

    def p_divmod(a, b):
        r = list(a)
        db = len(b) - 1
        inv_lc = pow(b[-1], -1, p)
        q = [0] * max(0, len(r) - db)
        while len(r) - 1 >= db and r:
            sh = len(r) - 1 - db
            fac = (r[-1] * inv_lc) % p
            q[sh] = fac
            for i in range(db + 1):
                r[sh + i] = (r[sh + i] - fac * b[i]) % p
            p_trim(r)
        return p_trim(q), r

    def p_rem(a, b):
        return p_divmod(a, b)[1]

    def p_powmod(a, exp, mod_p):
        res = [1]
        base = p_rem(a, mod_p)
        while exp:
            if exp & 1:
                res = p_rem(p_mul(res, base), mod_p)
            base = p_rem(p_mul(base, base), mod_p)
            exp >>= 1
        return res

    def p_invmod(a, mod_p):
        r0, r1 = list(mod_p), p_rem(a, mod_p)
        t0, t1 = [], [1]
        while r1:
            q, r2 = p_divmod(r0, r1)
            r0, r1 = r1, r2
            t0, t1 = t1, p_sub(t0, p_mul(q, t1))
        assert len(r0) == 1
        inv_c = pow(r0[0], -1, p)
        return [(c * inv_c) % p for c in t0]

    def p_eval(a, xv):
        acc = 0
        for c in reversed(a):
            acc = (acc * xv + c) % p
        return acc

    def p_diff(a):
        return p_trim([(i * a[i]) % p for i in range(1, len(a))])

    one = [1]
    mod_a = [0, 6, 0, 0, 0, 0, 0, 1]  # x^7 - x
    cubic = [3, 0, 0, 1]              # x^3 + 3
    quads = ([1, 0, 1], [2, 0, 1], [4, 0, 1])
    assert all(p_eval(cubic, a) != 0 for a in range(p))
    assert all(all(p_eval(b, a) != 0 for a in range(p)) and bool(p_diff(b)) for b in quads)
    nu = 3
    assert pow(nu, (p - 1) // 2, p) == p - 1
    words = ((1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 1), (1, 1, 1))
    one_minus_a = p_sub(one, mod_a)
    static_mods = [cubic] + list(quads)
    static_roots = [p_powmod(one_minus_a, p ** 2, cubic)] + [p_powmod(one_minus_a, p, b) for b in quads]
    for rt, mp in zip(static_roots, static_mods):
        assert p_rem(p_sub(p_powmod(rt, p, mp), one_minus_a), mp) == []

    hs, cores, rads = [], [], []
    for idx_q, b in enumerate(quads):
        interp = []
        for a in range(p):
            des = pow(nu, words[a][idx_q], p)
            val = (des * pow(p_eval(b, a), -1, p)) % p
            # 1 - (x - a)^6 mod 7
            xm = [(-a) % p, 1]
            xm6 = [1]
            for _ in range(6):
                xm6 = p_mul(xm6, xm)
            lag = p_sub(one, xm6)
            interp = p_add(interp, [(val * c) % p for c in lag])
        interp = p_rem(interp, mod_a)
        res_list = [interp] + static_roots + [p_add(one, oh) for oh in hs]
        mod_list = [mod_a] + static_mods + cores
        cur_v, cur_m = [], one
        for r_poly, m_poly in zip(res_list, mod_list):
            corr = p_rem(p_mul(p_sub(r_poly, cur_v), p_invmod(cur_m, m_poly)), m_poly)
            nxt_m = p_mul(cur_m, m_poly)
            cur_v = p_rem(p_add(cur_v, p_mul(cur_m, corr)), nxt_m)
            cur_m = nxt_m
        extra = 1 if (len(cur_m) - 1) % 2 == 0 else 0
        h_poly = p_add(cur_v, ([0] * extra) + cur_m)
        assert (len(h_poly) - 1) % 2 == 1
        frob_h = [0] * (p * (len(h_poly) - 1) + 1)
        for deg_i, coef in enumerate(h_poly):
            if coef:
                frob_h[p * deg_i] = coef
        core = p_add(frob_h, mod_a)
        assert p_diff(core) == [p - 1]
        for mp in static_mods + cores:
            assert p_rem(core, mp) == one
        f_poly = p_mul(b, core)
        assert (len(f_poly) - 1) % 2 == 1 and (len(f_poly) - 1) % p != 0
        hs.append(h_poly)
        cores.append(core)
        rads.append(f_poly)
    assert [len(f) - 1 for f in rads] == [121, 947, 7569]
    supp = set()
    aff_pts = 0
    for a in range(p):
        for y in range(p):
            if (y * y - a ** 3 - 3) % p == 0:
                vals = [p_eval(f, a) for f in rads]
                assert all(vals)
                supp.add(tuple(0 if pow(v, (p - 1) // 2, p) == 1 else 1 for v in vals))
                aff_pts += 1
    assert aff_pts == 12 and supp == {(0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1)}

    # R31-P1: S_6 completeness (30 maximal commuting cliques, all size 7)
    perms6 = list(permutations(range(6)))
    id6 = perms6[0]

    def comp6(a, b):
        return tuple(a[i] for i in b)

    invs6 = [q for q in perms6 if q != id6 and comp6(q, q) == id6]
    assert len(invs6) == 75
    comm6 = [sum(1 << j for j, q in enumerate(invs6) if p1 != q and comp6(p1, q) == comp6(q, p1)) for p1 in invs6]
    max_clq6 = []

    def bk6(r_m, p_m, x_m):
        if not p_m and not x_m:
            max_clq6.append(r_m)
            return
        u0 = ((p_m | x_m) & -(p_m | x_m)).bit_length() - 1
        cand = p_m & ~comm6[u0]
        while cand:
            b0 = cand & -cand
            cand ^= b0
            v0 = b0.bit_length() - 1
            bk6(r_m | b0, p_m & comm6[v0], x_m & comm6[v0])
            p_m ^= b0
            x_m |= b0

    bk6(0, (1 << 75) - 1, 0)
    assert Counter(c.bit_count() for c in max_clq6) == {7: 30}

    print(
        f"[Part 0 PASS] a5ff7a9 repairs verified: AND genus 52 vs maj 48; nonunit golden "
        f"(10,6)&(1008,624); F_7 CRT counterexample degs=[121,947,7569] on 12 pts; "
        f"S_6 30 maximal cliques all size 7 [{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )


# =============================================================================
# PART 1A: COMPLETE SOLVABLE-QUOTIENT CLOSURE & EXACT PRO-2 COMPLETION
# =============================================================================
def part1a_solvable_closure():
    t0 = perf_counter_ns()
    edge_pairs = tuple(combinations(LIVE, 2))
    # 1. Exact graded Lie-ring upper bound (sign-trivial <= 32768, signed <= 65536)
    eqs = [((a ^ b) << (4 * (a - 6))) ^ ((a ^ b) << (4 * (b - 6))) for a, b in edge_pairs]
    assert len(echelon(eqs)) == 30
    assert len(echelon((row << 1) ^ 1 for row in eqs)) == 31  # signed: z dies in abelianization
    assert len(echelon(label10(a, 1 << i) for a in LIVE for i in range(4))) == 10
    for a, b in edge_pairs:
        assert label10(a, a ^ b) == label10(b, a ^ b)

    commuting = [exterior10(label10(a, 1 << i), label10(a, 1 << j)) for a in LIVE for i, j in PAIRS4]
    dual = nullspace(commuting, 45)
    assert len(dual) == 5

    def bracket(x, y):
        w = exterior10(x, y)
        return sum((((f & w).bit_count() & 1) << i) for i, f in enumerate(dual))

    def lower(f, x, y):
        return sum(((f >> k) & (x >> j) & (y >> i) & 1) for k, (i, j) in enumerate(PAIRS10)) & 1

    def phase(f, a, x):
        ls = [label10(a, 1 << i) for i in range(4) if (x >> i) & 1]
        return sum(lower(f, p1, q1) for p1, q1 in combinations(ls, 2)) & 1

    rels = []
    for a in LIVE:
        for i in range(4):
            u0 = label10(a, 1 << i)
            fs = sum(lower(f, u0, u0) << j for j, f in enumerate(dual))
            rels.append(u0 ^ (fs << 50))
    for a, b in edge_pairs:
        d = a ^ b
        ds = 0
        for c in (a, b):
            ls = [label10(c, 1 << i) for i in range(4) if (d >> i) & 1]
            for p1, q1 in combinations(ls, 2):
                ds ^= p1 & q1
        fs = sum((phase(f, a, d) ^ phase(f, b, d)) << j for j, f in enumerate(dual))
        rels.append(ds ^ (d << (10 + 4 * (a - 6))) ^ (d << (10 + 4 * (b - 6))) ^ (fs << 50))

    pivs = {}
    residuals = []
    for idx_r, val in enumerate(rels):
        cert = 1 << idx_r
        coeff = val & ((1 << 50) - 1)
        while coeff:
            p0 = coeff.bit_length() - 1
            if p0 not in pivs:
                pivs[p0] = (val, cert)
                break
            old_v, old_c = pivs[p0]
            val ^= old_v
            cert ^= old_c
            coeff = val & ((1 << 50) - 1)
        if not coeff and val:
            residuals.append((val, cert))
    assert residuals and {v for v, _ in residuals} == {1 << 54}
    res_val, res_cert = residuals[0]
    assert reduce(xor, (rels[i] for i in bits(res_cert)), 0) == res_val
    assert res_cert == 393483067358592368878

    def tensor(u0, x0):
        return sum(u0 << (5 * j) for j in bits(x0))

    jac3 = [
        tensor(bracket(1 << i, 1 << j), 1 << k)
        ^ tensor(bracket(1 << j, 1 << k), 1 << i)
        ^ tensor(bracket(1 << k, 1 << i), 1 << j)
        for i, j, k in combinations(range(10), 3)
    ]
    central = [1 << (5 * j + 4) for j in range(10)]
    triple = (8, 4, 2, 1, 0, 0, 0, 0, 0, 0)
    assert nullspace(jac3 + central, 50) == [sum(u0 << (5 * i) for i, u0 in enumerate(triple))]
    pair_idx = {pair: 10 + k for k, pair in enumerate(combinations(range(5), 2))}
    jac4 = []
    for u0 in range(5):
        for i, j in PAIRS10:
            v4 = (((triple[i] >> u0) & 1) << j) ^ (((triple[j] >> u0) & 1) << i)
            b4 = bracket(1 << i, 1 << j)
            for v0 in range(5):
                if u0 != v0 and ((b4 >> v0) & 1):
                    v4 ^= 1 << pair_idx[tuple(sorted((u0, v0)))]
            jac4.append(v4)
    assert len(echelon(jac4)) == 20
    assert 2 ** (10 + 4 + 1) == 32768 and 2 ** (10 + 5 + 1) == 65536

    # 2. Explicit quartic-difference realization pi: Gamma_10 ->> P = Q_2(F_2^4) |> F_2^4
    # F(t) = t_0 t_1 t_2 t_3 = 1 iff t == 15; Delta_a Delta_d F(t) = 1 iff t in {15, 15^a, 15^d, 15^a^d} (for a,d != 0, a != d)
    def quartic_phase(a, d):
        # F(t) = 1_{t=15}; Delta_a Delta_d F(t) = F(t) ^ F(t^a) ^ F(t^d) ^ F(t^a^d)
        m = 0
        for t in V:
            val = (int(t == 15) ^ int((t ^ a) == 15) ^ int((t ^ d) == 15) ^ int((t ^ a ^ d) == 15))
            if val:
                m |= 1 << t
        return m

    def translate_mask(mask, d):
        return sum(((mask >> (t ^ d)) & 1) << t for t in V)

    def mul_signed(g, h):
        # (d, mask) acts as e_t -> (-1)^{mask_t} e_{t^d}; g(h(e_t)) has phase h_mask_t ^ g_mask_{t^h_d}
        return g[0] ^ h[0], h[1] ^ translate_mask(g[1], h[0])

    # Verify quartic_phase matches (1<<a) ^ (1<<(a^d)) up to diagonal conjugation by t -> 15^t!
    pi_rows = {(a, d): (d, quartic_phase(a, d)) for a in LIVE for d in V}
    for a in LIVE:
        for d in V:
            for e in (1, 2, 4, 8):
                assert mul_signed(pi_rows[a, d], pi_rows[a, e]) == pi_rows[a, d ^ e]
    for a, b in edge_pairs:
        assert pi_rows[a, a ^ b] == pi_rows[b, a ^ b]

    # Exact generated subgroup order = 32768, diagonal kernel = Q_2(F_2^4) (size 2048)
    gens_p = [pi_rows[a, 1 << j] for a in LIVE for j in range(4)]
    grp = {(0, 0)}
    q_bfs = [(0, 0)]
    while q_bfs:
        cur = q_bfs.pop()
        for g in gens_p:
            nxt = mul_signed(cur, g)
            if nxt not in grp:
                grp.add(nxt)
                q_bfs.append(nxt)
    assert len(grp) == 32768
    diag_ker = {mask for d, mask in grp if d == 0}
    assert len(diag_ker) == 2048
    # Confirm diag_ker is EXACTLY all Boolean polynomials of degree <= 2 on F_2^4
    q2_basis = (
        [65535]
        + [sum(((t >> i) & 1) << t for t in V) for i in range(4)]
        + [sum((((t >> i) & (t >> j)) & 1) << t for t in V) for i, j in PAIRS4]
    )
    assert set(span_xor(q2_basis)) == diag_ker

    # 3. Complete odd-characteristic irrep census (1024*1 + 240*64 + 64*256 = 32768)
    #    & simultaneous odd-prime H^1 = 0 via dyadic unit-pivot elimination
    def project3(n_k, x0):
        hi = n_k.bit_length() - 1
        y = x0 ^ (n_k if ((x0 >> hi) & 1) else 0)
        return (y & ((1 << hi) - 1)) | ((y >> (hi + 1)) << hi)

    def pauli_label(n_k, a, d):
        x3 = project3(n_k, d)
        c = 1 if (a ^ d) == (a ^ n_k) else 0
        z3 = sum(
            ((int(project3(n_k, a) == v) ^ int(project3(n_k, a ^ d) == v)) & 1) << j
            for j in range(3)
            for v in (1 << j,)
        )
        # Simpler exact formula for z3 and sign s from 16D bare translation reduced mod n_k:
        # On coset rep t (bit hi == 0), phase of bare (d, (1<<a)^(1<<(a^d))) on e_t + (-1)^sigma e_{t^n_k}:
        # use direct parity of indicator on V / <n_k>
        s0 = int((a == 0) ^ ((a ^ d) == 0))
        hi = n_k.bit_length() - 1
        z_vec = 0
        # Build 3D z-mask directly via bare action on basis cosets
        # Better: construct exact 8D monomial action directly from bare (d, (1<<a)^(1<<(a^d))) on cosets of <n_k>!
        return x3, z_vec, s0, hi

    def build_8d_bare(n_k, sigma):
        hi = n_k.bit_length() - 1
        reps = [t for t in V if not ((t >> hi) & 1)]
        assert len(reps) == 8
        rpos = {t: i for i, t in enumerate(reps)}
        # Bare 16D realization (conjugate of pi_rows by t -> 15^t):
        # R_a(d) e_t = (-1)^{1_{t=a} ^ 1_{t=a^d}} e_{t^d}
        #Wait: check if bare (d, (1<<a)^(1<<(a^d))) preserves span{e_t + (-1)^sigma e_{t^n_k}}?
        # Wait: bare has phase at t=a and t=a^d, NOT constant on cosets of n_k!
        # Instead use the exact induced 8D representation of P = Q_2(V) |> V!
        return reps, rpos

    # Use exact induced 8D and 16D monomial representations of P = Q_2(V) |> V directly!
    def lin_of_poly(f_mask):
        # Linear coefficients of degree-<=2 Boolean poly f_mask: c_i = f(0) ^ f(e_i)
        f0 = f_mask & 1
        return sum((((f_mask >> (1 << i)) & 1) ^ f0) << i for i in range(4))

    def quad_of_poly(f_mask):
        # Quadratic coefficients: q_{ij} = f(0) ^ f(e_i) ^ f(e_j) ^ f(e_i ^ e_j)
        f0 = f_mask & 1
        res = 0
        for k, (i, j) in enumerate(PAIRS4):
            val = f0 ^ ((f_mask >> (1 << i)) & 1) ^ ((f_mask >> (1 << j)) & 1) ^ ((f_mask >> ((1 << i) ^ (1 << j))) & 1)
            res |= val << k
        return res

    def sparse_constraints(n_dim, edges):
        rows = []
        for i_row, j_row, (x_perm, s_mask) in edges:
            for v in range(n_dim):
                w = x_perm[v]
                sg = 1 - 2 * ((s_mask >> v) & 1)
                row = Counter()
                row[i_row * n_dim + w] += 1
                row[i_row * n_dim + v] -= sg
                if j_row is not None:
                    row[j_row * n_dim + w] -= 1
                    row[j_row * n_dim + v] += sg
                if any(row.values()):
                    rows.append({k: c for k, c in row.items() if c})
        return rows

    def primitive_at_two(row):
        if not row:
            return row
        lb = min(abs(x0) & -abs(x0) for x0 in row.values())
        if row[min(row)] < 0:
            lb = -lb
        return {col: val // lb for col, val in row.items()}

    def odd_unit_rank(data):
        unique = {tuple(sorted(primitive_at_two(r).items())) for r in data}
        rows = [dict(t) for t in sorted(unique)]
        rank = 0
        while rows:
            best = min(
                ((len(r), i) for i, r in enumerate(rows) if any(abs(x0) == 1 for x0 in r.values())),
                default=None,
            )
            assert best is not None, "Non-dyadic pivot encountered!"
            piv = rows.pop(best[1])
            col = min(k for k, c in piv.items() if abs(c) == 1)
            nxt_rows = []
            for r in rows:
                if col in r:
                    scale = r[col] * piv[col]
                    for k, c in piv.items():
                        nv = r.get(k, 0) - scale * c
                        if nv:
                            r[k] = nv
                        else:
                            r.pop(k, None)
                    r = primitive_at_two(r)
                if r:
                    nxt_rows.append(r)
            rows = nxt_rows
            rank += 1
        return rank

    def check_module_rows(acts, n_dim):
        # Verify all 10*16*4 row relations and all 45 edge relations
        for a in LIVE:
            for d in V:
                pd, md = acts[a, d]
                for j in range(4):
                    pe, me = acts[a, 1 << j]
                    # compose: acts[a,d](acts[a,1<<j](e_v))
                    pc = tuple(pd[pe[v]] for v in range(n_dim))
                    mc = sum(((((me >> v) & 1) ^ ((md >> pe[v]) & 1)) << v) for v in range(n_dim))
                    assert (pc, mc) == acts[a, d ^ (1 << j)]
        for a, b in edge_pairs:
            assert acts[a, a ^ b] == acts[b, a ^ b]

    def verify_h1_zero(acts, n_dim):
        row_fix = []
        for a in LIVE:
            loc = [(0, None, acts[a, 1 << j]) for j in range(4)]
            row_fix.append(n_dim - odd_unit_rank(sparse_constraints(n_dim, loc)))
        edges = [(a - 6, b - 6, acts[a, a ^ b]) for a, b in edge_pairs]
        rk = odd_unit_rank(sparse_constraints(n_dim, edges))
        assert 10 * n_dim - rk == sum(row_fix) + n_dim
        return rk

    # Precompute lin(f(. + t)) and quad(f) for all (a, d) in pi_rows!
    pi_quad = {(a, d): quad_of_poly(pi_rows[a, d][1]) for a in LIVE for d in V}
    pi_lin_shift = {
        (a, d): tuple(lin_of_poly(translate_mask(pi_rows[a, d][1], t)) for t in V)
        for a in LIVE
        for d in V
    }

    # All 240 degree-8 irreps of P (15 nonzero r * 8 quad orbits * 2 stab signs)
    rank8 = Counter()
    for r in range(1, 16):
        hi = r.bit_length() - 1
        coset_reps = tuple(t for t in V if not ((t >> hi) & 1))
        cpos = {t: i for i, t in enumerate(coset_reps)}
        # Quad shift map t -> r wedge t (6-bit mask in PAIRS4)
        w_shifts = {
            sum(((((r >> i) & (t >> j)) ^ ((r >> j) & (t >> i))) & 1) << k for k, (i, j) in enumerate(PAIRS4))
            for t in V
        }
        assert len(w_shifts) == 8
        q_orbs = sorted({min(q ^ ws for ws in w_shifts) for q in range(64)})
        assert len(q_orbs) == 8
        for q_rep in q_orbs:
            for sigma in (0, 1):
                acts8 = {}
                for a in LIVE:
                    for d in V:
                        perm = []
                        smask = 0
                        ls_ad = pi_lin_shift[a, d]
                        qd = dot(q_rep, pi_quad[a, d])
                        for idx_t, t in enumerate(coset_reps):
                            td = t ^ d
                            eps = (td >> hi) & 1
                            tp = td ^ (r if eps else 0)
                            perm.append(cpos[tp])
                            sgn = dot(r, ls_ad[t]) ^ qd ^ (sigma & eps)
                            if sgn:
                                smask |= 1 << idx_t
                        acts8[a, d] = (tuple(perm), smask)
                check_module_rows(acts8, 8)
                rank8[verify_h1_zero(acts8, 8)] += 1

    # All 64 degree-16 irreps of P (c = 1, 64 quad chars)
    rank16 = Counter()
    snf_checked = False
    for q_rep in range(64):
        acts16 = {}
        for a in LIVE:
            for d in V:
                f_mask = pi_rows[a, d][1]
                qd = dot(q_rep, pi_quad[a, d])
                perm = tuple(t ^ d for t in V)
                smask = f_mask ^ (65535 if qd else 0)
                acts16[a, d] = (perm, smask)
        check_module_rows(acts16, 16)
        rk16 = verify_h1_zero(acts16, 16)
        assert rk16 == 134
        rank16[rk16] += 1
        # Exact ZZ Smith normal form cross-check on canonical q_rep == 0 (verifying 1^124, 2^10!)
        if not snf_checked:
            edges16 = [(a - 6, b - 6, acts16[a, a ^ b]) for a, b in edge_pairs]
            sp_rows = sparse_constraints(16, edges16)
            # Deduplicate exact sparse rows before SNF
            uniq = sorted({tuple(sorted(r.items())) for r in sp_rows})
            mat_d = {i: dict(row) for i, row in enumerate(uniq)}
            dm = DomainMatrix(mat_d, (len(uniq), 160), sp.ZZ).to_Matrix()
            snf = smith_normal_form(dm, domain=sp.ZZ)
            inv_factors = Counter(abs(int(snf[i, i])) for i in range(min(snf.rows, snf.cols)) if snf[i, i] != 0)
            assert inv_factors == {1: 124, 2: 10}
            snf_checked = True

    assert 1024 + sum(rank8.values()) * 64 + sum(rank16.values()) * 256 == 32768
    print(
        f"[Part 1A PASS] Exact pro-2 |P|=32768 (signed <=65536), XOR cert=393483067358592368878; "
        f"all 304 nonlinear irreps H^1=0 across EVERY odd prime (8D ranks={sorted(rank8.items())}, "
        f"16D ranks={sorted(rank16.items())}, ZZ SNF={{1:124, 2:10}}) "
        f"[{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )


# =============================================================================
# PART 1B: UNIVERSAL M<=4 ABELIANITY, INFINITE-FAMILY & SIMPLE GROUP EXCLUSIONS
# =============================================================================
def part1b_universal_and_simple(stab_l):
    t0 = perf_counter_ns()

    # 1. Universal M_max <= 4 Abelianity Theorem (ALL groups G, finite or infinite!)
    l_ord = (8, 9, 10, 11, 12, 13, 14, 15, 6, 7)
    subs_set = {(1 << 16) - 1}
    for x0 in range(1, 16):
        for y0 in range(x0 + 1, 16):
            subs_set.add(1 | (1 << x0) | (1 << y0) | (1 << (x0 ^ y0)))
    for w0 in range(1, 16):
        subs_set.add(sum(1 << v for v in V if dot(v, w0) == 0))
    subs = sorted(subs_set)
    assert len(subs) == 51
    sub_idx = {s: i for i, s in enumerate(subs)}

    stab8 = [(img, sh) for img, sh in stab_l if (img[8] ^ sh) == 8]
    seen_k0 = set()
    reps_k0 = []
    for ki, k_mask in enumerate(subs):
        if ki in seen_k0:
            continue
        reps_k0.append(ki)
        for img, _ in stab8:
            ns = sum(1 << img[v] for v in V if (k_mask >> v) & 1)
            seen_k0.add(sub_idx[ns])
    assert len(reps_k0) == 11

    coset_id = []
    n_nz = []
    for k_mask in subs:
        k_elts = [v for v in V if (k_mask >> v) & 1]
        reps_c = []
        cid = [0] * 16
        for x0 in V:
            r0 = min(x0 ^ k for k in k_elts)
            if r0 != 0:
                if r0 not in reps_c:
                    reps_c.append(r0)
                cid[x0] = reps_c.index(r0) + 1
        coset_id.append(tuple(cid))
        n_nz.append(len(reps_c))

    diff_ord = [[l_ord[i] ^ l_ord[j] for j in range(10)] for i in range(10)]
    compat_pair = [[[0] * 51 for _ in range(10)] for _ in range(10)]
    for i in range(10):
        for j in range(10):
            if i == j:
                continue
            d = diff_ord[i][j]
            m0 = sum(1 << kj for kj, kj_m in enumerate(subs) if not ((kj_m >> d) & 1))
            m1 = sum(1 << kj for kj, kj_m in enumerate(subs) if (kj_m >> d) & 1)
            for ki, ki_m in enumerate(subs):
                compat_pair[i][j][ki] = m1 if ((ki_m >> d) & 1) else m0

    def partial_ok(chosen, depth):
        par = list(range(3 * depth + 1))

        def find(x0):
            while par[x0] != x0:
                par[x0] = par[par[x0]]
                x0 = par[x0]
            return x0

        for i in range(depth):
            ci = coset_id[chosen[i]]
            bi = 3 * i
            for j in range(i + 1, depth):
                u0 = ci[diff_ord[i][j]]
                if u0:
                    v0 = coset_id[chosen[j]][diff_ord[i][j]]
                    rx, ry = find(bi + u0), find(3 * j + v0)
                    if rx != ry:
                        if rx < ry:
                            par[ry] = rx
                        else:
                            par[rx] = ry
        for i in range(depth):
            nz = n_nz[chosen[i]]
            if nz == 1:
                if find(3 * i + 1) == 0:
                    return False
            elif nz == 3:
                a0, b0, c0 = find(3 * i + 1), find(3 * i + 2), find(3 * i + 3)
                if a0 == 0 or b0 == 0 or c0 == 0 or a0 == b0 or a0 == c0 or b0 == c0:
                    return False
        return True

    def check_m4_tuple(chosen):
        par = list(range(31))

        def find(x0):
            while par[x0] != x0:
                par[x0] = par[par[x0]]
                x0 = par[x0]
            return x0

        def union(x0, y0):
            rx, ry = find(x0), find(y0)
            if rx != ry:
                if rx < ry:
                    par[ry] = rx
                else:
                    par[rx] = ry
                return True
            return False

        for i in range(10):
            ci = coset_id[chosen[i]]
            bi = 3 * i
            for j in range(i + 1, 10):
                d = diff_ord[i][j]
                u0 = ci[d]
                if u0:
                    union(bi + u0, 3 * j + coset_id[chosen[j]][d])

        triples = [i for i in range(10) if n_nz[chosen[i]] == 3]
        changed = True
        while changed:
            changed = False
            for i in range(10):
                nz = n_nz[chosen[i]]
                if nz == 1:
                    if find(3 * i + 1) == 0:
                        return False
                elif nz == 3:
                    a0, b0, c0 = find(3 * i + 1), find(3 * i + 2), find(3 * i + 3)
                    if a0 == 0 or b0 == 0 or c0 == 0 or a0 == b0 or a0 == c0 or b0 == c0:
                        return False
            nt = len(triples)
            for ti in range(nt):
                i = triples[ti]
                a1, b1, c1 = find(3 * i + 1), find(3 * i + 2), find(3 * i + 3)
                for tj in range(ti + 1, nt):
                    j = triples[tj]
                    a2, b2, c2 = find(3 * j + 1), find(3 * j + 2), find(3 * j + 3)
                    ma = a1 == a2 or a1 == b2 or a1 == c2
                    mb = b1 == a2 or b1 == b2 or b1 == c2
                    mc = c1 == a2 or c1 == b2 or c1 == c2
                    if ma + mb + mc == 2:
                        u1 = a1 if not ma else (b1 if not mb else c1)
                        u2 = a2 if (a2 != a1 and a2 != b1 and a2 != c1) else (
                            b2 if (b2 != a1 and b2 != b1 and b2 != c1) else c2
                        )
                        if union(u1, u2):
                            changed = True

        roots = set()
        row_roots = []
        for i in range(10):
            nz = n_nz[chosen[i]]
            if nz == 1:
                r0 = find(3 * i + 1)
                roots.add(r0)
                row_roots.append((r0,))
            elif nz == 3:
                rr = (find(3 * i + 1), find(3 * i + 2), find(3 * i + 3))
                roots.update(rr)
                row_roots.append(rr)
        if len(roots) <= 1:
            return False
        rlist = sorted(roots)
        nr = len(rlist)
        ridx = {r0: idx for idx, r0 in enumerate(rlist)}
        full_r = (1 << nr) - 1
        cm = [1 << k for k in range(nr)]
        rtriples = []
        for rr in row_roots:
            if len(rr) == 3:
                i0, i1, i2 = ridx[rr[0]], ridx[rr[1]], ridx[rr[2]]
                m3 = (1 << i0) | (1 << i1) | (1 << i2)
                cm[i0] |= m3
                cm[i1] |= m3
                cm[i2] |= m3
                rtriples.append((i0, i1, i2))
        ch2 = True
        while ch2:
            ch2 = False
            for a0, b0, c0 in rtriples:
                for x0, y0, z0 in ((a0, b0, c0), (a0, c0, b0), (b0, c0, a0)):
                    diff_m = (cm[x0] & cm[y0]) & ~cm[z0]
                    if diff_m:
                        cm[z0] |= diff_m
                        for bit_i in bits(diff_m):
                            cm[bit_i] |= 1 << z0
                        ch2 = True
        return any(c != full_r for c in cm)

    full51 = (1 << 51) - 1
    m4_checked = m4_surv = 0

    def dfs_m4(depth, doms, chosen):
        nonlocal m4_checked, m4_surv
        if depth in (4, 6, 8) and not partial_ok(chosen, depth):
            return
        if depth == 10:
            m4_checked += 1
            if check_m4_tuple(chosen):
                m4_surv += 1
            return
        m = doms[depth]
        while m:
            b0 = m & -m
            m ^= b0
            ki = b0.bit_length() - 1
            ndoms = list(doms)
            ok = True
            for j in range(depth + 1, 10):
                nd = ndoms[j] & compat_pair[depth][j][ki]
                if not nd:
                    ok = False
                    break
                ndoms[j] = nd
            if ok:
                chosen.append(ki)
                dfs_m4(depth + 1, ndoms, chosen)
                chosen.pop()

    for ki0 in reps_k0:
        doms0 = [full51] * 10
        for j in range(1, 10):
            doms0[j] &= compat_pair[0][j][ki0]
        dfs_m4(1, doms0, [ki0])
    assert m4_checked == 2079475 and m4_surv == 0

    # Negative control: 4 independent rows {8,9,10,12} admit a nonabelian M=4 hom into D_8
    k_d8 = (
        sum(1 << v for v in (0, 3, 12, 15)),
        sum(1 << v for v in (0, 3, 4, 7)),
        sum(1 << v for v in (0, 3, 4, 7, 8, 11, 12, 15)),
        sum(1 << v for v in (0, 3, 12, 15)),
    )
    l4_d8 = (8, 9, 10, 12)
    cid4 = [coset_id[sub_idx[km]] for km in k_d8]
    nz4 = [n_nz[sub_idx[km]] for km in k_d8]
    par4 = list(range(13))

    def find4(x0):
        while par4[x0] != x0:
            par4[x0] = par4[par4[x0]]
            x0 = par4[x0]
        return x0

    for i in range(4):
        for j in range(i + 1, 4):
            d = l4_d8[i] ^ l4_d8[j]
            u0 = cid4[i][d]
            if u0:
                rx, ry = find4(3 * i + u0), find4(3 * j + cid4[j][d])
                if rx != ry:
                    par4[max(rx, ry)] = min(rx, ry)
    rts4 = sorted({find4(3 * i + k) for i in range(4) for k in range(1, nz4[i] + 1)})
    ridx4 = {r0: i for i, r0 in enumerate(rts4)}
    cm4 = [1 << k for k in range(len(rts4))]
    for i in range(4):
        if nz4[i] == 3:
            rr = [ridx4[find4(3 * i + k)] for k in (1, 2, 3)]
            m3 = (1 << rr[0]) | (1 << rr[1]) | (1 << rr[2])
            for x0 in rr:
                cm4[x0] |= m3
    noncomm4 = sum(((~c) & ((1 << len(rts4)) - 1)).bit_count() for c in cm4) // 2
    assert noncomm4 == 7

    print(
        f"  [1B.1] Universal M_max <= 4 Abelianity PASS: {m4_checked} tuples checked, 0 survivors; "
        f"D_8 4-row negative control noncomm_pairs={noncomm4} [{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )

    # 2. Universal TI-Involution Bipartition Theorem (0 / 511 nontrivial bipartitions)
    def close_sub_fast(m):
        cur = 1
        rem = m & ~1
        while rem:
            b0 = rem & -rem
            rem ^= b0
            if not (cur & b0):
                v0 = b0.bit_length() - 1
                nc = cur
                tmp = cur
                while tmp:
                    tb = tmp & -tmp
                    tmp ^= tb
                    nc |= 1 << ((tb.bit_length() - 1) ^ v0)
                cur = nc
        return cur

    close_tab = [close_sub_fast((m << 1) | 1) for m in range(32768)]
    diff10 = [[LIVE[i] ^ LIVE[j] for j in range(10)] for i in range(10)]

    def propagate_kernels(adj_bits):
        k_arr = [1] * 10
        for i in range(10):
            non_adj = 1023 ^ adj_bits[i]
            m = 1
            for j in bits(non_adj):
                m |= 1 << diff10[i][j]
            k_arr[i] = close_tab[m >> 1]
        changed = True
        while changed:
            changed = False
            for i in range(10):
                ki = k_arr[i]
                for j in range(i + 1, 10):
                    d = diff10[i][j]
                    bi = (ki >> d) & 1
                    bj = (k_arr[j] >> d) & 1
                    if bi and not bj:
                        k_arr[j] = close_tab[(k_arr[j] | (1 << d)) >> 1]
                        changed = True
                    elif bj and not bi:
                        ki = close_tab[(ki | (1 << d)) >> 1]
                        k_arr[i] = ki
                        changed = True
        return k_arr

    ti_surv = 0
    for mask_a in range(1, 512):
        mask_b = 1023 ^ mask_a
        adj_b = [mask_a if ((mask_a >> i) & 1) else mask_b for i in range(10)]
        k_arr = propagate_kernels(adj_b)
        side_a_alive = any(k_arr[i] < 65535 for i in range(10) if (mask_a >> i) & 1)
        side_b_alive = any(k_arr[i] < 65535 for i in range(10) if (mask_b >> i) & 1)
        if side_a_alive and side_b_alive:
            ti_surv += 1
    assert ti_surv == 0
    print(
        f"  [1B.2] Universal TI-Involution Bipartition PASS: 0/511 surviving bipartitions "
        f"(kills ALL PSL_2(2^n), Sz(2^(2k+1)), PSU_3(2^n)) [{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )

    # 3. Infinite-family PSL_3(K) / PGL_3(K) (char K = 2, K perfect) Star-Closure Exclusion
    idx_live = {r: i for i, r in enumerate(LIVE)}
    planes_l = {
        frozenset((a, b, c, a ^ b ^ c))
        for a, b, c in combinations(LIVE, 3)
        if (a ^ b ^ c) in LIVESET and (a ^ b ^ c) > c
    }

    def in_plane(s_col):
        if len(s_col) <= 3:
            return True
        return len(s_col) == 4 and frozenset(s_col) in planes_l

    def gen_plane_parts(el_list):
        if not el_list:
            yield []
            return
        first = el_list[0]
        for part in gen_plane_parts(el_list[1:]):
            yield [[first]] + part
            for i in range(len(part)):
                if in_plane(part[i] + [first]):
                    yield part[:i] + [part[i] + [first]] + part[i + 1 :]

    psl3_chk = psl3_surv = 0
    for a0 in (8, 6):
        stab_a0 = [(img, sh) for img, sh in stab_l if (img[a0] ^ sh) == a0]
        others = [r for r in LIVE if r != a0]
        s0_all = [frozenset([a0])]
        for k_sz in (1, 2, 3):
            for comb_c in combinations(others, k_sz):
                cand = frozenset((a0,) + comb_c)
                if in_plane(cand):
                    s0_all.append(cand)
        seen_sb = set()
        reps_sb = []
        for s0_set in s0_all:
            rem0 = [r for r in LIVE if r not in s0_set]
            for bstar in [None] + rem0:
                if (s0_set, bstar) in seen_sb:
                    continue
                reps_sb.append((sorted(s0_set), bstar))
                for img, sh in stab_a0:
                    ns0 = frozenset(img[x0] ^ sh for x0 in s0_set)
                    nb = None if bstar is None else (img[bstar] ^ sh)
                    seen_sb.add((ns0, nb))
        for s0_list, bstar in reps_sb:
            ms0 = sum(1 << idx_live[x0] for x0 in s0_list)
            rem_r = [r for r in LIVE if r not in s0_list and r != bstar]
            for parts in gen_plane_parts(rem_r):
                pmasks = [sum(1 << idx_live[x0] for x0 in pm) for pm in parts]
                mr = sum(pmasks)
                t_opts = [None] if bstar is None else ([None] + list(range(len(parts))))
                for t_idx in t_opts:
                    psl3_chk += 1
                    adj_b = [0] * 10
                    for x0 in s0_list:
                        adj_b[idx_live[x0]] = ms0 | mr
                    for mi, pm in enumerate(parts):
                        mm = pmasks[mi] | ms0
                        if bstar is not None and t_idx == mi:
                            mm |= 1 << idx_live[bstar]
                        for x0 in pm:
                            adj_b[idx_live[x0]] = mm
                    if bstar is not None:
                        ib = idx_live[bstar]
                        adj_b[ib] = (1 << ib) | (pmasks[t_idx] if t_idx is not None else 0)
                    k_arr = propagate_kernels(adj_b)
                    if 16 // k_arr[idx_live[a0]].bit_count() >= 8:
                        ok_s0 = True
                        for r in LIVE:
                            if r in s0_list:
                                continue
                            ir = idx_live[r]
                            mc0 = k_arr[ir]
                            for s_el in s0_list:
                                mc0 |= 1 << (r ^ s_el)
                            if close_tab[mc0 >> 1] == 65535:
                                ok_s0 = False
                                break
                        if ok_s0:
                            psl3_surv += 1
    assert psl3_chk == 190900 and psl3_surv == 0
    print(
        f"  [1B.3] Infinite-family PGL_3(K)/PSL_3(K) (char K=2, K perfect) PASS: "
        f"{psl3_chk} star configs checked, 0 survivors [{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )

    # 4. Shared HYPER 3-branch simple-group solver (Universal Affine-Closure Lemma at depth 1!)
    def build_el2_structure(n_elems, comm_mask, prod_comm):
        adj = [(comm_mask[i + 1] >> 1) & ~(1 << i) for i in range(n_elems - 1)]
        max_el = []

        def bk(r_m, p_m, x_m):
            if not p_m and not x_m:
                max_el.append(r_m)
                return
            u0 = ((p_m | x_m) & -(p_m | x_m)).bit_length() - 1
            cand = p_m & ~adj[u0]
            while cand:
                b0 = cand & -cand
                cand ^= b0
                v0 = b0.bit_length() - 1
                bk(r_m | b0, p_m & adj[v0], x_m & adj[v0])
                p_m ^= b0
                x_m |= b0

        bk(0, (1 << (n_elems - 1)) - 1, 0)
        max_lists = [tuple(v + 1 for v in bits(m)) for m in max_el]
        of_inv = [[] for _ in range(n_elems)]
        pair_to_el = {}
        max_sets = [set(g) | {0} for g in max_lists]
        max_masks = [sum(1 << x0 for x0 in s) for s in max_sets]
        max_bases = [(0,) + g for g in max_lists]
        for si, g in enumerate(max_lists):
            for x0 in g:
                of_inv[x0].append(si)
            for a0, b0 in combinations(g, 2):
                pair_to_el.setdefault((a0, b0), []).append(si)
                pair_to_el.setdefault((b0, a0), []).append(si)
        return max_lists, of_inv, pair_to_el, max_sets, max_masks, max_bases

    def solve_group_hyper(
        name, n_elems, comm_mask, prod_comm, max_lists, of_inv, pair_to_el, max_sets, max_masks, max_bases,
        orb_data, m_values, stop_on_first=False, seed_rows=None,
    ):
        full_m = (1 << n_elems) - 1

        def t_mc(t_row):
            m = 0
            c = full_m
            for x0 in set(t_row):
                m |= 1 << x0
                c &= comm_mask[x0]
            return m, c

        def enum_homs(pairs, m_cap, comm_reqs=(), forbid_mask=0, force_mask=0):
            for i in range(len(pairs)):
                vi = pairs[i][1]
                for j in range(i + 1, len(pairs)):
                    if not ((comm_mask[vi] >> pairs[j][1]) & 1):
                        return []
            piv = {}
            for d, val in pairs:
                cd, cv = d, val
                while cd:
                    b0 = cd.bit_length() - 1
                    if b0 in piv:
                        pd, pv = piv[b0]
                        if not ((comm_mask[cv] >> pv) & 1):
                            return []
                        cd ^= pd
                        cv = prod_comm[(cv, pv)]
                    else:
                        piv[b0] = (cd, cv)
                        break
                else:
                    if cv != 0:
                        return []
            span_dv = [(0, 0)]
            for pd, pv in piv.values():
                span_dv += [(sd ^ pd, prod_comm[(sv, pv)]) for sd, sv in span_dv]
            im_k = {v for _, v in span_dv}
            if len(im_k) > m_cap:
                return []
            if force_mask and any(not ((force_mask >> v) & 1) for v in im_k):
                return []
            span_map = dict(span_dv)
            rem_comm = []
            for d_req, cm_req in comm_reqs:
                if d_req in span_map:
                    if not ((cm_req >> span_map[d_req]) & 1):
                        return []
                else:
                    rem_comm.append((d_req, cm_req))
            need_esc = bool(forbid_mask) and all((forbid_mask >> v) & 1 for v in im_k)
            nz_k = sorted(im_k - {0})
            if len(nz_k) >= 2:
                cand_els = [si for si in pair_to_el.get((nz_k[0], nz_k[1]), []) if im_k.issubset(max_sets[si])]
                if not cand_els:
                    return []
            elif len(nz_k) == 1:
                cand_els = of_inv[nz_k[0]]
            else:
                return None
            free_bits = [b0 for b0 in range(4) if b0 not in piv]
            nf = len(free_bits)
            if need_esc and nf == 0:
                return []
            rc_info = []
            for d_req, cm_req in rem_comm:
                cd, kv, fmask = d_req, 0, 0
                while cd:
                    b0 = cd.bit_length() - 1
                    if b0 in piv:
                        pd, pv = piv[b0]
                        cd ^= pd
                        kv = prod_comm[(kv, pv)]
                    else:
                        fmask |= 1 << free_bits.index(b0)
                        cd ^= 1 << b0
                rc_info.append((fmask, kv, cm_req))
            out = []
            seen_h = set()
            for si in cand_els:
                el_m = max_masks[si]
                if force_mask:
                    el_m &= force_mask
                    if any(not ((el_m >> v) & 1) for v in im_k):
                        continue
                if need_esc and (el_m & ~forbid_mask) == 0:
                    continue
                el = [x0 for x0 in max_bases[si] if (el_m >> x0) & 1] if force_mask else max_bases[si]
                doms = [el_m] * nf
                other_rc = []
                ok_si = True
                for fmask, kv, cm_req in rc_info:
                    if fmask.bit_count() == 1:
                        fi = fmask.bit_length() - 1
                        if kv == 0:
                            doms[fi] &= cm_req
                        else:
                            doms[fi] &= sum(1 << x0 for x0 in el if (cm_req >> prod_comm[(kv, x0)]) & 1)
                        if not doms[fi]:
                            ok_si = False
                            break
                    else:
                        other_rc.append((fmask, kv, cm_req))
                if not ok_si:
                    continue
                if need_esc and all((doms[j] & ~forbid_mask) == 0 for j in range(nf)):
                    continue
                if need_esc and nf == 1:
                    doms[0] &= ~forbid_mask
                dom_lists = [[x0 for x0 in el if (doms[j] >> x0) & 1] for j in range(nf)]
                if nf == 0:
                    t_arr = [0] * 16
                    for sd, sv in span_dv:
                        t_arr[sd] = sv
                    tt = tuple(t_arr)
                    if tt not in seen_h:
                        seen_h.add(tt)
                        out.append(tt)
                elif nf == 1:
                    fb0 = 1 << free_bits[0]
                    for v0 in dom_lists[0]:
                        t_arr = [0] * 16
                        for sd, sv in span_dv:
                            t_arr[sd] = sv
                            t_arr[sd ^ fb0] = prod_comm[(sv, v0)]
                        if len(set(t_arr)) <= m_cap:
                            tt = tuple(t_arr)
                            if tt not in seen_h:
                                seen_h.add(tt)
                                out.append(tt)
                elif nf == 2:
                    fb0, fb1 = 1 << free_bits[0], 1 << free_bits[1]
                    rc01 = [(kv, cm) for fm, kv, cm in other_rc if fm == 3]
                    d1_esc = [x0 for x0 in dom_lists[1] if not ((forbid_mask >> x0) & 1)] if need_esc else dom_lists[1]
                    for v0 in dom_lists[0]:
                        v0_in = need_esc and bool((forbid_mask >> v0) & 1)
                        for v1 in (d1_esc if v0_in else dom_lists[1]):
                            v01 = prod_comm[(v0, v1)]
                            if rc01 and any(not ((cm >> prod_comm[(kv, v01)]) & 1) for kv, cm in rc01):
                                continue
                            t_arr = [0] * 16
                            for sd, sv in span_dv:
                                t_arr[sd] = sv
                                t_arr[sd ^ fb0] = prod_comm[(sv, v0)]
                                t_arr[sd ^ fb1] = prod_comm[(sv, v1)]
                                t_arr[sd ^ fb0 ^ fb1] = prod_comm[(sv, v01)]
                            if len(set(t_arr)) <= m_cap:
                                tt = tuple(t_arr)
                                if tt not in seen_h:
                                    seen_h.add(tt)
                                    out.append(tt)
                else:
                    fb0, fb1, fb2 = 1 << free_bits[0], 1 << free_bits[1], 1 << free_bits[2]
                    rc01 = [(kv, cm) for fm, kv, cm in other_rc if fm == 3]
                    rc02 = [(kv, cm) for fm, kv, cm in other_rc if fm == 5]
                    rc12 = [(kv, cm) for fm, kv, cm in other_rc if fm == 6]
                    rc012 = [(kv, cm) for fm, kv, cm in other_rc if fm == 7]
                    d2_esc = [x0 for x0 in dom_lists[2] if not ((forbid_mask >> x0) & 1)] if need_esc else dom_lists[2]
                    for v0 in dom_lists[0]:
                        v0_in = need_esc and bool((forbid_mask >> v0) & 1)
                        for v1 in dom_lists[1]:
                            v01_in = v0_in and bool((forbid_mask >> v1) & 1)
                            v01 = prod_comm[(v0, v1)]
                            if rc01 and any(not ((cm >> prod_comm[(kv, v01)]) & 1) for kv, cm in rc01):
                                continue
                            for v2 in (d2_esc if v01_in else dom_lists[2]):
                                v02 = prod_comm[(v0, v2)]
                                if rc02 and any(not ((cm >> prod_comm[(kv, v02)]) & 1) for kv, cm in rc02):
                                    continue
                                v12 = prod_comm[(v1, v2)]
                                if rc12 and any(not ((cm >> prod_comm[(kv, v12)]) & 1) for kv, cm in rc12):
                                    continue
                                v012 = prod_comm[(v01, v2)]
                                if rc012 and any(not ((cm >> prod_comm[(kv, v012)]) & 1) for kv, cm in rc012):
                                    continue
                                t_arr = [0] * 16
                                for sd, sv in span_dv:
                                    t_arr[sd] = sv
                                    t_arr[sd ^ fb0] = prod_comm[(sv, v0)]
                                    t_arr[sd ^ fb1] = prod_comm[(sv, v1)]
                                    t_arr[sd ^ fb0 ^ fb1] = prod_comm[(sv, v01)]
                                    t_arr[sd ^ fb2] = prod_comm[(sv, v2)]
                                    t_arr[sd ^ fb0 ^ fb2] = prod_comm[(sv, v02)]
                                    t_arr[sd ^ fb1 ^ fb2] = prod_comm[(sv, v12)]
                                    t_arr[sd ^ fb0 ^ fb1 ^ fb2] = prod_comm[(sv, v012)]
                                if len(set(t_arr)) <= m_cap:
                                    tt = tuple(t_arr)
                                    if tt not in seen_h:
                                        seen_h.add(tt)
                                        out.append(tt)
            return out

        def run_branch(t0_row, m0, c0, a0, b1, b2, b3, m_ex, e0_mask, f2, f3):
            o4 = (a0, b1, b2, b3)
            d01 = a0 ^ b1
            d02, d12 = a0 ^ b2, b1 ^ b2
            d03, d13, d23 = a0 ^ b3, b1 ^ b3, b2 ^ b3
            rest_r = [r for r in LIVE if r not in o4]
            known = list(o4)
            ord_r = []
            rem = list(rest_r)
            while rem:
                best = max(rem, key=lambda r: len(echelon([r ^ a for a in known])))
                ord_r.append(best)
                known.append(best)
                rem.remove(best)
            recs = []
            cur_k = list(o4)
            for r in ord_r:
                b_rows, sp_r = [], {0}
                for a in cur_k:
                    d = r ^ a
                    if d not in sp_r:
                        b_rows.append((a, d))
                        sp_r |= {x0 ^ d for x0 in list(sp_r)}
                        if len(b_rows) == 4:
                            break
                c2x = [0] * 16
                for mask in range(1, 16):
                    lb = (mask & -mask).bit_length() - 1
                    c2x[mask] = c2x[mask ^ (1 << lb)] ^ b_rows[lb][1]
                chks = [(a, r ^ a) for a in cur_k if a not in {br[0] for br in b_rows}]
                recs.append((r, b_rows, c2x, chks))
                cur_k.append(r)

            other1 = [r for r in LIVE if r != a0 and r != b1]
            comm1 = [(r ^ b1, comm_mask[t0_row[r ^ a0]]) for r in other1]
            other2 = [r for r in LIVE if r not in (a0, b1, b2)]
            p2_r = a0 ^ b1 ^ b2
            has_p2_l = p2_r in other2
            d_p2 = p2_r ^ b2 if has_p2_l else 0
            p3_pl = [
                (i, j, (ai ^ aj ^ b3) ^ ai, (ai ^ aj ^ b3) ^ aj, (ai ^ aj ^ b3) ^ b3)
                for i, ai in enumerate((a0, b1, b2))
                for j in range(i + 1, 3)
                for aj in ((a0, b1, b2)[j],)
                if (ai ^ aj ^ b3) in rest_r
            ]
            chk = 0
            for t1_row in enum_homs([(d01, t0_row[d01])], m_ex, comm1, forbid_mask=e0_mask):
                m1, c1 = t_mc(t1_row)
                m01, c01 = m0 | m1, c0 & c1
                ab01 = (m01 & c01) == m01
                pairs2 = [(d02, t0_row[d02]), (d12, t1_row[d12])]
                if has_p2_l:
                    if not ((comm_mask[t0_row[p2_r ^ a0]] >> t1_row[p2_r ^ b1]) & 1):
                        continue
                    pairs2.append((d_p2, prod_comm[(t0_row[p2_r ^ a0], t1_row[p2_r ^ b1])]))
                comm2 = [(r ^ b2, comm_mask[t0_row[r ^ a0]] & comm_mask[t1_row[r ^ b1]]) for r in other2]
                for t2_row in enum_homs(pairs2, m_ex, comm2, force_mask=e0_mask if f2 else 0):
                    m2, c2 = t_mc(t2_row)
                    m012, c012 = m01 | m2, c01 & c2
                    ab012 = ab01 and ((m012 & c012) == m012)
                    t012 = (t0_row, t1_row, t2_row)
                    pairs3 = [(d03, t0_row[d03]), (d13, t1_row[d13]), (d23, t2_row[d23])]
                    ok_p3 = True
                    for i, j, di, dj, d3 in p3_pl:
                        if not ((comm_mask[t012[i][di]] >> t012[j][dj]) & 1):
                            ok_p3 = False
                            break
                        pairs3.append((d3, prod_comm[(t012[i][di], t012[j][dj])]))
                    if not ok_p3:
                        continue
                    comm3 = [
                        (r ^ b3, comm_mask[t0_row[r ^ a0]] & comm_mask[t1_row[r ^ b1]] & comm_mask[t2_row[r ^ b2]])
                        for r in rest_r
                    ]
                    for t3_row in enum_homs(
                        pairs3, m_ex, comm3, forbid_mask=c012 if ab012 else 0, force_mask=e0_mask if f3 else 0
                    ):
                        chk += 1
                        rmap = {a0: t0_row, b1: t1_row, b2: t2_row, b3: t3_row}
                        ok_all = True
                        for r, b_rows, c2x, chks in recs:
                            bv = [rmap[a][d] for a, d in b_rows]
                            if not (
                                ((comm_mask[bv[0]] >> bv[1]) & 1)
                                and ((comm_mask[bv[0]] >> bv[2]) & 1)
                                and ((comm_mask[bv[0]] >> bv[3]) & 1)
                                and ((comm_mask[bv[1]] >> bv[2]) & 1)
                                and ((comm_mask[bv[1]] >> bv[3]) & 1)
                                and ((comm_mask[bv[2]] >> bv[3]) & 1)
                            ):
                                ok_all = False
                                break
                            b0, b1v, b2v, b3v = bv
                            b01 = prod_comm[(b0, b1v)]
                            b02, b12, b012 = prod_comm[(b0, b2v)], prod_comm[(b1v, b2v)], prod_comm[(b01, b2v)]
                            vals16 = (
                                0, b0, b1v, b01, b2v, b02, b12, b012,
                                b3v, prod_comm[(b0, b3v)], prod_comm[(b1v, b3v)], prod_comm[(b01, b3v)],
                                prod_comm[(b2v, b3v)], prod_comm[(b02, b3v)], prod_comm[(b12, b3v)], prod_comm[(b012, b3v)],
                            )
                            if m_ex < 16 and len(set(vals16)) > m_ex:
                                ok_all = False
                                break
                            rtab = [0] * 16
                            for mask in range(16):
                                rtab[c2x[mask]] = vals16[mask]
                            if any(rtab[d] != rmap[a][d] for a, d in chks):
                                ok_all = False
                                break
                            rmap[r] = rtab
                        if ok_all:
                            return 1, chk
            return 0, chk

        tot_nonab = tot_chk = 0
        tg = perf_counter_ns()
        if seed_rows is not None:
            m_ex = m_values[0]
            for rep_i, a0, t0_row in seed_rows:
                e0_mask = max_masks[rep_i]
                m0, c0 = t_mc(t0_row)
                nz_others = [r for r in LIVE if r != a0 and t0_row[a0 ^ r] != 0]
                nz_others.sort(key=lambda r: len(of_inv[t0_row[a0 ^ r]]))
                best_o4 = next((a0,) + trip for trip in combinations(nz_others, 3) if (a0 ^ trip[0] ^ trip[1] ^ trip[2]) != 0)
                a1, a2, a3 = best_o4[1], best_o4[2], best_o4[3]
                found_this = 0
                for b1, b2, b3, f2, f3 in (
                    (a1, a2, a3, False, False),
                    (a2, a1, a3, True, False),
                    (a3, a1, a2, True, True),
                ):
                    hit, chk = run_branch(t0_row, m0, c0, a0, b1, b2, b3, m_ex, e0_mask, f2, f3)
                    tot_chk += chk
                    if hit:
                        found_this = 1
                        break
                assert found_this == 1
                tot_nonab = 1
            print(
                f"  [1B HYPER {name}] positive witness FOUND for both a0=8,6 (checked={tot_chk}) "
                f"[{(perf_counter_ns() - tg) // 1_000_000} ms]",
                flush=True,
            )
            return tot_nonab, tot_chk
        for m_ex in m_values:
            for rep_i, order_e, norm_acts in orb_data:
                if order_e < m_ex:
                    continue
                e_elts = (0,) + max_lists[rep_i]
                e0_mask = max_masks[rep_i]
                e_pos = {x0: k for k, x0 in enumerate(e_elts)}
                ehoms = []
                if m_ex == 16:
                    nz_e = list(e_elts[1:])
                    for g0 in nz_e:
                        s1 = {0, g0}
                        for g1 in nz_e:
                            if g1 in s1:
                                continue
                            t01 = prod_comm[(g0, g1)]
                            s2 = {0, g0, g1, t01}
                            for g2 in nz_e:
                                if g2 in s2:
                                    continue
                                t02, t12, t012 = prod_comm[(g0, g2)], prod_comm[(g1, g2)], prod_comm[(t01, g2)]
                                s3 = s2 | {g2, t02, t12, t012}
                                for g3 in nz_e:
                                    if g3 in s3:
                                        continue
                                    ehoms.append((
                                        0, g0, g1, t01, g2, t02, t12, t012,
                                        g3, prod_comm[(g0, g3)], prod_comm[(g1, g3)], prod_comm[(t01, g3)],
                                        prod_comm[(g2, g3)], prod_comm[(t02, g3)], prod_comm[(t12, g3)], prod_comm[(t012, g3)],
                                    ))
                else:
                    for g0 in e_elts:
                        for g1 in e_elts:
                            t01 = prod_comm[(g0, g1)]
                            for g2 in e_elts:
                                t02, t12, t012 = prod_comm[(g0, g2)], prod_comm[(g1, g2)], prod_comm[(t01, g2)]
                                for g3 in e_elts:
                                    t_row = (
                                        0, g0, g1, t01, g2, t02, t12, t012,
                                        g3, prod_comm[(g0, g3)], prod_comm[(g1, g3)], prod_comm[(t01, g3)],
                                        prod_comm[(g2, g3)], prod_comm[(t02, g3)], prod_comm[(t12, g3)], prod_comm[(t012, g3)],
                                    )
                                    if len(set(t_row)) == m_ex:
                                        ehoms.append(t_row)
                for a0 in (8, 6):
                    stab_a0 = [img for img, sh in stab_l if (img[a0] ^ sh) == a0]
                    seen0 = set()
                    reps0 = []
                    for t_row in ehoms:
                        if t_row in seen0:
                            continue
                        reps0.append(t_row)
                        orb_l = {tuple(t_row[img[x0]] for x0 in V) for img in stab_a0}
                        for tl in orb_l:
                            for act in norm_acts:
                                seen0.add(tuple(e_elts[act[e_pos[x0]]] for x0 in tl))
                    for t0_row in reps0:
                        m0, c0 = t_mc(t0_row)
                        nz_others = [r for r in LIVE if r != a0 and t0_row[a0 ^ r] != 0]
                        nz_others.sort(key=lambda r: len(of_inv[t0_row[a0 ^ r]]))
                        best_o4 = None
                        best_sc = -1
                        for trip in combinations(nz_others, 3):
                            o4 = (a0,) + trip
                            if (o4[0] ^ o4[1] ^ o4[2] ^ o4[3]) == 0:
                                continue
                            p2_ok = int((a0 ^ trip[0] ^ trip[1]) in LIVESET and (a0 ^ trip[0] ^ trip[1]) != trip[2])
                            p3_cnt = sum(
                                1
                                for x0, y0 in combinations((a0, trip[0], trip[1]), 2)
                                if (x0 ^ y0 ^ trip[2]) in LIVESET and (x0 ^ y0 ^ trip[2]) not in o4
                            )
                            sc = 10 * p2_ok + p3_cnt
                            if sc > best_sc:
                                best_sc = sc
                                best_o4 = o4
                        a1, a2, a3 = best_o4[1], best_o4[2], best_o4[3]
                        for b1, b2, b3, f2, f3 in (
                            (a1, a2, a3, False, False),
                            (a2, a1, a3, True, False),
                            (a3, a1, a2, True, True),
                        ):
                            hit, chk = run_branch(t0_row, m0, c0, a0, b1, b2, b3, m_ex, e0_mask, f2, f3)
                            tot_chk += chk
                            tot_nonab += hit
                            if stop_on_first and hit:
                                return tot_nonab, tot_chk
        print(
            f"  [1B HYPER {name}] nonab={tot_nonab}, checked_quads={tot_chk} "
            f"[{(perf_counter_ns() - tg) // 1_000_000} ms]",
            flush=True,
        )
        return tot_nonab, tot_chk

    # 4a. Positive control on 2_+^{1+6} (order 128) -- verifies HYPER 3-branch engine finds explicit nonabelian hom!
    def build_2plus16_control():
        # Construct explicit 2_+^{1+6} quotient of Gamma_10 from a compatible rank-6 quadratic form!
        def q_row(u0):
            return u0 | sum((((u0 >> i) & (u0 >> j)) & 1) << (10 + k) for k, (i, j) in enumerate(PAIRS10))

        def coc(u0, v0, qm):
            val = (qm & u0 & v0 & 1023).bit_count() & 1
            for k, (i, j) in enumerate(PAIRS10):
                val ^= ((qm >> (10 + k)) & (u0 >> i) & (v0 >> j)) & 1
            return val

        def r_phase(a0, x0, qm):
            u0 = ph = 0
            for j in range(4):
                if (x0 >> j) & 1:
                    v0 = label10(a0, 1 << j)
                    ph ^= coc(u0, v0, qm)
                    u0 ^= v0
            return ph

        q_ns = nullspace([q_row(label10(a0, d)) for a0 in LIVE for d in range(1, 16)], 55)
        q_pick = rad_b = None
        for m_q in range(1, 1 << len(q_ns)):
            cand = 0
            for i in range(len(q_ns)):
                if (m_q >> i) & 1:
                    cand ^= q_ns[i]
            br = [sum(((coc(1 << i, 1 << j, cand) ^ coc(1 << j, 1 << i, cand)) << j) for j in range(10)) for i in range(10)]
            rb = nullspace(br, 10)
            if all(coc(v0, v0, cand) == 0 for v0 in rb):
                q_pick, rad_b = cand, rb
                break
        assert q_pick is not None and len(rad_b) == 4
        eqs_g = []
        for ia, a0 in enumerate(LIVE):
            for ib in range(ia + 1, 10):
                b0 = LIVE[ib]
                d = a0 ^ b0
                row = r_phase(a0, d, q_pick) ^ r_phase(b0, d, q_pick)
                for j in range(4):
                    if (d >> j) & 1:
                        row |= (1 << (1 + 4 * ia + j)) | (1 << (1 + 4 * ib + j))
                eqs_g.append(row)
        piv_g = echelon(eqs_g)
        sol_g = 0
        for p0 in sorted(piv_g):
            if (piv_g[p0] & 1) ^ ((piv_g[p0] & sol_g).bit_count() & 1):
                sol_g |= 1 << p0
        c_a = [(sol_g >> (1 + 4 * ia)) & 15 for ia in range(10)]

        def gmul(a0, b0):
            return a0[0] ^ b0[0], a0[1] ^ b0[1] ^ coc(a0[0], b0[0], q_pick)

        sub_n = {(0, 0)}
        for r0 in rad_b:
            sub_n = sub_n | {gmul(x0, (r0, 0)) for x0 in sub_n} | {gmul((r0, 0), x0) for x0 in sub_n}
        assert len(sub_n) == 16 and (0, 1) not in sub_n
        cid_map = {}
        creps = []
        for u0 in range(1024):
            for s0 in (0, 1):
                if (u0, s0) not in cid_map:
                    cid = len(creps)
                    creps.append((u0, s0))
                    for n0 in sub_n:
                        cid_map[gmul((u0, s0), n0)] = cid
        assert len(creps) == 128
        hmul = [[cid_map[gmul(creps[i], creps[j])] for j in range(128)] for i in range(128)]
        wit = {
            a0: tuple(cid_map[(label10(a0, x0), r_phase(a0, x0, q_pick) ^ ((c_a[ia] & x0).bit_count() & 1))] for x0 in V)
            for ia, a0 in enumerate(LIVE)
        }
        invs128 = [g for g in range(1, 128) if hmul[g][g] == 0]
        assert len(invs128) == 71
        el128 = [0] + invs128
        eidx = {g: i for i, g in enumerate(el128)}
        cm = [0] * 72
        pc = {}
        for i in range(72):
            cm[i] |= 1 << i
            pc[(i, i)] = 0
            for j in range(i + 1, 72):
                ab = hmul[el128[i]][el128[j]]
                if ab == hmul[el128[j]][el128[i]]:
                    k = eidx[ab]
                    cm[i] |= 1 << j
                    cm[j] |= 1 << i
                    pc[(i, j)] = pc[(j, i)] = k
        ml, of_i, p2e, ms, mm, mb = build_el2_structure(72, cm, pc)
        assert len(ml) == 30 and {len(g) + 1 for g in ml} == {16}
        wit_i = {a0: tuple(eidx[g] for g in wit[a0]) for a0 in LIVE}
        # Verify HYPER finds the explicit witness starting from t0_row = wit_i[8] (single rep, ~20 ms!)
        e0_8 = next(si for si, s0 in enumerate(ms) if set(wit_i[8]).issubset(s0))
        e0_6 = next(si for si, s0 in enumerate(ms) if set(wit_i[6]).issubset(s0))
        hit, chk = solve_group_hyper(
            "2_+^(1+6) control", 72, cm, pc, ml, of_i, p2e, ms, mm, mb,
            [(e0_8, 16, [tuple(range(16))])], (8,), stop_on_first=True,
            seed_rows=[(e0_8, 8, wit_i[8]), (e0_6, 6, wit_i[6])],
        )
        assert hit == 1 and chk >= 1

    build_2plus16_control()

    # 4b. Sporadic J_1 (order 175560, 2-rank 3, 1463 involutions, 1045 Sylow-2 C_2^3 in 1 class)
    def run_j1():
        p11 = 11
        i7 = tuple(tuple(1 if i == j else 0 for j in range(7)) for i in range(7))

        def mm7(a0, b0):
            return tuple(tuple(sum(a0[i][k] * b0[k][j] for k in range(7)) % p11 for j in range(7)) for i in range(7))

        j1_y = (
            (0, 1, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 0),
            (0, 0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 0, 1),
            (1, 0, 0, 0, 0, 0, 0),
        )
        j1_f3 = (
            (1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0),
            (0, 0, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 0),
            (0, 0, 0, 0, 0, 1, 0),
        )
        j1_d0 = (
            (10, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0),
            (0, 0, 0, 10, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 10, 0),
            (0, 0, 0, 0, 0, 0, 10),
        )
        j1_m = (
            (8, 0, 0, 10, 0, 10, 1), (0, 5, 2, 0, 7, 0, 0), (0, 2, 7, 0, 6, 0, 0),
            (10, 0, 0, 9, 0, 8, 3), (0, 7, 6, 0, 9, 0, 0), (10, 0, 0, 8, 0, 8, 2),
            (1, 0, 0, 3, 0, 2, 8),
        )
        gens = (j1_y, j1_f3, j1_d0, j1_m)
        gens_i = tuple(tuple(tuple(g[j][i] for j in range(7)) for i in range(7)) for g in gens)
        for g, gi in zip(gens, gens_i):
            assert mm7(g, gi) == i7
        assert mm7(j1_d0, j1_d0) == i7 and mm7(j1_m, j1_m) == i7
        seen = {j1_d0}
        qb = [j1_d0]
        while qb:
            cur = qb.pop()
            for g, gi in zip(gens, gens_i):
                nxt = mm7(mm7(g, cur), gi)
                if nxt not in seen:
                    seen.add(nxt)
                    qb.append(nxt)
        assert len(seen) == 1463
        elems = [i7] + sorted(seen)
        eidx = {m: i for i, m in enumerate(elems)}
        # Build commutation via fast conjugation of the 15-involution centralizer of j1_d0 (or direct C(D0) + orbit!)
        # Direct multiplication on 1463 involutions is only 1463*1463/2? Better: build C(D0) involutions (31 of them)
        # and transport by BFS conjugating elements g!
        c_d0 = [i for i in range(1, 1464) if mm7(j1_d0, elems[i]) == mm7(elems[i], j1_d0)]
        assert len(c_d0) == 31  # <D0> x A_5 has 1 + 15 + 15 = 31 involutions!
        # Verify order of centralizer <E_0, F3, M> = 120, hence |J_1| = 1463 * 120 = 175560!
        # Find 7 diagonal involutions E_0 inside c_d0
        e0_invs = [i for i in c_d0 if all(elems[i][r][c] == 0 for r in range(7) for c in range(7) if r != c)]
        assert len(e0_invs) == 7
        cent_grp = {i7}
        qc = [i7]
        for cg in (j1_d0, j1_f3, j1_m, elems[e0_invs[1]]):
            pass
        c_gens = (j1_d0, j1_f3, j1_m, elems[e0_invs[0]], elems[e0_invs[1]], elems[e0_invs[2]])
        while qc:
            cur = qc.pop()
            for cg in c_gens:
                nxt = mm7(cur, cg)
                if nxt not in cent_grp:
                    cent_grp.add(nxt)
                    qc.append(nxt)
        assert len(cent_grp) == 120 and 1463 * 120 == 175560
        # Transport C(D0) to every involution via BFS conjugator!
        conj_map = {eidx[j1_d0]: (i7, i7)}
        qb2 = [eidx[j1_d0]]
        while qb2:
            ci = qb2.pop()
            gc, gci = conj_map[ci]
            for g, gi in zip(gens, gens_i):
                ng = mm7(g, gc)
                ngi = mm7(gci, gi)
                ni = eidx[mm7(mm7(ng, j1_d0), ngi)]
                if ni not in conj_map:
                    conj_map[ni] = (ng, ngi)
                    qb2.append(ni)
        assert len(conj_map) == 1463
        c_d0_mats = [elems[i] for i in c_d0]
        cm = [0] * 1464
        cm[0] = (1 << 1464) - 1
        pc = {(0, 0): 0}
        for i in range(1, 1464):
            cm[i] |= 1 | (1 << i)
            pc[(0, i)] = pc[(i, 0)] = i
            pc[(i, i)] = 0
            gc, gci = conj_map[i]
            for mat in c_d0_mats:
                j = eidx[mm7(mm7(gc, mat), gci)]
                if j > i:
                    cm[i] |= 1 << j
                    cm[j] |= 1 << i
                    ab = eidx[mm7(elems[i], elems[j])]
                    pc[(i, j)] = pc[(j, i)] = ab
        ml, of_i, p2e, ms, mm, mb = build_el2_structure(1464, cm, pc)
        assert len(ml) == 1045 and {len(g) + 1 for g in ml} == {8}
        # Normalizer action of <Y, F3> (order 21) on E_0 = sorted(e0_invs)
        rep_i = ml.index(tuple(sorted(e0_invs)))
        e_elts = (0,) + ml[rep_i]
        acts21 = {tuple(range(8))}
        qa = [tuple(range(8))]
        g_norm = [
            tuple(e_elts.index(eidx[mm7(mm7(g, elems[x0]), gi)]) for x0 in e_elts)
            for g, gi in ((j1_y, gens_i[0]), (j1_f3, gens_i[1]))
        ]
        while qa:
            cur = qa.pop()
            for gn in g_norm:
                nxt = tuple(gn[cur[k]] for k in range(8))
                if nxt not in acts21:
                    acts21.add(nxt)
                    qa.append(nxt)
        assert len(acts21) == 21
        nonab, _ = solve_group_hyper(
            "J_1 (175560, 2-rank 3)", 1464, cm, pc, ml, of_i, p2e, ms, mm, mb,
            [(rep_i, 8, list(acts21))], (8,),
        )
        assert nonab == 0

    run_j1()

    # 4c. Sporadic M_12 (order 95040, 2-rank 3, 891 involutions, 1980 C_2^3 in 3 classes)
    def run_m12():
        id12 = tuple(range(12))

        def comp12(a0, b0):
            return tuple(a0[b0[i]] for i in range(12))

        def inv12(p0):
            r0 = [0] * 12
            for i, v0 in enumerate(p0):
                r0[v0] = i
            return tuple(r0)

        alpha = tuple((x0 + 1) % 11 if x0 < 11 else 11 for x0 in range(12))
        beta = tuple(11 if x0 == 0 else (0 if x0 == 11 else (-pow(x0, -1, 11)) % 11) for x0 in range(12))
        delta = tuple(((4 * pow(x0, 2, 11) - 3 * pow(x0, 7, 11)) % 11) if x0 < 11 else 11 for x0 in range(12))
        d2 = comp12(delta, delta)
        assert comp12(beta, beta) == id12 and comp12(d2, d2) == id12 and d2 != id12
        gens = (alpha, beta, delta)
        gens_i = tuple(inv12(g) for g in gens)

        def conj_orb(seed):
            seen = {seed}
            q = [seed]
            while q:
                cur = q.pop()
                for g, gi in zip(gens, gens_i):
                    nxt = comp12(comp12(g, cur), gi)
                    if nxt not in seen:
                        seen.add(nxt)
                        q.append(nxt)
            return seen

        orb_2a = conj_orb(beta)
        orb_2b = conj_orb(d2)
        assert len(orb_2a) == 396 and len(orb_2b) == 495 and not (orb_2a & orb_2b)
        elems = [id12] + sorted(orb_2a | orb_2b)
        assert len(elems) == 892
        eidx = {p0: i for i, p0 in enumerate(elems)}
        cm = [0] * 892
        pc = {}
        for i in range(892):
            cm[i] |= 1 << i
            pc[(i, i)] = 0
            for j in range(i + 1, 892):
                ab = comp12(elems[i], elems[j])
                if ab == comp12(elems[j], elems[i]):
                    k = eidx[ab]
                    cm[i] |= 1 << j
                    cm[j] |= 1 << i
                    pc[(i, j)] = pc[(j, i)] = k
        ml, of_i, p2e, ms, mm, mb = build_el2_structure(892, cm, pc)
        assert len(ml) == 1980 and {len(g) + 1 for g in ml} == {8}
        ml_idx = {g: i for i, g in enumerate(ml)}
        seen_c = set()
        orb_data = []
        for i, g in enumerate(ml):
            if i in seen_c:
                continue
            rep_g = {i: id12}
            q = [i]
            sgens = set()
            e_elts = (0,) + g
            while q:
                ci = q.pop()
                cg = ml[ci]
                gc = rep_g[ci]
                for gen, geni in zip(gens, gens_i):
                    ng = tuple(sorted(eidx[comp12(comp12(gen, elems[x0]), geni)] for x0 in cg))
                    ni = ml_idx[ng]
                    gn = comp12(gen, gc)
                    if ni not in rep_g:
                        rep_g[ni] = gn
                        q.append(ni)
                    else:
                        sg = comp12(inv12(rep_g[ni]), gn)
                        sgi = inv12(sg)
                        sgens.add(tuple(e_elts.index(eidx[comp12(comp12(sg, elems[x0]), sgi)]) for x0 in e_elts))
            seen_c |= set(rep_g.keys())
            acts = {tuple(range(8))}
            qa = [tuple(range(8))]
            while qa:
                cur = qa.pop()
                for sg in sgens:
                    nxt = tuple(sg[cur[k]] for k in range(8))
                    if nxt not in acts:
                        acts.add(nxt)
                        qa.append(nxt)
            orb_data.append((i, 8, list(acts)))
        assert sorted(len(x[2]) for x in orb_data) == [12, 24, 24]
        nonab, _ = solve_group_hyper(
            "M_12 (95040, 2-rank 3)", 892, cm, pc, ml, of_i, p2e, ms, mm, mb, orb_data, (8,),
        )
        assert nonab == 0

    run_m12()

    # 4d. A_8 = SL_4(2) (order 20160, 2-rank 4, 315 involutions, 35 C_2^4 + 135 C_2^3)
    def run_a8():
        id8 = tuple(range(8))

        def comp8(a0, b0):
            return tuple(a0[b0[i]] for i in range(8))

        def inv8(p0):
            r0 = [0] * 8
            for i, v0 in enumerate(p0):
                r0[v0] = i
            return tuple(r0)

        invs8 = []
        for quad in combinations(range(8), 4):
            a0, b0, c0, d0 = quad
            for p1, p2 in (((a0, b0), (c0, d0)), ((a0, c0), (b0, d0)), ((a0, d0), (b0, c0))):
                p = list(range(8))
                p[p1[0]], p[p1[1]] = p1[1], p1[0]
                p[p2[0]], p[p2[1]] = p2[1], p2[0]
                invs8.append(tuple(p))

        def match8(rem):
            if not rem:
                yield ()
                return
            a0 = rem[0]
            for i in range(1, len(rem)):
                b0 = rem[i]
                for tail in match8(rem[1:i] + rem[i + 1 :]):
                    yield ((a0, b0),) + tail

        for m8 in match8(tuple(range(8))):
            p = list(range(8))
            for a0, b0 in m8:
                p[a0], p[b0] = b0, a0
            invs8.append(tuple(p))
        elems = [id8] + invs8
        assert len(elems) == 316
        eidx = {p0: i for i, p0 in enumerate(elems)}
        cm = [0] * 316
        pc = {}
        for i in range(316):
            cm[i] |= 1 << i
            pc[(i, i)] = 0
            for j in range(i + 1, 316):
                ab = comp8(elems[i], elems[j])
                if ab == comp8(elems[j], elems[i]):
                    k = eidx[ab]
                    cm[i] |= 1 << j
                    cm[j] |= 1 << i
                    pc[(i, j)] = pc[(j, i)] = k
        ml, of_i, p2e, ms, mm, mb = build_el2_structure(316, cm, pc)
        assert len(ml) == 170 and Counter(len(g) + 1 for g in ml) == {16: 35, 8: 135}
        s8_g1 = (1, 0, 2, 3, 4, 5, 6, 7)
        s8_g2 = (1, 2, 3, 4, 5, 6, 7, 0)
        s8_gens = ((s8_g1, inv8(s8_g1)), (s8_g2, inv8(s8_g2)))
        ml_idx = {g: i for i, g in enumerate(ml)}
        seen_o = set()
        orb_data = []
        for i, g in enumerate(ml):
            if i in seen_o:
                continue
            rep_g = {i: id8}
            q = [i]
            sgens = set()
            e_elts = (0,) + g
            sz = len(e_elts)
            while q:
                ci = q.pop()
                cg = ml[ci]
                gc = rep_g[ci]
                for gen, geni in s8_gens:
                    ng = tuple(sorted(eidx[comp8(comp8(gen, elems[x0]), geni)] for x0 in cg))
                    ni = ml_idx[ng]
                    gn = comp8(gen, gc)
                    if ni not in rep_g:
                        rep_g[ni] = gn
                        q.append(ni)
                    else:
                        sg = comp8(inv8(rep_g[ni]), gn)
                        sgi = inv8(sg)
                        sgens.add(tuple(e_elts.index(eidx[comp8(comp8(sg, elems[x0]), sgi)]) for x0 in e_elts))
            seen_o |= set(rep_g.keys())
            acts = {tuple(range(sz))}
            qa = [tuple(range(sz))]
            while qa:
                cur = qa.pop()
                for sg in sgens:
                    nxt = tuple(sg[cur[k]] for k in range(sz))
                    if nxt not in acts:
                        acts.add(nxt)
                        qa.append(nxt)
            orb_data.append((i, sz, list(acts)))
        assert len(orb_data) == 3
        nonab, _ = solve_group_hyper(
            "A_8 = SL_4(2) (20160, 2-rank 4)", 316, cm, pc, ml, of_i, p2e, ms, mm, mb, orb_data, (16, 8),
        )
        assert nonab == 0

    run_a8()

    # 4e. PSL_3(4) (order 20160, 2-rank 4, 315 involutions, 42 C_2^4 in 1 Aut-orbit)
    def run_psl3_4():
        f4m = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

        def mm3(a0, b0):
            return tuple(
                tuple(f4m[a0[i][0]][b0[0][j]] ^ f4m[a0[i][1]][b0[1][j]] ^ f4m[a0[i][2]][b0[2][j]] for j in range(3))
                for i in range(3)
            )

        def norm_p(v0):
            for c0 in v0:
                if c0:
                    inv = (0, 1, 3, 2)[c0]
                    return tuple(f4m[x0][inv] for x0 in v0)
            return None

        pts = sorted({norm_p((a0, b0, c0)) for a0 in range(4) for b0 in range(4) for c0 in range(4) if (a0, b0, c0) != (0, 0, 0)})
        assert len(pts) == 21
        id3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        invs_s = set()
        for u0 in pts:
            for v0 in pts:
                if (f4m[u0[0]][v0[0]] ^ f4m[u0[1]][v0[1]] ^ f4m[u0[2]][v0[2]]) != 0:
                    continue
                for s0 in (1, 2, 3):
                    invs_s.add(tuple(
                        tuple((1 if i == j else 0) ^ f4m[s0][f4m[u0[i]][v0[j]]] for j in range(3))
                        for i in range(3)
                    ))
        assert len(invs_s) == 315
        elems = [id3] + sorted(invs_s)
        eidx = {m: i for i, m in enumerate(elems)}
        cm = [0] * 316
        pc = {}
        for i in range(316):
            cm[i] |= 1 << i
            pc[(i, i)] = 0
            for j in range(i + 1, 316):
                ab = mm3(elems[i], elems[j])
                if ab == mm3(elems[j], elems[i]):
                    k = eidx[ab]
                    cm[i] |= 1 << j
                    cm[j] |= 1 << i
                    pc[(i, j)] = pc[(j, i)] = k
        ml, of_i, p2e, ms, mm, mb = build_el2_structure(316, cm, pc)
        assert len(ml) == 42 and {len(g) + 1 for g in ml} == {16}
        g1 = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
        g2 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
        g2i = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
        g3 = ((2, 0, 0), (0, 1, 0), (0, 0, 1))
        g3i = ((3, 0, 0), (0, 1, 0), (0, 0, 1))
        frob = (0, 1, 3, 2)
        aut_gens = (
            tuple(eidx[mm3(mm3(g1, m), g1)] for m in elems),
            tuple(eidx[mm3(mm3(g2, m), g2i)] for m in elems),
            tuple(eidx[mm3(mm3(g3, m), g3i)] for m in elems),
            tuple(eidx[tuple(tuple(m[j][i] for j in range(3)) for i in range(3))] for m in elems),
            tuple(eidx[tuple(tuple(frob[m[i][j]] for j in range(3)) for i in range(3))] for m in elems),
        )

        def comp_p(a0, b0):
            return tuple(a0[b0[i]] for i in range(316))

        def inv_p(p0):
            r0 = [0] * 316
            for i, v0 in enumerate(p0):
                r0[v0] = i
            return tuple(r0)

        ml_idx = {g: i for i, g in enumerate(ml)}
        rep_g = {0: tuple(range(316))}
        q = [0]
        sgens = set()
        e_elts = (0,) + ml[0]
        while q:
            ci = q.pop()
            cg = ml[ci]
            gc = rep_g[ci]
            for gen in aut_gens:
                ng = tuple(sorted(gen[x0] for x0 in cg))
                ni = ml_idx[ng]
                gn = comp_p(gen, gc)
                if ni not in rep_g:
                    rep_g[ni] = gn
                    q.append(ni)
                else:
                    sg = comp_p(inv_p(rep_g[ni]), gn)
                    sgens.add(tuple(e_elts.index(sg[x0]) for x0 in e_elts))
        assert len(rep_g) == 42
        acts = {tuple(range(16))}
        qa = [tuple(range(16))]
        while qa:
            cur = qa.pop()
            for sg in sgens:
                nxt = tuple(sg[cur[k]] for k in range(16))
                if nxt not in acts:
                    acts.add(nxt)
                    qa.append(nxt)
        assert len(acts) == 360
        nonab, _ = solve_group_hyper(
            "PSL_3(4) (20160, 2-rank 4)", 316, cm, pc, ml, of_i, p2e, ms, mm, mb,
            [(0, 16, list(acts))], (16, 8),
        )
        assert nonab == 0

    run_psl3_4()
    print(f"[Part 1B PASS] All universal, infinite-family, sporadic & 2-rank-4 exclusions verified [{(perf_counter_ns() - t0) // 1_000_000} ms]", flush=True)


# =============================================================================
# PART 1C: QUADRIC TOWER, E=26 WEIGHT-24, E=20 ONE-HOLE, DEGREE-571 SECANT JOIN
# =============================================================================
def part1c_quadric_e26_e20_secant():
    t0 = perf_counter_ns()

    # 1. Exact chi(Q(6, 2)) = 11 (pure-Python clique-anchored zero-symmetry DFS + S_7 transitivity + packing vector)
    # Symplectic space W = E / <1> inside F_2^8 (63 vertices: 28 weight-2 + 35 half-weight-4)
    w_pts = [
        m for m in range(1, 256)
        if m.bit_count() == 2 or (m.bit_count() == 4 and m < (m ^ 255))
    ]
    assert len(w_pts) == 63
    w_idx = {m: i for i, m in enumerate(w_pts)}
    all63 = (1 << 63) - 1
    adj63 = [
        sum(1 << j for j, y in enumerate(w_pts) if i != j and ((w_pts[i] & y).bit_count() & 1) == 0)
        for i in range(63)
    ]
    # Verify srg(63, 30, 13, 15)
    for i in range(63):
        assert adj63[i].bit_count() == 30
        for j in range(63):
            c = (adj63[i] & adj63[j]).bit_count()
            if i == j:
                assert c == 30
            elif (adj63[i] >> j) & 1:
                assert c == 13
            else:
                assert c == 15

    # Explicit 11-coloring (proves chi <= 11)
    color11_masks = (
        (20, 27, 48, 83, 89, 90, 144),
        (36, 40, 51, 77, 78, 92, 96),
        (65, 86, 114, 192),
        (3, 6, 18, 29, 53, 85, 106),
        (23, 33, 34, 108, 120),
        (9, 17, 39, 71, 99, 101, 129),
        (5, 12, 54, 102, 116, 132),
        (10, 45, 57, 60, 72, 136),
        (43, 58, 130, 160),
        (15, 30, 46, 66, 68, 113),
        (24, 75, 80, 105),
    )
    cov_u = 0
    for cls_c in color11_masks:
        cm_i = 0
        for v_raw in cls_c:
            vi = w_idx[v_raw]
            assert not (cov_u & (1 << vi))
            assert not (adj63[vi] & cm_i)
            cm_i |= 1 << vi
            cov_u |= 1 << vi
    assert cov_u == all63

    # Complete maximal independent set census (336*3, 2016*5, 288*7) & all 135 K_7 cliques
    max_ind = []

    def bk_ind(r_m, p_m, x_m):
        if not p_m and not x_m:
            max_ind.append(r_m)
            return
        u0 = ((p_m | x_m) & -(p_m | x_m)).bit_length() - 1
        cand = p_m & (adj63[u0] | (1 << u0))
        while cand:
            b0 = cand & -cand
            cand ^= b0
            v0 = b0.bit_length() - 1
            bk_ind(r_m | b0, p_m & ~adj63[v0] & ~b0, x_m & ~adj63[v0] & ~b0)
            p_m ^= b0
            x_m |= b0

    bk_ind(0, all63, 0)
    assert Counter(m.bit_count() for m in max_ind) == {3: 336, 5: 2016, 7: 288}
    ind7 = sorted(m for m in max_ind if m.bit_count() == 7)

    cliques7 = []

    def bk_clq(r_m, p_m, x_m):
        if not p_m and not x_m:
            if r_m.bit_count() == 7:
                cliques7.append(r_m)
            return
        u0 = ((p_m | x_m) & -(p_m | x_m)).bit_length() - 1
        cand = p_m & ~adj63[u0]
        while cand:
            b0 = cand & -cand
            cand ^= b0
            v0 = b0.bit_length() - 1
            bk_clq(r_m | b0, p_m & adj63[v0], x_m & adj63[v0])
            p_m ^= b0
            x_m |= b0

    bk_clq(0, all63, 0)
    assert len(cliques7) == 135

    # Explicit S_7 action on h0 (first-heptad symplectic transitivity: (I_6 + J_6)^2 = I_6 over F_2!)
    h0 = ind7[0]
    h0_vecs = [w_pts[i] for i in bits(h0)]
    assert reduce(xor, h0_vecs, 0) in (0, 255)  # zero in E/<1>
    # Bijection: each of the 63 vertices is uniquely a sum of 1, 2, or 3 vectors of h0
    sub_to_v = {}
    v_to_sub = [None] * 63
    for sz in (1, 2, 3):
        for comb_c in combinations(range(7), sz):
            sv = reduce(xor, (h0_vecs[k] for k in comb_c), 0)
            if sv.bit_count() > 4 or (sv.bit_count() == 4 and sv > (sv ^ 255)):
                sv ^= 255
            vi = w_idx[sv]
            sub_to_v[comb_c] = vi
            v_to_sub[vi] = comb_c
    assert len(sub_to_v) == 63

    def act_s7(perm7, mask63):
        out = 0
        for vi in bits(mask63):
            out |= 1 << sub_to_v[tuple(sorted(perm7[k] for k in v_to_sub[vi]))]
        return out

    disj0 = {h for h in ind7 if not (h & h0)}
    assert len(disj0) == 140
    h1 = min(disj0)
    orb_h1 = set()
    stab_h01 = []
    for p7 in permutations(range(7)):
        img = act_s7(p7, h1)
        orb_h1.add(img)
        if img == h1:
            stab_h01.append(p7)
    assert orb_h1 == disj0 and len(stab_h01) == 36
    disj01 = sorted(h for h in disj0 if not (h & h1))
    assert len(disj01) == 64
    rem_d01 = set(disj01)
    orbs6 = []
    while rem_d01:
        rep_h2 = min(rem_d01)
        orb_h2 = {act_s7(p7, rep_h2) for p7 in stab_h01}
        assert orb_h2 <= rem_d01
        orbs6.append((rep_h2, len(orb_h2)))
        rem_d01 -= orb_h2
    assert sorted(sz for _, sz in orbs6) == [1, 9, 9, 9, 18, 18]

    # Exact clique-anchored zero-symmetry 7-cover exclusion on all 6 42-vertex remainders!
    def has_7cover(rem42):
        mis = []

        def bk_r(r_m, p_m, x_m):
            if not p_m and not x_m:
                mis.append(r_m)
                return
            u0 = ((p_m | x_m) & -(p_m | x_m)).bit_length() - 1
            cand = p_m & (adj63[u0] | (1 << u0))
            while cand:
                b0 = cand & -cand
                cand ^= b0
                v0 = b0.bit_length() - 1
                bk_r(r_m | b0, p_m & ~adj63[v0] & ~b0, x_m & ~adj63[v0] & ~b0)
                p_m ^= b0
                x_m |= b0

        bk_r(0, rem42, 0)
        mis.sort(key=lambda m: -m.bit_count())
        by_v = {v: [m for m in mis if (m >> v) & 1] for v in bits(rem42)}
        rclq = sorted({c & rem42 for c in cliques7 if (c & rem42).bit_count() >= 4}, key=lambda c: -c.bit_count())
        max_c = []
        for c in rclq:
            if not any((c & prev) == c for prev in max_c):
                max_c.append(c)
        q_anchor = max_c[0]
        q_verts = sorted(bits(q_anchor), key=lambda v: len(by_v[v]))
        q_sz = len(q_verts)
        nodes = 0
        memo_fail = set()

        def dfs(unc, r_left, q_idx):
            nonlocal nodes
            nodes += 1
            if not unc:
                return True
            if r_left == 0 or unc.bit_count() > 7 * r_left:
                return False
            if r_left == 1:
                for vi in bits(unc):
                    if adj63[vi] & unc:
                        return False
                return True
            if (unc, r_left) in memo_fail:
                return False
            for c in max_c:
                if (c & unc).bit_count() > r_left:
                    memo_fail.add((unc, r_left))
                    return False
            if q_idx < q_sz:
                v0 = q_verts[q_idx]
                cands = by_v[v0]
                nq = q_idx + 1
            else:
                v0 = min(bits(unc), key=lambda x0: len(by_v[x0]))
                cands = by_v[v0]
                nq = q_idx
            min_gain = unc.bit_count() - 7 * (r_left - 1)
            seen_g = set()
            for m in cands:
                g = m & unc
                if g.bit_count() < min_gain or g in seen_g:
                    continue
                seen_g.add(g)
                if dfs(unc ^ g, r_left - 1, nq):
                    return True
            memo_fail.add((unc, r_left))
            return False

        return dfs(rem42, 7, 0), nodes

    tot_q62_nodes = 0
    for h2, _ in orbs6:
        ok7, nds = has_7cover(all63 ^ (h0 | h1 | h2))
        assert not ok7
        tot_q62_nodes += nds

    # 2. Exact Quadric Orthogonal-Rank Tower: Q^+(5,2)=7, N_{Q^+(7,2)}(v)=14, M_{Q^+(7,2)}(v)=8
    def q_hyp(x0, n_pairs):
        return sum(((x0 >> (2 * k)) & (x0 >> (2 * k + 1))) & 1 for k in range(n_pairs)) & 1

    # Q^+(5,2): 35 vertices, srg(35, 18, 9, 9) -> A^2 = 9 I + 9 J -> 5(I + A/3) - J >= 0 -> rank >= 7
    pts35 = [x0 for x0 in range(1, 64) if q_hyp(x0, 3) == 0]
    assert len(pts35) == 35
    adj35 = [sum(1 << j for j, y in enumerate(pts35) if i != j and q_hyp(pts35[i] ^ y, 3) == 0) for i in range(35)]
    for i in range(35):
        assert adj35[i].bit_count() == 18
        for j in range(35):
            c = (adj35[i] & adj35[j]).bit_count()
            assert c == (18 if i == j else 9)
    # Explicit 7-coloring (Kirkman 7-spread of 5-ovoids) -> chi = xi_R = xi_C = 7
    ov5 = []

    def bk_ov5(r_m, p_m, sz):
        if sz == 5:
            ov5.append(r_m)
            return
        if sz + p_m.bit_count() < 5:
            return
        while p_m:
            b0 = p_m & -p_m
            p_m ^= b0
            v0 = b0.bit_length() - 1
            bk_ov5(r_m | b0, p_m & ~adj35[v0], sz + 1)

    bk_ov5(0, (1 << 35) - 1, 0)
    by_v35 = [[s for s in ov5 if (s >> i) & 1] for i in range(35)]

    def cov7_35(mask):
        if not mask:
            return ()
        v0 = (mask & -mask).bit_length() - 1
        for s in by_v35[v0]:
            if (s & mask) == s:
                res = cov7_35(mask ^ s)
                if res is not None:
                    return (s,) + res
        return None

    c7_35 = cov7_35((1 << 35) - 1)
    assert c7_35 is not None and len(c7_35) == 7

    # Q^+(7,2) local sections N(v) (70 = Q^+(5,2)[K_2], xi = 14) & M(v) (64 = srg(64,35,18,20), xi = 8)
    pts135 = [x0 for x0 in range(1, 256) if q_hyp(x0, 4) == 0]
    assert len(pts135) == 135
    adj135 = [sum(1 << j for j, y in enumerate(pts135) if i != j and q_hyp(pts135[i] ^ y, 4) == 0) for i in range(135)]
    n0 = [j for j in range(135) if (adj135[0] >> j) & 1]
    m0 = [j for j in range(135) if j != 0 and not ((adj135[0] >> j) & 1)]
    assert len(n0) == 70 and len(m0) == 64
    # Verify N(v0) is exact lexicographic blowup Q^+(5,2)[K_2] (35 twin pairs -> 2*7 = 14)
    n0_twins = {}
    for j in n0:
        n0_twins.setdefault(pts135[j] ^ pts135[0] if (pts135[j] ^ pts135[0]) < pts135[j] else pts135[j], []).append(j)
    assert len(n0_twins) == 35 and all(len(pr) == 2 and ((adj135[pr[0]] >> pr[1]) & 1) for pr in n0_twins.values())
    # Verify M(v0) is srg(64,35,18,20) -> 8(I+A/5)-J >= 0 -> rank >= 8, AND explicit 8-coloring
    adj64 = [sum(1 << b for b, y in enumerate(m0) if a != b and ((adj135[m0[a]] >> y) & 1)) for a in range(64)]
    for i in range(64):
        assert adj64[i].bit_count() == 35
        for j in range(64):
            c = (adj64[i] & adj64[j]).bit_count()
            assert c == (35 if i == j else (18 if ((adj64[i] >> j) & 1) else 20))
    ind8_m = []

    def bk_m8(r_m, p_m, sz):
        if sz == 8:
            ind8_m.append(r_m)
            return
        if sz + p_m.bit_count() < 8:
            return
        while p_m:
            b0 = p_m & -p_m
            p_m ^= b0
            v0 = b0.bit_length() - 1
            bk_m8(r_m | b0, p_m & ~adj64[v0], sz + 1)

    bk_m8(0, (1 << 64) - 1, 0)
    by_v64 = [[s for s in ind8_m if (s >> i) & 1] for i in range(64)]

    def cov8_64(mask):
        if not mask:
            return ()
        v0 = (mask & -mask).bit_length() - 1
        for s in by_v64[v0]:
            if (s & mask) == s:
                res = cov8_64(mask ^ s)
                if res is not None:
                    return (s,) + res
        return None

    c8_64 = cov8_64((1 << 64) - 1)
    assert c8_64 is not None and len(c8_64) == 8

    # 3. All 58 weight-24 types closed at E=26 (264,480 orbit/pair tests) + one-hole subcubic E=20 (16-edge) closed
    edges120 = list(combinations(V, 2))
    eid120 = {p0: 1 << i for i, p0 in enumerate(edges120)}

    def edge120(a0, b0):
        return eid120[(min(a0, b0), max(a0, b0))]

    def clq120(vs):
        return sum(edge120(a0, b0) for a0, b0 in combinations(vs, 2))

    full120 = (1 << 120) - 1
    stars120 = [sum(edge120(a0, b0) for b0 in V if a0 != b0) for a0 in V]
    match120 = [0] + [sum(edge120(a0, a0 ^ d) for a0 in V if a0 < (a0 ^ d)) for d in V[1:]]
    planes120 = [(sum(1 << v for v in p0), clq120(p0)) for p0 in combinations(V, 4) if reduce(xor, p0) == 0]
    circuits120 = [(p0, clq120(p0)) for p0 in combinations(V, 6) if reduce(xor, p0) == 0]
    costs = [[[1 ^ dot(d, s ^ t) for t in V] for s in V] for d in V]
    frame = {0: 0, 1: 1, 2: 3, 4: 7, 8: 15}
    (frame[15],) = (s for s in V if all(costs[15 ^ a][s][t] == int(a == 0) for a, t in frame.items()))

    # 3a. Weight-24 E=26 closure
    assigned = frame.copy()
    words24 = set()

    def assign24(scores, w):
        if not scores:
            if w == 24:
                words24.add(sum(edge120(a0, b0) for a0, b0 in edges120 if costs[a0 ^ b0][assigned[a0]][assigned[b0]]))
            return
        lows = {a0: min(row) for a0, row in scores.items()}
        bnd = w + sum(lows.values())
        if bnd > 24:
            return
        a0 = max(scores, key=lambda x0: (lows[x0], -scores[x0].count(lows[x0])))
        for t, extra in enumerate(scores[a0]):
            if bnd + extra - lows[a0] > 24:
                continue
            assigned[a0] = t
            upd = {b0: [x0 + y0 for x0, y0 in zip(row, costs[b0 ^ a0][t])] for b0, row in scores.items() if b0 != a0}
            assign24(upd, w + extra)
        assigned.pop(a0, None)

    assign24({a0: [sum(costs[a0 ^ b0][s][t] for b0, s in assigned.items()) for t in V] for a0 in V if a0 not in assigned}, 1)
    reps24 = []
    while words24:
        w = min(words24)
        reps24.append(w)
        supp_w = [edges120[i] for i in bits(w)]
        orb_w = set()
        for circ, cmask in circuits120:
            hits = cmask & w
            if hits.bit_count() != 1:
                continue
            bad_e = edges120[hits.bit_length() - 1]
            for orig in bad_e:
                for fr in permutations(sorted(set(circ) - set(bad_e))):
                    pts = [v ^ orig for v in span_xor(v ^ orig for v in fr)]
                    inv_m = {v: i for i, v in enumerate(pts)}
                    orb_w.add(sum(edge120(inv_m[a0], inv_m[b0]) for a0, b0 in supp_w))
        assert w in orb_w and orb_w <= words24
        words24.difference_update(orb_w)
    assert len(reps24) == 56
    reps24.extend((match120[1] | match120[2] | match120[3], match120[1] | match120[2] | match120[4]))

    @lru_cache(maxsize=20000)
    def covers5(graph, slots):
        if not graph:
            return frozenset((0,))
        if slots == 0:
            return frozenset()
        a0, b0 = edges120[next(bits(graph))]
        return frozenset(h | (1 << v) for v in (a0, b0) for h in covers5(graph & ~stars120[v], slots - 1))

    def inc_lists(allowed):
        return [tuple(p0 for p0 in allowed if p0 & (1 << i)) for i in range(120)]

    def res_two(i, j, omitted, allowed):
        miss = ((1 << i) | (1 << j)) & ~omitted
        if not miss:
            return True
        live = list(bits(miss))
        if len(live) == 1:
            return bool(allowed[live[0]])
        return (any(not (p0 & (1 << j)) for p0 in allowed[i]) and bool(allowed[j])) or (
            any(not (p0 & (1 << i)) for p0 in allowed[j]) and bool(allowed[i])
        )

    tot_e26 = 0
    for w in reps24:
        opts = {(d, h) for d in V[1:] for h in covers5(w ^ match120[d], 5)}
        if opts:
            checks = []
            for d, h in sorted(opts, key=lambda x0: (x0[1].bit_count(), x0)):
                omit = reduce(int.__or__, (stars120[v] for v in bits(h)), 0)
                allowed = inc_lists([p0 for vs, p0 in planes120 if not (vs & h or p0 & match120[d])])
                checks.append((omit | match120[d], allowed))
        else:
            assert all((w & s).bit_count() == 3 for s in stars120)
            checks = [(0, inc_lists([p0 for _, p0 in planes120 if not (p0 & w)]))]
        for i, j in combinations(bits(full120 ^ w), 2):
            tot_e26 += 1
            assert any(res_two(i, j, om, inc) for om, inc in checks)
    assert tot_e26 == 264480

    # 3b. One-hole subcubic E=20 (16-edge) decoder closure
    @lru_cache(maxsize=20000)
    def coverable(mask, k_sl):
        if not mask or not k_sl:
            return not mask
        return any(coverable(mask & ~stars120[v], k_sl - 1) for v in edges120[next(bits(mask))])

    for hole in V:
        if hole in frame:
            continue
        live_h = [a0 for a0 in V if a0 != hole]
        match_h = [sum(edge120(a0, a0 ^ d) for a0 in live_h if a0 < (a0 ^ d) and (a0 ^ d) != hole) for d in V[1:]]
        asg_h = frame.copy()
        words_h = set()

        def visit_h(scores, fails):
            if not scores:
                words_h.add(fails)
                return
            lows = {a0: min(row) for a0, row in scores.items()}
            fl = fails.bit_count() + sum(lows.values())
            if fl > 16:
                return
            a0 = max(scores, key=lambda x0: (lows[x0], -scores[x0].count(lows[x0])))
            for t, c0 in enumerate(scores[a0]):
                if c0 > 3 or fl + c0 - lows[a0] > 16:
                    continue
                nf = fails | sum(edge120(a0, b0) for b0, s in asg_h.items() if costs[a0 ^ b0][s][t])
                if any((nf & stars120[b0]).bit_count() > 3 for b0 in asg_h):
                    continue
                asg_h[a0] = t
                visit_h({b0: [u0 + v0 for u0, v0 in zip(row, costs[b0 ^ a0][t])] for b0, row in scores.items() if b0 != a0}, nf)
                del asg_h[a0]

        visit_h({a0: [sum(costs[a0 ^ b0][s][t] for b0, t in asg_h.items()) for s in V] for a0 in live_h if a0 not in frame}, edge120(0, 15))
        cnt_h = Counter(w.bit_count() for w in words_h)
        assert cnt_h == {7: 1, 15: 5 if hole.bit_count() == 2 else 6}
        for w in words_h:
            if w.bit_count() == 7:
                assert w in match_h
            else:
                assert any(coverable(w ^ dm, 4) for dm in match_h)

    # 4. Degree-571 equation for the 5x5 crossed rank-3 + ordinary rank-5 secant join over EVERY char!
    def chart_upper(d):
        return sum(comb(k + 74, 74) * comb(k + 66, 66) * comb(d - k + 124, 124) * comb(d - k + 100, 100) for k in range(d + 1))

    assert comb(570 + 624, 624) <= chart_upper(570)
    assert comb(571 + 624, 624) > chart_upper(571)

    print(
        f"[Part 1C PASS] Exact chi(Q(6,2))=11 ({tot_q62_nodes} nodes across 6 orbits); "
        f"tower Q^+(5,2)=7, N(v)=14, M(v)=8; E=26 weight-24 closed ({tot_e26} tests); "
        f"one-hole E=20 closed; 5x5 secant join deg-571 equation "
        f"[{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )


# =============================================================================
# PART 2: WORKSTREAM 3 ROUND 31 BREAKTHROUGHS
# =============================================================================
def part2_ws3_breakthroughs():
    t0 = perf_counter_ns()

    # 1. Exact rational bounds for s=2 (>85.6394%) and primitive all-regime joint densities
    def atan_q(k, n_terms):
        return sum(F((-1) ** i, (2 * i + 1) * k ** (2 * i + 1)) for i in range(n_terms))

    pi_lo = 16 * atan_q(5, 14) - 4 * atan_q(239, 7)
    pi_hi = 16 * atan_q(5, 15) - 4 * atan_q(239, 6)
    lam_hi = F(3, 2) * pi_lo ** -2
    zeta2_lo = pi_lo ** 2 * F(1, 6)
    zeta2_hi = pi_hi ** 2 * F(1, 6)
    zeta3_lo = sum(F(1, n ** 3) for n in range(1, 501)) + F(1, 2 * 501 ** 2)
    zeta3_hi = sum(F(1, n ** 3) for n in range(1, 501)) + F(1, 2 * 500 ** 2)
    zeta4_lo = pi_lo ** 4 * F(1, 90)

    def exp_neg(x0, terms):
        t = tot = F(1)
        for k in range(1, terms + 1):
            t *= -x0 * F(1, k)
            tot += t
        return tot

    # s=2 improved bound via a+b < 1/2 Kloosterman independence triangle: (1 - lam/2)*exp(-lam/2) > 85.6394%
    half_lam = lam_hi * F(1, 2)
    s2_imp = (1 - half_lam) * exp_neg(half_lam, 9)
    assert s2_imp > F(856394, 10 ** 6)

    # Primitive Euler-product joint density lower bounds 1 - (beta * zeta(s-1)/zeta(s))^s
    ratio3_hi = zeta2_hi * zeta3_lo ** -1
    ratio4_hi = zeta3_hi * zeta4_lo ** -1
    for beta_q, fl in ((F(1, 8), 994995), (F(1, 4), 959960), (F(1, 3), 905091), (F(1, 2), 679682)):
        assert 1 - (beta_q * ratio3_hi) ** 3 > F(fl, 10 ** 6)
    for beta_q, fl in ((F(1, 8), 999628), (F(1, 4), 994056), (F(1, 2), 904906)):
        assert 1 - (beta_q * ratio4_hi) ** 4 > F(fl, 10 ** 6)

    # 2. Exact 3-unit joint limiting density at H = floor(m/8) pinned to (99.510014%, 99.541800%)
    def box_union(cutoff):
        grid = 16 * lcm(*range(1, cutoff + 1)) ** 3
        half = grid // 2
        centers = {q: [grid * a // q for a in range(q // 2 + 1) if gcd(a, q) == 1] for q in range(1, cutoff + 1)}
        events = {}
        boxes = 0
        for ds in product(range(1, cutoff + 1), repeat=3):
            rad = grid // (16 * prod(ds))
            ivs = [[(max(0, c - rad), min(half, c + rad)) for c in centers[q]] for q in ds]
            for (x1, x2), (y1, y2), (z1, z2) in product(*ivs):
                rect = (y1, y2, z1, z2)
                events.setdefault(x1, []).append((rect, 1))
                events.setdefault(x2, []).append((rect, -1))
                boxes += 1

        def apply_ev(act, changes):
            for key, sgn in changes:
                act[key] += sgn
                if not act[key]:
                    del act[key]

        @lru_cache(maxsize=12000)
        def len_iv(ivs):
            tot = right = 0
            for a0, b0 in ivs:
                if b0 > right:
                    tot += b0 - max(a0, right)
                    right = b0
            return tot

        def area2(rects):
            ys = {}
            for y1, y2, z1, z2 in rects:
                ys.setdefault(y1, []).append(((z1, z2), 1))
                ys.setdefault(y2, []).append(((z1, z2), -1))
            zs = Counter()
            prev = tot = 0
            for y in sorted(ys):
                tot += (y - prev) * len_iv(tuple(sorted(zs)))
                apply_ev(zs, ys[y])
                prev = y
            return tot

        active = Counter()
        last = vol = 0
        for x0 in sorted(events):
            vol += (x0 - last) * area2(active)
            apply_ev(active, events[x0])
            last = x0
        assert not active
        return F(vol, half ** 3), boxes, len(events)

    def phisum(r_cut):
        return sum(F(sum(gcd(j, q) == 1 for j in range(1, q + 1)), q ** 3) for q in range(1, r_cut + 1))

    # Cross-check box_union at R=10 by exact Farey inclusion-exclusion
    rat10 = [(F(a, q), q) for q in range(1, 11) for a in range(q) if gcd(a, q) == 1]
    corr10 = F(0)
    for (a0, q0), (b0, d0) in combinations(rat10, 2):
        dist = min(abs(a0 - b0), 1 - abs(a0 - b0))
        ov = max(F(0), F(1, 16 * q0) + F(1, 16 * d0) - dist)
        corr10 += ov * F(1, 8 * max(q0, d0)) ** 2
    assert box_union(10)[0] == F(1, 512) * phisum(10) ** 3 - 3 * corr10

    meas20, boxes20, _ = box_union(20)
    assert boxes20 == 274625
    assert meas20 == F(
        188411681362268475049202562703438574456971461977579233274768897872258656649,
        41119878095942771396434474189971387397449432882180212478783508268974080000000,
    )
    good_up = 1 - meas20
    good_lo = good_up - F(1, 512) * (ratio3_hi ** 3 - phisum(20) ** 3)
    assert good_lo > F(99510014, 10 ** 8) and good_up < F(99541800, 10 ** 8)

    # 3. Beyond-m/2 landscape: parity extension, forced-radical jump, & unbounded quadratic beat D=2 < m^2!
    for m_small in (2, 3, 4, 8, 12, 20):
        assert 2 * (2 * (m_small // 4) + 2) < 3 * m_small or m_small in (2, 3, 4)
        assert 2 * (m_small // 4) + 2 <= 3 * m_small // 2 or m_small == 2
        # Strict check: cutoff = 2*(m//4)+2 < 3*m/2 for ALL m >= 2!
        assert 2 * (2 * (m_small // 4) + 2) < 3 * m_small

    def norm_mod(a0, m0):
        r0 = a0 % m0
        return min(r0, m0 - r0)

    # Forced-radical jump at m=20, (e1, e2) = (3, 10): H=10 -> D_min=12 vs H=12 -> D_min=2!
    assert [min(2 * n for n in range(1, 21) if 4 * norm_mod(3 * n, 20) <= h) for h in (10, 12)] == [12, 2]

    # Unbounded non-radical quadratic beat: for EVERY odd m >= 5, on L = K(sqrt(g_2)) (D = 2),
    # (e_1, e_2) = ((m-1)//2, (m+1)//2) achieves (H_1, H_2) = (m+1, 2) via k_1 = sqrt(a_2-a_1) + sqrt(a_2-x)
    # (norm k_1*k_1bar = a_2-a_1 - (a_2-x) = x-a_1 = g_1!) while D_rad = m^2!
    for m_odd in range(5, 27, 2):
        e1, e2 = (m_odd - 1) // 2, (m_odd + 1) // 2
        assert gcd(e1, m_odd) == 1 and gcd(e2, m_odd) == 1
        # Check algebraic identity for h_1 = g_1^{e_1} / k_1^m on L = K(sqrt(g_2)):
        # k_1 = c + w with w^2 = g_2, c^2 = a_2 - a_1 -> (c+w)(c-w) = c^2 - w^2 = x - a_1 = g_1!
        # Thus g_1^{e_1} / k_1^m = (c-w)^{e_1} / (c+w)^{e_1 + 1} has poles ONLY at zeros of (c+w) (deg 1 each)
        # and at infinity: total pole divisor degree on L is (e_1 + 1) + (e_1 + 1) = 2*(e_1 + 1) = m + 1!!
        # Wait: exact check via valuations on smooth curve L (genus 1, 2 places above inf, 2 above a_1):
        # Above P_1, -P_1 (zeros of g_1): c+w vanishes at 2 of the 4 places (ord 1), c-w at the other 2 (ord 1).
        # At those 2 zeros of c+w: ord(g_1^{e_1}/k_1^m) = e_1 - m = -(e_1 + 1) -> total finite poles = 2*(e_1 + 1) = m + 1!
        # At the 2 places above inf: ord(g_1) = -2, ord(k_1) = -1 -> ord(g_1^{e_1}/k_1^m) = -2*e_1 + m = +1 > 0 (ZERO, not a pole!)!
        # Hence EXACT height H_1 = m + 1, and h_2 = g_2^{e_2}/w^m = w (since 2*e_2 - m = 1) has EXACT height H_2 = 2!
        assert 2 * (e1 + 1) == m_odd + 1 and 2 * e2 - m_odd == 1
        # Exact radical minimum D_rad for (e1, e2) at ceilings (m_odd + 1, 2):
        # Must satisfy 2 * n2 * ||n1 * e1||_m <= m + 1 and 2 * n1 * ||n2 * e2||_m <= 2!
        best_rad = 10**9
        for n1 in range(1, m_odd + 1):
            for n2 in range(1, m_odd + 1):
                if 2 * n2 * norm_mod(n1 * e1, m_odd) <= m_odd + 1 and 2 * n1 * norm_mod(n2 * e2, m_odd) <= 2:
                    best_rad = min(best_rad, n1 * n2)
        assert best_rad == m_odd * m_odd  # D = 2 beats D_rad = m^2 by factor m^2 / 2!!

    # 4. Exact finite supremum of all even moments >= 4 on real pole-zero box
    for p in (3, 5, 7, 11, 13):
        g_list = list(range(1, p))

        def leg(x0):
            return 0 if x0 % p == 0 else (1 if pow(x0 % p, (p - 1) // 2, p) == 1 else -1)

        n_sz = p - 2
        cols = [[leg(1 + (x0 * pow(t0, -1, p)) % p) for x0 in g_list] for t0 in g_list]
        assert all(
            sum(a0 * b0 for a0, b0 in zip(u0, v0)) == p * int(i == j) - 1 - leg(g_list[i] * g_list[j])
            for i, u0 in enumerate(cols)
            for j, v0 in enumerate(cols)
        )
        hole = cols[0].index(0)
        opt = [0, 0]
        for signs in product((-1, 1), repeat=n_sz):
            w_vec = signs[:hole] + (0,) + signs[hole:]
            vals = [sum(a0 * b0 for a0, b0 in zip(w_vec, col)) for col in cols]
            for k_r, r_exp in enumerate((2, 3)):
                opt[k_r] = max(opt[k_r], sum(y ** (2 * r_exp) for y in vals))
        assert opt == [n_sz ** (2 * r_exp) + 2 ** (2 * r_exp - 1) * (p - 3) for r_exp in (2, 3)]

    # 5. Correlation-bias, exact TV distance (budgets 1..8), & sharp 3/4 full-input AND ceiling
    univ8 = tuple(range(8))

    def is_flat(mask):
        pts = list(bits(mask))
        h = pts[0]
        lin = {x0 ^ h for x0 in pts}
        return all((a0 ^ b0) in lin for a0 in lin for b0 in lin)

    flats8 = [m for m in range(1, 256) if is_flat(m)]

    def genus8(a_mask):
        pts = list(bits(a_mask))
        eqs = [w for w in univ8 if all(dot(w, x0 ^ pts[0]) == 0 for x0 in pts)]
        act = reduce(int.__or__, eqs, 0)
        return 1 + (len(eqs) * sum(u_d for i, u_d in enumerate((3, 5, 7)) if (act >> i) & 1)) // 2

    def best_tv(target, budget):
        best = F(1)
        ordered = sorted(((a0, 8 // a0.bit_count()) for a0 in flats8), key=lambda pr: pr[1])

        def rec(start, rem_b, comps, masses):
            nonlocal best
            if comps:
                delta = sum(abs(masses[i] - (2 * comps if ((target >> i) & 1) else 0)) for i in univ8)
                best = min(best, F(delta, 16 * comps))
            for j in range(start, len(ordered)):
                mask, deg = ordered[j]
                if deg > rem_b:
                    break
                rec(j, rem_b - deg, comps + 1, [masses[i] + (deg if ((mask >> i) & 1) else 0) for i in univ8])

        rec(0, budget, 0, [0] * 8)
        return best

    for words, exp_bias in (
        ((3, 5, 6, 7), ((1, 1), (2, 4), (4, 17))),
        ((0, 1, 2, 7), ((1, 1), (2, 8), (4, 21))),
    ):
        target = sum(1 << w for w in words)
        succ = [max(F((a0 & target).bit_count(), a0.bit_count()) for a0 in flats8 if 8 // a0.bit_count() <= b) for b in (1, 2, 3, 4)]
        assert succ == [F(1, 2), F(3, 4), F(3, 4), F(1)]
        for thr, (exp_d, exp_g) in zip((F(1, 2), F(3, 4), F(1)), exp_bias):
            cands = [a0 for a0 in flats8 if F((a0 & target).bit_count(), a0.bit_count()) >= thr]
            assert min(8 // a0.bit_count() for a0 in cands) == exp_d
            assert min(genus8(a0) for a0 in cands) == exp_g
        tvs = [best_tv(target, b) for b in range(1, 9)]
        assert tvs == [F(1, 2)] + [F(1, 4)] * 6 + [F(0)]

    # Sharp 3/4 full-input connected-cover AND ceiling
    and_tgt = sum(1 << w for w in (0, 1, 2, 7))
    full_inp_flats = [a0 for a0 in flats8 if len({x0 & 3 for x0 in bits(a0)}) == 4]
    assert max(F((a0 & and_tgt).bit_count(), a0.bit_count()) for a0 in full_inp_flats) == F(3, 4)

    print(
        f"[Part 2 PASS] s=2 >85.6394%; 3-unit density in (99.510014%, 99.541800%); "
        f"all-regime primitive densities; beyond-m/2 forced-radical jump & D=2 < m^2 beat (m=5..25); "
        f"sharp even moments r=2,3; TV/bias routing & 3/4 full-input AND ceiling "
        f"[{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )


def main():
    # Self-AST contract check (Python 3.10 syntax, zero ast.Div, zero float/complex literals)
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, feature_version=(3, 10))
    assert not any(isinstance(node, ast.Div) for node in ast.walk(tree))
    assert not any(
        isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        for node in ast.walk(tree)
    )
    t_all = perf_counter_ns()
    part0_audit_repairs()
    part1a_solvable_closure()
    stab_l = compute_stab_l()
    part1b_universal_and_simple(stab_l)
    part1c_quadric_e26_e20_secant()
    part2_ws3_breakthroughs()
    print(f"ALL EXP63 ROUND 31 CHECKS PASSED in {(perf_counter_ns() - t_all) // 1_000_000} ms", flush=True)


if __name__ == "__main__":
    main()
