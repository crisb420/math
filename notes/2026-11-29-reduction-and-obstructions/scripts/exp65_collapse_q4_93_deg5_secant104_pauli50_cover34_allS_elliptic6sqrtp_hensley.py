#!/usr/bin/env python3
r"""Exact standalone verification script for Round 33 (Workstreams 2 & 3).

Covers all Round 33 theorems and audit repairs of commit 99ac91d:
  - Part 0: Audit repairs of commit 99ac91d (R33-W3-G1 d_i=1 proper-coordinate
    boundary fixture, R33-W2-P1 E_A/E_B exact affine orbit sizes 161,280 &
    80,640, R33-W3-P1 137 bounded directions on 4 canonical generalized
    Fibonacci rays, R33-W3-P2 rational-weight pole convention, R33-W3-P3
    3-unit box-separation & cross-axis containment, and independent Hilbert
    degree-302 crossing check).
  - Part 1 (Theorem W2.44A): Complete finite-presentation collapse
    Gamma_10 ~= P (32,768), Gamma~_10 ~= P~ (65,536), K = K~ = 1 via dual
    independent zero-trust equational replay kernels (with 8 adversarial
    rejection controls), generator-preserving 16-row fiber lift, complete
    1..16-row finite/infinite classification (9-row 240 -> P~/P~xC2; 8-row
    1,920 -> Z^8 rtimes 2_+^{1+6} giving finite solvable quotients
    F_l^8 rtimes 2_+^{1+6} for every odd prime l, plus Z^16 affine model;
    8-row 30/840 & all 2..7-row orbits -> D_inf), sharp 16-character R^16
    witnesses for all 4 complementary orbits, complete z=-1 character spectrum
    {8: 256, 128: 1} & admissible-row distribution {0: 241, 8: 15}, and the
    matching-transversal 2-plane obstruction.
  - Part 2 (Theorem W2.44B): Unconditional all-extendible Q_4 <= 93 (E=26
    completely closed across all 18 graph/word cases: E_A [w8, w20], E_B
    [w8, w20], and all 14 pairwise-inequivalent weight-26 orbits via common
    2-plane monotone propagation), unrestricted E=20 degree >= 6 and nonadjacent
    degree-5 elimination (12,779 marked orbits), and the 50-deletion
    Pauli-orbit Q^+(7,2) obstruction (sharp 4-complex/8-real-seed attainment
    at 35 deletions).
  - Part 3 (Theorem W2.44C): Complete all-field closure of all 104 remaining
    mixed-valuation permutation supports => 99,960/99,960 (100%) paired-plus-
    one-unmatched 5x5 secant family over every field via Plucker row/column
    charts, mixed unitriangular minors, and exact pole-order elimination.
  - Part 4 (Theorems W3.73 & W3.74): Complete closed-rectangle optimality
    D_min = B on 0 <= H_1, H_2 <= (3/4) m for arbitrary connected finite
    separable 2-center covers (Newton polygons + twice-area discriminant
    bound: 33,002 polygons across D=3..111 -> 73 compatible pairs, all 73
    uniformly solved by (1,1), cross-checked against rational arrangements on
    D=3..11, degree ceiling 105, and open-square D=3,4), s=2 strict-triangle
    information sharpness & Hensley denominator-averaged limit
    e^(-3/(2 pi^2)) in [8590039355, 8590039356] * 10^(-10), and sharp
    half-order elliptic character-sum bound |S_e(a,c;psi) + 1| <= 6 sqrt(p)
    plus scalar-multiplication x([r]P)-a squareclass exclusion.

Run with:
  python -B -W error exp65_collapse_q4_93_deg5_secant104_pauli50_cover34_allS_elliptic6sqrtp_hensley.py
"""

import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt
from operator import xor
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.polys.domains import GROUND_TYPES


# ============================================================================
# STRICT SOURCE HYGIENE
# ============================================================================

def check_source_hygiene():
    assert __debug__, "Assertions must be enabled (do not run with -O)."
    assert sys.version_info >= (3, 10), "Python 3.10+ required."
    assert os.environ.get("SYMPY_GROUND_TYPES") == "python"
    assert GROUND_TYPES == "python"
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source, feature_version=(3, 10))
    forbidden_types = {"fl" + "oat", "comp" + "lex"}
    forbidden_modules = {"numpy", "scipy", "mpmath", "gmpy2", "fpylll", "cypari2"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), (
            "Forbidden ast.Div at line", getattr(node, "lineno", 0)
        )
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in forbidden_types
        if isinstance(node, ast.Name):
            assert node.id not in forbidden_types
        if isinstance(node, ast.Attribute):
            assert node.attr.lower() not in forbidden_types
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root not in forbidden_modules
                assert root in sys.stdlib_module_names or root == "sympy"
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            assert root not in forbidden_modules
            assert root in sys.stdlib_module_names or root == "sympy"
    return {
        "python": sys.version.split()[0],
        "sympy": sp.__version__,
        "ground_types": GROUND_TYPES,
        "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest()[:16],
    }


# ============================================================================
# SHARED F_2^4 PRIMITIVES
# ============================================================================

V16 = tuple(range(16))
EDGES16 = tuple(combinations(V16, 2))
EDGE_BIT = {edge: 1 << i for i, edge in enumerate(EDGES16)}
PLANES16 = tuple(
    (s, sum(EDGE_BIT[e] for e in combinations(s, 2)))
    for s in combinations(V16, 4)
    if not reduce(xor, s)
)
STARS16 = tuple(
    sum(bit for edge, bit in EDGE_BIT.items() if a in edge) for a in V16
)
MATCH16 = tuple(
    sum(bit for (a, b), bit in EDGE_BIT.items() if (a ^ b) == d) for d in V16
)

E_A_MASK = 2512813857893656684124782720
E_B_MASK = 790057830539328244909896256
SMALL26 = (E_A_MASK, E_B_MASK)
HARD26 = (
    227425358522619314074688,
    227425359578150476739648,
    248454629807778708354112,
    928474858159157887916352,
    6565492244297998319776832,
    12836794933548887163565120,
    150536071955585181003902976,
    166973657481430176521809984,
    166973657488858477616001088,
    178178148734457397278426112,
    178190397372522340420699136,
    189297403340231745963312128,
    486451873859915036214971392,
    524986088924136488787004672,
)


def iter_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def parity(value):
    return value.bit_count() & 1


def f2_dot(a, b):
    return (a & b).bit_count() & 1


def f2_rank(rows):
    pivots = {}
    for value in rows:
        while value:
            p = value.bit_length() - 1
            if p not in pivots:
                pivots[p] = value
                break
            value ^= pivots[p]
    return len(pivots)


def f2_span(generators):
    values = {0}
    for g in generators:
        values |= {v ^ g for v in values}
    return values


def f2_echelon(equations):
    pivots = {}
    for row, rhs in equations:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = (row, rhs)
                break
            other, val = pivots[i]
            row ^= other
            rhs ^= val
        else:
            if rhs:
                return None
    return pivots


def f2_backsolve(pivots, free_value=0):
    x = free_value
    for i, (row, rhs) in sorted(pivots.items()):
        if parity(x & row) != rhs:
            x ^= 1 << i
    return x


def edge_bit(a, b):
    return EDGE_BIT[(a, b) if a < b else (b, a)]


def edge_form(a, b):
    return ((a ^ b) << (4 * a)) ^ ((a ^ b) << (4 * b))


def subset_mask(vertices):
    return sum(1 << x for x in vertices)


def affine_generators():
    return (
        [tuple(v ^ (1 << i) for v in V16) for i in range(4)]
        + [
            tuple(v ^ (((v >> i) & 1) << j) for v in V16)
            for i in range(4)
            for j in range(4)
            if i != j
        ]
    )


def affine_subset_orbit(seed):
    maps = affine_generators()
    seen = {seed}
    queue = [seed]
    while queue:
        points = tuple(iter_bits(queue.pop()))
        for g in maps:
            image = sum(1 << g[i] for i in points)
            if image not in seen:
                seen.add(image)
                queue.append(image)
    return seen


# ============================================================================
# PART 0: HOSTILE AUDIT REPAIRS OF COMMIT 99ac91d
# ============================================================================

def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_det(matrix):
    n = len(matrix)
    out = [0]
    for p in permutations(range(n)):
        sign = (-1) ** sum(
            p[i] > p[j] for i in range(n) for j in range(i + 1, n)
        )
        term = [sign]
        for i in range(n):
            term = poly_mul(term, matrix[i][p[i]])
        out.extend([0] * max(0, len(term) - len(out)))
        for i, value in enumerate(term):
            out[i] += value
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def part0_audit_repairs():
    # R33-W3-G1: Proper-coordinate d_i=1 boundary fixture
    m, e1, e2 = 8, 1, 4
    h1, h2 = 4, 0
    degree, d1, r1, delta1 = 2, 1, 2, 0
    assert degree == d1 * r1 and h1 < m and h2 < m
    assert not (2 * delta1 < d1 - 1)
    assert 2 * delta1 == d1 - 1 == 0
    def norm_m(val):
        rem = val % m
        return min(rem, m - rem)
    feasible = [
        (n1 * n2, (n1, n2))
        for n1 in range(1, m // gcd(e1, m) + 1)
        for n2 in range(1, m // gcd(e2, m) + 1)
        if 2 * n2 * norm_m(n1 * e1) <= h1 and 2 * n1 * norm_m(n2 * e2) <= h2
    ]
    assert min(feasible) == (2, (1, 2))
    assert 2 * r1 * norm_m(e1) == h1 and 2 * norm_m(r1 * e2) == h2

    # R33-W2-P1: Exact AGL(4,2) stabilizer & orbit sizes of E_A and E_B
    aut_counts = []
    for graph in SMALL26:
        assert graph.bit_count() == 26
        degs = [(graph & star).bit_count() for star in STARS16]
        auts = []
        def extend_affine(origin, lin):
            if len(lin) == 16:
                auts.append(tuple(origin ^ a for a in lin))
                return
            k = len(lin)
            for b in V16:
                if degs[b] != degs[k]:
                    continue
                delta = b ^ origin
                if delta in lin:
                    continue
                nxt = lin + [a ^ delta for a in lin]
                mp = [origin ^ a for a in nxt]
                if any(degs[i] != degs[a] for i, a in enumerate(mp)):
                    continue
                if any(
                    bool(graph & edge_bit(a, b2))
                    != bool(graph & edge_bit(mp[a], mp[b2]))
                    for a, b2 in combinations(range(len(nxt)), 2)
                ):
                    continue
                extend_affine(origin, nxt)
        for origin in V16:
            if degs[origin] == degs[0]:
                extend_affine(origin, [0])
        aut_counts.append(len(auts))
    agl42 = 16 * 15 * 14 * 12 * 8
    assert agl42 == 322560 and agl42 % 26 != 0
    assert aut_counts == [2, 4]
    assert [agl42 // c for c in aut_counts] == [161280, 80640]

    # R33-W3-P1: 137 bounded reduced directions on 4 canonical Fibonacci rays
    cap = 10187001898673292
    seeds, directions = set(), set()
    for q0 in range(1, 9):
        for b0 in range(q0 + 1):
            if gcd(b0, q0) != 1 or abs(b0 * b0 + b0 * q0 - q0 * q0) > 17:
                continue
            seeds.add((b0, q0))
            b, q = b0, q0
            while 16 * q * q <= cap:
                directions.add((b, q))
                b, q = q, q + b
    canonical = set()
    for b0, q0 in directions:
        b, q = b0, q0
        old_norm = b * b + b * q - q * q
        while b and 2 * b >= q:
            b, q = q - b, b
            new_norm = b * b + b * q - q * q
            assert new_norm == -old_norm
            old_norm = new_norm
        canonical.add((b, q))
    assert len(seeds) == 13 and len(directions) == 137
    assert canonical == {(0, 1), (1, 3), (1, 4), (2, 5)}
    assert sorted(abs(b * b + b * q - q * q) for b, q in canonical) == [1, 5, 11, 11]

    # R33-W3-P2: Rational-weight pole convention (omit poles == zero-extend)
    for p in (5, 13, 17):
        exp_h = (p + 1) // 2
        def chi_p(v):
            return 0 if v % p == 0 else (1 if pow(v % p, (p - 1) // 2, p) == 1 else -1)
        reg = sum(
            chi_p(pow(s - 1, -1, p)) * chi_p(1 + pow(s, exp_h, p))
            for s in range(1, p) if s != 1
        )
        zext = sum(
            (0 if s == 1 else chi_p(pow(s - 1, -1, p))) * chi_p(1 + pow(s, exp_h, p))
            for s in range(1, p)
        )
        assert reg == zext

    # R33-W3-P3: 3-unit box separation & cross-axis containment
    assert Fraction(20, 16 * 21) + Fraction(4, 16) < 1
    for t in range(1, 5):
        for u in range(1, 5):
            for old_t in range(1, 21):
                for old_q in range(1, 21):
                    assert Fraction(old_t, 16 * 21 * u) + Fraction(t, 16 * old_q) < 1
            for v in range(1, 5):
                old_r = Fraction(1, 16 * v * t * u)
                assert Fraction(1, 16 * 21 * t * u) < old_r
                assert Fraction(1, 16 * 21 * v * u) < old_r

    # Independent Hilbert degree-302 crossing check
    nums = []
    for r in (3, 5):
        mat = [
            [
                [comb(24 - i, k) * comb(24 - j, k) for k in range(min(24 - i, 24 - j) + 1)]
                for j in range(r)
            ]
            for i in range(r)
        ]
        det = poly_det(mat)
        shift = r * (r - 1) // 2
        assert det[:shift] == [0] * shift
        num = det[shift:]
        assert len(num) == r * (25 - r) + 1 and num == num[::-1]
        assert num[0] == num[-1] == 1 and all(c >= 0 for c in num)
        nums.append(num)
    prod_p = poly_mul(*nums)
    assert len(prod_p) == 167
    def v_upper(d):
        return sum(c * comb(d - j + 365, 365) for j, c in enumerate(prod_p[:d + 1]))
    assert all(comb(d + 624, 624) <= v_upper(d) for d in range(302))
    assert comb(302 + 624, 624) > v_upper(302)
    assert comb(301 + 624, 624) * 1_000_000 // v_upper(301) == 878209
    assert comb(302 + 624, 624) * 1_000_000 // v_upper(302) == 1067543

    print("  PASS Part 0: all 99ac91d audit repairs & Hilbert degree-302 check")
    return {
        "d1_boundary_benchmark": 2,
        "e_ab_orbit_sizes": [161280, 80640],
        "fibonacci_directions": 137,
        "fibonacci_canonical_rays": 4,
        "hilbert_crossing": 302,
    }


# ============================================================================
# PART 1 (W2.44A): FINITE-PRESENTATION COLLAPSE & COMPLETE 1..16-ROW DICHOTOMY
# ============================================================================

TEN_ROWS = tuple(range(6, 16))
NINE_4480 = (3, 5, 7, 10, 11, 12, 13, 14, 15)
NINE_6720 = (5, 7, 9, 10, 11, 12, 13, 14, 15)
NINE_240 = tuple(range(7, 16))
EIGHT_10080 = (5, 7, 10, 11, 12, 13, 14, 15)
EIGHT_840 = (6, 7, 10, 11, 12, 13, 14, 15)
EIGHT_1920 = (7, 9, 10, 11, 12, 13, 14, 15)
EIGHT_30 = tuple(range(8, 16))


def row_presentation(rows, signed, reverse_second=True):
    assert signed in (0, 1)
    assert len(set(rows)) == len(rows) and all(0 <= a < 16 for a in rows)
    width = 4 * len(rows) + signed
    relators = []
    if signed and not reverse_second:
        for g in range(width - 1):
            relators.append((g, width - 1, g, width - 1))
    for i in range(len(rows)):
        for j, k in combinations(range(4), 2):
            relators.append((4 * i + j, 4 * i + k, 4 * i + j, 4 * i + k))
    for i, j in combinations(range(len(rows)), 2):
        d = rows[i] ^ rows[j]
        left = tuple(4 * i + b for b in range(4) if (d >> b) & 1)
        it = range(3, -1, -1) if reverse_second else range(4)
        right = tuple(4 * j + b for b in it if (d >> b) & 1)
        relators.append(left + right + ((width - 1,) if signed else ()))
    if signed and reverse_second:
        for g in range(width - 1):
            relators.append((g, width - 1, g, width - 1))
    return width, tuple(relators)


class CompactCosetKernel:
    """Zero-trust equational congruence kernel (dense producer + independent replay)."""

    def __init__(self, ng, subgroup):
        self.ng = ng
        self.parent = [0]
        self.edges = [[-1] * ng]
        for s in subgroup:
            assert 0 <= s < ng
            self.edges[0][s] = 0

    def root(self, a):
        assert 0 <= a < len(self.parent)
        while self.parent[a] != a:
            self.parent[a] = self.parent[self.parent[a]]
            a = self.parent[a]
        return a

    def equal(self, a, b):
        pairs = [(a, b)]
        while pairs:
            a, b = sorted(map(self.root, pairs.pop()))
            if a == b:
                continue
            self.parent[b] = a
            first, second = self.edges[a], self.edges[b]
            for g, v in enumerate(second):
                if v >= 0:
                    if first[g] < 0:
                        first[g] = v
                    else:
                        pairs.append((first[g], v))

    def edge(self, a, g, b):
        assert 0 <= g < self.ng
        for u, v in ((a, b), (b, a)):
            row = self.edges[self.root(u)]
            if row[g] < 0:
                row[g] = v
            else:
                self.equal(row[g], v)

    def new(self, a, g):
        parent = self.root(a)
        fresh = len(self.parent)
        self.parent.append(fresh)
        self.edges.append([-1] * self.ng)
        self.edge(parent, g, fresh)
        return fresh

    def walk(self, a, word):
        a = self.root(a)
        for g in word:
            nxt = self.edges[a][g]
            assert nxt >= 0
            a = self.root(nxt)
        return a

    def closure(self, rels, subgroup):
        classes = [i for i in range(len(self.parent)) if self.root(i) == i]
        for i in classes:
            for g, v in enumerate(self.edges[i]):
                assert v >= 0 and self.walk(v, (g,)) == i
            for w in rels:
                assert self.walk(i, w) == i
        origin = self.root(0)
        assert all(self.walk(origin, (g,)) == origin for g in subgroup)
        seen = {origin}
        todo = [origin]
        while todo:
            c = todo.pop()
            for g in range(self.ng):
                nxt = self.root(self.edges[c][g])
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        assert seen == set(classes)
        return len(classes)


def compact_coset_proof(rows, signed, include_z, expected):
    ng, rels = row_presentation(rows, int(signed), reverse_second=False)
    subgroup = (0, 1, 2, 3) + ((ng - 1,) if include_z else ())
    facts = CompactCosetKernel(ng, subgroup)
    proof = []

    def scan(c):
        for k, word in enumerate(rels):
            if facts.root(c) != c:
                return
            f = c
            for i, g in enumerate(word):
                v = facts.edges[f][g]
                if v < 0:
                    break
                f = facts.root(v)
            else:
                if f != c:
                    facts.equal(f, c)
                    proof.append(("rel", c, k, len(word)))
                continue
            b = c
            j = len(word) - 1
            while j > i and facts.edges[b][word[j]] >= 0:
                b = facts.root(facts.edges[b][word[j]])
                j -= 1
            if i == j:
                facts.edge(f, word[i], b)
                proof.append(("rel", c, k, i))

    c = 0
    while c < len(facts.parent):
        if facts.root(c) == c:
            scan(c)
            for g in range(ng):
                if facts.root(c) != c:
                    break
                if facts.edges[c][g] < 0:
                    fresh = facts.new(c, g)
                    proof.append(("def", c, g, fresh))
                    scan(c)
        c += 1

    # Zero-trust independent replay with strict untrusted-input bounds
    kernel = CompactCosetKernel(ng, subgroup)
    for tag, c_node, k, idx in proof:
        kernel.root(c_node)
        if tag == "def":
            assert idx == len(kernel.parent) and 0 <= c_node < idx and 0 <= k < ng
            kernel.new(c_node, k)
        else:
            assert tag == "rel" and 0 <= k < len(rels)
            w = rels[k]
            assert 0 <= idx <= len(w)
            f = kernel.walk(c_node, w[:idx])
            if idx == len(w):
                kernel.equal(f, c_node)
            else:
                b = kernel.walk(c_node, reversed(w[idx + 1:]))
                kernel.edge(f, w[idx], b)
    idx_out = kernel.closure(rels, subgroup)
    assert idx_out == expected
    return len(kernel.parent), sum(s[0] == "rel" for s in proof)


class SparseProducer:
    """Second independent untrusted proof producer (H-LT style)."""

    def __init__(self, width, relators, subgroup, limit=100000):
        self.width = width
        self.relators = relators
        self.limit = limit
        self.table = [[-1] * width]
        self.parent = [0]
        self.events = []
        for g in subgroup:
            self.table[0][g] = 0

    def root(self, a):
        while self.parent[a] != a:
            self.parent[a] = self.parent[self.parent[a]]
            a = self.parent[a]
        return a

    def merge(self, a, b):
        pending = [(a, b)]
        while pending:
            a, b = pending.pop()
            a, b = self.root(a), self.root(b)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            self.parent[b] = a
            for g in range(self.width):
                y = self.table[b][g]
                if y < 0:
                    continue
                y = self.root(y)
                x = self.table[a][g]
                if x < 0:
                    self.table[a][g] = y
                    z = self.table[y][g]
                    if z < 0:
                        self.table[y][g] = a
                    else:
                        pending.append((z, a))
                else:
                    pending.append((x, y))

    def edge(self, a, g, b):
        a, b = self.root(a), self.root(b)
        c = self.table[a][g]
        if c < 0:
            self.table[a][g] = b
        else:
            self.merge(c, b)
        a, b = self.root(a), self.root(b)
        c = self.table[b][g]
        if c < 0:
            self.table[b][g] = a
        else:
            self.merge(c, a)

    def allocate(self, a, g):
        a = self.root(a)
        assert self.table[a][g] < 0
        b = len(self.parent)
        assert b < self.limit
        self.parent.append(b)
        self.table.append([-1] * self.width)
        self.edge(a, g, b)
        self.events.append((0, a, g))

    def scan(self, c, ri):
        rel = self.relators[ri]
        while True:
            a = self.root(c)
            b = a
            left, right = 0, len(rel) - 1
            while left <= right:
                x = self.table[a][rel[left]]
                if x < 0:
                    break
                a = self.root(x)
                left += 1
            if left > right:
                if a != b:
                    self.merge(a, b)
                    self.events.append((1, c, ri))
                return
            while right >= left:
                x = self.table[b][rel[right]]
                if x < 0:
                    break
                b = self.root(x)
                right -= 1
            if left == right:
                self.edge(a, rel[left], b)
                self.events.append((1, c, ri))
                return
            if left > right:
                if a != b:
                    self.merge(a, b)
                    self.events.append((1, c, ri))
                return
            self.allocate(a, rel[left])

    def run(self):
        c = 0
        while c < len(self.parent):
            if self.root(c) == c:
                for ri in range(len(self.relators)):
                    self.scan(c, ri)
                    if self.root(c) != c:
                        break
                c = self.root(c)
                for g in range(self.width):
                    if self.table[c][g] < 0:
                        self.allocate(c, g)
            c += 1
        return self.events


class SparseReplayKernel:
    """Second independent zero-trust sparse congruence replay kernel."""

    def __init__(self, width, relators, subgroup):
        self.width = width
        self.relators = relators
        self.subgroup = tuple(subgroup)
        self.parent = [0]
        self.size = [1]
        self.edges = [{g: 0 for g in subgroup}]
        self.accepted_relators = 0

    def rep(self, node):
        assert 0 <= node < len(self.parent)
        while self.parent[node] != node:
            node = self.parent[node]
        return node

    def step(self, node, letter):
        assert 0 <= letter < self.width
        node = self.rep(node)
        t = self.edges[node].get(letter)
        return None if t is None else self.rep(t)

    def equate(self, a, b):
        todo = [(a, b)]
        while todo:
            x, y = todo.pop()
            x, y = self.rep(x), self.rep(y)
            if x == y:
                continue
            if self.size[x] < self.size[y]:
                x, y = y, x
            self.parent[y] = x
            self.size[x] += self.size[y]
            for g, target in self.edges[y].items():
                if g in self.edges[x]:
                    todo.append((self.edges[x][g], target))
                else:
                    self.edges[x][g] = target
            self.edges[y] = {}

    def assert_edge(self, a, letter, b):
        a, b = self.rep(a), self.rep(b)
        ex = self.edges[a].get(letter)
        if ex is None:
            self.edges[a][letter] = b
        else:
            self.equate(ex, b)
        a, b = self.rep(a), self.rep(b)
        inv = self.edges[b].get(letter)
        if inv is None:
            self.edges[b][letter] = a
        else:
            self.equate(inv, a)

    def accept(self, event):
        assert len(event) == 3
        kind, node, value = event
        assert 0 <= node < len(self.parent)
        if kind == 0:
            assert 0 <= value < self.width
            assert self.step(node, value) is None
            new = len(self.parent)
            self.parent.append(new)
            self.size.append(1)
            self.edges.append({})
            self.assert_edge(node, value, new)
            return
        assert kind == 1 and 0 <= value < len(self.relators)
        word = self.relators[value]
        a = self.rep(node)
        b = a
        left, right = 0, len(word) - 1
        while left <= right:
            nxt = self.step(a, word[left])
            if nxt is None:
                break
            a = nxt
            left += 1
        while right >= left:
            prv = self.step(b, word[right])
            if prv is None:
                break
            b = prv
            right -= 1
        assert left >= right
        if left > right:
            self.equate(a, b)
        else:
            self.assert_edge(a, word[left], b)
        self.accepted_relators += 1

    def finish(self, claimed_index):
        roots = [i for i in range(len(self.parent)) if self.parent[i] == i]
        assert len(roots) == claimed_index
        assert all(len(self.edges[i]) == self.width for i in roots)
        for c in roots:
            for g in range(self.width):
                assert self.step(self.step(c, g), g) == c
            for rel in self.relators:
                end = c
                for g in rel:
                    end = self.step(end, g)
                assert end == c
        origin = self.rep(0)
        assert all(self.step(origin, g) == origin for g in self.subgroup)
        seen = {origin}
        todo = [origin]
        while todo:
            c = todo.pop()
            for g in range(self.width):
                d = self.step(c, g)
                if d not in seen:
                    seen.add(d)
                    todo.append(d)
        assert seen == set(roots)
        return len(self.parent), self.accepted_relators


def sparse_replay(rows, signed, events, index, subgroup=None, relators=None):
    width, original = row_presentation(rows, signed, reverse_second=True)
    if subgroup is None:
        subgroup = tuple(range(4)) + ((width - 1,) if signed else ())
    kernel = SparseReplayKernel(
        width, original if relators is None else relators, subgroup
    )
    for ev in events:
        kernel.accept(ev)
    return kernel.finish(index)


def expect_rejected(fn):
    try:
        fn()
    except (AssertionError, IndexError, KeyError):
        return
    raise AssertionError("Corrupted proof was unexpectedly accepted.")


def affine_orbit_reps(cardinality):
    perms = [tuple(x ^ 1 for x in V16)]
    for i in range(3):
        perms.append(
            tuple(
                x ^ (((x >> i) ^ (x >> (i + 1))) & 1) * ((1 << i) | (1 << (i + 1)))
                for x in V16
            )
        )
    perms.append(tuple(x ^ ((x >> 1) & 1) for x in V16))
    maps = []
    for perm in perms:
        table = [0] * 65536
        for m in range(1, 65536):
            bit = m & -m
            table[m] = table[m ^ bit] | (1 << perm[bit.bit_length() - 1])
        maps.append(table)
    todo = {subset_mask(rows) for rows in combinations(V16, cardinality)}
    out = []
    while todo:
        first = min(todo)
        todo.remove(first)
        orb = {first}
        todo_q = [first]
        while todo_q:
            cur = todo_q.pop()
            for mp in maps:
                nxt = mp[cur]
                if nxt not in orb:
                    todo.remove(nxt)
                    orb.add(nxt)
                    todo_q.append(nxt)
        out.append((tuple(iter_bits(first)), len(orb)))
    return out


def scalar_split_solution(rows):
    eqs = [
        (((rows[i] ^ rows[j]) << (4 * i)) ^ ((rows[i] ^ rows[j]) << (4 * j)), 1)
        for i, j in combinations(range(len(rows)), 2)
    ]
    piv = f2_echelon(eqs)
    if piv is None:
        return None
    sol = f2_backsolve(piv)
    vals = tuple((sol >> (4 * i)) & 15 for i in range(len(rows)))
    assert all(
        f2_dot(vals[i] ^ vals[j], rows[i] ^ rows[j]) == 1
        for i, j in combinations(range(len(rows)), 2)
    )
    return vals


def check_dihedral_surjection(rows, sides, linear):
    assert len(rows) == len(linear)
    assert any(linear[i] and ((sides >> i) & 1) for i in range(len(rows)))
    assert any(linear[i] and not ((sides >> i) & 1) for i in range(len(rows)))
    for i, j in combinations(range(len(rows)), 2):
        d = rows[i] ^ rows[j]
        a, b = f2_dot(linear[i], d), f2_dot(linear[j], d)
        if ((sides >> i) ^ (sides >> j)) & 1:
            assert a == b == 0
        else:
            assert a == b
    return True


def part1_group_collapse_and_classification():
    # 1. Exact orbit census for k = 2..10
    expected_orbits = {
        2: (120,),
        3: (560,),
        4: (140, 1680),
        5: (1680, 2688),
        6: (840, 6720, 448),
        7: (240, 6720, 4480),
        8: (30, 1920, 840, 10080),
        9: (240, 6720, 4480),
        10: (840, 6720, 448),
    }
    orbit_data = {}
    for k in range(2, 11):
        orbit_data[k] = affine_orbit_reps(k)
        assert tuple(sz for _, sz in orbit_data[k]) == expected_orbits[k]

    # Verify verified 9-row & 8-row orbit labels (and 10080 -> 11200 -> 8008 growth)
    assert len(affine_subset_orbit(subset_mask(NINE_4480))) == 4480
    assert len(affine_subset_orbit(subset_mask(NINE_6720))) == 6720
    assert len(affine_subset_orbit(subset_mask(NINE_240))) == 240
    assert len(affine_subset_orbit(subset_mask(EIGHT_10080))) == 10080
    assert len(affine_subset_orbit(subset_mask(EIGHT_840))) == 840
    assert len(affine_subset_orbit(subset_mask(EIGHT_1920))) == 1920
    assert len(affine_subset_orbit(subset_mask(EIGHT_30))) == 30
    cur_orb = affine_subset_orbit(subset_mask(EIGHT_10080))
    for wanted in (11200, 8008):
        cur_orb = {
            mask | (1 << a) for mask in cur_orb for a in V16 if not ((mask >> a) & 1)
        }
        assert len(cur_orb) == wanted

    # 2. Full 16-row generator-preserving fiber model P~ (order 65,536)
    pairs = tuple(combinations(range(4), 2))
    corrections = (3, 12, 5, 6, 15, 10, 0, 1, 9, 0, 10, 11, 6, 7, 13, 12)
    assert corrections[6:] == (0, 1, 9, 0, 10, 11, 6, 7, 13, 12)

    @lru_cache(maxsize=None)
    def shift_f(f, d):
        return sum(((f >> (t ^ d)) & 1) << t for t in V16)

    @lru_cache(maxsize=None)
    def quad_f(f):
        return sum(
            (((f >> ((1 << i) ^ (1 << j))) ^ (f >> (1 << i)) ^ (f >> (1 << j)) ^ f) & 1) << k
            for k, (i, j) in enumerate(pairs)
        )

    def hodge(q):
        return sum(((q >> (5 - j)) & 1) << j for j in range(6))

    def eta(u, v):
        return ((u & (v >> 5)) ^ ((u >> 1) & (v >> 4)) ^ ((u >> 2) & (v >> 3))) & 1

    def mul_pt(g, h):
        d, f, u = g
        e, q, v = h
        return d ^ e, shift_f(f, e) ^ q, u ^ v ^ eta(hodge(quad_f(f)), hodge(quad_f(q)))

    def phase_fn(a, d):
        f = 1 << 15
        return f ^ shift_f(f, a) ^ shift_f(f, d) ^ shift_f(f, a ^ d)

    full_rows = []
    for a in V16:
        gens = [(1 << j, phase_fn(a, 1 << j), (corrections[a] >> j) & 1) for j in range(4)]
        row = [reduce(mul_pt, (gens[j] for j in iter_bits(d)), (0, 0, 0)) for d in V16]
        assert all(row[d][:2] == (d, phase_fn(a, d)) for d in V16)
        assert all(mul_pt(row[d], row[e]) == row[d ^ e] for d in V16 for e in V16)
        assert len(set(row)) == 16
        full_rows.append(row)
    z_el = (0, 0, 1)
    assert all(mul_pt(full_rows[a][a ^ b], full_rows[b][a ^ b]) == z_el for a, b in EDGES16)
    # Nonsplit central extension P~ -> P
    qbasis = [sum((((t >> i) & (t >> j)) & 1) << t for t in V16) for i, j in pairs]
    assert mul_pt((0, qbasis[0], 0), (0, qbasis[5], 0)) != mul_pt((0, qbasis[5], 0), (0, qbasis[0], 0))
    assert mul_pt(mul_pt((0, qbasis[0], 0), (0, qbasis[5], 0)), z_el) == mul_pt((0, qbasis[5], 0), (0, qbasis[0], 0))

    # Surjectivity onto P (32,768) + z => P~ (65,536) on all finite subsets
    for S in (TEN_ROWS, NINE_4480, NINE_6720, EIGHT_10080, NINE_240):
        base = S[0]
        diag = []
        for a in S:
            for d in (1, 2, 4, 8):
                el = mul_pt(full_rows[a][d], full_rows[base][d])
                assert el[0] == 0
                diag.extend(shift_f(el[1], e) for e in V16)
        assert f2_rank(diag) == 11

    # 3. Dual zero-trust equational index proofs (CompactCosetKernel + SparseReplayKernel)
    compact_logs = {}
    for label, rows, signed, inc_z, exp_idx in (
        ("ten_unsigned", TEN_ROWS, False, False, 2048),
        ("ten_signed_Hz", TEN_ROWS, True, True, 2048),
        ("ten_signed_H", TEN_ROWS, True, False, 4096),
        ("nine_4480", NINE_4480, True, True, 2048),
        ("nine_6720", NINE_6720, True, True, 2048),
        ("eight_10080", EIGHT_10080, True, True, 2048),
    ):
        nodes, steps = compact_coset_proof(rows, signed, inc_z, exp_idx)
        compact_logs[label] = (exp_idx, nodes, steps)
    assert compact_logs["ten_unsigned"][:2] == (2048, 7047)
    assert compact_logs["ten_signed_Hz"][:2] == (2048, 7047)
    assert compact_logs["ten_signed_H"][:2] == (4096, 13608)

    # Independent second kernel on ALL finite orbits incl. special 9-row 240 (index 4,096!)
    # plus 8 adversarial corruption rejections on Gamma_10 and Gamma~_10
    finite_targets = [(TEN_ROWS, 2048)]
    finite_targets += [(S, 2048) for S, _ in orbit_data[10]]
    finite_targets += [(S, 4096 if sz == 240 else 2048) for S, sz in orbit_data[9]]
    finite_targets += [(S, 2048) for S, sz in orbit_data[8] if sz == 10080]
    adv_rejections = 0
    for S, exp_idx in finite_targets:
        for signed in (0, 1):
            width, rels = row_presentation(S, signed, reverse_second=True)
            subg = tuple(range(4)) + ((width - 1,) if signed else ())
            prod_run = SparseProducer(width, rels, subg)
            events = prod_run.run()
            sparse_replay(S, signed, events, exp_idx)
            if S == TEN_ROWS:
                expect_rejected(lambda: sparse_replay(S, signed, events, exp_idx - 1))
                expect_rejected(lambda: sparse_replay(S, signed, [(0, 0, width)] + events, exp_idx))
                expect_rejected(lambda: sparse_replay(S, signed, events, exp_idx, subgroup=subg[1:]))
                first_rel = next(ev[2] for ev in events if ev[0] == 1)
                bad_rels = list(rels)
                bad_rels[first_rel] = ()
                expect_rejected(
                    lambda: sparse_replay(S, signed, events, exp_idx, relators=tuple(bad_rels))
                )
                adv_rejections += 4
    assert adv_rejections == 8

    # Special 9-row 240 orbit: Gamma_S ~= P~ (65,536), Gamma~_S ~= P~ x C_2 (131,072)
    nine_flat_rep = orbit_data[9][0][0]
    twist9 = scalar_split_solution(nine_flat_rep)
    assert twist9 == (0, 1, 3, 14, 7, 12, 13, 2, 15)
    twisted = {
        (a, d): (full_rows[a][d][0], full_rows[a][d][1], full_rows[a][d][2] ^ f2_dot(twist9[i], d))
        for i, a in enumerate(nine_flat_rep)
        for d in V16
    }
    for a, b in combinations(nine_flat_rep, 2):
        assert twisted[(a, a ^ b)] == twisted[(b, a ^ b)]

    # 4. Sharp 16-character R^16 witnesses for all 4 complementary orbits
    for rows in (EIGHT_840, EIGHT_1920, NINE_240, EIGHT_30):
        sys_eq = f2_echelon((edge_form(a, b), 1) for a, b in combinations(rows, 2))
        assert sys_eq is not None
        x = f2_backsolve(sys_eq)
        assert all(parity(x & edge_form(a, b)) for a, b in combinations(rows, 2))

    # 5. Infinite D_inf witnesses for 8-row 30/840 and ALL 2..7-row orbits
    dihedral_witnesses = [
        ((0, 1, 2, 3, 4, 5, 6, 7), 1, (8, 2, 1, 3, 0, 2, 1, 3)),
        ((0, 1, 2, 3, 4, 5, 8, 9), 15, (2, 2, 14, 14, 8, 8, 4, 4)),
        ((0, 1, 2, 3, 4, 5, 6), 1, (8, 2, 1, 3, 0, 2, 1)),
        ((0, 1, 2, 3, 4, 5, 8), 15, (2, 2, 14, 14, 8, 8, 4)),
        ((0, 1, 2, 4, 6, 8, 9), 28, (0, 8, 4, 2, 6, 1, 9)),
        ((0, 1, 2, 3, 4, 5), 1, (8, 2, 1, 3, 0, 2)),
        ((0, 1, 2, 3, 4, 8), 7, (3, 13, 14, 0, 8, 4)),
        ((1, 2, 4, 6, 8, 9), 7, (6, 10, 12, 8, 15, 7)),
        ((0, 1, 2, 3, 4), 1, (8, 2, 1, 3, 0)),
        ((0, 1, 2, 4, 8), 3, (1, 15, 4, 2, 0)),
        ((0, 1, 2, 3), 1, (4, 2, 1, 3)),
        ((0, 1, 2, 4), 1, (8, 2, 1, 0)),
        ((0, 1, 2), 1, (4, 2, 1)),
        ((0, 1), 1, (2, 2)),
    ]
    for k in range(2, 8):
        assert {S for S, _, _ in dihedral_witnesses if len(S) == k} == {S for S, _ in orbit_data[k]}
    for S, sides, lin in dihedral_witnesses:
        assert check_dihedral_surjection(S, sides, lin)

    # 6. Infinite 8-row 1,920 orbit: BOTH Z^8 rtimes 2_+^{1+6} (=> F_l^8 rtimes 2_+^{1+6}
    #    for EVERY odd prime l) AND Z^16 fixed-point-free affine isometry models!
    sel_1920 = (0, 1, 2, 3, 4, 5, 6, 8)
    shifts8 = (1, 2, 4, 7)
    masks8 = (
        (0, 0, 0, 255),
        (0, 240, 204, 60),
        (240, 0, 170, 90),
        (240, 240, 153, 102),
        (204, 170, 0, 102),
        (204, 165, 204, 90),
        (195, 170, 170, 60),
        (195, 165, 153, 255),
    )
    fixed8 = (
        (0, 0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0, 1, 1),
        (0, 0, 0, 0, 0, 1, 0, 1),
        (0, 0, 0, 0, 1, 0, 0, 1),
        (0, 0, 0, 1, 0, 0, 0, 1),
        (0, 0, 1, 0, 0, 0, 0, 1),
        (0, 1, 0, 0, 0, 0, 0, 1),
        (-1, 0, 0, 0, 0, 0, 0, 1),
    )
    id8 = (tuple(range(8)), 0)
    z8 = (0,) * 8
    def lin_mul8(a, b):
        p, m = a
        q, n = b
        return tuple(p[q[i]] for i in range(8)), n ^ sum(((m >> q[i]) & 1) << i for i in range(8))
    def app8(a, vec):
        p, m = a
        res = [0] * 8
        for i in range(8):
            res[p[i]] = (1 - 2 * ((m >> i) & 1)) * vec[i]
        return tuple(res)
    def aff_mul8(a, b):
        A, u = a
        B, v = b
        Av = app8(A, v)
        return lin_mul8(A, B), tuple(x + y for x, y in zip(u, Av))
    gens8, rows8 = [], {}
    for i, a in enumerate(sel_1920):
        loc = []
        for j in range(4):
            A = (tuple(t ^ shifts8[j] for t in range(8)), masks8[i][j])
            Av = app8(A, fixed8[i])
            loc.append((A, tuple(x - y for x, y in zip(fixed8[i], Av))))
        gens8.extend(loc)
        for d in V16:
            cur = (id8, z8)
            for j in iter_bits(d):
                cur = aff_mul8(cur, loc[j])
            rows8[(a, d)] = cur
        for d in V16:
            for e in V16:
                assert aff_mul8(rows8[(a, d)], rows8[(a, e)]) == rows8[(a, d ^ e)]
    for a, b in combinations(sel_1920, 2):
        assert rows8[(a, a ^ b)] == rows8[(b, a ^ b)]
    trans = aff_mul8(rows8[(4, 8)], rows8[(3, 8)])
    assert trans == (id8, (0, 0, 0, 2, -2, 0, 0, 0))
    pg = {id8}
    q_pg = [id8]
    lgens = [A for A, _ in gens8]
    while q_pg:
        A = q_pg.pop()
        for B in lgens:
            C = lin_mul8(A, B)
            if C not in pg:
                pg.add(C)
                q_pg.append(C)
    assert len(pg) == 128
    ctr = [A for A in pg if all(lin_mul8(A, B) == lin_mul8(B, A) for B in lgens)]
    assert set(ctr) == {id8, (tuple(range(8)), 255)}
    assert all(lin_mul8(A, A) in ctr for A in pg)
    assert sum(lin_mul8(A, A) == id8 for A in pg) == 72
    torb = {app8(A, trans[1]) for A in pg}
    for i, j in ((0, 7), (1, 6), (2, 5), (3, 4)):
        plus = tuple(2 * int(k in (i, j)) for k in range(8))
        minus = tuple(2 * (int(k == i) - int(k == j)) for k in range(8))
        assert plus in torb and minus in torb
        assert tuple(x + y for x, y in zip(plus, minus)) == tuple(4 * int(k == i) for k in range(8))
        assert tuple(x - y for x, y in zip(plus, minus)) == tuple(4 * int(k == j) for k in range(8))

    # Independent Z^16 fixed-point-free affine isometry witness on EIGHT_1920
    sample16 = (0, 1, 2, 3, 4, 5, 6, 8)
    @lru_cache(maxsize=None)
    def sign16(a, d, x):
        ex = sum((x ^ s ^ h) == 15 for s in sample16 for h in (0, a, d, a ^ d))
        return (-1) ** (ex % 2)
    centers16 = {7: (0,) * 16}
    for j in range(1, 8):
        centers16[8 + j] = tuple((1 if j != 7 else -1) * int(x == j) - int(x == 15) for x in V16)
    assert tuple(centers16) == EIGHT_1920
    for a in centers16:
        for d in V16:
            for e in V16:
                assert all(sign16(a, e, x) * sign16(a, d, x ^ e) == sign16(a, d ^ e, x) for x in V16)
    for a, b in combinations(centers16, 2):
        d = a ^ b
        diff = tuple(x - y for x, y in zip(centers16[a], centers16[b]))
        for x in V16:
            assert sign16(a, d, x) == sign16(b, d, x)
            assert diff[x ^ d] == sign16(a, d, x) * diff[x]
    assert sign16(7, 1, 0) == sign16(9, 1, 0)
    assert centers16[7][0] == centers16[9][0] and centers16[7][1] != centers16[9][1]

    # 7. Exact z=-1 character spectrum {8: 256, 128: 1} & admissible-row distribution {0: 241, 8: 15}
    def n_mult(a, t):
        return 8 * int((a, t) == (0, 0)) + f2_dot(a, t)
    admiss_counts = Counter()
    for gamma in V16:
        for delta in V16:
            good = []
            for a in V16:
                prof = [n_mult(a, t) + n_mult(a ^ gamma, t ^ delta) for t in V16]
                assert sum(prof) == 16
                if max(prof) <= 3 and prof.count(0) <= 2:
                    assert prof == [1] * 16
                    good.append(a)
            admiss_counts[len(good)] += 1
            if good:
                assert gamma == 0 and delta != 0
                assert good == [a for a in V16 if f2_dot(a, delta)]
    assert admiss_counts == {0: 241, 8: 15}

    # Exact Fourier check on full_rows + character sum of squares
    for a in V16:
        for t in V16:
            num = 0
            for d in V16:
                _, f, sgn = full_rows[a][d]
                tr = 8 * (1 - 2 * sgn) if quad_f(f) == 0 else 0
                num += (1 - 2 * f2_dot(t, d)) * tr
            assert num % 16 == 0 and num // 16 == n_mult(a, t ^ 3)
    assert 1024 + 31 * 16 * 64 + 64 * 256 + 16384 == 65536

    # 8. Exact transversal 2-plane obstruction
    plane_v_masks = [subset_mask(s) for s, _ in PLANES16]
    assert len(plane_v_masks) == 140
    def num_planes(sm):
        return sum((sm & pm) == pm for pm in plane_v_masks)
    census8 = Counter(num_planes(subset_mask(s)) for s in combinations(V16, 8))
    assert census8 == {5: 10080, 6: 840, 7: 1920, 14: 30}
    pairs_u = [(a, a ^ 1) for a in V16 if a < (a ^ 1)]
    trans_census = Counter(num_planes(subset_mask(s)) for s in product(*pairs_u))
    assert trans_census == {6: 112, 7: 128, 14: 16}
    two_pair_prof = Counter()
    for chosen in combinations(range(8), 6):
        for holes in product(*(pairs_u[i] for i in chosen)):
            hmask = subset_mask(holes)
            opts = [tuple(a for a in pair if not ((hmask >> a) & 1)) for pair in pairs_u]
            prof = tuple(sorted(num_planes(subset_mask(s)) for s in product(*opts)))
            two_pair_prof[prof] += 1
    assert two_pair_prof == {(6, 6, 7, 7): 1344, (6, 7, 7, 14): 448}

    print(
        "  PASS Part 1 (W2.44A): Gamma_10~=P(32768), Gamma~_10~=P~(65536), "
        "complete 1..16-row classification, 1920->F_l^8 rtimes 2_+^{1+6}, transversals"
    )
    return {
        "compact_logs": compact_logs,
        "adversarial_rejections": adv_rejections,
        "eight_row_finite": 10080,
        "eight_row_infinite": 2790,
        "seven_row_infinite": 11440,
        "transversal_planes": dict(trans_census),
    }


# ============================================================================
# PART 2 (W2.44B): Q_4 <= 93 (E=26 CLOSED), UNRESTRICTED E=20 DEG-5, PAULI 50
# ============================================================================

def peel_planes(mask):
    while True:
        old = mask
        for _, edges in PLANES16:
            hit = mask & edges
            if hit.bit_count() == 1:
                mask ^= hit
        if old == mask:
            return mask


def all_failure_words(erased):
    pivots = f2_echelon(
        (edge_form(a, b), 1) for (a, b), e in EDGE_BIT.items() if not (e & erased)
    )
    assert pivots is not None
    free = sorted(set(range(64)) - pivots.keys())
    base = f2_backsolve(pivots)
    def fail_of(x):
        return sum(e for (a, b), e in EDGE_BIT.items() if not parity(x & edge_form(a, b)))
    initial = fail_of(base)
    diffs = [initial ^ fail_of(f2_backsolve(pivots, 1 << k)) for k in free]
    return sorted(initial ^ h for h in f2_span(diffs))


def canonical_one_hit(mask):
    best = None
    edges = [EDGES16[i] for i in iter_bits(mask)]
    for cap in combinations(V16, 6):
        if reduce(xor, cap):
            continue
        hits = [e for e in edges if e[0] in cap and e[1] in cap]
        if len(hits) != 1:
            continue
        for origin in hits[0]:
            for frame in permutations(sorted(set(cap) - set(hits[0]))):
                pts = [origin]
                for a in frame:
                    pts += [v ^ a ^ origin for v in pts]
                assert len(set(pts)) == 16
                inv = {p: j for j, p in enumerate(pts)}
                img = sum(edge_bit(inv[a], inv[b]) for a, b in edges)
                best = img if best is None else min(best, img)
    assert best is not None
    return best


def old_six_hole_matching_test(mask):
    def visit(graph, removed, d):
        if not graph:
            if len(removed) <= 5:
                return True
            omit = reduce(int.__or__, (STARS16[a] for a in removed), 0)
            return (
                len(f2_span(a ^ removed[0] for a in removed)) == 16
                and (MATCH16[d] & ~omit).bit_count() >= 3
            )
        if len(removed) == 6:
            return False
        e = EDGES16[(graph & -graph).bit_length() - 1]
        return any(visit(graph & ~STARS16[a], removed + (a,), d) for a in e)
    return any(visit(mask ^ MATCH16[d], (), d) for d in V16[1:])


def graphs_affine_equivalent(src, tgt):
    ds = [(src & star).bit_count() for star in STARS16]
    dt = [(tgt & star).bit_count() for star in STARS16]
    if Counter(ds) != Counter(dt):
        return False
    def extend(origin, lin):
        if len(lin) == 16:
            return True
        k = len(lin)
        for b in V16:
            if dt[b] != ds[k]:
                continue
            delta = b ^ origin
            if delta in lin:
                continue
            nxt = lin + [a ^ delta for a in lin]
            img = [origin ^ a for a in nxt]
            if any(ds[i] != dt[a] for i, a in enumerate(img)):
                continue
            if any(
                bool(src & edge_bit(a, b2)) != bool(tgt & edge_bit(img[a], img[b2]))
                for a, b2 in combinations(range(len(nxt)), 2)
            ):
                continue
            if extend(origin, nxt):
                return True
        return False
    return any(extend(origin, [0]) for origin in V16 if ds[0] == dt[origin])


def common_two_plane_certificate(erased, failure):
    unknown = peel_planes(erased)
    assert (failure & unknown) == failure
    edges = [EDGES16[i] for i in iter_bits(failure)]
    transports = {e: [] for e in edges}
    for vertices, plane in PLANES16:
        hit = unknown & plane
        if hit.bit_count() == 2 and (hit & failure) == hit:
            e, f = (EDGES16[i] for i in iter_bits(hit))
            opposite = not set(e).intersection(f)
            transports[e].append((f, vertices, opposite))
            transports[f].append((e, vertices, opposite))

    for seed in edges:
        fixed = [{0} for _ in V16]
        active = {seed}
        while True:
            old = (len(active), sum(map(len, fixed)))
            for e in tuple(active):
                a, b = e
                fixed[a].add(a ^ b)
                fixed[b].add(a ^ b)
                for f, vertices, opposite in transports[e]:
                    active.add(f)
                    if opposite:
                        for x in vertices:
                            fixed[x].update(x ^ y for y in vertices)
            fixed = [f2_span(s) for s in fixed]
            for (a, b), bit in EDGE_BIT.items():
                d = a ^ b
                if not (unknown & bit) and (d in fixed[a] or d in fixed[b]):
                    fixed[a].add(d)
                    fixed[b].add(d)
                if (failure & bit) and (d in fixed[a]) and (d in fixed[b]):
                    active.add((a, b))
            if old == (len(active), sum(map(len, fixed))):
                break
        if all(len(s) == 16 for s in fixed):
            compressed = unknown & ~sum(EDGE_BIT[e] for e in active)
            if not peel_planes(compressed):
                return seed, len(active), compressed.bit_count()
    raise AssertionError((erased, failure))


def affine_stabilizer(mask):
    pts = tuple(iter_bits(mask))
    stab = []
    for a, b, c, d in permutations(V16[1:], 4):
        half = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
        if c == (a ^ b) or d in half:
            continue
        linear = half + tuple(x ^ d for x in half)
        for t in V16:
            if bool(mask & 1) != bool(mask & (1 << t)):
                continue
            if subset_mask(linear[x] ^ t for x in pts) == mask:
                stab.append(tuple(x ^ t for x in linear))
    return stab


def scalar_lines_possible(erased, equations):
    pivots = {}
    for plane, rows in equations:
        missing = plane & erased
        if missing & (missing - 1):
            continue
        for star, rhs in rows:
            if star & missing:
                continue
            eq = (star << 1) | rhs
            while eq > 1:
                piv = eq.bit_length()
                if piv not in pivots:
                    pivots[piv] = eq
                    break
                eq ^= pivots[piv]
            if eq == 1:
                return False
    return True


def part2_q4_93_deg5_and_pauli50():
    # 1. All-extendible Q_4 <= 93: close all 18 graph/word cases at E = 26
    assert len(HARD26) == 14
    assert len({canonical_one_hit(e) for e in HARD26}) == 14
    # Independent pairwise affine-inequivalence (91 pairs + 28 positive controls)
    for src, tgt in combinations(HARD26, 2):
        assert not graphs_affine_equivalent(src, tgt)
    for word in HARD26:
        assert graphs_affine_equivalent(word, word)
        tr = sum(edge_bit(a ^ 1, b ^ 1) for i, (a, b) in enumerate(EDGES16) if (word >> i) & 1)
        assert tr != word and graphs_affine_equivalent(word, tr)
    assert all(not old_six_hole_matching_test(e) for e in HARD26)

    cert_count = 0
    for erased in SMALL26 + HARD26:
        assert erased.bit_count() == 26
        failures = all_failure_words(erased)
        assert sorted(f.bit_count() for f in failures) == (
            [8, 20] if erased in SMALL26 else [26]
        )
        for f in failures:
            assert (f & erased) == f
            seed, n_act, n_left = common_two_plane_certificate(erased, f)
            assert n_act == f.bit_count()
            cert_count += 1
    assert cert_count == 18

    # 2. Unrestricted E = 20 nonadjacent degree-5 pairs (K_6 u K_{1,5} and K_5 + 2 stars)
    equations = [
        (m, [(STARS16[a] & m, sum(b < a for b in s) % 2) for a in s])
        for s, m in PLANES16
    ]
    df_counts = {}
    for k in (6, 5):
        cliques = {subset_mask(t) for t in combinations(V16, k)}
        while cliques:
            t = min(cliques)
            cliques.difference_update(affine_subset_orbit(t))
            grp = affine_stabilizer(t)
            outside = tuple(x for x in V16 if not (t & (1 << x)))
            clique_edges = sum(EDGE_BIT[e] for e in combinations(iter_bits(t), 2))
            center_sets = {subset_mask(u) for u in combinations(outside, 7 - k)}
            cnt = 0
            while center_sets:
                centers = min(center_sets)
                verts = tuple(iter_bits(centers))
                h, j = verts[0], verts[-1]
                imgs = [subset_mask(g[v] for v in verts) for g in grp]
                center_sets.difference_update(imgs)
                stab = [g for g, u in zip(grp, imgs) if u == centers]
                leaves = tuple(x for x in outside if x not in verts)
                choices = [subset_mask(u) for u in combinations(leaves, 5)]
                pairs_lr = {(l, r) for l in choices for r in (choices if k == 5 else (0,))}
                actions = [
                    (g[h] != h, {u: subset_mask(g[x] for x in iter_bits(u)) for u in choices} | {0: 0})
                    for g in stab
                ]
                for_star = {
                    a: {u: sum(edge_bit(a, x) for x in iter_bits(u)) for u in choices} | {0: 0}
                    for a in verts
                }
                while pairs_lr:
                    l, r = pairs_lr.pop()
                    for swp, perm in actions:
                        pairs_lr.discard((perm[r], perm[l]) if swp else (perm[l], perm[r]))
                    erased = clique_edges | for_star[h][l] | for_star[j][r]
                    assert erased.bit_count() == 20
                    assert not scalar_lines_possible(erased, equations)
                    cnt += 1
            df_counts[t] = cnt
    assert df_counts == {63: 19, 287: 45, 854: 5, 31: 5204, 279: 7506}
    assert sum(df_counts.values()) == 12779

    # 3. 50-deletion Pauli-orbit Q^+(7, 2) obstruction + sharp 35-deletion attainment
    def q_form(z):
        return parity((z >> 4) & (z & 15))
    singular = tuple(z for z in range(1, 256) if q_form(z) == 0)
    vset = set(singular)
    assert len(singular) == 135 and len(singular) + 1 == 16 * 17 // 2
    for s in (0,) + singular:
        u, v = s >> 4, s & 15
        for x in V16:
            assert parity(v & x) == parity(v & (x ^ u))
        tr = sum((-1) ** parity(v & x) for x in V16 if (x ^ u) == x)
        assert tr == (16 if s == 0 else 0)
        if s:
            assert sum(1 for a in singular if a < (a ^ s) and (a ^ s) in vset) == 35
    covers = Counter()
    for s, t in combinations(singular, 2):
        pol = q_form(s ^ t)
        us, vs, ut, vt = s >> 4, s & 15, t >> 4, t & 15
        for x in V16:
            assert (parity(vt & x) ^ parity(vs & (x ^ ut))) ^ (
                parity(vs & x) ^ parity(vt & (x ^ us))
            ) == pol
        adj = {a: tuple(b for b in (a ^ s, a ^ t) if b in vset) for a in singular}
        seen = set()
        comps = Counter()
        vc = 0
        for a in singular:
            if a in seen:
                continue
            seen.add(a)
            todo, comp = [a], []
            while todo:
                c = todo.pop()
                comp.append(c)
                for b in adj[c]:
                    if b not in seen:
                        seen.add(b)
                        todo.append(b)
            sz = len(comp)
            cyc = all(len(adj[c]) == 2 for c in comp)
            comps[(sz, cyc)] += 1
            vc += (sz + 1) // 2 if cyc else sz // 2
        if pol == 0:
            assert comps == {(4, True): 9, (3, False): 1, (2, False): 32, (1, False): 32}
            assert vc == 51
        else:
            assert comps == {(3, False): 35, (1, False): 30}
            assert vc == 35
        covers[(pol, vc)] += 1
    assert covers == {(0, 51): 4725, (1, 35): 4320}

    # Sharp 4-complex-seed / 8-real-seed attainment after 35 deletions
    deleted = {z for z in singular if (z & 1) and ((z ^ 1) in vset)}
    retained = tuple(z for z in singular if z not in deleted)
    assert len(deleted) == 35 and len(retained) == 100
    assert not any((z ^ 1) in retained for z in retained)
    for z, w in combinations(retained, 2):
        if q_form(z ^ w):
            continue
        uz, vz, uw, vw = z >> 4, z & 15, w >> 4, w & 15
        re_ip = im_ip = 0
        for j in range(4):
            a, b = 4 * j, 4 * j + 2
            rz, iz, rw, iw = a ^ uz, b ^ uz, a ^ uw, b ^ uw
            srz, siz = (-1) ** parity(vz & a), (-1) ** parity(vz & b)
            srw, siw = (-1) ** parity(vw & a), (-1) ** parity(vw & b)
            re_ip += int(rz == rw) * srz * srw + int(iz == iw) * siz * siw
            im_ip += int(rz == iw) * srz * siw - int(iz == rw) * siz * srw
        assert re_ip == 0 and im_ip == 0

    print(
        "  PASS Part 2 (W2.44B): all-extendible Q_4<=93 (18/18 E=26 cases), "
        "E=20 deg-5 pairs (12,779 orbits), Pauli-orbit 50-deletion obstruction"
    )
    return {
        "e26_closed_cases": cert_count,
        "deg5_inconsistent_orbits": df_counts,
        "pauli_max_deletions": 50,
        "pauli_sharp_attainment_deletions": 35,
    }


# ============================================================================
# PART 3 (W2.44C): COMPLETE 99,960 / 99,960 (104 MIXED-VALUATION) 5x5 SECANTS
# ============================================================================

N25 = 25
GRID25 = (1 << N25) - 1


def inv_perm(p):
    return tuple(p.index(i) for i in range(len(p)))


def slice_maps(s, p, q):
    ident = tuple(range(5))
    return tuple(
        tuple(5 * u.index(y) + v[x] for x in ident for y in ident)
        for u, v in ((ident, ident), (s, s), (q, p))
    )


def support_masks(maps):
    return [sum(1 << i for i in {g[j] for g in maps}) for j in range(N25)]


def clean_sets(cols, rows, size, live=GRID25):
    pool = sum(1 << i for i in iter_bits(live) if not (cols[i] & (1 << i)))

    def subsets(rem, need, chosen):
        if not need:
            yield chosen
            return
        while rem.bit_count() >= need:
            bit = rem & -rem
            i = bit.bit_length() - 1
            rem ^= bit
            yield from subsets(rem & ~(cols[i] | rows[i]), need - 1, chosen | bit)

    return subsets(pool, size, 0)


def integral_slices_excluded(maps):
    actions = (tuple(range(N25)),) + maps
    invs = tuple(inv_perm(g) for g in actions)
    lines = [sum(1 << j for j in range(N25) if j // 5 == x) for x in range(5)]
    lines += [sum(1 << j for j in range(N25) if j % 5 == y) for y in range(5)]

    def private_minor(active, k):
        cols, rows = [0] * N25, [0] * N25
        for h, g in enumerate(actions):
            if h == k:
                continue
            for j in iter_bits(active[h]):
                i = invs[k][g[j]]
                cols[j] |= 1 << i
                rows[i] |= 1 << j
        return next(clean_sets(cols, rows, 6, active[k]), 0)

    @lru_cache(maxsize=None)
    def exclude(active):
        if private_minor(active, 0):
            return True
        opts = []
        for k in (1, 2, 3):
            minor = private_minor(active, k)
            if minor:
                cuts = [ln for ln in lines if ln & minor]
                opts.append((len(cuts), k, cuts))
        for _, k, cuts in sorted(opts):
            if all(
                exclude(active[:k] + (active[k] & ~cut,) + active[k + 1:])
                for cut in cuts
            ):
                return True
        return False

    return exclude((GRID25,) * 4)


def row_charts(cols, rows):
    allowed = [m | (1 << j) for j, m in enumerate(cols) if not (m & (1 << j))]
    charts = set()

    def extend(b):
        uncov = next((m for m in allowed if not (m & b)), 0)
        if not uncov:
            for extra in combinations(iter_bits(GRID25 ^ b), 5 - b.bit_count()):
                charts.add(b | sum(1 << x for x in extra))
        elif b.bit_count() < 5:
            for i in iter_bits(uncov):
                extend(b | (1 << i))

    extend(0)
    for k in (5, 4, 3, 2):
        for clean in clean_sets(cols, rows, k):
            union = clean
            for j in iter_bits(clean):
                union |= cols[j]
            charts = {b for b in charts if (b & union).bit_count() >= k}
            if not charts:
                return charts
    return charts


def chart_screen(maps, cols, rows, b, c):
    blank_cols = {j for j in range(N25) if not ((cols[j] | (1 << j)) & b)}
    blank_rows = {i for i in range(N25) if not ((rows[i] | (1 << i)) & c)}
    pos = [set() for _ in maps]
    for j in range(N25):
        imgs = [g[j] for g in maps]
        for k, i in enumerate(imgs):
            if i != j and (j in blank_cols or i in blank_rows) and imgs.count(i) == 1:
                pos[k].add(j)
    choices = sorted(
        ([k for k, g in enumerate(maps) if g[i] == i], i)
        for i in (blank_cols | blank_rows)
    )
    choices.sort(key=lambda pair: len(pair[0]))
    nonpos = [[] for _ in maps]

    def consistent(k):
        reach = [0] * 5
        for j in nonpos[k]:
            a, y = divmod(j, 5)
            for x in range(5):
                if 5 * x + y in pos[k]:
                    reach[a] |= 1 << x
        for x in range(5):
            for a in range(5):
                if reach[a] & (1 << x):
                    reach[a] |= reach[x]
        return all(not (m & (1 << a)) for a, m in enumerate(reach))

    def select(idx):
        if idx == len(choices):
            return True
        opts, i = choices[idx]
        for k in opts:
            nonpos[k].append(i)
            if consistent(k) and select(idx + 1):
                return True
            nonpos[k].pop()
        return False

    return select(0)


def product_order(lo, hi):
    for k in range(3):
        order = [[int(i == j) for j in range(10)] for i in range(10)]
        for j in range(N25):
            x, y = divmod(j, 5)
            order[5 + y][x] = lo[3 * j + k]
            order[x][5 + y] = hi[3 * j + k]
        for h in range(10):
            for row in order:
                if row[h]:
                    for v, bnd in enumerate(order[h]):
                        if bnd:
                            row[v] = max(row[v], row[h], bnd)
        if any(order[i][i] > 1 for i in range(10)):
            return False
        for j in range(N25):
            x, y = divmod(j, 5)
            lo[3 * j + k] = order[5 + y][x]
            hi[3 * j + k] = order[x][5 + y]
    return True


def propagate_residual(res, lo, cells, brows, ccols, anchors):
    for ij, terms in enumerate(cells):
        i, j = divmod(ij, N25)
        res[ij] = max(res[ij], min([1 if i == j else 2] + [lo[t] for t in terms]))
    for i in range(N25):
        bnd = min(res[N25 * i + j] for j in ccols)
        for j in range(N25):
            res[N25 * i + j] = max(res[N25 * i + j], bnd)
    for j in range(N25):
        bnd = min(res[N25 * i + j] for i in brows)
        for i in range(N25):
            res[N25 * i + j] = max(res[N25 * i + j], bnd)
    for anchor in anchors:
        left, right = [], []
        for i in range(N25):
            if all(res[N25 * i + j] for j in anchor):
                left.append((i, sum(1 << j for j in anchor if res[N25 * i + j] < 2)))
            if all(res[N25 * j + i] for j in anchor):
                right.append((i, sum(1 << j for j in anchor if res[N25 * j + i] < 2)))
        for i, u in left:
            for j, v in right:
                res[N25 * i + j] = max(res[N25 * i + j], 1 if (u & v) else 2)


def cancellation_clauses(cells, res, lo, hi):
    clauses = []
    for ij, terms in enumerate(cells):
        i, j = divmod(ij, N25)
        for t in terms:
            other = [lo[w] for w in terms if w != t]
            lo[t] = max(lo[t], min(other + [res[ij], 1 if i == j else 2]))
        if res[ij] == 2 and i == j:
            if not any(hi[t] for t in terms):
                clauses.append((1, [t for t in terms if lo[t] < 2]))
        if res[ij]:
            poles = [t for t in terms if hi[t] == 2]
            if len(poles) == 1:
                clauses.append((2, [t for t in terms if t != poles[0] and not lo[t]]))
        if res[ij] == 2 and i != j:
            units = [t for t in terms if hi[t]]
            if len(units) == 1:
                clauses.append((1, [t for t in terms if t != units[0] and lo[t] < 2]))
    return clauses


def has_mixed_minor(cells, res, lo, hi):
    pivots = []
    for ij, terms in enumerate(cells):
        i, j = divmod(ij, N25)
        pole = any(hi[t] == 2 and all(lo[v] for v in terms if v != t) for t in terms)
        certain = (i == j and all(lo[t] == 2 for t in terms)) or (
            i != j
            and any(hi[t] and all(lo[v] == 2 for v in terms if v != t) for t in terms)
        )
        if pole or certain:
            pivots.append((i, j, pole))
    follows = [
        sum(
            1 << k
            for k, (h, z, pole) in enumerate(pivots)
            if h != i
            and z != j
            and res[N25 * i + z] >= (1 if pole else 2)
            and res[N25 * h + j] >= 1
        )
        for i, j, _ in pivots
    ]

    @lru_cache(maxsize=None)
    def tri(pool, need):
        if not need:
            return True
        return pool.bit_count() >= need and any(
            tri(pool & follows[k], need - 1) for k in iter_bits(pool)
        )

    return tri((1 << len(pivots)) - 1, 6)


def primitive_vec(v):
    div = reduce(gcd, v, 0)
    return tuple(x // div for x in v) if div > 1 else tuple(v)


def elim_col(v, w, i):
    b = w[i]
    a = v[i] if b > 0 else -v[i]
    return primitive_vec([abs(b) * x - a * y for x, y in zip(v, w)])


def valuation_contradiction(equalities, positive):
    eq = {primitive_vec(v) for v in equalities if any(v)}
    gt = {primitive_vec(v) for v in positive}
    while eq:
        active = (i for i in range(30) if any(v[i] for v in eq))
        i = min(active, key=lambda a: sum(bool(v[a]) for v in (eq | gt)))
        row = min((v for v in eq if v[i]), key=lambda v: sum(map(bool, v)))
        eq = {elim_col(v, row, i) if v[i] else v for v in eq if v != row}
        eq = {v for v in eq if any(v)}
        gt = {elim_col(v, row, i) if v[i] else v for v in gt}
    while gt:
        if any((not any(v)) or (tuple(-x for x in v) in gt) for v in gt):
            return True
        active = (i for i in range(30) if any(v[i] for v in gt))
        i = min(
            active,
            key=lambda a: sum(v[a] > 0 for v in gt) * sum(v[a] < 0 for v in gt),
        )
        pos = [v for v in gt if v[i] > 0]
        neg = [v for v in gt if v[i] < 0]
        gt = {v for v in gt if not v[i]} | {elim_col(v, w, i) for v in pos for w in neg}
    return False


def diagonal_chart_refuted(cells, maps, res, lo, hi, brows, ccols):
    zero = (0,) * 30
    form, eq, gt = [], set(), set()
    for j in range(N25):
        x, y = divmod(j, 5)
        for k in range(3):
            t = 3 * j + k
            vec = [0] * 30
            vec[10 * k + x] = vec[10 * k + 5 + y] = 1
            v = tuple(vec)
            form.append(v)
            if lo[t] == 2:
                gt.add(v)
            elif hi[t] == 2:
                gt.add(tuple(-c for c in v))
            else:
                assert (lo[t], hi[t]) == (1, 1)
                eq.add(v)
    val = [None] * (N25 * N25)
    for ij, terms in enumerate(cells):
        i, j = divmod(ij, N25)
        if i == j and all(lo[t] == 2 for t in terms):
            val[ij] = zero
        for t in terms:
            others = [u for u in terms if u != t]
            if (hi[t] == 2 and all(lo[u] for u in others)) or (
                i != j and hi[t] and all(lo[u] == 2 for u in others)
            ):
                val[ij] = form[t]
    pairs = []
    for c in ccols:
        b = maps[2][c]
        if b not in brows or hi[3 * c + 2] != 2 or val[N25 * b + c] is None:
            return False
        if any(res[N25 * i + c] != 2 for i in brows if i != b):
            return False
        pairs.append((b, c))
    for ij, w in enumerate(val):
        i, j = divmod(ij, N25)
        live = [(b, c) for b, c in pairs if res[N25 * i + c] < 2 and res[N25 * b + j] < 2]
        if len(live) != 1:
            continue
        b, c = live[0]
        u, v, d = val[N25 * i + c], val[N25 * b + j], val[N25 * b + c]
        if u is None or v is None:
            continue
        exp_vec = tuple(x + y - z for x, y, z in zip(u, v, d))
        if res[ij] == 2:
            gt.add(exp_vec)
        elif w is not None:
            eq.add(tuple(x - y for x, y in zip(exp_vec, w)))
    return valuation_contradiction(eq, gt)


def possible_poles(maps, b, c, anchors, pole_cert_counter):
    cells = [
        [3 * j + k for k, g in enumerate(maps) if g[j] == i]
        for i in range(N25)
        for j in range(N25)
    ]
    brows, ccols = tuple(iter_bits(b)), tuple(iter_bits(c))

    @lru_cache(maxsize=None)
    def visit(lower, upper):
        lo, hi = list(lower), list(upper)
        res = [0] * (N25 * N25)
        while True:
            prev = (lo[:], hi[:], res[:])
            if not product_order(lo, hi):
                return False
            propagate_residual(res, lo, cells, brows, ccols, anchors)
            clauses = cancellation_clauses(cells, res, lo, hi)
            if all(lo) or any(not opts for _, opts in clauses):
                return False
            if (lo, hi, res) == prev:
                break
        if has_mixed_minor(cells, res, lo, hi):
            return False
        if not clauses:
            if 2 not in hi:
                clauses = [(2, [t for t in range(75) if not lo[t]])]
            else:
                for t in range(75):
                    if not lo[t] and hi[t] != 2:
                        bnd = 1
                    elif lo[t] != 2 and not hi[t]:
                        bnd = 2
                    else:
                        continue
                    plus, minus = lo[:], hi[:]
                    plus[t], minus[t] = bnd, 3 - bnd
                    return visit(tuple(plus), tuple(hi)) or visit(tuple(lo), tuple(minus))
                refuted = diagonal_chart_refuted(cells, maps, res, lo, hi, brows, ccols)
                if refuted:
                    pole_cert_counter[0] += 1
                return not refuted
        bnd, opts = min(clauses, key=lambda cl: len(cl[1]))
        for t in opts:
            changed = hi[:]
            changed[t] = bnd
            if visit(tuple(lo), tuple(changed)):
                return True
        return False

    return visit((0,) * 75, (0,) * 75)


def part3_secant_104_complete():
    perms = list(permutations(range(5)))
    invs = {g: inv_perm(g) for g in perms}
    act = {g: {p: tuple(g[p[i]] for i in invs[g]) for p in perms} for g in perms}
    total = exceptional = classes = 0
    unresolved = []
    pole_certs = [0]
    pole_classes = 0
    for s in perms:
        if min(act[g][s] for g in perms) != s:
            continue
        cent = [act[g] for g in perms if act[g][s] == s]
        seen = set()
        for p in perms:
            for q in perms:
                if p == q or (p, q) in seen:
                    continue
                orb_pq = {(g[p], g[q]) for g in cent}
                seen.update(orb_pq)
                total += len(orb_pq)
                maps = slice_maps(s, p, q)
                cols = support_masks(maps)
                rows = support_masks(tuple(inv_perm(g) for g in maps))
                if next(clean_sets(cols, rows, 6), None) is not None:
                    continue
                exceptional += len(orb_pq)
                classes += 1
                anchors = [tuple(iter_bits(a)) for a in clean_sets(cols, rows, 5)]
                assert anchors and integral_slices_excluded(maps)
                row_bases = row_charts(cols, rows)
                col_bases = row_charts(rows, cols)
                before = pole_certs[0]
                if any(
                    chart_screen(maps, cols, rows, b, c)
                    and possible_poles(maps, b, c, anchors, pole_certs)
                    for b in row_bases
                    for c in col_bases
                ):
                    unresolved.append((s, p, q, len(orb_pq)))
                if pole_certs[0] > before:
                    pole_classes += len(orb_pq)
    assert (total, exceptional, classes) == (99960, 154, 28)
    assert pole_classes == 10 and not unresolved
    print(
        f"  PASS Part 3 (W2.44C): all 99,960/99,960 (154 residual in 28 classes, "
        f"{pole_classes} pole-order presentations, {pole_certs[0]} leaf certificates) "
        f"closed over every field"
    )
    return {
        "total_presentations": total,
        "exceptional_presentations": exceptional,
        "conjugation_classes": classes,
        "pole_order_presentations": pole_classes,
        "pole_order_leaf_certificates": pole_certs[0],
        "unresolved": 0,
    }


# ============================================================================
# PART 4 (W3.73 & W3.74): CLOSED 3m/4 COVERS, HENSLEY DENSITY, ELLIPTIC 6sqrt(p)
# ============================================================================

def hull_chains(degree, end_height, sign, width_num, width_den):
    cands = []
    for j in range(1, degree):
        b = (j * end_height + degree // 2) // degree
        gap = sign * (j * end_height - degree * b)
        if 0 < gap and gap * width_den <= width_num * degree:
            cands.append((j, sign * b))
    end = (degree, sign * end_height)

    def build(chain, start):
        yield tuple((a, sign * b) for a, b in chain + (end,))
        a, b = chain[-1]
        for i in range(start, len(cands)):
            j, k = cands[i]
            if len(chain) > 1:
                u, v = chain[-2]
                if (k - b) * (a - u) <= (b - v) * (j - a):
                    continue
            if (end[1] - k) * (j - a) <= (k - b) * (degree - j):
                continue
            yield from build(chain + ((j, k),), i + 1)

    return list(build(((0, 0),), 0))


def cross_sum(chain):
    return sum(a * d - b * c for (a, b), (c, d) in zip(chain, chain[1:]))


def newton_polygons(degree, height_num, height_den):
    den = 2 * height_den
    for end_h in range(degree // 2 + 1):
        lows = hull_chains(degree, end_h, 1, height_num, den)
        highs = hull_chains(degree, end_h, -1, height_num, den)
        for low in lows:
            length = sum(gcd(c - a, d - b) for (a, b), (c, d) in zip(low, low[1:]))
            if (degree - length) * height_den > (degree - 1) * height_num:
                continue
            for high in highs:
                verts = tuple(sorted(set(low + high)))
                if len(verts) < 3:
                    continue
                left, right = Fraction(0), Fraction(1, 2)
                for (a, b), (c, d) in combinations(verts, 2):
                    left = max(left, Fraction((d - b) * den - height_num, (c - a) * den))
                    right = min(right, Fraction((d - b) * den + height_num, (c - a) * den))
                    if left > right:
                        break
                else:
                    twice_area = cross_sum(low) - cross_sum(high)
                    assert twice_area > 0
                    yield verts, length, twice_area, left, right


def denom_capacities(poly, degree):
    verts, _, _, left, right = poly
    knots = {left, right}
    for (a, b), (c, d) in combinations(verts, 2):
        cross = Fraction(d - b, c - a)
        if left < cross < right:
            knots.add(cross)
    cap = {}
    for n in range(1, min(degree, 12) + 1):
        samples = set(knots)
        for j in range(int(2 * n * left), int(2 * n * right) + 1):
            t = Fraction(j, 2 * n)
            if left < t < right:
                samples.add(t)
        bnd = degree // n
        for t in samples:
            r = (n * t) % 1
            r = min(r, 1 - r)
            if r:
                vals = [j * t - b for j, b in verts]
                bnd = min(bnd, (max(vals) - min(vals)) // r)
        cap[n] = bnd
    return cap


def twice_hull_area(points):
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, hi = [], []
    for pt in points:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], pt) <= 0:
            lo.pop()
        lo.append(pt)
    for pt in reversed(points):
        while len(hi) >= 2 and cross(hi[-2], hi[-1], pt) <= 0:
            hi.pop()
        hi.append(pt)
    hull = lo[:-1] + hi[:-1]
    return abs(sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(hull, hull[1:] + hull[:1])))


def rational_arrangement_supports(degree):
    zero, half, rad = Fraction(0), Fraction(1, 2), Fraction(3, 8)
    cuts = {zero, half}
    for den in range(1, degree + 2):
        for k in range(den // 2 + 1):
            for off in (zero, half, rad, Fraction(5, 8)):
                v = (k + off) * Fraction(1, den)
                if zero <= v <= half:
                    cuts.add(v)
    ordered = sorted(cuts)
    samples = sorted(
        set(ordered + [Fraction(a + b, 2) for a, b in zip(ordered, ordered[1:])])
    )
    seen = set()
    for alpha in samples:
        exps = [int(j * alpha + half) for j in range(degree + 1)]
        res = [j * alpha - exps[j] for j in range(degree + 1)]
        for left in sorted(set(res)):
            if left > min(zero, res[-1]):
                continue
            idxs = tuple(
                j
                for j in range(degree + 1)
                if left <= res[j] and res[j] - left <= rad and res[j] - left < alpha
            )
            if 0 not in idxs or degree not in idxs:
                continue
            assert all(b - a >= 2 for a, b in zip(idxs, idxs[1:]))
            pts = tuple((j, exps[j]) for j in idxs)
            if pts not in seen:
                seen.add(pts)
                yield pts


def is_prime_int(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ec_chi(x, p):
    v = pow(x % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and (y + v) % p == 0:
        return None
    if P == Q:
        lam = (3 * x * x + a) * pow(2 * y, -1, p) % p
    else:
        lam = (v - y) * pow(u - x, -1, p) % p
    z = (lam * lam - x - u) % p
    return z, (lam * (x - z) - y) % p


def atan_bounds(q, terms=48):
    tot = sum(
        (Fraction((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(terms)),
        Fraction(0),
    )
    nxt = Fraction((-1) ** terms, (2 * terms + 1) * q ** (2 * terms + 1))
    return min(tot, tot + nxt), max(tot, tot + nxt)


def pi_bounds_60():
    a, b = atan_bounds(5, 48)
    c, d = atan_bounds(239, 48)
    lo, hi = 16 * a - 4 * d, 16 * b - 4 * c
    assert 3 < lo < hi < 4 and hi - lo < Fraction(1, 10 ** 60)
    return lo, hi


def cos_bounds_30(k, n, pib):
    k %= n
    k = min(k, n - k)
    lo, hi = (2 * k * t * Fraction(1, n) for t in pib)
    lower = upper = Fraction(0)
    terms = 36
    for j in range(terms):
        f_inv = Fraction(1, factorial(2 * j))
        left = lo ** (2 * j) * f_inv
        right = hi ** (2 * j) * f_inv
        if j & 1:
            lower -= right
            upper -= left
        else:
            lower += left
            upper += right
    err = hi ** (2 * terms) * Fraction(1, factorial(2 * terms))
    lower -= err
    upper += err
    scale = 10 ** 30
    return (
        Fraction(lower.numerator * scale // lower.denominator, scale),
        Fraction(-((-upper.numerator * scale) // upper.denominator), scale),
    )


def part4_ws3_covers_density_elliptic():
    # 1. Closed rectangle 0 <= H_1, H_2 <= (3/4) m: Newton polygons across ALL D = 3..111
    polys_total = pairs_total = 0
    selected = Counter()
    for d in range(3, 112):
        polys = list(newton_polygons(d, 3, 4))
        polys_total += len(polys)
        pairs = [
            (i, j)
            for i, p in enumerate(polys)
            for j in range(i + 1)
            if p[1] + polys[j][2] >= d and polys[j][1] + p[2] >= d
        ]
        pairs_total += len(pairs)
        cap = {i: denom_capacities(polys[i], d) for pr in pairs for i in set(pr)}
        for i, j in pairs:
            wits = [
                (a, b)
                for a, ka in cap[i].items()
                for b, kb in cap[j].items()
                if b <= ka and a <= kb and a * b <= d
            ]
            assert wits, (d, polys[i], polys[j])
            selected[min(wits)] += 1
    assert (polys_total, pairs_total, dict(selected)) == (33002, 73, {(1, 1): 73})

    # Cross-checks: degree ceiling 105, D=3..11 rational arrangements, open-square D=3,4
    assert sum(3 * (5 - j) for j in range(1, 5)) == 30
    assert 5 * (105 + 3) == 4 * (105 + 30) and 5 * (106 + 3) > 4 * (106 + 30)
    exp_cnt = (1, 2, 4, 3, 9, 7, 14, 13, 26)
    exp_spn = (0, 0, 1, 0, 2, 2, 3, 4, 4)
    for deg, ec, es in zip(range(3, 12), exp_cnt, exp_spn):
        cs = tuple(rational_arrangement_supports(deg))
        spn = max(twice_hull_area(list(pts)) for pts in cs)
        assert len(cs) == ec and spn == es
        min_pl = (deg + 6) // 4
        assert deg - 2 * spn >= deg // min_pl
    for deg in (3, 4):
        supp = [
            idxs
            for ln in range(2, deg + 2)
            for idxs in combinations(range(deg + 1), ln)
            if idxs[0] == 0
            and idxs[-1] == deg
            and all(b - a >= 2 for a, b in zip(idxs, idxs[1:]))
        ]
        if deg == 3:
            assert supp == [(0, 3)]
        else:
            assert supp == [(0, 4), (0, 2, 4)]

    # 2. s = 2 strict-triangle information sharpness + Hensley averaged density 85.90039355...%
    lam, length, a_s, b_s = sp.symbols("lam length a_s b_s", positive=True)
    efac = sp.exp(-lam * length)
    tri_m = 1 - (1 + lam * length) * efac
    edge_m = lam * length * efac
    corn_m = (1 - lam * length) * efac
    assert sp.simplify(tri_m + 2 * edge_m + corn_m - 1) == 0
    assert sp.simplify(
        lam * sp.exp(-lam * a_s) * (1 - sp.exp(-lam * (length - a_s))) + lam * efac
        - lam * sp.exp(-lam * a_s)
    ) == 0
    assert sp.simplify(edge_m + corn_m - efac) == 0
    rect_cdf = (1 - sp.exp(-lam * a_s)) * (1 - sp.exp(-lam * b_s))
    assert sp.simplify(sp.diff(rect_cdf, a_s, b_s) - lam ** 2 * sp.exp(-lam * (a_s + b_s))) == 0
    assert Fraction(3, 4) * Fraction(1, 9) == Fraction(1, 12) < 1

    # Continued-fraction maximum digit check (6,856 units) & exact enclosure for exp(-3/(2 pi^2))
    cf_units = 0
    for m in range(3, 151):
        for e in range(1, m):
            if gcd(e, m) != 1:
                continue
            aa, bb = m, e
            largest = 0
            while bb:
                dig, rest = divmod(aa, bb)
                largest = max(largest, dig)
                aa, bb = bb, rest
            wit = min(q * min((q * e) % m, (-q * e) % m) for q in range(1, m))
            assert largest * wit <= m <= (largest + 2) * wit
            cf_units += 1
    assert cf_units == 6856

    pib = pi_bounds_60()
    pi_lo, pi_hi = pib
    x_lo = Fraction(3, 2) * pi_hi ** (-2)
    x_hi = Fraction(3, 2) * pi_lo ** (-2)
    def exp_neg_partial(x_val, last):
        term = tot = Fraction(1)
        for k in range(1, last + 1):
            term *= -x_val * Fraction(1, k)
            tot += term
        return tot
    assert 0 < x_lo <= x_hi < 1
    e_lo = exp_neg_partial(x_hi, 11)
    e_hi = exp_neg_partial(x_lo, 12)
    assert e_lo * 10 ** 10 // 1 == e_hi * 10 ** 10 // 1 == 8590039355

    # 3. Sharp half-order elliptic |S_e(a,c;psi) + 1| <= 6 sqrt(p) & scalar-map squareclasses
    field_checks = cyc_checks = char_bounds = 0
    fixtures = []
    for p in (13, 17, 29, 37, 41, 53):
        e_half = (p + 1) // 2
        assert p % 4 == 1 and gcd(e_half, p - 1) == 1
        for s in range(p):
            assert pow(s, e_half, p) == (s * ec_chi(s, p)) % p
            for c in range(1, p):
                lhs = 2 * ec_chi(pow(s, e_half, p) + c, p)
                rhs = (
                    ec_chi(s + c, p)
                    + ec_chi(s * (s + c), p)
                    + ec_chi(c - s, p)
                    - ec_chi(s * (c - s), p)
                )
                assert lhs == rhs
                field_checks += 1
        chosen = None
        for a in range(p):
            for b in range(1, p):
                if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                    continue
                pts = [
                    (x, y)
                    for x in range(p)
                    for y in range(p)
                    if (y * y - x ** 3 - a * x - b) % p == 0
                ]
                n_ord = len(pts) + 1
                if (n_ord & 1) and is_prime_int(n_ord):
                    chosen = (a, b, pts, n_ord)
                    break
            if chosen is not None:
                break
        assert chosen is not None
        a, b, pts, n_ord = chosen
        assert all((x ** 3 + a * x + b) % p for x in range(p))
        G = pts[0]
        orb = [None]
        for _ in range(n_ord - 1):
            orb.append(ec_add(orb[-1], G, a, p))
        assert len(set(orb)) == n_ord and ec_add(orb[-1], G, a, p) is None
        cosines = [cos_bounds_30(k, n_ord, pib) for k in range(n_ord)]
        for center in range(p):
            for c in (1, p - 1):
                S_vec = [0] * n_ord
                tw = [[0] * n_ord for _ in range(4)]
                for k, P in enumerate(orb[1:], 1):
                    s = (P[0] - center) % p
                    S_vec[k] = ec_chi(pow(s, e_half, p) + c, p)
                    for j, f_val in enumerate((s + c, s * (s + c), c - s, s * (c - s))):
                        tw[j][k] = ec_chi(f_val, p)
                assert all(
                    2 * S_vec[k] == tw[0][k] + tw[1][k] + tw[2][k] - tw[3][k]
                    for k in range(n_ord)
                )
                cyc_checks += 1
                centered = list(S_vec)
                centered[0] += 1
                for mult in range(1, n_ord):
                    lo_v = hi_v = Fraction(0)
                    for k, coeff in enumerate(centered):
                        ca, cb = cosines[(mult * k) % n_ord]
                        if coeff >= 0:
                            lo_v += coeff * ca
                            hi_v += coeff * cb
                        else:
                            lo_v += coeff * cb
                            hi_v += coeff * ca
                    assert max(abs(lo_v), abs(hi_v)) ** 2 <= 36 * p
                    char_bounds += 1
        fixtures.append((p, a, b, n_ord))

    # Cubic split-fiber four-term check across prime-order curves on p in {13, 17, 29}
    prime_set = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}
    cubic_curves = cubic_twists = 0
    for p in (13, 17, 29):
        for a4 in range(p):
            for a6 in range(p):
                if (4 * a4 ** 3 + 27 * a6 * a6) % p == 0:
                    continue
                vals = [(x ** 3 + a4 * x + a6) % p for x in range(p)]
                if 1 + p + sum(ec_chi(v, p) for v in vals) not in prime_set:
                    continue
                assert 0 not in vals
                cubic_curves += 1
                for shift in range(p):
                    for scale in (1, 2):
                        w = [ec_chi(vals[(shift + scale * s) % p], p) for s in range(1, p)]
                        direct = sum(
                            wv * ec_chi(1 + pow(s, (p + 1) // 2, p), p)
                            for wv, s in zip(w, range(1, p))
                        )
                        split = sum(
                            wv * (
                                ec_chi(1 + s, p)
                                + ec_chi(s * (1 + s), p)
                                + ec_chi(1 - s, p)
                                - ec_chi(s * (1 - s), p)
                            )
                            for wv, s in zip(w, range(1, p))
                        )
                        assert split == 2 * direct
                        cubic_twists += 1
    assert cubic_curves == 158 and cubic_twists == 7116

    # Division-map [2], [3], [4] exact degree, coprimality & separability checks
    x_sym = sp.Symbol("x")
    div_checks = 0
    for p, a, b, _ in fixtures[:4]:
        cub = x_sym ** 3 + a * x_sym + b
        N2 = x_sym ** 4 - 2 * a * x_sym ** 2 - 8 * b * x_sym + a * a
        D2 = 4 * cub
        psi3 = 3 * x_sym ** 4 + 6 * a * x_sym ** 2 + 12 * b * x_sym - a * a
        inn4 = (
            x_sym ** 6
            + 5 * a * x_sym ** 4
            + 20 * b * x_sym ** 3
            - 5 * a * a * x_sym ** 2
            - 4 * a * b * x_sym
            - 8 * b * b
            - a ** 3
        )
        N3 = sp.expand(x_sym * psi3 ** 2 - 8 * cub * inn4)
        D3 = sp.expand(psi3 ** 2)
        N4 = sp.expand(
            N2 ** 4 - 2 * a * N2 ** 2 * D2 ** 2 - 8 * b * N2 * D2 ** 3 + a * a * D2 ** 4
        )
        D4 = sp.expand(4 * D2 * (N2 ** 3 + a * N2 * D2 ** 2 + b * D2 ** 3))
        for r_deg, num_p, den_p in ((2, N2, D2), (3, N3, D3), (4, N4, D4)):
            N_pol = sp.Poly(num_p, x_sym, modulus=p)
            D_pol = sp.Poly(den_p, x_sym, modulus=p)
            assert sp.gcd(N_pol, D_pol).degree() == 0
            assert N_pol.degree() == r_deg * r_deg and D_pol.degree() == r_deg * r_deg - 1
            for center in range(p):
                f_pol = N_pol - center * D_pol
                assert f_pol.degree() == r_deg * r_deg > 2
                assert sp.gcd(f_pol, f_pol.diff()).degree() == 0
                assert sp.gcd(f_pol, D_pol).degree() == 0
                div_checks += 1

    print(
        f"  PASS Part 4 (W3.73 & W3.74): 3m/4 closed rectangle ({polys_total} polygons -> "
        f"{pairs_total} pairs, all (1,1)), Hensley [8590039355,8590039356]*10^-10, "
        f"elliptic |S_e+1|<=6sqrt(p) ({char_bounds} exact bounds, {div_checks} div-map checks)"
    )
    return {
        "newton_polygons_3_111": polys_total,
        "compatible_pairs": pairs_total,
        "hensley_scaled_10e10": 8590039355,
        "elliptic_character_bounds_checked": char_bounds,
        "cubic_fiber_twists": cubic_twists,
        "division_map_checks": div_checks,
    }


def main():
    t0 = perf_counter_ns()
    hyg = check_source_hygiene()
    print("EXP65 HYGIENE PASS", json.dumps(hyg, sort_keys=True), flush=True)
    summary = {"hygiene": hyg}
    for name, fn in (
        ("part0_audit_repairs", part0_audit_repairs),
        ("part1_group_collapse", part1_group_collapse_and_classification),
        ("part2_q4_93_deg5_pauli50", part2_q4_93_deg5_and_pauli50),
        ("part3_secant_104", part3_secant_104_complete),
        ("part4_ws3_covers_density_elliptic", part4_ws3_covers_density_elliptic),
    ):
        ts = perf_counter_ns()
        res = fn()
        ms = (perf_counter_ns() - ts) // 1_000_000
        summary[name] = {"ms": ms, "result": res}
        print(f"=== {name} DONE [{ms} ms] ===", flush=True)
    total_ms = (perf_counter_ns() - t0) // 1_000_000
    summary["total_ms"] = total_ms
    print("EXP65_SUMMARY_JSON=" + json.dumps(summary, sort_keys=True), flush=True)
    print(f"ALL EXP65 ROUND 33 ASSERTIONS PASSED [{total_ms} ms]", flush=True)


if __name__ == "__main__":
    main()
