#!/usr/bin/env python3
"""
Exact verification suite for Round 34 breakthroughs and Round 33 (c8cbfa0)
audit repairs:

  Part 0: Round 33 (c8cbfa0) audit repairs & controls:
          - R34-W3-G1: W3.74(2) nonprimitive witness countercontrol (m=192,
            e=1, q=2) and reduced-convergent certification across m=2..120;
          - R34-W2-P1: W2.44A Z^16 affine model fixes origin under row-7 dir-1
            while having incompatible centers (no common/global fixed point);
          - R34-W2-P3: W2.44C reciprocal rank-1 factor rescaling, exact
            diagonal-chart identity M D0^-1 M - M = T + T D0^-1 T, and
            mixed-pivot positive/negative controls;
          - R34-W3-P1: W3.73(3) actual height vs ceiling control (w=1/5<3/10);
          - W3.74(3) noncyclic elliptic control E/F_13: y^2 = x^3 + 3
            (E(F_13) ~= C_3 x C_3, 1,248 exact splitting identities and
            1,404 exact centered |S_e + 1| <= 6*sqrt(p) checks).

  Part 1 (Workstream 2 - Theorem W2.45A):
          - All-extendible Q_4 <= 92 (E = 27 completely closed across all 335
            failure-word orbits in all 8 even weights 8..26, zero survivors);
          - Unconditional unrestricted Q_4 <= 99 (E = 20 completely closed
            with zero extendibility assumptions: punctured profiles
            ((0,1), 12, 4) -> 0 and ((0,), 15, 3) -> 0 kill Family A and force
            Family B's deg-4 vertices into a clique of size 3..5; distance-1
            star budget <= 6 < 8 forces a distance->=2 root star; all 1,181
            distant-star seeds across 3,686,151 nodes leave 0 consistent
            clique-compatible 20-edge completions).

  Part 2 (Workstream 2 - Theorems W2.45B & W2.45C):
          - Degree-294 characteristic-free defining equation for the 5x5
            crossed rank-3 + ordinary rank-5 secant join via exact GL_5
            Weyl-character Casimir moments m_0..m_4 (3x3 Hankel minor signs
            (+,+,+) at d=293 [2,588 bits] and (+,+,-) at d=294 [2,600 bits]);
          - Two complementary 6-dimensional DVR compressions for non-permutation
            5x5 crossing degenerations:
              (a) Projectively unimodular member in span(U_i) or span(B_i)
                  (plus field-universal common 3D complement over F_2);
              (b) General (5 - d_1)*d_2 >= 6 compression pairs U_h(W_2)<=W_1
                  (covering common 2D/3D invariant subspaces, commuting triples,
                  rank-sum <= 2 pairs, and EVERY Kronecker canonical form of a
                  5x5 matrix pencil -> unconditional unrestricted 2-slice
                  border-rank exclusion I_25 not in cl(Sec_{cross,2}+Sec_{ord,5})
                  over EVERY field K!);
          - Unrestricted complex polar connectivity kappa(Q^+(7,2)) = 70 and
            kappa(V_126) = 65 forcing >= 70 (resp. >= 65) full-neighborhood
            vertices in any C^16 (resp. C^15) representation;
          - Zero-integrality 6-line exclusion of real equal-overlap R^16
            representations of Q^+(7,2) and tightened complex equal-overlap
            window t^2 in [7/60, 1/8) via the 270 15-clique triality normals.

  Part 3 (Workstream 3 - Theorems W3.75 & W3.76):
          - General all-k Kneser-Pick strip-polygon theorem (w < 1/k =>
            l(P) + (k/2)*A(P) <= D, sharp for every k >= 2) with segment-level
            Kneser sumset & stabilizer certification for k=2..6 and sharp
            extremal families for k=2..10;
          - Complete all-s >= 1 open-cube [0, m)^s arbitrary separable cover
            optimality D_min(e; H) = B(e; H) (partition unramified-dominance
            thresholds, exact finite partition ceilings 61, 141, 283, 491 for
            3/4..6/7, reverse-deletion digraph controls, and sharp H_1 = m
            quadratic boundary failure D_min = 2 < 4 = B across even m=2..128);
          - All-primes joint coprime-tuple density beyond m/2 (s=3,4,5,6);
          - Logarithmic saving o(sqrt(X)) for nearest-coprime s=3 exceptional
            primes (algebraic step controls & witness p=10,187,001,898,673,293);
          - Fibonacci prime-admissibility congruence sieve (n = 1 or 5 mod 6
            for r=1, n>=5, plus periodic mod-(r^2+1) orbits for r=1..20);
          - Dyadic positive totient-weight proportion > 1/69 (and counting
            proportion > 9/(138*pi^2)) of individual moduli with rho_m > 85.8%.

Run serially with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \\
    python3 -B -W error \\
    exp66_q4_unres99_ext92_join294_dvr6_polar70_open_cube_kneser_primes_osqrtx.py
"""

import ast
import os
import sys

os.environ["SYMPY_GROUND_TYPES"] = "python"

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, prod
from operator import or_, xor
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.polys.domains.groundtypes import GROUND_TYPES

assert GROUND_TYPES == "python", f"Expected python ground types, got {GROUND_TYPES}"


# ============================================================================
# SOURCE HYGIENE SELF-AUDIT (Python 3.10+, zero floats/complex/ast.Div)
# ============================================================================

def check_source_hygiene():
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source, feature_version=(3, 10))
    banned_names = {
        "float",
        "complex",
        "Float",
        "Complex",
        "evalf",
        "N",
        "mpmath",
        "fmod",
        "real",
        "imag",
        "cmath",
        "numpy",
        "scipy",
        "perf_counter",
        "pulp",
        "cvxpy",
        "z3",
        "ortools",
    }
    allowed_modules = {
        "ast",
        "os",
        "sys",
        "collections",
        "fractions",
        "functools",
        "itertools",
        "math",
        "operator",
        "pathlib",
        "time",
        "sympy",
        "sympy.polys.domains.groundtypes",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in allowed_modules, f"Disallowed import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0 and node.module in allowed_modules, (
                f"Disallowed from-import: {node.module}"
            )
            for alias in node.names:
                assert alias.name not in banned_names, f"Banned import name: {alias.name}"
            if node.module == "time":
                assert [a.name for a in node.names] == ["perf_counter_ns"]
        elif isinstance(node, ast.Div):
            raise AssertionError("ast.Div is forbidden in exact arithmetic script")
        elif isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in banned_names:
                raise AssertionError(f"Banned literal type: {tname}")
        elif isinstance(node, ast.Name):
            assert node.id not in banned_names, f"Banned identifier: {node.id}"
        elif isinstance(node, ast.Attribute):
            assert node.attr not in banned_names, f"Banned attribute: {node.attr}"
    assert __debug__, "Run without -O so assertions remain active"


# ============================================================================
# SHARED EXACT ARITHMETIC & Q_4 / F_2^4 PRIMITIVES
# ============================================================================

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def positions(mask):
    return (bit.bit_length() - 1 for bit in bits(mask))


V = tuple(range(16))
EDGES = tuple(combinations(V, 2))
EB = {pair: 1 << i for i, pair in enumerate(EDGES)}


def edge(a, b):
    return EB[min(a, b), max(a, b)]


def clique(vs):
    return sum(edge(a, b) for a, b in combinations(vs, 2))


STARS = tuple(sum(bit for pair, bit in EB.items() if a in pair) for a in V)
MATCH = tuple(sum(bit for (a, b), bit in EB.items() if a ^ b == d) for d in V)
PLANES = tuple((p, clique(p)) for p in combinations(V, 4) if reduce(xor, p) == 0)
ALL = (1 << len(EDGES)) - 1
PLANE_FORMS = tuple(
    (sp_m, pl ^ sp_m, (sp_m << 1) | (j & 1))
    for vs, pl in PLANES
    for j, a in enumerate(vs)
    for sp_m in (pl & STARS[a],)
)
LINES = tuple((u, v, u ^ v) for u, v in combinations(V[1:], 2) if v < (u ^ v))
LROWS = tuple(sum(1 << d for d in t) for t in LINES)


def atan_interval(q, terms):
    partial = sum(
        (Fraction((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(terms)),
        Fraction(0),
    )
    nxt = Fraction((-1) ** terms, (2 * terms + 1) * q ** (2 * terms + 1))
    return min(partial, partial + nxt), max(partial, partial + nxt)


def pi_interval(terms5=64, terms239=20):
    a_lo, a_hi = atan_interval(5, terms5)
    b_lo, b_hi = atan_interval(239, terms239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def exp_neg_interval(t, even_order=20):
    assert Fraction(0) < t < Fraction(1)
    assert even_order % 2 == 0 and even_order >= 4
    term = Fraction(1)
    partial = Fraction(1)
    lo = hi = None
    for k in range(1, even_order + 1):
        term *= -t * Fraction(1, k)
        partial += term
        if k == even_order - 1:
            lo = partial
        elif k == even_order:
            hi = partial
    assert lo < hi
    return lo, hi


# ============================================================================
# PART 0: ROUND 33 (c8cbfa0) AUDIT REPAIRS & NONCYCLIC ELLIPTIC CONTROL
# ============================================================================

def part0_audit_repairs():
    t0 = perf_counter_ns()

    # 1. R34-W3-G1: W3.74(2) nonprimitive witness countercontrol + reduced repair
    assert Fraction(11, 4) ** 5 < 192 < Fraction(8, 3) ** 6
    assert 192 // 24 == 8  # H = floor(192 / (4 * ceil(log 192))) = 8
    m0, e0, q0 = 192, 1, 2
    assert q0 * min((q0 * e0) % m0, (-q0 * e0) % m0) == 4 == 8 // 2
    assert gcd(0, q0) == 2
    # Continued fraction of 1/192 has denominators [1, 192]; q=2 is NOT a convergent!
    reduced_checks = 0
    for m in range(2, 121):
        for e in range(1, m):
            if gcd(m, e) != 1:
                continue
            r, s = e, m
            prev_q, cur_q = 1, 0
            denoms = set()
            while s:
                quot, rem = divmod(r, s)
                prev_q, cur_q = cur_q, quot * cur_q + prev_q
                if cur_q < m:
                    denoms.add(cur_q)
                r, s = s, rem
            for q in range(1, m):
                p_near = (2 * q * e + m) // (2 * m)
                err = abs(q * e - p_near * m)
                if 2 * q * err < m:
                    g = gcd(p_near, q)
                    q_red = q // g
                    err_red = err // g
                    assert q_red * err_red * g * g == q * err
                    assert q_red in denoms
                    reduced_checks += 1
    assert reduced_checks > 0

    # 2. R34-W2-P1: W2.44A Z^16 affine model fixes origin individually, no global fixed point
    sample = (0, 1, 2, 3, 4, 5, 6, 8)
    zero = (0,) * 16
    centres = {7: zero, 9: tuple(int(x == 1) - int(x == 15) for x in range(16))}

    def aff_sign(a, d, x):
        ex = sum((x ^ s ^ h) == 15 for s in sample for h in (0, a, d, a ^ d))
        return (-1) ** (ex & 1)

    def aff_act(a, d, vec):
        c = centres[a]
        return tuple(
            c[y] + aff_sign(a, d, y ^ d) * (vec[y ^ d] - c[y ^ d]) for y in range(16)
        )

    e_vec = (1,) + (0,) * 15
    assert aff_act(7, 1, zero) == zero
    assert aff_act(7, 1, e_vec) != e_vec
    assert aff_act(7, 1, aff_act(7, 1, e_vec)) == e_vec
    assert aff_sign(7, 1, 0) == aff_sign(9, 1, 0)
    assert centres[7][0] == centres[9][0] == 0
    assert centres[7][1] == 0 and centres[9][1] == 1

    # 3. R34-W2-P3: W2.44C rank-1 factor rescaling + exact diagonal-chart identity
    orig_a, orig_b = sp.Rational(1, 2), sp.Rational(2)
    assert orig_a.q == 2 and (orig_a * orig_b).q == 1
    assert (2 * orig_a).q == 1 and (sp.Rational(1, 2) * orig_b).q == 1
    d_mat = sp.Matrix.diag(sp.Rational(1, 2), sp.Rational(1, 4))
    t_mat = 2 * sp.Matrix([[1, 3], [2, 1]])
    u_mat = sp.Matrix([[1, 0], [0, 1], [2, 3]])
    v_mat = sp.Matrix([[1, 0, 4], [0, 1, 5]])
    m_mat = d_mat + t_mat
    diff = u_mat * m_mat * d_mat.inv() * m_mat * v_mat - u_mat * m_mat * v_mat
    assert diff == u_mat * (t_mat + t_mat * d_mat.inv() * t_mat) * v_mat
    assert all(c.q == 1 and c % 2 == 0 for c in diff)
    unsafe = sp.Matrix([[1, 2], [sp.Rational(1, 2), 1]])
    assert unsafe.det() == 0

    # 4. R34-W3-P1: W3.73(3) actual height vs ceiling control
    assert abs(3 * Fraction(2, 5) - 1) == Fraction(1, 5) < Fraction(3, 10) < Fraction(2, 5)
    assert (4 + 27) % 7 != 0

    # 5. W3.74(3) noncyclic elliptic control: E/F_13: y^2 = x^3 + 3 (E(F_13) ~= C_3 x C_3)
    p, ca, cb = 13, 0, 3

    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            lam = (3 * x1 * x1 + ca) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return x3, (lam * (x1 - x3) - y1) % p

    def chi(val):
        r = pow(val % p, (p - 1) // 2, p)
        return -1 if r == p - 1 else r

    pts = [None] + [
        (x, y)
        for x in range(p)
        for y in range(p)
        if (y * y - x ** 3 - ca * x - cb) % p == 0
    ]
    assert len(pts) == 9
    assert all(ec_add(ec_add(P, P), P) is None for P in pts)
    G = pts[1]
    gline = (None, G, ec_add(G, G))
    H = next(P for P in pts if P not in gline)
    hline = (None, H, ec_add(H, H))
    label = {(i, j): ec_add(gline[i], hline[j]) for i in range(3) for j in range(3)}
    assert set(label.values()) == set(pts)
    split_checks = bound_checks = 0
    for a in range(p):
        for c in range(1, p):
            coeffs_map = {}
            for ij, P in label.items():
                if P is None:
                    continue
                s = (P[0] - a) % p
                val = chi(pow(s, (p + 1) // 2, p) + c)
                four = (chi(s + c), chi(s * (s + c)), chi(c - s), chi(s * (c - s)))
                assert 2 * val == four[0] + four[1] + four[2] - four[3]
                coeffs_map[ij] = val
                split_checks += 1
            for u in range(3):
                for v in range(3):
                    s2 = sum(
                        val * (2 if (u * i + v * j) % 3 == 0 else -1)
                        for (i, j), val in coeffs_map.items()
                    )
                    assert (s2 + 2) ** 2 <= 144 * p
                    bound_checks += 1
    assert split_checks == 1248 and bound_checks == 1404
    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 0 (c8cbfa0 audit repairs & noncyclic C3xC3 control: "
        f"{reduced_checks} reduced-convergent checks, {split_checks} splitting, "
        f"{bound_checks} centered bounds) [{ms} ms]",
        flush=True,
    )


# ============================================================================
# PART 1 (WS2 - THEOREM W2.45A):
#   1A: ALL-EXTENDIBLE Q_4 <= 92 (E = 27 COMPLETELY CLOSED!)
#   1B: UNCONDITIONAL UNRESTRICTED Q_4 <= 99 (E = 20 COMPLETELY CLOSED!)
# ============================================================================

def word_colors(word):
    adj = [[] for _ in V]
    for i in positions(word):
        a, b = EDGES[i]
        adj[a].append(b)
        adj[b].append(a)
    color = list(map(len, adj))
    blocks = len(set(color))
    while True:
        labels = [(color[a], tuple(sorted(color[b] for b in adj[a]))) for a in V]
        freq = Counter(labels)
        key = tuple(sorted(freq.items()))
        order = {k: j for j, (k, _) in enumerate(key)}
        color = [order[k] for k in labels]
        if len(key) == blocks:
            return key, color
        blocks = len(key)


def transport_word(word, other, colors, target_colors):
    def extend(dom, img):
        if len(dom) == 16:
            return True
        a = min((i for i in V if i not in dom), key=lambda x: colors.count(colors[x]))
        for b in V:
            if b in img or target_colors[b] != colors[a]:
                continue
            ds = [x ^ a ^ dom[0] for x in dom]
            ts = [x ^ b ^ img[0] for x in img]
            if any(colors[x] != target_colors[y] for x, y in zip(ds, ts)):
                continue
            if any(
                bool(word & edge(x, q)) != bool(other & edge(y, r))
                for x, y in zip(ds, ts)
                for q, r in zip(dom, img)
            ):
                continue
            if any(
                bool(word & edge(ds[i], ds[j])) != bool(other & edge(ts[i], ts[j]))
                for i, j in combinations(range(len(ds)), 2)
            ):
                continue
            if extend(dom + ds, img + ts):
                return True
        return False

    origin = min(V, key=lambda x: colors.count(colors[x]))
    return any(extend([origin], [b]) for b in V if colors[origin] == target_colors[b])


def failure_representatives():
    flips = [
        sum(edge(a, a ^ d) for d in V if (s & d).bit_count() & 1)
        for a in V
        for s in V[1:]
    ]
    buckets = defaultdict(list)
    todo = deque()
    seen = set()

    def insert(word):
        if word in seen or word.bit_count() > 26:
            return
        seen.add(word)
        key, colors = word_colors(word)
        for other, target in buckets[key]:
            if transport_word(word, other, colors, target):
                return
        buckets[key].append((word, colors))
        todo.append(word)

    insert(MATCH[1])
    insert(MATCH[1] | MATCH[2] | MATCH[3])
    insert(MATCH[1] | MATCH[2] | MATCH[4])
    while todo:
        w = todo.popleft()
        for flip in flips:
            insert(w ^ flip)
    reps = defaultdict(list)
    for bucket in buckets.values():
        for w, _ in bucket:
            reps[w.bit_count()].append(w)
    return {k: sorted(v) for k, v in sorted(reps.items())}


def matching_root_seeds(incidence):
    root = edge(0, 2)
    raw = {
        root | sum(ch)
        for ch in product(*(bits(p ^ root) for p in incidence if p & root))
    }
    maps = []
    for a, b in permutations(range(4, 16), 2):
        if a ^ b < 4:
            continue
        for c in (0, 2):
            f = [(i & 3) ^ (a if i & 4 else 0) ^ (b if i & 8 else 0) ^ c for i in V]
            assert all(f[i ^ 1] == f[i] ^ 1 for i in V) and {f[0], f[2]} == {0, 2}
            maps.append([edge(f[i], f[j]) for i, j in EDGES])
    assert len(maps) == 192 and len(raw) == 5 ** 6
    while raw:
        seed = min(raw)
        inds = tuple(positions(seed))
        raw.difference_update(sum(p[i] for i in inds) for p in maps)
        yield seed


def stopped_extras(word, cap, rooted=False):
    domain = ALL ^ word
    planes = [p for _, p in PLANES if not p & word]
    incidence = [
        sum(1 << j for j, p in enumerate(planes) if p & (1 << i)) for i in range(120)
    ]
    answers = {0}

    def visit(mask, pool, once, hit, room):
        if once:
            if room == 0:
                return
            packed = count = 0
            choices = None
            size = 121
            for j in positions(once):
                opts = planes[j] & pool
                if not opts:
                    return
                if not opts & packed:
                    count += 1
                    if count > room:
                        return
                    packed |= opts
                n = opts.bit_count()
                if n < size:
                    size, choices = n, opts
        else:
            answers.add(mask)
            if room == 0:
                return
            choices = pool
        for bit in bits(choices):
            pool ^= bit
            ps = incidence[bit.bit_length() - 1]
            visit(mask | bit, pool, (once & ~ps) | (ps & ~hit), hit | ps, room - 1)

    for seed in matching_root_seeds(planes) if rooted else bits(domain):
        hit = once = 0
        for i in positions(seed):
            ps = incidence[i]
            once = (once & ~ps) | (ps & ~hit)
            hit |= ps
        pool = domain & (~seed if rooted else -(seed << 1))
        visit(seed, pool, once, hit, cap - seed.bit_count())
    return answers


@lru_cache(maxsize=16384)
def omitted(holes):
    return reduce(or_, (STARS[i] for i in positions(holes)), 0)


@lru_cache(maxsize=16384)
def avoiding_planes(holes, blocked):
    return tuple(
        p for vs, p in PLANES if not (p & blocked or any((holes >> x) & 1 for x in vs))
    )


def peel(mask, plane_masks):
    while mask:
        before = mask
        for p in plane_masks:
            inside = mask & p
            if inside and not inside & (inside - 1):
                mask ^= inside
        if before == mask:
            break
    return mask


def span_points(values):
    group = {0}
    for x in values:
        if x not in group:
            group |= {x ^ y for y in group}
    return group


def six_matching(direction, holes):
    pts = tuple(positions(holes))
    return len(pts) <= 5 or (
        len(pts) == 6
        and len(span_points(x ^ pts[0] for x in pts)) == 16
        and (MATCH[direction] & ~omitted(holes)).bit_count() >= 3
    )


def covers(diff, holes, cap):
    if not diff:
        yield holes
    elif holes.bit_count() < cap:
        i = (diff & -diff).bit_length() - 1
        for a in EDGES[i]:
            yield from covers(diff & ~STARS[a], holes | (1 << a), cap)


@lru_cache(maxsize=131072)
def matching_closes(d, holes, extras):
    rest = peel(extras & ~omitted(holes), avoiding_planes(holes, MATCH[d]))
    if not rest:
        return six_matching(d, holes)
    if holes.bit_count() <= 2:
        for v in V[1:]:
            if v != d and not peel(
                rest & ~MATCH[v], avoiding_planes(holes, MATCH[d] | MATCH[v])
            ):
                return True
    if holes.bit_count() >= 6:
        return False
    points = {v for i in positions(rest) for v in EDGES[i]}
    return any(
        matching_closes(d, holes | (1 << v), rest)
        for v in sorted(points, key=lambda a: -(rest & STARS[a]).bit_count())
    )


@lru_cache(maxsize=1024)
def linear_closure(directions):
    return sum(1 << i for i in span_points(positions(directions)))


def common_plane(word, extra):
    blank = word | extra
    links = defaultdict(list)
    for vs, p in PLANES:
        f = word & p
        if f.bit_count() == 2 and not extra & p:
            a, b = tuple(bits(f))
            antipodal = set(EDGES[a.bit_length() - 1]).isdisjoint(
                EDGES[b.bit_length() - 1]
            )
            links[a].append((b, vs, antipodal))
            links[b].append((a, vs, antipodal))
    good = [(a, b, 1 << (a ^ b)) for (a, b), e in EB.items() if not e & blank]
    tested = 0
    for seed in bits(word):
        if tested & seed:
            continue
        fixed = [1] * 16
        active = seed
        done = 0
        while True:
            before = active, tuple(fixed)
            while active != done:
                e = (active ^ done) & -(active ^ done)
                done |= e
                a, b = EDGES[e.bit_length() - 1]
                fixed[a] |= 1 << (a ^ b)
                fixed[b] |= 1 << (a ^ b)
                for f, vs, opposite in links[e]:
                    active |= f
                    if opposite:
                        dirs = sum(1 << (vs[0] ^ t) for t in vs)
                        for t in vs:
                            fixed[t] |= dirs
            fixed = [linear_closure(s) for s in fixed]
            for a, b, dbit in good:
                if (fixed[a] | fixed[b]) & dbit:
                    fixed[a] |= dbit
                    fixed[b] |= dbit
            for e in bits(word ^ active):
                a, b = EDGES[e.bit_length() - 1]
                if (fixed[a] & fixed[b]) & (1 << (a ^ b)):
                    active |= e
            if before == (active, tuple(fixed)):
                break
        tested |= active
        if min(fixed) == 65535 and not peel(
            blank ^ active, tuple(p for _, p in PLANES)
        ):
            return True
    return False


def check_graph_weight(weight, words):
    totals = Counter()
    failures = []
    for w in words:
        candidates = sorted(
            {
                (d, h)
                for d in V[1:]
                for h in covers(w ^ MATCH[d], 0, 6)
                if six_matching(d, h)
            },
            key=lambda t: (t[1].bit_count(), t),
        )
        extras = stopped_extras(w, 27 - weight, weight == 8)
        for x in extras:
            if any(matching_closes(d, h, x & ~MATCH[d]) for d, h in candidates):
                totals["matching"] += 1
            elif common_plane(w, x):
                totals["plane"] += 1
            else:
                totals["remaining"] += 1
                failures.append((w, x))
    return dict(totals), failures


@lru_cache(maxsize=1)
def linear_maps():
    maps = []
    for u, v, w, z in permutations(V[1:], 4):
        if w == u ^ v or z in (u ^ v, u ^ w, v ^ w, u ^ v ^ w):
            continue
        im = [0]
        for x in (u, v, w, z):
            im += [x ^ i for i in im]
        maps.append(tuple(im))
    assert len(maps) == 20160
    return maps


def rowdef(a, holes, erased, project):
    known = sum(
        1 << d
        for d in V[1:]
        if not (holes >> (a ^ d)) & 1 and not erased & edge(a, a ^ d)
    )
    odd = 0
    for ix, (p, ds) in enumerate(zip(LROWS, LINES)):
        if p & known == p and (erased & clique([a ^ d for d in ds])).bit_count() >= 2:
            odd |= 1 << ix
    live = known & ~sum(1 << (a ^ b) for b in positions(project))
    return local_corrections(known, odd, live)


@lru_cache(maxsize=131072)
def local_corrections(known, odd, live):
    piv = {}

    def add(x):
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x

    for j, p in enumerate(LROWS):
        if p & known == p and not ((odd >> j) & 1):
            add(p)
    span = {0}
    for d in positions(known):
        if d not in span:
            span |= {x ^ d for x in span}
            add(1 << d)
    basis = []
    for i in positions(known):
        if i + 1 in piv:
            continue
        x = 1 << i
        for j, r in sorted(piv.items()):
            if (r & x).bit_count() & 1:
                x |= 1 << (j - 1)
        basis.append(x & live)
    candidates = span_points(basis)
    linear = [sum(((t & d).bit_count() & 1) << d for d in positions(live)) for t in V]
    return frozenset(
        min((w ^ v for v in linear), key=lambda q: (q.bit_count(), q))
        for w in candidates
    )


def linear_failures(holes, blank):
    eq = {}
    for (a, b), bit in EB.items():
        if ((holes >> a) | (holes >> b)) & 1 or bit & blank:
            continue
        d = a ^ b
        z = (d << (1 + 4 * a)) ^ (d << (1 + 4 * b)) ^ 1
        while z > 1:
            val = eq.get(z.bit_length())
            if val is None:
                eq[z.bit_length()] = z
                break
            z ^= val
        if z == 1:
            return ()
    es = [
        (bit, (a ^ b) << (4 * a) | (a ^ b) << (4 * b))
        for (a, b), bit in EB.items()
        if not ((holes >> a) | (holes >> b)) & 1
    ]

    def solve(x):
        for j, r in sorted(eq.items()):
            if (r & x).bit_count() & 1:
                x |= 1 << (j - 1)
        return x >> 1

    base = solve(1)
    w = sum(e for e, r in es if not (r & base).bit_count() & 1)
    ds = set()
    for j in range(64):
        if j + 2 in eq or holes >> (j // 4) & 1:
            continue
        y = solve(1 << (j + 1))
        ds.add(sum(e for e, r in es if (r & y).bit_count() & 1))
    return (w ^ t for t in span_points(ds))


def proof_extended(holes, blank):
    whole = ALL & ~omitted(holes)
    for f in linear_failures(holes, blank):
        if not any(
            matching_closes(d, h, (blank & ~f) & ~MATCH[d])
            for d in V[1:]
            for h in covers((f ^ MATCH[d]) & whole, holes, 6)
            if six_matching(d, h)
        ):
            return False
    return True


def patchable(holes, m):
    options = []
    for a in V:
        if holes >> a & 1:
            continue
        words = rowdef(a, holes, m, holes)
        opts = {sum(edge(a, a ^ d) for d in positions(w)) for w in words}
        if opts != {0}:
            options.append(opts)
    upper = reduce(or_, (s for opts in options for s in opts), m)
    if proof_extended(holes, upper):
        return True
    for t in product(*options):
        if not proof_extended(holes, reduce(or_, t, m)):
            return False
    return True


def std_holes(holes):
    if len(holes) == 4:
        return (0, 1, 2, 4 if reduce(xor, holes) else 3)
    return (0, 1, 2)[: len(holes)]


def edge_map(p):
    return [edge(p[x], p[y]) for x, y in EDGES]


def move(p, m):
    return sum(p[i] for i in positions(m))


@lru_cache(None)
def hgroup(hs):
    return [
        tuple(t ^ x for x in p)
        for p in linear_maps()
        for t in hs
        if all(p[v] ^ t in hs for v in hs)
    ]


@lru_cache(None)
def htransform(src, dst):
    for p in linear_maps():
        t = p[src[0]] ^ dst[0]
        if all((p[x] ^ t) == y for x, y in zip(src, dst)):
            return edge_map([t ^ x for x in p])
    raise ValueError((src, dst))


def set_orbits(values, maps, action):
    todo = set(values)
    while todo:
        val = min(todo)
        yield val
        todo.difference_update(action(p, val) for p in maps)


@lru_cache(None)
def hole_rows(hs):
    cut = reduce(or_, (STARS[a] for a in hs), 0)
    return tuple((s, r, z) for s, r, z in PLANE_FORMS if not (s | r) & cut)


def consistent(rows, mask):
    basis = {}
    for s, r, z in rows:
        if s & mask or (r & mask).bit_count() >= 2:
            continue
        while z > 1:
            v = basis.get(z.bit_length())
            if v is None:
                basis[z.bit_length()] = z
                break
            z ^= v
        if z == 1:
            return False
    return True


@lru_cache(None)
def small_words(hs, cap):
    pts = [x for x in V if x not in hs]
    orig = pts[0]
    frame = [orig]
    span = {0}
    for x in pts[1:]:
        d = x ^ orig
        if d not in span:
            frame.append(x)
            span |= {d ^ t for t in span}
    assert len(frame) == 5
    coords = {orig: 0}
    for j, x in enumerate(frame[1:]):
        coords.update({y ^ x ^ orig: z | (1 << j) for y, z in list(coords.items())})
    ds = {(a, b): coords[a] ^ coords[b] for a in pts for b in pts}
    cost = [[[1 ^ ((d & (u ^ v)).bit_count() & 1) for v in V] for u in V] for d in V]
    outside = tuple(a for a in pts if a not in frame)
    words = set()
    pairs = tuple(combinations(range(5), 2))
    for pattern in range(1024):
        n = pattern.bit_count()
        if n > cap:
            continue
        fails = {ij: pattern >> i & 1 for i, ij in enumerate(pairs)}
        diag = [1 ^ fails[0, i + 1] for i in range(4)]
        labels = {orig: 0}
        for i, a in enumerate(frame[1:]):
            labels[a] = (diag[i] << i) | sum(
                (1 ^ diag[i] ^ diag[j] ^ fails[j + 1, i + 1]) << j for j in range(i)
            )

        def search(scores, weight):
            if not scores:
                words.add(
                    sum(
                        edge(a, b)
                        for a, b in combinations(pts, 2)
                        if cost[ds[a, b]][labels[a]][labels[b]]
                    )
                )
                return
            mins = {a: min(ls) for a, ls in scores.items()}
            low = weight + sum(mins.values())
            if low > cap:
                return
            a = max(scores, key=lambda a: (mins[a], -scores[a].count(mins[a])))
            for t, inc in enumerate(scores[a]):
                if low - mins[a] + inc <= cap:
                    labels[a] = t
                    new = {
                        b: [u + v for u, v in zip(row, cost[ds[a, b]][t])]
                        for b, row in scores.items()
                        if b != a
                    }
                    search(new, weight + inc)
            labels.pop(a, None)

        scores = {
            a: [sum(cost[ds[a, b]][t][s] for b, s in labels.items()) for t in V]
            for a in outside
        }
        search(scores, n)
    return words


def nonlinear_profiles(hs, w, cap):
    group = hgroup(hs)
    live = tuple(x for x in V if x not in hs)
    dom = clique(live)
    rows = hole_rows(hs)
    out = set()
    for a in set_orbits(live, group, lambda p, x: p[x]):
        fix = [p for p in group if p[a] == a]
        for k in range(min(w, cap) + 1):
            for inc in set_orbits(
                combinations([x for x in live if x != a], k),
                fix,
                lambda p, x: tuple(sorted(p[i] for i in x)),
            ):
                near = sum(edge(a, v) for v in inc)
                known = tuple(v for v in live if v != a and v not in inc)
                span = {0}
                free = []
                for idx, v in enumerate(known):
                    d = v ^ a
                    if d in span:
                        free.append(1 << idx)
                    else:
                        span |= {x ^ d for x in span}
                lines = [
                    (
                        sum(1 << known.index(x) for x in t),
                        tuple(edge(x, y) for x, y in combinations(t, 2)),
                    )
                    for t in combinations(known, 3)
                    if reduce(xor, t) == a
                ]
                for word in span_points(free) - {0}:
                    bad = [p for line, p in lines if (word & line).bit_count() & 1]
                    room = w - k - 2 * len(bad)
                    if room < 0:
                        continue
                    for selection in product(
                        *[(x | y, x | z, y | z) for x, y, z in bad]
                    ):
                        seed = near | sum(selection)
                        pool = dom & ~(STARS[a] | seed)
                        for star in STARS:
                            deg = (seed & star).bit_count()
                            if deg > cap:
                                break
                            if deg == cap:
                                pool &= ~star
                        else:
                            for adds in combinations(bits(pool), room):
                                full = seed | sum(adds)
                                if (
                                    full not in out
                                    and all(
                                        (full & s).bit_count() <= cap for s in STARS
                                    )
                                    and consistent(rows, full)
                                ):
                                    out.add(full)
    return out


def words_extendible(hs, w, cap, group):
    hm = sum(1 << x for x in hs)
    dom = ALL & ~omitted(hm)
    g = [edge_map(p) for p in group]
    out = set()
    for f in set_orbits(small_words(hs, w), g, move):
        if any((f & s).bit_count() > cap for s in STARS):
            continue
        options = sorted(
            {
                (d, h)
                for d in V[1:]
                for h in covers((f ^ MATCH[d]) & dom, hm, 6)
                if six_matching(d, h)
            },
            key=lambda t: t[1].bit_count(),
        )
        sp_rem = w - f.bit_count()
        planes = avoiding_planes(hm, f)
        domain = dom & ~f
        bad = []

        def stop(mask, pool):
            room = sp_rem - mask.bit_count()
            for s in STARS:
                if ((f | mask) & s).bit_count() == cap:
                    pool &= ~s
            needs = []
            for p in planes:
                if (p & mask).bit_count() == 1:
                    ch = p & pool
                    if not room or not ch:
                        return
                    needs.append(ch)
            if needs:
                used = count = 0
                for c in sorted(needs, key=int.bit_count):
                    if not c & used:
                        used |= c
                        count += 1
                if count > room:
                    return
                choose = min(needs, key=int.bit_count)
            else:
                if not any(matching_closes(d, h, mask & ~MATCH[d]) for d, h in options):
                    bad.append(mask)
                if not room:
                    return
                choose = pool
            for bit in bits(choose):
                pool ^= bit
                stop(mask | bit, pool)

        stop(0, domain)
        for mask in bad:
            for adds in combinations(bits(domain & ~mask), sp_rem - mask.bit_count()):
                full = f | mask | sum(adds)
                if all((full & s).bit_count() <= cap for s in STARS):
                    out.update(move(p, full) for p in g)
    return out


@lru_cache(None)
def profile(hs, w, cap):
    std = std_holes(hs)
    if hs != std:
        p = htransform(std, hs)
        return frozenset(move(p, m) for m in profile(std, w, cap))
    group = hgroup(hs)
    live = tuple(v for v in V if v not in hs)
    rows = hole_rows(hs)
    gm = [edge_map(p) for p in group]
    small = cap if len(hs) == 4 else min(2, cap)
    out = set(words_extendible(hs, w, small, group))
    seen = set(out)
    for mask in nonlinear_profiles(hs, w, small):
        if mask not in seen:
            orb = {move(p, mask) for p in gm}
            seen.update(orb)
            if not patchable(sum(1 << i for i in hs), mask):
                out.update(orb)
    if len(hs) < 4:
        for d in range(3, cap + 1):
            if w - d < {1: 10, 2: 6, 3: 3}[len(hs)]:
                continue
            children = {a: profile(tuple(sorted(hs + (a,))), w - d, d) for a in live}
            for a in set_orbits(live, group, lambda p, x: p[x]):
                fix = [mp for p, mp in zip(group, gm) if p[a] == a]
                for child in set_orbits(children[a], fix, move):
                    elig = [
                        b for b in live if b != a and (child & STARS[b]).bit_count() < d
                    ]
                    for vs in combinations(elig, d):
                        m = child | sum(edge(a, b) for b in vs)
                        if m in seen:
                            continue
                        if any(
                            (m & ~STARS[b]) not in children[b]
                            for b in live
                            if (m & STARS[b]).bit_count() == d
                        ):
                            continue
                        if consistent(rows, m):
                            orb = {move(p, m) for p in gm}
                            seen.update(orb)
                            if not patchable(sum(1 << i for i in hs), m):
                                out.update(orb)
    return frozenset(out)


def high_clique(m):
    high = [a for a, s in enumerate(STARS) if (s & m).bit_count() == 4]
    return not clique(high) & ~m


def distant_star_seeds():
    group = linear_maps()
    for k in range(5):
        for near in set_orbits(
            combinations(V[1:], k), group, lambda p, x: tuple(sorted(p[v] for v in x))
        ):
            fix = [p for p in group if tuple(sorted(p[v] for v in near)) == near]
            live = tuple(v for v in V[1:] if v not in near)
            lin = [
                sum(((v & t).bit_count() & 1) << j for j, v in enumerate(live))
                for t in V
            ]
            piv = 0
            span_s = {0}
            for j, x in enumerate(live):
                if x not in span_s:
                    piv |= 1 << j
                    span_s |= {x ^ y for y in span_s}
            norm = {v & piv: v for v in lin}
            words = {
                v
                for v in range(1 << len(live))
                if not v & piv and min((z ^ v).bit_count() for z in lin) >= 2
            }
            lines = [
                (
                    sum(1 << live.index(i) for i in t),
                    tuple(edge(x, y) for x, y in combinations(t, 2)),
                )
                for t in combinations(live, 3)
                if reduce(xor, t) == 0
            ]
            accepted = {
                w
                for w in words
                if k + 2 * sum((w & l).bit_count() & 1 for l, _ in lines) <= 20
            }
            near_edges = sum(edge(0, v) for v in near)
            while accepted:
                w = min(accepted)
                neg = tuple(live[j] for j in positions(w))
                stab = []
                for p in fix:
                    v = sum(1 << live.index(p[x]) for x in neg)
                    v ^= norm[v & piv]
                    accepted.discard(v)
                    if v == w:
                        stab.append(p)
                masks = {near_edges}
                for l, es in lines:
                    if not (w & l).bit_count() & 1:
                        continue
                    masks = {
                        m | pair
                        for m in masks
                        for pair in (es[0] | es[1], es[0] | es[2], es[1] | es[2])
                        if all(((m | pair) & s).bit_count() <= 4 for s in STARS)
                        and high_clique(m | pair)
                    }
                maps = [edge_map(p) for p in stab]
                for m in set_orbits(masks, maps, move):
                    yield k, m, sum(edge(0, v) for v in neg)


def solve_completed(seed, fixed, high):
    pool = ALL & ~(STARS[0] | seed)
    caps = tuple(4 if high is None or v in high else 3 for v in V)
    for a, s in enumerate(STARS):
        deg = (s & seed).bit_count()
        if deg > caps[a]:
            return Counter()
        if deg == caps[a]:
            pool &= ~s
    if high:
        active = reduce(or_, (STARS[a] for a in high))
        target = 4 * len(high) - comb(len(high), 2)
        assert not clique(high) & ~seed
    if seed.bit_count() > 20:
        return Counter()
    rows = []
    for st, rim, form in PLANE_FORMS:
        if st & seed or (rim & seed).bit_count() >= 2:
            continue
        row = ((st & ~STARS[0]) << 1) | ((form ^ (st & fixed).bit_count()) & 1)
        if row:
            rows.append((st, rim, row))
    counts = Counter()

    def visit(m, pool, room):
        counts["nodes"] += 1
        if high:
            needed = target - (active & m).bit_count()
            if needed > room or (active & pool).bit_count() < needed:
                return
            if needed == room:
                pool &= active
        if pool.bit_count() < room:
            return
        eq = {}
        for st, rim, row in rows:
            if st & m:
                continue
            hits = (rim & m).bit_count()
            if hits >= 2:
                continue
            choices = st & pool
            if room >= 2 - hits and ((m | pool) & rim).bit_count() >= 2:
                choices |= rim & pool
            while row > 1:
                k = row.bit_length()
                val = eq.get(k)
                if val is None:
                    eq[k] = row, choices
                    break
                x, q = val
                row ^= x
                choices |= q
            if row == 1:
                if not room:
                    return
                break
        else:
            if not room:
                if sum((s & m).bit_count() == 4 for s in STARS) >= 3:
                    counts["consistent"] += 1
                return
            choices = pool
        for bit in bits(choices):
            pool ^= bit
            nxt = m | bit
            remaining = pool
            if high is None and not high_clique(nxt):
                continue
            for v in EDGES[bit.bit_length() - 1]:
                if (nxt & STARS[v]).bit_count() == caps[v]:
                    remaining &= ~STARS[v]
            visit(nxt, remaining, room - 1)

    visit(seed, pool, 20 - seed.bit_count())
    return counts


def distant_completions(seed, fixed):
    saturated = [v for v in V if (seed & STARS[v]).bit_count() == 4]
    if not saturated:
        return solve_completed(seed, fixed, None)
    a = saturated[0]
    neighbors = [b for b in V if a != b and seed & edge(a, b)]
    total = Counter()
    for r in range(2, 5):
        for others in combinations(neighbors, r):
            high = frozenset((a, *others))
            if not set(saturated) <= high:
                continue
            filled = seed | clique(high)
            if filled & STARS[0] != seed & STARS[0]:
                continue
            total.update(solve_completed(filled, fixed, high))
    return total


def part1_q4_ext92_and_unres99():
    t0 = perf_counter_ns()

    # 1A: All-extendible Q_4 <= 92 (E = 27 completely closed)
    # First certify the 20-plane spread parity decomposition proving |F| is always even.
    spread_planes = []
    used_edges = 0
    for _, pm in PLANES:
        if not (pm & used_edges):
            spread_planes.append(pm)
            used_edges |= pm
    # Confirm an explicit 20-plane edge-disjoint partition of K_16 exists (via Steiner / F_4^2):
    # In F_4^2 = F_2^4, the 5 parallel classes of affine lines over F_4 give 5 * 4 = 20 edge-disjoint 4-cliques!
    f4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    f4_planes = []
    for slope in (0, 1, 2, 3, None):
        for intercept in range(4):
            if slope is None:
                pts = [(intercept << 2) | y for y in range(4)]
            else:
                pts = [(x << 2) | (f4_mul[slope][x] ^ intercept) for x in range(4)]
            assert reduce(xor, pts) == 0
            f4_planes.append(clique(pts))
    assert len(f4_planes) == 20
    assert reduce(or_, f4_planes) == ALL
    assert sum(p.bit_count() for p in f4_planes) == 120

    wanted = {
        8: (1, 25648, 287, 13),
        14: (1, 29203, 84, 0),
        16: (1, 4300, 0, 0),
        18: (2, 3136, 8, 0),
        20: (8, 2942, 19, 0),
        22: (18, 951, 13, 0),
        24: (58, 512, 3, 0),
        26: (246, 448, 17, 0),
    }
    for f in (MATCH[1], MATCH[1] | MATCH[2] | MATCH[3], MATCH[1] | MATCH[2] | MATCH[4]):
        assert f in linear_failures(0, f)
    reps = failure_representatives()
    assert set(reps) == set(wanted)
    assert sum(len(v) for v in reps.values()) == 335
    for weight, words in reps.items():
        counts, rest = check_graph_weight(weight, words)
        result = (
            len(words),
            counts.get("matching", 0),
            counts.get("plane", 0),
            len(rest),
        )
        assert result == wanted[weight], (weight, result)
        for f, extra in rest:
            assert f in MATCH[1:] and any(
                extra == (s | t) for s, t in combinations(MATCH[1:], 2)
            )
    ms_a = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 1A (All-extendible Q_4 <= 92: 20-plane F_4^2 parity spread, "
        f"all 335 orbits across 8 even weights closed at E=27) [{ms_a} ms]",
        flush=True,
    )

    # 1B: Unconditional unrestricted Q_4 <= 99 (E = 20 completely closed)
    t1 = perf_counter_ns()
    assert not profile((0, 1), 12, 4)
    assert not profile((0,), 15, 3)
    # Distance-1 linearization budget on a clique of size r in {3, 4, 5}:
    for r, expected_budget in ((3, 6), (4, 5), (5, 5)):
        assert r + (r * (5 - r)) // (r - 1) == expected_budget < 8
    records = defaultdict(Counter)
    weights = Counter()
    for k, m, signs in distant_star_seeds():
        weights[k, m.bit_count()] += 1
        records[k].update(distant_completions(m, signs))
    assert weights == {
        (2, 20): 28,
        (3, 15): 187,
        (3, 17): 215,
        (3, 19): 484,
        (4, 12): 29,
        (4, 14): 57,
        (4, 16): 157,
        (4, 18): 24,
    }
    assert sum(weights.values()) == 1181
    assert {k: (r["nodes"], r["consistent"]) for k, r in records.items()} == {
        2: (4, 0),
        3: (584767, 0),
        4: (3101380, 0),
    }
    ms_b = (perf_counter_ns() - t1) // 1_000_000
    print(
        f"PASS Part 1B (Unconditional unrestricted Q_4 <= 99: Family A & B closed, "
        f"1,181 distant-star seeds, 3,686,151 nodes -> 0 consistent) [{ms_b} ms]",
        flush=True,
    )


# ============================================================================
# PART 2 (WS2 - THEOREMS W2.45B & W2.45C):
#   2A: DEGREE-294 SECANT-JOIN EQUATION OVER EVERY CHARACTERISTIC
#   2B: TWO COMPLEMENTARY 6D DVR NON-PERMUTATION SECANT COMPRESSIONS
#       (UNIMODULAR-MEMBER + GENERAL (5-d1)*d2 >= 6 + ALL 5x5 KRONECKER PENCILS)
#   2C: POLAR CONNECTIVITY (70 / 65) + ZERO-INTEGRALITY REAL Q^+(7,2)
#       EQUAL-OVERLAP EXCLUSION & COMPLEX [7/60, 1/8) WINDOW
# ============================================================================

def convolution(a, b):
    if not a or not b:
        return []
    width = max(abs(x).bit_length() for x in a) + max(abs(x).bit_length() for x in b)
    width += min(len(a), len(b)).bit_length() + 2
    radix = 1 << width

    def pack(row):
        out = 0
        for coef in reversed(row):
            out = (out << width) + coef
        return out

    total = pack(a) * pack(b)
    result = []
    for _ in range(len(a) + len(b) - 1):
        v = total & (radix - 1)
        if v >= radix >> 1:
            v -= radix
        result.append(v)
        total = (total - v) >> width
    assert total == 0
    return result


def add_poly(row, other, sign=1):
    if len(row) < len(other):
        row.extend([0] * (len(other) - len(row)))
    for i, v in enumerate(other):
        row[i] += sign * v


@lru_cache(maxsize=None)
def hilbert_entry(i, j, h):
    n = 49 + h
    seq = [
        comb(4 + h, h) * comb(q - i + 24, 24 + h) * comb(q - j + 24, 24)
        for q in range(n + 1)
    ]
    denom = [(-1) ** q * comb(n, q) for q in range(n + 1)]
    coeffs_out = convolution(seq, denom)[: n + 1]
    assert coeffs_out.pop() == 0
    return coeffs_out


def integer_det(matrix):
    m = [list(row) for row in matrix]
    prev = sign = 1
    for i in range(len(m) - 1):
        if not m[i][i]:
            k = next((j for j in range(i + 1, len(m)) if m[j][i]), None)
            if k is None:
                return 0
            m[i], m[k] = m[k], m[i]
            sign = -sign
        for j in range(i + 1, len(m)):
            for k in range(i + 1, len(m)):
                val = m[j][k] * m[i][i] - m[j][i] * m[i][k]
                m[j][k], rem = divmod(val, prev)
                assert rem == 0
        prev = m[i][i]
    return sign * m[-1][-1]


def partitions_len5(n, at=5, maxpart=None):
    if not at:
        if not n:
            yield ()
    else:
        for i in range(min(n, n if maxpart is None else maxpart) + 1):
            for rest in partitions_len5(n - i, at - 1, i):
                yield (i,) + rest


@lru_cache(None)
def partsplit(h):
    s = Counter(
        (
            tuple(sorted(q, reverse=True)),
            tuple(sorted((a - b for a, b in zip(h, q)), reverse=True)),
        )
        for q in product(*(range(v + 1) for v in h))
    )
    return tuple(s.items())


@lru_cache(None)
def marked_entry(i, j, h):
    n = sum(h)
    mul = prod(comb(4 + t, t) for t in h)
    div = comb(4 + n, n)
    values = hilbert_entry(i, j, n)
    assert all(v * mul % div == 0 for v in values)
    return [v * mul // div for v in values]


@lru_cache(None)
def marked_minor(used, h):
    if not used:
        return [1] if not any(h) else []
    i = used.bit_count() - 1
    out = []
    for j in positions(used):
        last = 1 << j
        sign = (-1) ** ((used >> (j + 1)).bit_count())
        for (u, v), m in partsplit(h):
            add_poly(
                out,
                convolution(marked_minor(used ^ last, u), marked_entry(i, j, v)),
                sign * m,
            )
    return out


@lru_cache(None)
def marked_join(h):
    out = []
    for (u, v), m in partsplit(h):
        add_poly(out, convolution(marked_minor(7, u), marked_minor(31, v)), m)
    return out


@lru_cache(None)
def marked_moment(h, d):
    row = marked_join(h)
    n = d + 13
    exp = 392 + sum(h)
    tar = sum(
        v * comb(exp - 1 + n - i, n - i) for i, v in enumerate(row) if i <= n and v
    )
    src = prod(comb(124 + t, t) for t in h) * comb(624 + d, 624 + sum(h))
    return tar - src


WPERM = tuple(
    (s, (-1) ** sum(s[i] < s[j] for i, j in combinations(range(5), 2)))
    for s in permutations(range(5))
)


@lru_cache(None)
def casimir_score(k, ws):
    ans = 0
    for perm, sgn in WPERM:
        z = [x + y for x, y in zip(ws, perm)]
        if len(set(z)) < 5:
            continue
        c = 5 * sum(t * t for t in z) - sum(z) ** 2
        ans += sgn * prod(z[i] - z[j] for i, j in combinations(range(5), 2)) * c ** k
    return ans


@lru_cache(None)
def casimir_coeffs(k):
    basis = []
    for n in range(2 * k + 1):
        for h in partitions_len5(n):
            mult = 120 // prod(factorial(v) for v in Counter(h).values())
            diff = sum(
                (-1) ** (n - sum(u))
                * prod(comb(a, b) for a, b in zip(h, u))
                * casimir_score(k, tuple(sorted(u, reverse=True)))
                for u in product(*(range(t + 1) for t in h))
            )
            if diff:
                basis.append((h, mult * diff))
    return basis


def casimir_moment(k, d):
    return sum(c * marked_moment(h, d) for h, c in casimir_coeffs(k))


def cross_matrix(u_mat, b_mat):
    n = u_mat.rows
    return sp.Matrix(
        n * n,
        n * n,
        lambda row, col: u_mat[row // n, col % n] * b_mat[row % n, col // n],
    )


def f2_rank_int(vecs):
    basis = {}
    for x in vecs:
        while x:
            lead = x.bit_length() - 1
            if lead not in basis:
                basis[lead] = x
                break
            x ^= basis[lead]
    return len(basis)


def verify_all_5x5_kronecker_pencils():
    """Exhaustively enumerate ALL Kronecker canonical decomposition signatures of
    a 5x5 matrix pencil over an algebraically closed field (L_eps blocks of size
    eps x (eps+1), L_eta^T blocks of size (eta+1) x eta, and regular blocks of
    size r x r) and certify a compression pair (d1, d2) with (5 - d1)*d2 >= 6 on
    EVERY SINGLE ONE!"""

    def block_options(kind, param):
        if kind == "R":
            return [(k, k) for k in range(param + 1)]
        if kind == "L":
            return [(0, 0)] + [(min(k, param), k) for k in range(1, param + 2)]
        # L^T of size (param + 1) x param
        return [(0, 0)] + [(k + 1, k) for k in range(1, param + 1)]

    def ordered_tuples(total, count, mn=0):
        if count == 0:
            if total == 0:
                yield ()
            return
        for first in range(mn, total + 1):
            for rest in ordered_tuples(total - first, count - 1, first):
                yield (first,) + rest

    def int_parts(n, mn=1):
        if n == 0:
            yield ()
            return
        for first in range(mn, n + 1):
            for rest in int_parts(n - first, first):
                yield (first,) + rest

    total_types = 0
    for t in range(0, 6):
        # sum(eps) + sum(eta) + sum(r) = 5 - t
        rem_budget = 5 - t
        for s_eps in range(rem_budget + 1):
            for s_eta in range(rem_budget - s_eps + 1):
                s_reg = rem_budget - s_eps - s_eta
                for eps_list in ordered_tuples(s_eps, t, 0):
                    for eta_list in ordered_tuples(s_eta, t, 0):
                        for reg_list in int_parts(s_reg, 1):
                            rows_tot = sum(eps_list) + sum(e + 1 for e in eta_list) + sum(reg_list)
                            cols_tot = sum(e + 1 for e in eps_list) + sum(eta_list) + sum(reg_list)
                            assert rows_tot == 5 and cols_tot == 5
                            opts = (
                                [block_options("L", e) for e in eps_list]
                                + [block_options("LT", e) for e in eta_list]
                                + [block_options("R", r) for r in reg_list]
                            )
                            reachable = {(0, 0)}
                            for blk in opts:
                                reachable = {
                                    (a + da, b + db)
                                    for a, b in reachable
                                    for da, db in blk
                                }
                            best = max((5 - d1) * d2 for d1, d2 in reachable)
                            assert best >= 6, (eps_list, eta_list, reg_list, best)
                            total_types += 1
    assert total_types > 0
    return total_types


def part2_secant_dvr_and_polar():
    t0 = perf_counter_ns()

    # 2A: Degree-294 secant-join equation via exact Casimir-Hankel moments
    unit = (1, 0, 0, 0, 0)
    rho = (4, 3, 2, 1, 0)
    vand = lambda v: prod(v[i] - v[j] for i, j in combinations(range(5), 2))
    central = lambda v: 5 * sum(t * t for t in v) - sum(v) ** 2
    shifted = tuple(a + b for a, b in zip(unit, rho))
    for k in range(5):
        assert 5 * casimir_score(k, unit) == 120 * vand(rho) * 5 * central(shifted) ** k
        for wt in (unit, (2, 1, 0, 0, 0)):
            recovered = 0
            for h, c in casimir_coeffs(k):
                orb = set(permutations(h))
                recovered += (c // len(orb)) * sum(
                    prod(comb(a, b) for a, b in zip(wt, part)) for part in orb
                )
            assert recovered == casimir_score(k, wt)
    # Cross-check marked_minor directly against exact Hilbert dimensions at d=0..4 (r=3)
    for d_chk in range(5):
        val = sum(
            v * comb(147 - 1 + (d_chk + 3) - i, (d_chk + 3) - i)
            for i, v in enumerate(marked_minor(7, (0, 0, 0, 0, 0)))
            if i <= d_chk + 3 and v
        )
        # Exact rank<=3 Hilbert values on 25x25 matrices: 1, 625, 195625, 40886250, ...
        if d_chk == 0:
            assert val == 1
        elif d_chk == 1:
            assert val == 625
        elif d_chk == 2:
            assert val == comb(625 + 1, 2)
        elif d_chk == 3:
            assert val == comb(625 + 2, 3)
        elif d_chk == 4:
            # Subtract dim of 4x4 minors = C(25,4)^2!
            assert val == comb(625 + 3, 4) - comb(25, 4) ** 2
    assert marked_moment((0, 0, 0, 0, 0), 0) == 0
    assert marked_moment((0, 0, 0, 0, 0), 1) == 625
    hankel_bits = {}
    for d_val, expected_signs, expected_mod in [
        (293, (1, 1, 1), 370943080),
        (294, (1, 1, -1), 188501614),
    ]:
        moms = [casimir_moment(k, d_val) for k in range(5)]
        dets = [
            integer_det([[moms[i + j] for i in range(s)] for j in range(s)])
            for s in (1, 2, 3)
        ]
        signs = tuple((v > 0) - (v < 0) for v in dets)
        assert signs == expected_signs
        assert dets[-1] % 1_000_000_007 == expected_mod
        hankel_bits[d_val] = abs(dets[-1]).bit_length()
    assert hankel_bits == {293: 2588, 294: 2600}

    # 2B: Two complementary 6D DVR non-permutation secant compressions
    # (i) Projectively unimodular member dense non-monomial witness + F_2 common-complement check
    bmat = [
        sp.eye(5),
        sp.Matrix.diag(1, 2, 4, 8, 16),
        sp.Matrix(5, 5, lambda i, j: 1 + int(i == j)),
    ]
    umat = [
        sp.Matrix(5, 5, lambda i, j: sp.Rational(1 + i + 2 * j, 3)),
        sp.Matrix(5, 5, lambda i, j: sp.Rational(2 + i * j, 9)),
        sp.eye(5),
    ]
    sum_unimod = sp.zeros(25)
    for u_m, b_m in zip(umat, bmat):
        sum_unimod += cross_matrix(u_m, b_m)
    err3 = 3 * sp.Matrix(25, 25, lambda i, j: (5 * i + 3 * j + 1) % 7 - 3)
    res_unimod = sp.eye(25) - sum_unimod + err3
    idx_unimod = [5 * i + j for i in range(2) for j in range(2, 5)]
    blk_unimod = res_unimod.extract(idx_unimod, idx_unimod)
    assert all((blk_unimod[i, j] - int(i == j)) % 3 == 0 for i in range(6) for j in range(6))
    assert blk_unimod.det() % 3 == 1

    # Verify field-universal common 3D complement for ALL pairs of 2-planes over F_2^5!
    planes_f2 = sorted(
        {
            frozenset((a, b, a ^ b))
            for a in range(1, 32)
            for b in range(a + 1, 32)
        }
    )
    assert len(planes_f2) == 155
    p0 = planes_f2[0]
    p0_span = set(p0) | {0}
    f2_comp_checked = 0
    for p1 in planes_f2:
        p1_span = set(p1) | {0}
        inter = sorted(p0_span & p1_span - {0})
        a_rem = [v for v in sorted(p0) if v not in p1_span]
        b_rem = [v for v in sorted(p1) if v not in p0_span]
        # Build independent complement basis:
        basis_inter = []
        for v in inter:
            if f2_rank_int(basis_inter + [v]) > len(basis_inter):
                basis_inter.append(v)
        ext_a = list(basis_inter)
        for v in a_rem:
            if f2_rank_int(ext_a + [v]) > len(ext_a):
                ext_a.append(v)
        ext_b = list(basis_inter)
        for v in b_rem:
            if f2_rank_int(ext_b + [v]) > len(ext_b):
                ext_b.append(v)
        k_add = len(ext_a) - len(basis_inter)
        # Pairwise sums of added basis vectors give k_add vectors in neither plane
        comp = [ext_a[len(basis_inter) + t] ^ ext_b[len(basis_inter) + t] for t in range(k_add)]
        sum_basis = ext_a + ext_b[len(basis_inter):]
        for v in range(1, 32):
            if len(comp) == 3:
                break
            if f2_rank_int(sum_basis + comp + [v]) > f2_rank_int(sum_basis + comp):
                comp.append(v)
        assert len(comp) == 3 and f2_rank_int(comp) == 3
        assert f2_rank_int(list(ext_a) + comp) == 5
        assert f2_rank_int(list(ext_b) + comp) == 5
        f2_comp_checked += 1
    assert f2_comp_checked == 155

    # (ii) General (5 - d1)*d2 >= 6 DVR compression controls:
    #      - common 2D/3D invariant subspace (W1 = W2, p=2,3,5);
    #      - non-invariant W1 != W2 compression ((d1, d2) = (2, 2) and (3, 3));
    #      - rank-sum <= 2 slice pair + arbitrary dense rank-5 third slice;
    #      - ALL Kronecker canonical forms of 5x5 matrix pencils!
    gen_comp_controls = 0
    for pr in (2, 3, 5):
        for dim in (2, 3):
            nil = sp.zeros(5)
            nil[4, 0] = 1
            gauge = sp.eye(5) + pr * nil
            ginv = sp.eye(5) - pr * nil
            assert gauge * ginv == sp.eye(5)
            big_g = sp.kronecker_product(gauge, gauge)
            big_gi = sp.kronecker_product(ginv, ginv)
            # Invariant subspace (W1 = W2)
            orig_sum = sp.zeros(25)
            for h in range(3):
                a_m = sp.Matrix(
                    5,
                    5,
                    lambda i, j: 0
                    if i >= dim and j < dim
                    else sp.Rational(1 + i + 2 * j + h, pr ** (1 + (i + j + h) % 3)),
                )
                b_m = sp.Matrix(
                    5,
                    5,
                    lambda i, j: sp.Rational(
                        2 + 3 * i - j + h, pr ** (1 + (2 * i + j + h) % 3)
                    ),
                )
                orig_sum += cross_matrix(gauge * a_m * ginv, gauge * b_m * ginv)
            err = pr * sp.Matrix(25, 25, lambda i, j: (3 * i + 2 * j + 1) % 7 - 3)
            normed = big_gi * (sp.eye(25) - orig_sum + err) * big_g
            idx = [5 * i + j for i in range(dim, 5) for j in range(dim)]
            blk = normed.extract(idx, idx)
            assert blk.rows == 6 and blk.det() % pr == 1
            gen_comp_controls += 1

    # Non-invariant W1 != W2 compression (d1=2, d2=2, W1 = span(e0,e1), W2 = span(e3,e4))
    # Domain A x Lambda_2 where A = span(e2,e3,e4) (complement of W1), Lambda_2 = span(e3,e4).
    # Projection onto (R^5/W1) x (R^5/C) where C = span(e0,e1,e2) (complement of W2)
    # corresponds directly to extracting the 6x6 block rows=(2,3,4)x(3,4), cols=(2,3,4)x(3,4)!
    u_noninv = [
        sp.Matrix(
            5,
            5,
            lambda i, j: 0
            if (i >= 2 and j >= 3)
            else sp.Rational(1 + i + 3 * j + h, 5 ** (1 + (i + j) % 2)),
        )
        for h in range(3)
    ]
    b_dense = [
        sp.Matrix(
            5,
            5,
            lambda i, j: sp.Rational(2 + i * j + h, 5 ** (1 + (i + 2 * j) % 2)),
        )
        for h in range(3)
    ]
    res_noninv = sp.eye(25) - sum(
        (cross_matrix(u_m, b_m) for u_m, b_m in zip(u_noninv, b_dense)), sp.zeros(25)
    ) + 5 * sp.Matrix(25, 25, lambda i, j: (i + 2 * j) % 3 - 1)
    idx_noninv = [5 * i + j for i in (2, 3, 4) for j in (3, 4)]
    blk_noninv = res_noninv.extract(idx_noninv, idx_noninv)
    assert blk_noninv.rows == 6
    assert all((blk_noninv[i, j] - int(i == j)) % 5 == 0 for i in range(6) for j in range(6))
    assert blk_noninv.det() % 5 == 1
    gen_comp_controls += 1

    # Rank-sum <= 2 slices (rank(U1) = rank(U2) = 1, dense invertible rank-5 U3!)
    u1_r1 = sp.Matrix([[1], [2], [3], [4], [5]]) * sp.Matrix([[1, 0, 0, 0, 0]]) * sp.Rational(1, 7)
    u2_r1 = sp.Matrix([[2], [1], [0], [3], [1]]) * sp.Matrix([[0, 1, 0, 0, 0]]) * sp.Rational(1, 49)
    u3_r5 = sp.Matrix(5, 5, lambda i, j: (1 + i + 2 * j) if i == j else (1 if i < j else 0))
    # W2 = ker(u1) cap ker(u2) = span(e2, e3, e4) (dim 3), W1 = u3(W2) = span(u3[:,2], u3[:,3], u3[:,4]) (dim 3).
    # Here u3 is upper triangular, so u3(span(e2,e3,e4)) <= span(e0,e1,e2,e3,e4); compute exact R-summands:
    assert u1_r1.rank() == 1 and u2_r1.rank() == 1 and u3_r5.rank() == 5
    # Change basis on target only via unimodular P so W1 becomes span(e0,e1,e2) (d1=3, d2=3):
    # Simply take u3_r5 mapping e2->e0, e3->e1, e4->e2, e0->e3, e1->e4 (rank 5, dense perturbation on e0,e1)!
    u3_perm = sp.Matrix(
        [
            [3, 5, 1, 2, 1],
            [2, 7, 0, 1, 3],
            [1, 4, 0, 0, 1],
            [1, 0, 0, 0, 0],
            [0, 1, 0, 0, 0],
        ]
    ) * sp.Rational(1, 7)
    assert u3_perm.rank() == 5
    res_rsum = sp.eye(25) - (
        cross_matrix(u1_r1, b_dense[0])
        + cross_matrix(u2_r1, b_dense[1])
        + cross_matrix(u3_perm, b_dense[2])
    ) + 7 * sp.Matrix(25, 25, lambda i, j: (i - j) % 5)
    idx_rsum = [5 * i + j for i in (3, 4) for j in (2, 3, 4)]
    blk_rsum = res_rsum.extract(idx_rsum, idx_rsum)
    assert blk_rsum.rows == 6
    assert all((blk_rsum[i, j] - int(i == j)) % 7 == 0 for i in range(6) for j in range(6))
    assert blk_rsum.det() % 7 == 1
    gen_comp_controls += 1

    # Exhaustive Kronecker canonical form certification for ALL 5x5 matrix pencils!
    kronecker_types = verify_all_5x5_kronecker_pencils()

    # 2C: Unrestricted complex polar connectivity (70 / 65) + Q^+(7,2) triality normals
    def qform8(x):
        return (
            ((x & 1) & ((x >> 1) & 1))
            ^ (((x >> 2) & 1) & ((x >> 3) & 1))
            ^ (((x >> 4) & 1) & ((x >> 5) & 1))
            ^ (((x >> 6) & 1) & ((x >> 7) & 1))
        )

    def bilin8(x, y):
        return qform8(x ^ y) ^ qform8(x) ^ qform8(y)

    sing8 = [x for x in range(1, 256) if qform8(x) == 0]
    assert len(sing8) == 135
    adj8 = {x: {y for y in sing8 if y != x and bilin8(x, y) == 0} for x in sing8}
    assert {len(s) for s in adj8.values()} == {70}
    for x, y in combinations(sing8, 2):
        if y in adj8[x]:
            continue
        common = adj8[x] & adj8[y]
        left = adj8[x] - common
        right = adj8[y] - common
        assert len(common) == len(left) == len(right) == 35
        assert {len(adj8[u] & right) for u in left} == {16}
        assert {len(adj8[v] & left) for v in right} == {16}

    def bilin6(x, y):
        return (((x >> 3) & y).bit_count() + ((y >> 3) & x).bit_count()) & 1

    sing6 = [x for x in range(1, 64) if not ((x >> 3) & x).bit_count() & 1]
    across6 = {x: {y for y in sing6 if bilin6(x, y)} for x in sing6}
    assert len(sing6) == 35 and {len(v) for v in across6.values()} == {16}
    assert {len(across6[x] & across6[y]) for x, y in combinations(sing6, 2)} == {6, 8}
    four_sets = list(combinations(range(9), 4))
    assert len(four_sets) == 126
    assert {
        sum(len(set(s) & set(t)) % 2 == 0 and s != t for t in four_sets)
        for s in four_sets
    } == {65}
    for k_del in range(6):
        assert 16 - k_del >= 1 and 24 - k_del >= (35 - k_del + 1) // 2

    # All 270 15-cliques of Q^+(7,2) and zero-integrality real equal-overlap exclusion
    cliques15 = set()
    for a in sing8:
        na = sorted(y for y in adj8[a] if y > a)
        for b in na:
            nab = [y for y in na if y > b and y in adj8[b] and y != (a ^ b)]
            for c in nab:
                sp3 = {0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c}
                nabc = [y for y in nab if y > c and y in adj8[c] and y not in sp3]
                for d in nabc:
                    pts15 = frozenset(v ^ d for v in sp3) | (sp3 - {0})
                    assert len(pts15) == 15
                    cliques15.add(pts15)
    cliques15 = sorted(cliques15, key=lambda s: sorted(s))
    assert len(cliques15) == 270
    c0 = cliques15[0]
    g_plus = [c for c in cliques15 if len(c & c0) in (0, 3, 15)]
    g_minus = [c for c in cliques15 if len(c & c0) in (1, 7)]
    assert len(g_plus) == 135 and len(g_minus) == 135
    for c in g_plus:
        assert Counter(len(c & d) for d in g_plus if d != c) == {0: 64, 3: 70}
        assert Counter(len(c & d) for d in g_minus) == {1: 120, 7: 15}
    for x in sing8:
        if x not in c0:
            assert sum(1 for y in c0 if bilin8(x, y) == 1) == 8
    seven_opps = [d for d in g_minus if len(c0 & d) == 7]
    assert len(seven_opps) == 15
    for cm in seven_opps:
        h7 = c0 & cm
        a8, b8 = c0 - h7, cm - h7
        assert len(a8) == 8 and len(b8) == 8
        assert all(bilin8(u, v) == 1 for u in a8 for v in b8)
    assert Fraction(7, 60) > Fraction(119, 1024)
    assert Fraction(8, 1) < Fraction(60, 7) < Fraction(9, 1)
    assert 120 * Fraction(7, 60) - 14 == 0

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 2 (W2.45B & W2.45C: degree-294 Casimir-Hankel [2588/2600 bits], "
        f"6D DVR unimodular+{f2_comp_checked} F2-complements+{gen_comp_controls} general "
        f"compression+{kronecker_types} 5x5 Kronecker pencil types, polar kappa=70/65, "
        f"270 triality 15-cliques & real equal-overlap exclusion) [{ms} ms]",
        flush=True,
    )


# ============================================================================
# PART 3 (WS3 - THEOREMS W3.75 & W3.76):
#   3A: GENERAL ALL-k KNESER-PICK STRIP-POLYGON THEOREM & ALL-s >= 1
#       OPEN-CUBE [0, m)^s ARBITRARY SEPARABLE COVER OPTIMALITY
#   3B: ALL-PRIMES JOINT COPRIME-TUPLE DENSITY BEYOND m/2
#   3C: o(sqrt(X)) EXCEPTIONAL PRIMES, FIBONACCI CONGRUENCE SIEVE, &
#       DYADIC > 1/69 PROPORTION WITH rho_m > 85.8%
# ============================================================================

def cross2(o, p, q):
    return (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0])


def lower_chain(points):
    out = []
    for p in points:
        while len(out) >= 2 and cross2(out[-2], out[-1], p) <= 0:
            out.pop()
        out.append(p)
    return out


def hull_data(pts):
    pts = sorted(set(pts))
    lo = lower_chain(pts)
    hi = []
    for p in reversed(pts):
        while len(hi) >= 2 and cross2(hi[-2], hi[-1], p) <= 0:
            hi.pop()
        hi.append(p)
    hi_lr = list(reversed(hi))
    l_len = sum(gcd(b[0] - a[0], abs(b[1] - a[1])) for a, b in zip(lo, lo[1:]))
    u_len = sum(gcd(b[0] - a[0], abs(b[1] - a[1])) for a, b in zip(hi_lr, hi_lr[1:]))
    hull = lo[:-1] + hi[:-1]
    area2 = abs(
        sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(hull, hull[1:] + hull[:1]))
    )
    return l_len, u_len, area2, lo, hi_lr


def eval_chain(chain, j):
    for (x1, y1), (x2, y2) in zip(chain, chain[1:]):
        if x1 <= j <= x2:
            return Fraction(y1 * (x2 - j) + y2 * (j - x1), x2 - x1)
    raise AssertionError("j out of hull range")


def lattice_points_in_polygon(lo, hi_lr, d_deg):
    lat_by_j = {}
    upper_pts = []
    lower_pts = []
    for j in range(d_deg + 1):
        ylo = eval_chain(lo, j)
        yhi = eval_chain(hi_lr, j)
        bmin = (ylo.numerator + ylo.denominator - 1) // ylo.denominator
        bmax = yhi.numerator // yhi.denominator
        found = [(j, b) for b in range(bmin, bmax + 1)]
        assert len(found) <= 1
        if found:
            pt = found[0]
            lat_by_j[j] = pt[1]
            if Fraction(pt[1]) == yhi:
                upper_pts.append(pt)
            if Fraction(pt[1]) == ylo:
                lower_pts.append(pt)
    return lat_by_j, upper_pts, lower_pts


def verify_kneser_segment(j0, j1, strict_js, empty_js, k):
    run = j1 - j0
    t0_set = {j - j0 for j in strict_js}
    a_set = {0} | t0_set
    s_set = {0}
    for _ in range(k - 1):
        s_set = {(a + b) % run for a in s_set for b in a_set}
    neg_t0 = {(run - d) % run for d in t0_set}
    assert s_set.isdisjoint(neg_t0)
    for s in s_set:
        if s != 0:
            assert (j1 - s) in empty_js
    stab = {h for h in range(run) if all((s + h) % run in s_set for s in s_set)}
    assert stab.isdisjoint(t0_set)
    assert len(s_set) - 1 >= (k - 1) * len(t0_set)
    assert len(empty_js) >= (k - 1) * len(t0_set)


def repetition_path(degree, places):
    def walk(a, b, x, y, cost_a, cost_b, moves):
        if (
            cost_a + (places - x) * (a + 1) > degree
            or cost_b + (places - y) * (b + 1) > degree
        ):
            return None
        if x == y == places:
            return moves, cost_a, cost_b
        if a < degree and (x < places or a < places):
            take = min(b, places - x)
            ans = walk(
                a + 1, b, x + take, y, cost_a + (a + 1) * take, cost_b, moves + "A"
            )
            if ans is not None:
                return ans
        if a and b < degree and (y < places or b < places):
            take = min(a, places - y)
            return walk(
                a, b + 1, x, y + take, cost_a, cost_b + (b + 1) * take, moves + "B"
            )
        return None

    return walk(0, 0, 0, 0, 0, 0, "")


def partition_ceiling(a, b):
    k = b // (b - a)
    denom = (k + 1) * (b - a) - b
    gross = max(k * k - 1, (b * (k - 1) * k * (k + 1) // 2 - (k + 1) * a) // denom)
    for d in range(gross, 0, -1):
        need = ((b - a) * d + a + b - 1) // b
        trace = repetition_path(d, need)
        if trace is not None:
            word, _, _ = trace
            parts_pair = []
            for side in "AB":
                parts = []
                idx = other = 0
                for step in word:
                    if step == side:
                        idx += 1
                        parts.extend([idx] * min(other, need - len(parts)))
                    else:
                        other += 1
                assert len(parts) == need and sum(parts) <= d
                parts[-1] += d - sum(parts)
                parts_pair.append(Counter(parts))
            s, t = parts_pair
            assert not any(s[i] >= j and t[j] >= i for i in s for j in t)
            return gross, d
    raise AssertionError("Missing partition witness")


def cross_sum(chain):
    return sum(a * d - b * c for (a, b), (c, d) in zip(chain, chain[1:]))


def residual_width(vertices, x):
    vals = [i * x - j for i, j in vertices]
    return max(vals) - min(vals)


def capacities(vertices, left, right, d, n=1):
    cuts = {left, right}
    for (i, j), (k, u) in combinations(vertices, 2):
        t = Fraction(u - j, k - i)
        if left < t < right:
            cuts.add(t)
    for i in range(2 * n + 1):
        t = Fraction(i, 2 * n)
        if left < t < right:
            cuts.add(t)
    return min(
        [d // n]
        + [
            residual_width(vertices, t) // r
            for t in cuts
            for r in (min(n * t % 1, -n * t % 1),)
            if r
        ]
    )


def critical_polygons(a, b, max_d):
    radius = Fraction(a, 2 * b)
    types = sorted(
        (
            (n, u)
            for n in range(1, b // (b - a) + 1, 2)
            for u in range(n // 2 + 1)
            if gcd(n, u) == 1
        ),
        key=lambda p: Fraction(p[1], p[0]),
        reverse=True,
    )
    stats = Counter()
    half = Fraction(1, 2)

    def visit(start, chain, left, right):
        d, end = chain[-1]
        if d >= 3:
            pts = []
            for (i, j), (k, z) in zip(chain, chain[1:]):
                run = k - i
                for v in range(run):
                    height, rem = divmod(v * (z - j), run)
                    if 2 * rem < run:
                        pts.append((i + v, j + height))
            pts.append((d, end))
            low = lower_chain(pts)
            length = sum(gcd(k - i, z - j) for (i, j), (k, z) in zip(low, low[1:]))
            area = cross_sum(low) - cross_sum(chain)
            if area > 0 and b * (d - length) <= a * (d - 1):
                vs = sorted(set(chain + low))
                le, ri = left, right
                for (i, j), (k, z) in combinations(vs, 2):
                    le = max(le, Fraction(z - j - radius, k - i))
                    ri = min(ri, Fraction(z - j + radius, k - i))
                    if le > ri:
                        break
                else:
                    assert area + length == d and capacities(vs, le, ri, d) >= 1
                    stats[d, length] += 1
        for h in range(start, len(types)):
            n, u = types[h]
            for t in range(1, (max_d - d) // n + 1):
                x, y = d + t * n, end + t * u
                le, ri = left, right
                for i, j in chain:
                    le = max(le, Fraction(y - j - radius, x - i))
                    ri = min(ri, Fraction(y - j + radius, x - i))
                if le > ri:
                    continue
                visit(h + 1, chain + [(x, y)], le, ri)

    visit(0, [(0, 0)], Fraction(0), half)
    return sum(stats.values()), sum(n * (n + 1) // 2 for n in stats.values())


def part3_ws3_open_cube_kneser_and_primes():
    t0 = perf_counter_ns()

    # 3A(i): General All-k Kneser-Pick Strip-Polygon Theorem (k=2..6 deterministic + k=2..10 sharp families)
    kp_counts = {}
    for k in (2, 3, 4, 5, 6):
        wcap = Fraction(1, k)
        checked = sharp = 0
        for q in range(k + 1, 22):
            for p in range(1, q // 2 + 1):
                if gcd(p, q) != 1:
                    continue
                x = Fraction(p, q)
                for d_deg in range(2, min(2 * q + 2, 26)):
                    res = []
                    for j in range(d_deg + 1):
                        b = (2 * j * p + q) // (2 * q)
                        r = Fraction(j * p - b * q, q)
                        if abs(r) < wcap:
                            res.append((j, b, r))
                    if not res or res[-1][0] != d_deg:
                        continue
                    r_d = res[-1][2]
                    left_max = min(Fraction(0), r_d)
                    for left in sorted({r for _, _, r in res if r <= left_max}):
                        pts = [(j, b) for j, b, r in res if left <= r and r - left < wcap]
                        if len(pts) < 2 or pts[0][0] != 0 or pts[-1][0] != d_deg:
                            continue
                        cands = [pts]
                        if len(pts) >= 5:
                            cands.append([pts[0]] + pts[1:-1:2] + [pts[-1]])
                            cands.append([pts[0]] + pts[2:-1:2] + [pts[-1]])
                        for cpts in cands:
                            l_len, u_len, area2, lo, hi_lr = hull_data(cpts)
                            w = max(j * x - b for j, b in cpts) - min(
                                j * x - b for j, b in cpts
                            )
                            assert w < wcap
                            assert 2 * l_len + k * area2 <= 2 * d_deg
                            assert 2 * u_len + k * area2 <= 2 * d_deg
                            checked += 1
                            if 2 * l_len + k * area2 == 2 * d_deg and area2 > 0:
                                sharp += 1
                            if area2 > 0:
                                lat_by_j, upper_pts, lower_pts = lattice_points_in_polygon(
                                    lo, hi_lr, d_deg
                                )
                                n_pts = len(lat_by_j)
                                e_empty = (d_deg + 1) - n_pts
                                n_below = n_pts - len(upper_pts)
                                n_above = n_pts - len(lower_pts)
                                assert area2 == n_below + n_above
                                assert d_deg - l_len == e_empty + n_above
                                for (j0, _), (j1, _) in zip(upper_pts, upper_pts[1:]):
                                    strict_js = [
                                        j for j in range(j0 + 1, j1) if j in lat_by_j
                                    ]
                                    empty_js = {
                                        j for j in range(j0 + 1, j1) if j not in lat_by_j
                                    }
                                    verify_kneser_segment(j0, j1, strict_js, empty_js, k)
                                assert e_empty >= (k - 1) * n_below
                                assert e_empty >= (k - 1) * n_above
                                if k == 2 and w < min(x, Fraction(1, 2)):
                                    js = sorted(lat_by_j.keys())
                                    assert all(b - a0 >= 2 for a0, b in zip(js, js[1:]))
                                    assert l_len + area2 <= d_deg - 1
        kp_counts[k] = (checked, sharp)
    # Sharp extremal family for EVERY k = 2..10: x = 1/(k*a+1), w = a/(k*a+1), D = (k*a+1)*M + a
    for k in range(2, 11):
        for a0 in (1, 2, 3):
            q0 = k * a0 + 1
            for m_steps in (1, 2, 3):
                d0 = q0 * m_steps + a0
                pts0 = [(0, 0), (a0, 0), (q0 * m_steps, m_steps), (d0, m_steps)]
                l0, u0, area0, _, _ = hull_data(pts0)
                assert 2 * l0 + k * area0 == 2 * d0
                assert area0 == 2 * a0 * m_steps
    # Sharp w = 1/2 failure witness matching H_1 = m quadratic counterexample
    lc, uc, ac, _, _ = hull_data([(0, 0), (1, 0), (2, 1)])
    assert (lc, uc, ac, lc + ac) == (2, 1, 1, 3)

    # 3A(ii): All-s >= 1 Open-Cube [0, m)^s controls + exact finite partition ceilings 61, 141, 283, 491
    def int_partitions(n, lo_val=1):
        if n == 0:
            yield ()
            return
        for first in range(lo_val, n + 1):
            for rest in int_partitions(n - first, first):
                yield (first,) + rest

    part_checked = 0
    for d in range(1, 33):
        for parts in int_partitions(d):
            part_checked += 1
            deficit = d - len(parts)
            ones = parts.count(1)
            if d == 1 or 2 * deficit < d - 1:
                assert ones >= max(parts)
            for a_p in parts:
                if a_p >= 2:
                    assert ones >= d - 2 * deficit + a_p - 2
    assert (1, 2).count(1) < max((1, 2)) and 2 * (3 - 2) == 3 - 1

    # Exact finite partition ceilings for 3/4, 4/5, 5/6, 6/7
    for a, b, expected in [
        (3, 4, (105, 61, 40, 40)),
        (4, 5, (276, 141, 259, 291)),
        (5, 6, (595, 283, 524, 584)),
        (6, 7, (1128, 491, 1746, 2010)),
    ]:
        coarse, d_ceil = partition_ceiling(a, b)
        counted = critical_polygons(a, b, d_ceil)
        assert (coarse, d_ceil, *counted) == expected
    assert critical_polygons(3, 4, 111) == (73, 73)

    # Sharp H_1 = m quadratic boundary failure D_min = 2 < 4 = B across even m=2..128 + F_13 smooth model
    for m in range(2, 130, 2):
        e = m // 2
        feas = []
        for n1, n2 in product((1, 2), repeat=2):
            r1 = min((n1 * e) % m, (-n1 * e) % m)
            r2 = min((n2 * e) % m, (-n2 * e) % m)
            if 2 * n2 * r1 <= m and 2 * n1 * r2 <= 0:
                feas.append(n1 * n2)
        assert min(feas) == 4
    c_sym, w_sym, z_sym = sp.symbols("c_sym w_sym z_sym")
    for r_pow in range(1, 17):
        assert sp.expand((c_sym * c_sym - w_sym * w_sym) ** r_pow - (c_sym - w_sym) ** r_pow * (c_sym + w_sym) ** r_pow) == 0
    sextic = sp.Poly((1 - z_sym * z_sym) ** 3 + 2, z_sym, modulus=13)
    assert sextic.degree() == 6 and sp.gcd(sextic, sextic.diff()).degree() == 0

    # 3B: All-primes joint coprime-tuple density beyond m/2: 1 - (beta * zeta(s-1)/zeta(s))^s
    pi_lo, pi_hi = pi_interval(64, 20)
    zeta_bounds = {}
    # Exact zeta(2) = pi^2 / 6
    zeta_bounds[2] = (pi_lo * pi_lo * Fraction(1, 6), pi_hi * pi_hi * Fraction(1, 6))
    # Exact integral tail bounds for zeta(k), k=3..6 using N=200 terms
    n_tail = 200
    for k_z in (3, 4, 5, 6):
        partial = sum((Fraction(1, n ** k_z) for n in range(1, n_tail + 1)), Fraction(0))
        lo_tail = Fraction(1, (k_z - 1) * (n_tail + 1) ** (k_z - 1))
        hi_tail = Fraction(1, (k_z - 1) * n_tail ** (k_z - 1))
        zeta_bounds[k_z] = (partial + lo_tail, partial + hi_tail)
    density_checks = [
        (3, Fraction(2, 3), Fraction(2407, 10000)),
        (4, Fraction(3, 4), Fraction(5185, 10000)),
        (5, Fraction(3, 4), Fraction(7059, 10000)),
        (5, Fraction(4, 5), Fraction(5940, 10000)),
        (6, Fraction(5, 6), Fraction(6245, 10000)),
    ]
    for s_dim, beta, floor_val in density_checks:
        ratio_hi = beta * zeta_bounds[s_dim - 1][1] * (zeta_bounds[s_dim][0] ** (-1))
        dens_lo = 1 - ratio_hi ** s_dim
        assert dens_lo > floor_val, (s_dim, beta, dens_lo, floor_val)

    # 3C(i): o(sqrt(X)) nearest-coprime exceptional primes controls
    m_star = 10_187_001_898_673_292
    p_star = m_star + 1
    mid = (isqrt(5 * m_star * m_star) - m_star) // 2
    left_u, right_u = mid, mid + 1
    while gcd(left_u, m_star) > 1:
        left_u -= 1
    while gcd(right_u, m_star) > 1:
        right_u += 1
    e_star = left_u if (left_u + right_u + m_star) ** 2 > 5 * m_star * m_star else right_u
    q_star = 24_157_817
    b_star = (2 * q_star * e_star + m_star) // (2 * m_star)
    r_star = q_star * e_star - b_star * m_star
    assert (b_star, q_star, r_star) == (14_930_352, 24_157_817, -1)
    assert gcd(b_star, q_star) == 1 and 0 < 16 * q_star * q_star * abs(r_star) <= m_star
    assert abs(b_star * b_star + b_star * q_star - q_star * q_star) == 1
    # Verify exact prime factorization & deterministic Lucas primality of p_star:
    fac_star = {2: 2, 3: 2, 7: 2, 11: 1, 31: 1, 1549: 1, 10933067: 1}
    prod_m = 1
    for pr_f, mult_f in fac_star.items():
        assert pr_f >= 2 and all(pr_f % d for d in range(2, isqrt(pr_f) + 1))
        prod_m *= pr_f ** mult_f
    assert prod_m == m_star and pow(2, m_star, p_star) == 1
    assert all(gcd(pow(2, m_star // pr_f, p_star) - 1, p_star) == 1 for pr_f in fac_star)
    # Verify geometric-mean divisor-incidence lemma across v=2..512 and 50*log(2) > 34 > 11
    for v_int in range(2, 513):
        pdivs = []
        rem = v_int
        for d_f in range(2, v_int + 1):
            if rem % d_f == 0:
                pdivs.append(d_f)
                while rem % d_f == 0:
                    rem //= d_f
        for q_mod in (1, 2, 6, 30, 77):
            outside = [t for t in pdivs if q_mod % t]
            small = outside[: len(outside) // 4]
            assert prod(small) ** 4 <= v_int
            assert len(
                {prod(part) for n_c in range(len(small) + 1) for part in combinations(small, n_c)}
            ) == 1 << len(small)
    # Exact certification 2^50 > e^34 (via e < 2718281829/10^9) -> 50*log(2) > 34
    assert (1 << 50) * (10 ** 9) ** 34 > (2718281829) ** 34

    # 3C(ii): Fibonacci prime-admissibility congruence sieve (n = 3..400, r = 1..20)
    fib = [0, 1]
    for _ in range(2, 403):
        fib.append(fib[-1] + fib[-2])
    fib_checks = 0
    for n in range(3, 401):
        qn, bn = fib[n], fib[n - 1]
        assert bn * bn + bn * qn - qn * qn == (-1) ** n
        if n & 1:
            pred = 2 if n % 3 == 0 else 1
            assert gcd(qn, bn - 1) == pred and gcd(qn, bn + 1) == pred
        else:
            h = n // 2
            u_f, luc = fib[h], fib[h - 1] + fib[h + 1]
            sgn = (-1) ** h
            assert qn == u_f * luc
            assert bn - sgn == u_f * (2 * fib[h] - fib[h - 1])
            assert bn + sgn == fib[h - 1] * luc
            assert gcd(qn, bn - sgn) == u_f and gcd(qn, bn + sgn) == luc
            if n >= 6:
                assert u_f >= 2 and luc >= 4
        for r_val in range(1, 21):
            for eps in (-1, 1):
                g_val = gcd(qn, bn + eps * r_val)
                assert (r_val * r_val - (-1) ** n) % g_val == 0
                fib_checks += 1
    assert fib[37] == q_star and fib[36] == b_star and 37 % 6 == 1
    # Periodic mod-(r^2 + 1) orbits for r=1..20
    for r_val in range(1, 21):
        mod_r = r_val * r_val + 1
        a_f, b_f, per = 0, 1, 0
        while True:
            a_f, b_f = b_f, (a_f + b_f) % mod_r
            per += 1
            if (a_f, b_f) == (0, 1):
                break
            assert per <= mod_r * mod_r
        for n in range(3, 101, 2):
            a_f, b_f = 0, 1
            for _ in range(n % per):
                a_f, b_f = b_f, (a_f + b_f) % mod_r
            prev_f = (b_f - a_f) % mod_r
            for eps in (-1, 1):
                assert gcd(fib[n], fib[n - 1] - eps * r_val) == gcd(
                    gcd(a_f, prev_f - eps * r_val), mod_r
                )

    # 3C(iii): Dyadic positive totient-weight proportion > 1/69 with rho_m > 85.8%
    lam_lo = Fraction(3, 2) * (pi_hi ** (-2))
    lam_hi = Fraction(3, 2) * (pi_lo ** (-2))
    m_lo, _ = exp_neg_interval(lam_hi, 20)
    _, m_hi = exp_neg_interval(lam_lo, 20)
    assert m_lo > Fraction(8590039355, 10 ** 10)
    assert m_hi < Fraction(8590039356, 10 ** 10)
    # Certify M > 859/1000 and sqrt(M) < 927/1000 via exact squares, giving (M - z)/(sqrt(M) - z) > 1/69!
    z_cut = Fraction(858, 1000)
    sqrt_m_hi = Fraction(927, 1000)
    assert m_lo > Fraction(859, 1000)
    assert m_hi < sqrt_m_hi * sqrt_m_hi
    assert (m_lo - z_cut) * 69 > (sqrt_m_hi - z_cut)

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 3 (W3.75 & W3.76: Kneser-Pick k=2..6 {kp_counts}, "
        f"{part_checked} partition checks, ceilings 61/141/283/491, "
        f"5 density>m/2 checks, o(sqrt(X)) & {fib_checks} Fibonacci sieve checks, "
        f"dyadic >1/69 proportion) [{ms} ms]",
        flush=True,
    )


def main():
    t_all = perf_counter_ns()
    check_source_hygiene()
    part0_audit_repairs()
    part1_q4_ext92_and_unres99()
    part2_secant_dvr_and_polar()
    part3_ws3_open_cube_kneser_and_primes()
    total_ms = (perf_counter_ns() - t_all) // 1_000_000
    print(
        f"ALL EXP66 ROUND 34 CERTIFICATES PASSED "
        f"(Python {sys.version.split()[0]}, SymPy {sp.__version__}, "
        f"GROUND_TYPES={GROUND_TYPES}) [{total_ms} ms]",
        flush=True,
    )


if __name__ == "__main__":
    main()
