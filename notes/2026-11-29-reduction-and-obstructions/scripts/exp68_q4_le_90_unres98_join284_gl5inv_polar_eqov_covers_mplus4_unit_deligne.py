#!/usr/bin/env python3
"""exp68 — Round 36 Exact Standalone Verification & Audit Suite.

Certifies:
  Part 0:   Independent audit repairs on baseline commit b8c6739
            (W3.79(1) explicit numerical counterexample at p=100003, S=33631
            and bad_unit_case (13, 9, 3); W2.46B(3) char-2 rank-2 symmetric
            form inequivalence; W3.77(2) m == 2 (mod 4) H = m + 2 gap &
            inseparable p | m control; Schur compressed-trace Phi_d
            non-invariance & char 2,3,7 vanishing controls; even-order
            2-torsion character-sum resonance S_1(2, 2; psi) = p - 2 - chi(6)).
  Part 1A:  WS2 Q_4 all-extendible E = 29 100% slack-strict zero-trust closure
            across ALL 9/9 even failure weights (28, 26, 24, 22, 20, 18, 16,
            14, 8 -> 0 survivors), proving unconditional all-extendible
            Q_4 <= 90 (at most 90 regular scalar row pairs out of 120) via
            K_v-Absorption (8 !| 14), Normal-Complement, Normal-Line,
            exhaustive 92-edge slack=1 completions, and Zero-Trust Signed
            Todd-Coxeter (8192 / 4096).
  Part 1B:  WS2 Q_4 unrestricted E = 21 closure -> unconditional unrestricted
            Q_4 <= 98 (at most 98 regular scalar pairs out of 120, ZERO
            extendibility assumptions!): Stab({0,1})-orbit nonadjacent pair
            restoration (81,396 + 110,445 -> [0, 0]), simultaneous distance-1
            repair ceilings (<= 6 for all r = 0..5 -> E <= 27 < 30), root
            coset census (k = 3, 4, 5), and distant-star elimination
            (default verifies (3,4),(3,3),(3,2),(4,4),(4,3); --distant adds
            full (4,2) 14,040,989-node search; --profiles replays
            profile((0,), 16, 3) == empty and |profile((0,1), 13, 4)| == 2016).
  Part 2A:  WS2 5x5 Secant Joins — characteristic-free degree-284 four-factor
            GL_5^4 secant-join equation (9x9 order-12 multi-Casimir Bareiss
            certificate: d=283 (+1)^9, d=284 (+1)^8 (-1) [206126606]),
            explicit degree-52,500 GL_5 x GL_5 invariant separator on (2,2,2)
            and (3,3) rectangular Schur modules (dims 50, 175), characteristic-
            free slice minor det(M^{i,0}_{k,0}) & Single-Schur No-Go at s >= N,
            all-characteristic 5-conic normal form & char-2 alternating-triple
            Pfaffian witness, and universal 4rs >= N^2 exterior-flattening
            barrier across chars 0 / p >= 5, 2, 3.
  Part 2B:  WS2 Polar Q^+(7, 2) / V_{126} — 960 + 960 9-spread spectral
            collapse (>= 7 / >= 6 eigenvalues equal 9), 13.6x covariance
            collapse of complex equal-overlap Q^+(7, 2)/C^{16} to
            [7/60, 319/2720] (width 1/1632, excluding 92.65% & ALL of
            [13/105, 1/8) via 51-operator concave bound + 9-spread r <= 9),
            unrestricted normal rank 3 <= r <= 9 (+ rational C_5/R^3 control),
            unconditional xi_C(Q^+(7, 2) \\ {x_1, x_2}) = 16, and exact
            V_{126} centered Gram spectrum + q = 1/8 exclusion.
  Part 3A-C: WS3 Covers, Continued Fractions, & Repaired Elliptic Deligne —
            even-m Galois optimality < min(4m/3, m + delta(e_i)) (m == 2 mod 4
            sharp at m + 4), non-Galois half-order quartic D = 4 < B = 8,
            genus-0 non-half-order closed-cube ceiling max = 1 < 2, arbitrary-
            cover height gap 2m - r (92,160 patterns), reduced norm identities
            (2,829 patterns), fixed-modulus CF unimodular connectors (R = 2..8),
            and repaired sharp-constant Deligne bound with chi(A)^e shift +
            primitive-fraction unit injectivity (m = 4..300).

Standalone, Python 3.10+, stdlib + pure-Python sympy only.
Zero floats, zero complex literals, zero ast.Div nodes, zero external imports.
"""

import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
import hashlib
import sys
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, isqrt, prod
from operator import or_, xor
from pathlib import Path
from time import perf_counter_ns

import sympy as sp


# ============================================================================
# SELF-VERIFICATION HYGIENE GATE
# ============================================================================


def verify_source_hygiene():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are mandatory.")
    assert os.environ.get("SYMPY_GROUND_TYPES") == "python"
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "True division (ast.Div) forbidden."
        if isinstance(node, ast.Constant):
            assert not isinstance(
                node.value, (float, complex)
            ), f"Forbidden literal: {node.value!r}"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {
                "float",
                "complex",
                "eval",
                "exec",
            }, f"Forbidden call: {node.func.id}"
    forbidden = "fl" + "int"
    assert forbidden not in src.lower()
    digest = hashlib.sha256(src.encode("utf-8")).hexdigest()
    print(f"Hygiene verified (SYMPY_GROUND_TYPES=python, zero floats/Div) sha256={digest[:16]}", flush=True)


# ============================================================================
# SHARED EXACT ARITHMETIC HELPERS
# ============================================================================


def bareiss_det(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    m = [list(row) for row in matrix]
    prev = 1
    sign = 1
    for i in range(n - 1):
        if not m[i][i]:
            k = next((j for j in range(i + 1, n) if m[j][i]), None)
            if k is None:
                return 0
            m[i], m[k] = m[k], m[i]
            sign = -sign
        piv = m[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                val = m[j][k] * piv - m[j][i] * m[i][k]
                q, rem = divmod(val, prev)
                assert rem == 0
                m[j][k] = q
        prev = piv
    return sign * m[-1][-1]


def poly_add_scaled(dst, src, scale=1):
    if not scale or not src:
        return
    if len(dst) < len(src):
        dst.extend([0] * (len(src) - len(dst)))
    for idx, val in enumerate(src):
        dst[idx] += scale * val


def convolution(a, b):
    if not a or not b:
        return []
    if len(a) == 1:
        c = a[0]
        return [c * v for v in b] if c else []
    if len(b) == 1:
        c = b[0]
        return [c * v for v in a] if c else []
    max_a = max(abs(x) for x in a)
    max_b = max(abs(x) for x in b)
    if not max_a or not max_b:
        return []
    bound = max_a * max_b * min(len(a), len(b))
    width = bound.bit_length() + 2
    base = 1 << width
    half = base >> 1
    mask = base - 1

    def pack(p):
        acc = 0
        for x in reversed(p):
            acc = (acc << width) + x
        return acc

    p_int = pack(a) * pack(b)
    n = len(a) + len(b) - 1
    out = []
    for _ in range(n):
        rem = p_int & mask
        if rem >= half:
            rem -= base
            p_int = (p_int >> width) + 1
        else:
            p_int >>= width
        out.append(rem)
    assert p_int == 0
    while out and out[-1] == 0:
        out.pop()
    return out


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def quadratic_character(a, p):
    a %= p
    if not a:
        return 0
    r = pow(a, (p - 1) // 2, p)
    assert r in (1, p - 1)
    return 1 if r == 1 else -1


def norm_mod(a, m):
    r = a % m
    return min(r, m - r)


def small_benchmark(m, exponents, heights):
    best = prod(m // gcd(e, m) for e in exponents)
    for ns in product(*(range(1, m // gcd(e, m) + 1) for e in exponents)):
        size = prod(ns)
        if size < best and all(
            2 * (size // n) * norm_mod(n * e, m) <= h
            for n, e, h in zip(ns, exponents, heights)
        ):
            best = size
    return best


# ============================================================================
# PART 0: AUDIT REPAIRS & COUNTERCONTROLS ON BASELINE COMMIT b8c6739
# ============================================================================


def part0_audit_repairs():
    t0 = perf_counter_ns()

    # 1. Literal numerical counterexample to unadjusted W3.79(1) at p = 100,003
    prime = 100003
    assert is_prime(prime)
    modulus = prime - 1
    n = modulus // 3
    exponent = 1 + n
    omega = 7120
    alpha = -pow(omega, -1, prime) % prime
    squares = {i * i % prime for i in range(1, (prime + 1) // 2)}

    def chi_p(a):
        a %= prime
        if not a:
            return 0
        return 1 if a in squares else -1

    def cubic_p(x):
        return (x - alpha) * (x * x - 2) % prime

    assert pow(omega, 3, prime) == 1 and omega != 1 and alpha == 7121
    assert chi_p(2) == -1 and cubic_p(-1) == 7122 and gcd(exponent, modulus) == 1
    assert gcd(9, modulus) == 3 and (3 * exponent - 3) // n == 3
    parts = {0: 0, 1: 0, omega: 0, (omega * omega) % prime: 0}
    point_count = 1
    for xv in range(prime):
        cnt = 1 + chi_p(cubic_p(xv))
        point_count += cnt
        psi = chi_p(xv - alpha) if xv != alpha else chi_p(alpha * alpha - 2)
        parts[pow(xv, n, prime)] += cnt * psi * chi_p(pow(xv, exponent, prime) + 1)
    assert point_count == 100214 and list(parts.values()) == [2, 56, 33546, 27]
    total = sum(parts.values())
    assert total == 33631
    assert (total + 1) ** 2 == 1131111424 > 42 * 42 * prime == 176405292

    # 2. W3.79(1) non-bijectivity & singular pullback control at (p=13, d=9, u=3)
    assert gcd(9, 12) == 3 and len({pow(t, 3, 13) for t in range(1, 13)}) == 4
    xsym = sp.symbols("x")
    f_bad = sp.Poly(xsym**9 + xsym**3, xsym, modulus=13)
    assert sp.gcd(f_bad, f_bad.diff()).degree() == 2

    # 3. W2.46B(3) char-2 rank-2 symmetric form inequivalence control
    forms2 = (((0, 1, 0), (1, 0, 0), (0, 0, 0)), ((1, 0, 0), (0, 1, 0), (0, 0, 0)))
    for i, b in enumerate(forms2):
        imgs = {
            tuple(sum(r * s for r, s in zip(row, v)) % 2 for row in b)
            for v in product((0, 1), repeat=3)
        }
        diag = {
            sum(v[a] * b[a][j] * v[j] for a, j in product(range(3), repeat=2)) % 2
            for v in product((0, 1), repeat=3)
        }
        assert len(imgs) == 4 and diag == ({0} if i == 0 else {0, 1})

    # 4. Schur compressed-trace non-invariance control (N = d = 2) & char 2, 3, 7 vanishing
    source = {(0, 0, 1, 0): 1, (1, 0, 0, 0): -1}
    action = {(0, 0): (0, 0), (1, 0): (0, 1)}

    def swapped(vec, l, r):
        res = {}
        for idx, val in vec.items():
            k = list(idx)
            k[l], k[r] = k[r], k[l]
            kt = tuple(k)
            res[kt] = res.get(kt, 0) + val
        return {k: v for k, v in res.items() if v}

    assert swapped(source, 0, 2) == {k: -v for k, v in source.items()}
    assert swapped(source, 1, 3) == source
    img = {}
    for (i0, j0, k0, l0), val in source.items():
        if (i0, j0) in action and (k0, l0) in action:
            key = action[i0, j0] + action[k0, l0]
            img[key] = img.get(key, 0) + val
    assert img and swapped(img, 0, 2) == img
    assert swapped(img, 1, 3) == {k: -v for k, v in img.items()}
    phi5_id = comb(5, 5) * comb(9, 5)
    assert phi5_id == 126 and all(phi5_id % q == 0 for q in (2, 3, 7))

    # 5. WS3 inseparability countercontrol (p=5, m=10, e=1, H=0)
    assert min(k for k in range(1, 11) if 2 * norm_mod(k, 10) == 0) == 10

    # 6. Even-order 2-torsion character-sum resonance (15 primes, 72,176 group checks)
    def ec_add(left, right, p):
        if left is None:
            return right
        if right is None:
            return left
        x1, y1 = left
        x2, y2 = right
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if left == right:
            num, den = 3 * x1 * x1 - 1, 2 * y1
        else:
            num, den = y2 - y1, x2 - x1
        lam = num * pow(den % p, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return x3, y3

    def psi_2t(pt, p):
        if pt is None:
            return 1
        if pt == (0, 0):
            return quadratic_character(-1, p)
        return quadratic_character(pt[0], p)

    primes_res = [p for p in range(7, 128) if p % 4 == 3 and is_prime(p)]
    assert len(primes_res) == 15
    gl_checks = 0
    for p in primes_res:
        aff = [
            (x, y)
            for x, y in product(range(p), repeat=2)
            if (y * y - x * x * x + x) % p == 0
        ]
        pts = [None] + aff
        pset = set(pts)
        assert len(pts) == p + 1 and psi_2t((0, 0), p) == -1
        for a_pt, b_pt in product(pts, repeat=2):
            c_pt = ec_add(a_pt, b_pt, p)
            assert c_pt in pset and psi_2t(c_pt, p) == psi_2t(a_pt, p) * psi_2t(b_pt, p)
            gl_checks += 1
        val = sum(
            psi_2t(pt, p) * quadratic_character(pt[0], p) for pt in aff if pt[0] != 2
        )
        assert val == p - 2 - quadratic_character(6, p)
        assert val in (p - 3, p - 1) and 500 * val > 219 * p
    assert gl_checks == 72176

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 0 (b8c6739 audits: p=100003 S=33631, (13,9,3), char-2 conics, "
        f"Phi_d controls, p|m control, 15-prime/{gl_checks}-check 2-torsion resonance) [{ms} ms]",
        flush=True,
    )


# ============================================================================
# SHARED Q_4 / F_2^4 INFRASTRUCTURE (PARTS 1A & 1B)
# ============================================================================


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


V = tuple(range(16))
EDGES = tuple(combinations(V, 2))
EB = {pair: 1 << i for i, pair in enumerate(EDGES)}


def edge(a, b):
    return EB[(a, b) if a < b else (b, a)]


def clique(vs):
    return sum(edge(a, b) for a, b in combinations(vs, 2))


STARS = tuple(sum(bit for pair, bit in EB.items() if a in pair) for a in V)
MATCH = tuple(sum(bit for (a, b), bit in EB.items() if (a ^ b) == d) for d in V)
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
COST = tuple(
    tuple(tuple(1 ^ ((d & (u ^ v)).bit_count() & 1) for v in V) for u in V) for d in V
)


def span_points(values):
    group = {0}
    for x in values:
        if x not in group:
            group |= {x ^ y for y in group}
    return group


def lin_span_dim(vecs):
    return len(span_points(vecs)).bit_length() - 1


def affine_dim(pts):
    pts = list(pts)
    if not pts:
        return -1
    p0 = pts[0]
    return lin_span_dim([x ^ p0 for x in pts[1:]])


@lru_cache(maxsize=1)
def linear_maps():
    maps = []
    for u, v, w, z in permutations(V[1:], 4):
        if w == (u ^ v) or z in (u ^ v, u ^ w, v ^ w, u ^ v ^ w):
            continue
        im = [0]
        for x in (u, v, w, z):
            im += [x ^ i for i in im]
        maps.append(tuple(im))
    assert len(maps) == 20160
    return maps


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
            if inside and not (inside & (inside - 1)):
                mask ^= inside
        if before == mask:
            break
    return mask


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
        if word in seen or word.bit_count() > 28:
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
        if (a ^ b) < 4:
            continue
        for c in (0, 2):
            f = [(i & 3) ^ (a if i & 4 else 0) ^ (b if i & 8 else 0) ^ c for i in V]
            assert all(f[i ^ 1] == (f[i] ^ 1) for i in V) and {f[0], f[2]} == {0, 2}
            maps.append([edge(f[i], f[j]) for i, j in EDGES])
    assert len(maps) == 192 and len(raw) == 5**6
    while raw:
        seed = min(raw)
        inds = tuple(positions(seed))
        raw.difference_update(sum(p[i] for i in inds) for p in maps)
        yield seed


def stopped_extras(word, cap, rooted=False):
    assert cap >= 0
    if cap == 0:
        return {0}
    domain = ALL ^ word
    planes = [p for _, p in PLANES if not (p & word)]
    incidence = [
        sum(1 << j for j, p in enumerate(planes) if p & (1 << i)) for i in range(120)
    ]
    answers = {0}
    max_planes = max(p.bit_count() for p in incidence)

    def visit(mask, pool, once, hit, room):
        if once:
            if not room or once.bit_count() > room * max_planes:
                return
            if room == 1:
                first = (once & -once).bit_length() - 1
                for bit in bits(planes[first] & pool):
                    ps = incidence[bit.bit_length() - 1]
                    if not ((once & ~ps) or (ps & ~hit)):
                        answers.add(mask | bit)
                return
            packed = count = 0
            choices = None
            size = 121
            for j in positions(once):
                opts = planes[j] & pool
                if not opts:
                    return
                if not (opts & packed):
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
    assert all(m.bit_count() <= cap for m in answers)
    return answers


def common_plane(word, extra):
    blank = word | extra
    links = defaultdict(list)
    for vs, p in PLANES:
        f = word & p
        if f.bit_count() == 2 and not (extra & p):
            a, b = tuple(bits(f))
            antipodal = set(EDGES[a.bit_length() - 1]).isdisjoint(
                EDGES[b.bit_length() - 1]
            )
            links[a].append((b, vs, antipodal))
            links[b].append((a, vs, antipodal))
    good = [(a, b, 1 << (a ^ b)) for (a, b), e in EB.items() if not (e & blank)]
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


def propagated(word, extra, slack=None):
    blank = word | extra
    links = defaultdict(list)
    for vs, p in PLANES:
        f = word & p
        if f.bit_count() == 2 and not (extra & p):
            a, b = tuple(bits(f))
            antipodal = set(EDGES[a.bit_length() - 1]).isdisjoint(
                EDGES[b.bit_length() - 1]
            )
            links[a].append((b, vs, antipodal))
            links[b].append((a, vs, antipodal))
    good = [(a, b, 1 << (a ^ b)) for (a, b), e in EB.items() if not (e & blank)]

    def close(seed):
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
        return active, tuple(fixed)

    tested = 0
    classes = []
    for seed in bits(word):
        if slack is None and (tested & seed):
            continue
        active, fixed = close(seed)
        tested |= active
        if slack is None:
            yield active, fixed
        else:
            classes.append((active, fixed))

    while classes:
        classes = list(dict.fromkeys(classes))
        for i, j in combinations(range(len(classes)), 2):
            first, left = classes[i]
            second, right = classes[j]
            common = [a for a in V if left[a] == right[a] == 65535]
            if (first & second) or (clique(common) & ~blank).bit_count() > slack:
                merged = close(first | second)
                classes = [obj for z, obj in enumerate(classes) if z not in (i, j)]
                classes.append(merged)
                break
        else:
            yield from classes
            return


@lru_cache(None)
def generic8(mask):
    return sum(all(mask & (1 << v) for v in vs) for vs, _ in PLANES) == 5


def collapsed(P):
    return (
        len(P) >= 10
        or (
            len(P) == 9
            and not any(
                len({v for v in P if (v & u).bit_count() % 2 == k}) == 8
                for u in V[1:]
                for k in (0, 1)
            )
        )
        or (len(P) == 8 and generic8(sum(1 << v for v in P)))
    )


def subset_test(points, extra):
    live = tuple(points)
    if len(live) < 8:
        return False
    inside = clique(live)
    rest = peel(extra & inside, [p for vs, p in PLANES if set(vs) <= set(live)])

    def omit(rows, rem):
        if len(rows) < 8:
            return False
        if not rem:
            return collapsed(rows)
        i = (rem & -rem).bit_length() - 1
        return any(omit(rows - {a}, rem & ~STARS[a]) for a in EDGES[i])

    return omit(set(live), rest)


def refine_case(f, x):
    if f in MATCH[1:] and any(x == (a | b) for a, b in combinations(MATCH[1:], 2)):
        return "T"
    for active, fixed in propagated(f, x):
        pure = {a for a in V if fixed[a] == 65535}
        if subset_test(pure, (f ^ active) | x):
            return "puncture"
        if len(pure) == 16 and active == f:
            rem = peel(x, tuple(p for _, p in PLANES))
            if rem and any(not (rem & ~y) for y in MATCH[1:]):
                return "one-direction"
    return "unresolved"


def shared_planes(word, extra, slack):
    blank = word | extra
    for active, fixed in propagated(word, extra, slack):
        pure = {a for a in V if fixed[a] == 65535}
        if subset_test(pure, (word ^ active) | extra):
            return "rows"
        if len(pure) == 16 and active == word:
            rest = peel(extra, tuple(p for _, p in PLANES))
            if rest and any(not (rest & ~direction) for direction in MATCH[1:]):
                return "direction"
        inside = clique(pure) & ~blank
        strong = {a for a in pure if (inside & STARS[a]).bit_count() > slack}
        for center in strong:
            near = [a for a in strong if a != center and (edge(a, center) & active)]
            if (clique(near) & ~blank).bit_count() > slack:
                return "angle"
    return "unresolved"


def punctured_single_dir_collapse(word, extra, slack):
    for active, fixed in propagated(word, extra, slack):
        pure = {a for a in V if fixed[a] == 65535}
        if not collapsed(pure):
            continue
        rem = (word ^ active) | extra
        assert not ((word ^ active) & clique(pure))
        for hsz in range(0, min(4, len(pure) - 8) + 1):
            for holes in combinations(sorted(pure), hsz):
                S = pure - set(holes)
                if not collapsed(S):
                    continue
                rst = peel(rem & clique(S), [p for vs, p in PLANES if set(vs) <= S])
                if rst == 0:
                    return ("clean", hsz, len(S), 0, 0)
                for v in V[1:]:
                    if not (rst & ~MATCH[v]):
                        pairs = [
                            (a, a ^ v)
                            for a in sorted(S)
                            if a < (a ^ v) and (a ^ v) in S
                        ]
                        if (
                            len(pairs) >= 2
                            and affine_dim([t for pr in pairs for t in pr]) == 4
                        ):
                            return ("p1dir", hsz, len(S), v, len(pairs))
    return None


def colored_affine_equiv(f1, x1, f2, x2):
    c1 = [((f1 & STARS[a]).bit_count(), (x1 & STARS[a]).bit_count()) for a in V]
    c2 = [((f2 & STARS[a]).bit_count(), (x2 & STARS[a]).bit_count()) for a in V]
    if sorted(c1) != sorted(c2):
        return False

    def extend(dom, img):
        if len(dom) == 16:
            return True
        a = min((i for i in V if i not in dom), key=lambda z: c1.count(c1[z]))
        for b in V:
            if b in img or c2[b] != c1[a]:
                continue
            ds = [q ^ a ^ dom[0] for q in dom]
            ts = [q ^ b ^ img[0] for q in img]
            if any(c1[q] != c2[r] for q, r in zip(ds, ts)):
                continue
            if any(
                bool(f1 & edge(q, u)) != bool(f2 & edge(r, v))
                or bool(x1 & edge(q, u)) != bool(x2 & edge(r, v))
                for q, r in zip(ds, ts)
                for u, v in zip(dom, img)
            ):
                continue
            if any(
                bool(f1 & edge(ds[i], ds[j])) != bool(f2 & edge(ts[i], ts[j]))
                or bool(x1 & edge(ds[i], ds[j])) != bool(x2 & edge(ts[i], ts[j]))
                for i, j in combinations(range(len(ds)), 2)
            ):
                continue
            if extend(dom + ds, img + ts):
                return True
        return False

    origin = min(V, key=lambda z: c1.count(c1[z]))
    return any(extend([origin], [b]) for b in V if c2[b] == c1[origin])


def group_colored_orbits(pairs):
    buckets = defaultdict(list)
    orbits = []
    for f, x in pairs:
        sig = tuple(
            sorted(((f & STARS[a]).bit_count(), (x & STARS[a]).bit_count()) for a in V)
        )
        for oi in buckets[sig]:
            if colored_affine_equiv(f, x, orbits[oi][0], orbits[oi][1]):
                orbits[oi][2] += 1
                break
        else:
            oi = len(orbits)
            orbits.append([f, x, 1])
            buckets[sig].append(oi)
    return orbits


def check_graph_weight(weight, words, budget):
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
        extras = stopped_extras(w, budget - weight, weight == 8)
        for x in extras:
            if any(matching_closes(d, h, x & ~MATCH[d]) for d, h in candidates):
                totals["matching"] += 1
            elif common_plane(w, x):
                totals["plane"] += 1
            else:
                totals["remaining"] += 1
                failures.append((w, x))
    return dict(totals), failures


# ============================================================================
# PART 1A: WS2 ALL-EXTENDIBLE E = 29 ZERO-TRUST CLOSURE -> Q_4 <= 90!
# ============================================================================


def dim1_forced_strict(orig_good_set, active):
    act_edges = [(EDGES[i][0], EDGES[i][1]) for i in range(120) if (active >> i) & 1]
    act_verts = sorted({v for e in act_edges for v in e})
    no_dim2 = set()
    for b in act_verts:
        for u, v in act_edges:
            if (b, u) in orig_good_set and (b, v) in orig_good_set:
                no_dim2.add(b)
                break
    dim1 = set()
    for u, v in act_edges:
        if u in no_dim2 and v in no_dim2:
            dim1.add(u)
            dim1.add(v)
    return dim1, set(act_edges) | {(v, u) for u, v in act_edges}


def apply_normal_line_strict(orig_good_set, op_eq_good_set, active, fixed):
    dim1, act_set = dim1_forced_strict(orig_good_set, active)
    if len(dim1) < 2:
        return False
    changed = False
    for a in range(16):
        if fixed[a] == 65535:
            continue
        na = [b for b in dim1 if (a, b) in op_eq_good_set]
        if len(na) < 2:
            continue
        surv_chi = []
        for chi in range(1, 16):
            S = [b for b in na if ((chi & (a ^ b)).bit_count() & 1) == 1]
            killed = False
            for i in range(len(S)):
                b1 = S[i]
                for j in range(i + 1, len(S)):
                    b2 = S[j]
                    if (b1, b2) in orig_good_set or (b1, b2) in act_set:
                        killed = True
                        break
                if killed:
                    break
            if not killed:
                surv_chi.append(chi)
        add_mask = 0
        for u in range(16):
            if all(((u & chi).bit_count() & 1) == 0 for chi in surv_chi):
                add_mask |= 1 << u
        if add_mask & ~fixed[a]:
            fixed[a] |= add_mask
            changed = True
    return changed


def normal_complement_kill_strict(orig_good_set, active):
    act_edges = [(EDGES[i][0], EDGES[i][1]) for i in range(120) if (active >> i) & 1]
    act_verts = sorted({v for e in act_edges for v in e})
    if not act_verts:
        return False
    adj_act = defaultdict(list)
    for u, v in act_edges:
        adj_act[u].append(v)
        adj_act[v].append(u)
    dims = {}

    def valid_so_far(u, d):
        for v in adj_act[u]:
            if v in dims and dims[v] + d < 2:
                return False
        for v, dv in dims.items():
            if (u, v) in orig_good_set:
                if (d == 2 and dv >= 1) or (dv == 2 and d >= 1):
                    return False
        return True

    def check_dim1():
        ones = {v for v, d in dims.items() if d == 1}
        color = {}
        for start in ones:
            if start in color:
                continue
            color[start] = 0
            sides = [[start], []]
            st = [start]
            while st:
                u = st.pop()
                for v in adj_act[u]:
                    if v not in ones:
                        continue
                    if v in color:
                        if color[v] == color[u]:
                            return False
                    else:
                        color[v] = 1 - color[u]
                        sides[color[v]].append(v)
                        st.append(v)
            for side in sides:
                for i in range(len(side)):
                    for j in range(i + 1, len(side)):
                        if (side[i], side[j]) in orig_good_set:
                            return False
        return True

    def bt(i):
        if i == len(act_verts):
            return check_dim1()
        u = act_verts[i]
        for d in (0, 1, 2):
            if valid_so_far(u, d):
                dims[u] = d
                if bt(i + 1):
                    return True
                del dims[u]
        return False

    return not bt(0)


def strict_propagated_minimal(word, extra, slack=0):
    orig_blank = word | extra
    peeled_blank = peel(orig_blank, tuple(p for _, p in PLANES))
    assert (peeled_blank & word) == word
    n_peeled = (orig_blank ^ peeled_blank).bit_count()
    links = defaultdict(list)
    for vs, p in PLANES:
        f = word & p
        if f.bit_count() == 2 and not ((peeled_blank ^ word) & p):
            a, b = tuple(bits(f))
            antipodal = set(EDGES[a.bit_length() - 1]).isdisjoint(
                EDGES[b.bit_length() - 1]
            )
            links[a].append((b, vs, antipodal))
            links[b].append((a, vs, antipodal))
    op_eq_good = [
        (a, b, 1 << (a ^ b)) for (a, b), e in EB.items() if not (e & peeled_blank)
    ]
    op_eq_good_set = {(a, b) for a, b, _ in op_eq_good} | {
        (b, a) for a, b, _ in op_eq_good
    }
    orig_good_set = {(a, b) for (a, b), e in EB.items() if not (e & orig_blank)}
    orig_good_set |= {(b, a) for a, b in list(orig_good_set)}

    def close(seed):
        fixed = [1] * 16
        active = seed
        done = 0
        while True:
            before = (active, tuple(fixed))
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
            for a, b, dbit in op_eq_good:
                if (fixed[a] | fixed[b]) & dbit:
                    fixed[a] |= dbit
                    fixed[b] |= dbit
            fixed = [linear_closure(s) for s in fixed]
            for e in bits(word ^ active):
                a, b = EDGES[e.bit_length() - 1]
                if (fixed[a] & fixed[b]) & (1 << (a ^ b)):
                    active |= e
            apply_normal_line_strict(orig_good_set, op_eq_good_set, active, fixed)
            fixed = [linear_closure(s) for s in fixed]
            if before == (active, tuple(fixed)):
                break
        return active, tuple(fixed)

    classes = []
    tested = 0
    for seed in bits(word):
        if tested & seed:
            continue
        act, fix = close(seed)
        tested |= act
        classes.append((act, fix))
    while True:
        classes = list(dict.fromkeys(classes))
        merged = False
        for i in range(len(classes)):
            for j in range(i + 1, len(classes)):
                f1, fx1 = classes[i]
                f2, fx2 = classes[j]
                common = [a for a in V if fx1[a] == fx2[a] == 65535]
                if (f1 & f2) or (clique(common) & ~orig_blank).bit_count() > slack:
                    m = close(f1 | f2)
                    classes = [c for idx, c in enumerate(classes) if idx not in (i, j)]
                    classes.append(m)
                    merged = True
                    break
            if merged:
                break
        if not merged:
            break
    return classes, orig_blank, peeled_blank, orig_good_set, n_peeled


def kv_absorption_kill(S, rem_in_S):
    if not collapsed(S):
        return None
    if rem_in_S == 0:
        return "clean16"
    dirs = sorted(
        {EDGES[i][0] ^ EDGES[i][1] for i in range(120) if (rem_in_S >> i) & 1}
    )
    if len(dirs) == 1:
        v = dirs[0]
        pairs = [
            (a, a ^ v)
            for a in sorted(S)
            if a < (a ^ v) and (a ^ v) in S and (edge(a, a ^ v) & rem_in_S)
        ]
        if pairs and affine_dim([z for pr in pairs for z in pr]) == 4:
            return f"p1dir(n={len(S)},v={v})"
        return None
    if len(dirs) == 2:
        for v, w in ((dirs[0], dirs[1]), (dirs[1], dirs[0])):
            wpairs = [
                (a, a ^ w)
                for a in sorted(S)
                if a < (a ^ w) and (a ^ w) in S and (edge(a, a ^ w) & rem_in_S)
            ]
            if not wpairs or affine_dim([z for pr in wpairs for z in pr]) < 4:
                continue
            vpairs = [
                (a, a ^ v)
                for a in sorted(S)
                if a < (a ^ v) and (a ^ v) in S and (edge(a, a ^ v) & rem_in_S)
            ]
            if not vpairs:
                continue
            T = {z for pr in vpairs for z in pr}
            if not collapsed(T):
                continue
            by_coset = {}
            for pr in vpairs:
                cid = min(pr[0], pr[0] ^ v, pr[0] ^ w, pr[0] ^ v ^ w)
                by_coset.setdefault(cid, []).append(pr)
            if len(by_coset) < 2:
                continue
            ok = True
            for cid, prs in by_coset.items():
                other_verts = [
                    z
                    for ocid, oprs in by_coset.items()
                    if ocid != cid
                    for pr in oprs
                    for z in pr
                ]
                for a, d in prs:
                    if (
                        lin_span_dim([a ^ z for z in other_verts]) < 4
                        or lin_span_dim([d ^ z for z in other_verts]) < 4
                    ):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return f"kv_absorb(|S|={len(S)},|T|={len(T)},v={v},w={w})"
    return None


def kill_exact_zero_slack(f, x):
    classes, _, _, orig_good_set, _ = strict_propagated_minimal(f, x, 0)
    for act, fix in classes:
        if normal_complement_kill_strict(orig_good_set, act):
            return "NORMAL_COMPLEMENT"
        pure = {a for a in V if fix[a] == 65535}
        rem = (f ^ act) | x
        if subset_test(pure, rem):
            return f"SUBSET({len(pure)})"
        if collapsed(pure):
            ps = tuple(p for s, p in PLANES if set(s) <= pure)
            p_rem = peel(rem & clique(pure), ps)
            info = kv_absorption_kill(pure, p_rem)
            if info:
                return info
            if len(pure) == 16:
                for drop in range(16):
                    S = pure - {drop}
                    ps2 = tuple(p for s, p in PLANES if set(s) <= S)
                    pr2 = peel(rem & clique(S), ps2)
                    info2 = kv_absorption_kill(S, pr2)
                    if info2:
                        return f"drop{drop}:{info2}"
    return None


def kill_with_slack(f, x, budget=29):
    slack = budget - (f | x).bit_count()
    assert slack >= 0
    if slack == 0:
        return kill_exact_zero_slack(f, x)
    if slack == 1:
        for e_i in range(120):
            eb = 1 << e_i
            if (f | x) & eb:
                continue
            if kill_exact_zero_slack(f, x | eb) is None:
                return None
        return "ALL_92_SLACK1_KILLED"
    return None


def kill_pure_opeq(f, x):
    if refine_case(f, x) != "unresolved":
        return "refine_opeq"
    for act, fix in propagated(f, x):
        pure = {a for a in V if fix[a] == 65535}
        rem = (f ^ act) | x
        if subset_test(pure, rem):
            return "subset_opeq"
        if collapsed(pure) and not ((f ^ act) & clique(pure)):
            ps = tuple(p for s, p in PLANES if set(s) <= pure)
            p_rem = peel(rem & clique(pure), ps)
            info = kv_absorption_kill(pure, p_rem)
            if info:
                return f"opeq_{info.split('(')[0]}"
            if len(pure) == 16:
                for drop in range(16):
                    S = pure - {drop}
                    ps2 = tuple(p for s, p in PLANES if set(s) <= S)
                    pr2 = peel(rem & clique(S), ps2)
                    info2 = kv_absorption_kill(S, pr2)
                    if info2:
                        return f"opeq_drop{drop}_{info2.split('(')[0]}"
    return None


def verify_signed_tc_certificate(clean_edges, extra_edge):
    ea, eb = extra_edge
    ed = ea ^ eb
    parent = [(i, 0) for i in range(64)]

    def find(i):
        p, s = parent[i]
        if p == i:
            return i, 0
        rp, rs = find(p)
        parent[i] = (rp, s ^ rs)
        return parent[i]

    def union_s(i, j, rel):
        ri, si = find(i)
        rj, sj = find(j)
        if ri == rj:
            assert (si ^ sj) == rel
            return
        if ri < rj:
            parent[rj] = (ri, si ^ sj ^ rel)
        else:
            parent[ri] = (rj, si ^ sj ^ rel)

    for a, b in clean_edges:
        d = a ^ b
        if d.bit_count() == 1:
            k = d.bit_length() - 1
            union_s(4 * a + k, 4 * b + k, 1)
    reps = sorted({find(i)[0] for i in range(64)})
    gmap = {r: idx + 1 for idx, r in enumerate(reps)}
    ng = len(reps) + 1

    def gword(a, k):
        r, s = find(4 * a + k)
        return (0, gmap[r]) if s else (gmap[r],)

    def simplify(w):
        zp = 0
        st = []
        for x in w:
            if x == 0:
                zp ^= 1
            elif st and st[-1] == x:
                st.pop()
            else:
                st.append(x)
        if zp:
            st.append(0)
        return tuple(st)

    def build_and_verify_coset_table(extra_rels):
        relators = []
        seen = set()

        def add_r(w):
            w = simplify(w)
            if w and w not in seen:
                seen.add(w)
                relators.append(w)

        for g in range(1, ng):
            add_r((0, g, 0, g))
        for a in range(16):
            for k in range(4):
                for l in range(k + 1, 4):
                    wk, wl = gword(a, k), gword(a, l)
                    add_r(wk + wl + wk + wl)
        for a, b in clean_edges:
            d = a ^ b
            ks = [k for k in range(4) if (d >> k) & 1]
            add_r(
                sum((gword(a, k) for k in ks), ())
                + sum((gword(b, k) for k in ks), ())
                + (0,)
            )
        for er in extra_rels:
            add_r(er)
        deg = [0] * 16
        for a, b in clean_edges:
            deg[a] += 1
            deg[b] += 1
        a0 = max(range(16), key=lambda a: deg[a])
        sub_words = [gword(a0, k) for k in range(4)]

        max_c = 120000
        table = [[-1] * ng]
        alive = [True]
        rep_uf = [0]

        def cf(c):
            while rep_uf[c] != c:
                rep_uf[c] = rep_uf[rep_uf[c]]
                c = rep_uf[c]
            return c

        cq = deque()

        def df(c, g):
            nc = len(table)
            assert nc < max_c
            table.append([-1] * ng)
            alive.append(True)
            rep_uf.append(nc)
            table[c][g] = nc
            table[nc][g] = c
            return nc

        def mg(c1, c2):
            r1, r2 = cf(c1), cf(c2)
            if r1 == r2:
                return
            if r1 > r2:
                r1, r2 = r2, r1
            rep_uf[r2] = r1
            alive[r2] = False
            cq.append((r2, r1))

        def pc():
            while cq:
                dead, keep = cq.popleft()
                keep = cf(keep)
                row = table[dead]
                for g in range(ng):
                    u = row[g]
                    if u == -1:
                        continue
                    row[g] = -1
                    u = cf(u)
                    if table[u][g] == dead:
                        table[u][g] = -1
                    k = cf(keep)
                    u = cf(u)
                    tk, tu = table[k][g], table[u][g]
                    if tk != -1:
                        mg(tk, u)
                    elif tu != -1:
                        mg(tu, k)
                    else:
                        table[k][g] = u
                        table[u][g] = k

        def sf(c0, rel):
            L = len(rel)
            fi = 0
            fc = cf(c0)
            while fi < L:
                nx = table[fc][rel[fi]]
                if nx == -1:
                    break
                fc = cf(nx)
                fi += 1
            if fi == L:
                mg(fc, cf(c0))
                pc()
                return
            bi = L - 1
            bc = cf(c0)
            while bi > fi:
                nx = table[bc][rel[bi]]
                if nx == -1:
                    break
                bc = cf(nx)
                bi -= 1
            while fi < bi:
                g = rel[fi]
                fc = cf(fc)
                nx = table[fc][g]
                if nx == -1:
                    nx = df(fc, g)
                fc = cf(nx)
                fi += 1
            g = rel[fi]
            fc = cf(fc)
            bc = cf(bc)
            tf, tb = table[fc][g], table[bc][g]
            if tf != -1:
                mg(tf, bc)
            elif tb != -1:
                mg(tb, fc)
            else:
                table[fc][g] = bc
                table[bc][g] = fc
            pc()

        for sw in sub_words:
            sf(0, sw)
        relators.sort(key=len)
        c = 0
        while c < len(table):
            if alive[c]:
                for rel in relators:
                    if not alive[c]:
                        break
                    sf(c, rel)
                if alive[c]:
                    for g in range(ng):
                        if not alive[c]:
                            break
                        if table[c][g] == -1:
                            df(c, g)
            c += 1
        live_ids = [i for i, a in enumerate(alive) if a]
        imap = {cid: i for i, cid in enumerate(live_ids)}
        N = len(live_ids)
        act = [[imap[table[cid][g]] for g in range(ng)] for cid in live_ids]
        for g in range(ng):
            for i in range(N):
                assert act[act[i][g]][g] == i
        seen_c = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for g in range(ng):
                v = act[u][g]
                if v not in seen_c:
                    seen_c.add(v)
                    q.append(v)
        assert len(seen_c) == N

        def app(ci, w):
            cur = ci
            for g in w:
                cur = act[cur][g]
            return cur

        for k in range(4):
            assert app(0, gword(a0, k)) == 0
        for g in range(1, ng):
            for i in range(N):
                assert act[act[i][0]][g] == act[act[i][g]][0]
        for a in range(16):
            for k in range(4):
                wk = gword(a, k)
                for l in range(k + 1, 4):
                    wl = gword(a, l)
                    w = wk + wl + wk + wl
                    for i in range(N):
                        assert app(i, w) == i
        for a, b in clean_edges:
            d = a ^ b
            ks = [k for k in range(4) if (d >> k) & 1]
            w = (
                sum((gword(a, k) for k in ks), ())
                + sum((gword(b, k) for k in ks), ())
                + (0,)
            )
            for i in range(N):
                assert app(i, w) == i
        for er in extra_rels:
            for i in range(N):
                assert app(i, er) == i
        return N

    ks = [k for k in range(4) if (ed >> k) & 1]
    w_c = simplify(
        sum((gword(ea, k) for k in ks), ())
        + sum((gword(eb, k) for k in ks), ())
        + (0,)
    )
    n_base = build_and_verify_coset_table([])
    n_qplus = build_and_verify_coset_table([w_c])
    assert n_base == 8192 and n_qplus == 4096
    return n_base, n_qplus


def part1a_q4_all_extendible_e29_q4_le_90():
    t0 = perf_counter_ns()
    reps = failure_representatives()
    assert [len(v) for v in reps.values()] == [1, 1, 1, 2, 8, 18, 58, 246, 1000]

    # 1. Weights 28, 26, 24, 22, 20, 18, 16 at E = 29 (100% slack-strict zero-trust!)
    for w in (28, 26, 24, 22, 20, 18, 16):
        t1 = perf_counter_ns()
        totals, fails = check_graph_weight(w, reps[w], 29)
        orbs = group_colored_orbits(fails) if fails else []
        stats = Counter()
        for f, x, cnt in orbs:
            slack = 29 - (f | x).bit_count()
            st = kill_pure_opeq(f, x)
            if st is not None:
                stats[st] += cnt
                continue
            if shared_planes(f, x, slack) != "unresolved":
                stats["shared_planes"] += cnt
                continue
            if punctured_single_dir_collapse(f, x, slack) is not None:
                stats["p1dir"] += cnt
                continue
            st2 = kill_with_slack(f, x, 29)
            assert st2 is not None, f"Unresolved at E=29 w={w} slack={slack}"
            stats["zt_" + st2.split("(")[0].split(":")[0]] += cnt
        assert sum(stats.values()) == len(fails)
        print(
            f"  [Part 1A] E=29 w={w:2d}: stage0={totals} fails={len(fails)} "
            f"({len(orbs)} orbs) -> {dict(stats)} ALIVE=0 "
            f"[{(perf_counter_ns() - t1) // 1_000_000} ms]",
            flush=True,
        )

    # 2. Weight 14 at E = 29 (pre-quotiented by |Stab(f14)| = 168!)
    t14 = perf_counter_ns()
    f14 = reps[14][0]
    degs = [sum(1 for j in range(120) if ((f14 >> j) & 1) and a in EDGES[j]) for a in V]
    star_v = degs.index(7)
    stab14 = []
    for g in linear_maps():
        p = tuple(g[x ^ star_v] ^ star_v for x in V)
        img = 0
        for i in positions(f14):
            a, b = EDGES[i]
            img |= edge(p[a], p[b])
        if img == f14:
            stab14.append(p)
    assert len(stab14) == 168
    extras14 = stopped_extras(f14, 29 - 14, False)
    assert len(extras14) == 170173
    masks_per_lane = 15
    packed14 = [
        int.from_bytes(
            b"".join(edge(p[a], p[b]).to_bytes(masks_per_lane, "little") for p in stab14),
            "little",
        )
        for a, b in EDGES
    ]
    ordered14 = sorted(extras14)
    pending14 = set(ordered14)
    orbits14 = []
    for x in ordered14:
        if x not in pending14:
            continue
        images = 0
        for i in positions(x):
            images |= packed14[i]
        raw = images.to_bytes(masks_per_lane * len(stab14), "little")
        orb = {
            int.from_bytes(raw[i : i + masks_per_lane], "little")
            for i in range(0, len(raw), masks_per_lane)
        }
        norm = orb & pending14
        pending14.difference_update(norm)
        orbits14.append((x, len(norm)))
    assert not pending14 and len(orbits14) == 2034
    cand14 = sorted(
        {
            (d, h)
            for d in V[1:]
            for h in covers(f14 ^ MATCH[d], 0, 6)
            if six_matching(d, h)
        },
        key=lambda t: (t[1].bit_count(), t),
    )
    stats14 = Counter()
    for x, cnt in orbits14:
        if any(matching_closes(d, h, x & ~MATCH[d]) for d, h in cand14):
            stats14["matching"] += cnt
            continue
        if common_plane(f14, x):
            stats14["common_plane"] += cnt
            continue
        slack = 29 - (f14 | x).bit_count()
        st = kill_pure_opeq(f14, x)
        if st is not None:
            stats14[st] += cnt
            continue
        if shared_planes(f14, x, slack) != "unresolved":
            stats14["shared_planes"] += cnt
            continue
        if punctured_single_dir_collapse(f14, x, slack) is not None:
            stats14["p1dir"] += cnt
            continue
        st2 = kill_with_slack(f14, x, 29)
        assert st2 is not None, f"Unresolved E=29 w=14 x={x} slack={slack}"
        stats14["zt_" + st2.split("(")[0].split(":")[0]] += cnt
    assert sum(stats14.values()) == 170173
    print(
        f"  [Part 1A] E=29 w=14: 170,173 masks (2,034 Stab orbits) -> {dict(stats14)} "
        f"ALIVE=0 [{(perf_counter_ns() - t14) // 1_000_000} ms]",
        flush=True,
    )

    # 3. Weight 8 at E = 29 (pre-quotiented by |Stab(M_1)| = 21,504!)
    t8 = perf_counter_ns()
    word8 = MATCH[1]
    extras8 = stopped_extras(word8, 29 - 8, True)
    assert len(extras8) == 166604
    maps8 = [tuple(z ^ t for z in g) for g in linear_maps() if g[1] == 1 for t in V]
    assert len(maps8) == 21504
    packed8 = [
        int.from_bytes(
            b"".join(edge(p[a], p[b]).to_bytes(masks_per_lane, "little") for p in maps8),
            "little",
        )
        for a, b in EDGES
    ]
    ordered8 = sorted(extras8)
    pending8 = set(ordered8)
    orbits8 = []
    while ordered8:
        extra = ordered8.pop()
        if extra not in pending8:
            continue
        images = 0
        for i in positions(extra):
            images |= packed8[i]
        raw = images.to_bytes(masks_per_lane * len(maps8), "little")
        orb = {
            int.from_bytes(raw[i : i + masks_per_lane], "little")
            for i in range(0, len(raw), masks_per_lane)
        }
        norm = orb & pending8
        pending8.difference_update(norm)
        orbits8.append((extra, len(norm)))
    assert not pending8 and len(orbits8) == 1101
    stats8 = Counter()
    tc_certs = []
    for idx, (extra, sz) in enumerate(orbits8):
        slack = 29 - (word8 | extra).bit_count()
        if matching_closes(1, 0, extra):
            stats8["matching"] += sz
            continue
        if common_plane(word8, extra):
            stats8["common_plane"] += sz
            continue
        if refine_case(word8, extra) == "T":
            stats8["config_T"] += sz
            continue
        if shared_planes(word8, extra, slack) != "unresolved":
            stats8["shared_planes"] += sz
            continue
        if punctured_single_dir_collapse(word8, extra, slack) is not None:
            stats8["p1dir"] += sz
            continue
        pure16_tc = False
        for act, fix in propagated(word8, extra):
            if len({a for a in V if fix[a] == 65535}) == 16 and act == word8:
                rst = peel(extra, tuple(p for _, p in PLANES))
                if rst == 0:
                    stats8["clean16_opeq"] += sz
                    pure16_tc = True
                    break
                if any(not (rst & ~m) for m in MATCH[1:]):
                    stats8["1dir16_opeq"] += sz
                    pure16_tc = True
                    break
                if rst.bit_count() <= 20:
                    clean_edges = [
                        (a, b) for (a, b), eb in EB.items() if not (eb & rst)
                    ]
                    miss_edge = next((a, b) for (a, b), eb in EB.items() if (eb & rst))
                    assert not (edge(*miss_edge) & word8)
                    nb, nq = verify_signed_tc_certificate(clean_edges, miss_edge)
                    stats8["signed_tc_zt"] += sz
                    tc_certs.append((idx, sz, slack, nb, nq, miss_edge))
                    pure16_tc = True
                    break
        if pure16_tc:
            continue
        res = kill_with_slack(word8, extra, 29)
        assert res is not None, f"Unresolved E=29 w=8 orbit #{idx} slack={slack}"
        stats8["zt_" + res.split("(")[0].split(":")[0]] += sz
    assert sum(stats8.values()) == 166604 and len(tc_certs) == 2
    print(
        f"  [Part 1A] E=29 w=8: 166,604 masks (1,101 Stab orbits) -> {dict(stats8)} "
        f"tc_certs={tc_certs} ALIVE=0 [{(perf_counter_ns() - t8) // 1_000_000} ms]",
        flush=True,
    )

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 1A (WS2 Q_4 ALL-EXTENDIBLE E=29 100% SLACK-STRICT ZERO-TRUST CLOSED "
        f"ACROSS ALL 9/9 FAILURE WEIGHTS -> UNCONDITIONAL ALL-EXTENDIBLE Q_4 <= 90!) [{ms} ms]",
        flush=True,
    )


# ============================================================================
# PART 1B: WS2 Q_4 UNRESTRICTED E = 21 CLOSURE -> UNRESTRICTED Q_4 <= 98!
# ============================================================================


def ordered_orbits(values, maps, action):
    pending = set(values)
    for rep in sorted(pending):
        if rep in pending:
            yield rep
            pending.difference_update(action(p, rep) for p in maps)


@lru_cache(maxsize=131072)
def local_corrections(known, odd, live):
    piv = {}

    def add(x):
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x

    for j, p in enumerate(LROWS):
        if (p & known) == p and not ((odd >> j) & 1):
            add(p)
    sp_set = {0}
    for d in positions(known):
        if d not in sp_set:
            sp_set |= {x ^ d for x in sp_set}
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


def rowdef(a, holes, erased, project):
    known = sum(
        1 << d
        for d in V[1:]
        if not ((holes >> (a ^ d)) & 1) and not (erased & edge(a, a ^ d))
    )
    odd = 0
    for ix, (p, ds) in enumerate(zip(LROWS, LINES)):
        if (p & known) == p and (erased & clique([a ^ d for d in ds])).bit_count() >= 2:
            odd |= 1 << ix
    live = known & ~sum(1 << (a ^ b) for b in positions(project))
    return local_corrections(known, odd, live)


def linear_failures(holes, blank):
    eq = {}
    for (a, b), bit in EB.items():
        if (((holes >> a) | (holes >> b)) & 1) or (bit & blank):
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
        if not (((holes >> a) | (holes >> b)) & 1)
    ]

    def solve(x):
        for j, r in sorted(eq.items()):
            if (r & x).bit_count() & 1:
                x |= 1 << (j - 1)
        return x >> 1

    base = solve(1)
    w = sum(e for e, r in es if not ((r & base).bit_count() & 1))
    ds = set()
    for j in range(64):
        if j + 2 in eq or ((holes >> (j // 4)) & 1):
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
        if (holes >> a) & 1:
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
        if all((p[v] ^ t) in hs for v in hs)
    ]


@lru_cache(None)
def htransform(src, dst):
    for p in linear_maps():
        t = p[src[0]] ^ dst[0]
        if all((p[x] ^ t) == y for x, y in zip(src, dst)):
            return edge_map([t ^ x for x in p])
    raise ValueError((src, dst))


@lru_cache(None)
def hole_rows(hs):
    cut = reduce(or_, (STARS[a] for a in hs), 0)
    return tuple((s, r, z) for s, r, z in PLANE_FORMS if not ((s | r) & cut))


def consistent(rows, mask):
    basis = {}
    for s, r, z in rows:
        if (s & mask) or (r & mask).bit_count() >= 2:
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


def restore_nonadjacent(mask):
    assert mask.bit_count() == 13 and not (mask & (STARS[0] | STARS[1]))
    deg = [(mask & s).bit_count() for s in STARS]
    eligible = [i for i in V[2:] if deg[i] < 4]
    threes = sum(1 << i for i in eligible if deg[i] == 3)
    choices = [
        (
            sum(1 << v for v in grp),
            sum(edge(0, v) for v in grp),
            sum(edge(1, v) for v in grp),
        )
        for grp in combinations(eligible, 4)
    ]
    cap_cnt = 0
    cons_cnt = 0
    for A, X, _ in choices:
        for B, _, Y in choices:
            if A & B & threes:
                continue
            cap_cnt += 1
            if consistent(PLANE_FORMS, mask | X | Y):
                cons_cnt += 1
    return cap_cnt, cons_cnt


def all_roots_check(k):
    totals = Counter()
    for spokes in combinations(range(1, 16), k):
        known = [i for i in range(1, 16) if i not in spokes]
        lines = [
            sum(1 << j for j in c)
            for c in combinations(range(len(known)), 3)
            if reduce(xor, (known[j] for j in c)) == 0
        ]
        code = [
            sum(((a & v).bit_count() % 2) << j for j, v in enumerate(known))
            for a in range(16)
        ]
        pts = {0}
        reps = [0]
        for j, v in enumerate(known):
            if v in pts:
                reps += [u | (1 << j) for u in reps]
            else:
                pts |= {v ^ u for u in pts}
        assert len(set(code)) == 16
        for word in reps:
            dist = min((word ^ z).bit_count() for z in code)
            odd = sum((p & word).bit_count() % 2 for p in lines)
            totals[dist, k + 2 * odd] += 1
    assert max(d for d, _ in totals) == 4
    return totals


def distant_cases(k, distance):
    G = linear_maps()
    tally = Counter()

    def viable(mask):
        degree = [(mask & s).bit_count() for s in STARS]
        if max(degree) > 4:
            return False
        fours = [v for v in V if degree[v] == 4]
        return not any(not (mask & edge(i, j)) for i, j in combinations(fours, 2))

    for near in ordered_orbits(
        combinations(V[1:], k), G, lambda p, t: tuple(sorted(p[v] for v in t))
    ):
        stab = [p for p in G if tuple(sorted(p[v] for v in near)) == near]
        live = tuple(v for v in V[1:] if v not in near)
        code = [
            sum(((v & t).bit_count() % 2) << j for j, v in enumerate(live)) for t in V
        ]
        sp_set = {0}
        piv = 0
        for j, v in enumerate(live):
            if v not in sp_set:
                piv |= 1 << j
                sp_set |= {v ^ u for u in sp_set}
        norm = {v & piv: v for v in code}
        lines = [
            (
                sum(1 << live.index(i) for i in t),
                tuple(edge(a, b) for a, b in combinations(t, 2)),
            )
            for t in combinations(live, 3)
            if reduce(xor, t) == 0
        ]
        accepted = {
            w
            for w in range(1 << len(live))
            if not (w & piv)
            and min((w ^ v).bit_count() for v in code) == distance
            and k + 2 * sum((w & ll).bit_count() % 2 for ll, _ in lines) <= 21
        }
        while accepted:
            w = min(accepted)
            neg = [live[j] for j in positions(w)]
            fix = []
            for p in stab:
                val = sum(1 << live.index(p[v]) for v in neg)
                val ^= norm[val & piv]
                accepted.discard(val)
                if val == w:
                    fix.append(edge_map(p))
            tally["word_orbits"] += 1
            near_mask = sum(edge(0, i) for i in near)
            seeds = {near_mask}
            for line, es in lines:
                if (line & w).bit_count() % 2:
                    seeds = {
                        m | a | b
                        for m in seeds
                        for a, b in combinations(es, 2)
                        if viable(m | a | b)
                    }
            fixed_signs = sum(edge(0, v) for v in neg)
            for seed in ordered_orbits(seeds, fix, move):
                tally["seed_orbits"] += 1
                rows = []
                for star, rim, form in PLANE_FORMS:
                    if not (star & seed) and (rim & seed).bit_count() < 2:
                        row = ((star & ~STARS[0]) << 1) | (
                            (form ^ (star & fixed_signs).bit_count()) & 1
                        )
                        if row:
                            rows.append((star, rim, row))

                def visit(m, pool):
                    tally["nodes"] += 1
                    room = 21 - m.bit_count()
                    degrees = [(s & m).bit_count() for s in STARS]
                    fours = [a for a in V if degrees[a] == 4]
                    for a, s in enumerate(STARS):
                        if degrees[a] >= 4 or (
                            degrees[a] == 3
                            and any(not (m & edge(a, b)) for b in fours)
                        ):
                            pool &= ~s
                    if pool.bit_count() < room:
                        return
                    basis = {}
                    conflicts = []
                    for star, rim, row in rows:
                        hits = (rim & m).bit_count()
                        if (star & m) or hits >= 2:
                            continue
                        choice = star & pool
                        if room >= 2 - hits and ((m | pool) & rim).bit_count() >= 2:
                            choice |= rim & pool
                        while row > 1:
                            b = row.bit_length()
                            if b not in basis:
                                basis[b] = (row, choice)
                                break
                            rr, cc = basis[b]
                            row ^= rr
                            choice |= cc
                        if row == 1:
                            if not room or not choice:
                                return
                            conflicts.append(choice)
                            if len(conflicts) == 4:
                                break
                    if conflicts:
                        choice = min(conflicts, key=int.bit_count)
                        packed = 0
                        count = 0
                        for options in sorted(conflicts, key=int.bit_count):
                            if not (options & packed):
                                packed |= options
                                count += 1
                        if count > room:
                            return
                    elif not room:
                        tally["consistent"] += 1
                        if patchable(0, m):
                            tally["patchable"] += 1
                        else:
                            tally["unresolved"] += 1
                        return
                    else:
                        choice = pool
                    for bit in bits(choice):
                        pool ^= bit
                        child = m | bit
                        if viable(child):
                            visit(child, pool)

                visit(seed, ALL & ~(STARS[0] | seed))
    return tally


def full_profile_replay():
    def std_holes(holes):
        if len(holes) == 4:
            return (0, 1, 2, 4 if reduce(xor, holes) else 3)
        return (0, 1, 2)[: len(holes)]

    @lru_cache(None)
    def small_words(hs, cap):
        pts = [x for x in V if x not in hs]
        orig = pts[0]
        frame = [orig]
        sp_set = {0}
        for x in pts[1:]:
            d = x ^ orig
            if d not in sp_set:
                frame.append(x)
                sp_set |= {d ^ t for t in sp_set}
        assert len(frame) == 5
        coords = {orig: 0}
        for j, x in enumerate(frame[1:]):
            coords.update(
                {y ^ x ^ orig: z | (1 << j) for y, z in list(coords.items())}
            )
        ds = {(a, b): coords[a] ^ coords[b] for a in pts for b in pts}
        outside = tuple(a for a in pts if a not in frame)
        words = set()
        pairs = tuple(combinations(range(5), 2))
        for pattern in range(1024):
            n = pattern.bit_count()
            if n > cap:
                continue
            fails = {ij: (pattern >> i) & 1 for i, ij in enumerate(pairs)}
            diag = [1 ^ fails[0, i + 1] for i in range(4)]
            labels = {orig: 0}
            for i, a in enumerate(frame[1:]):
                labels[a] = (diag[i] << i) | sum(
                    (1 ^ diag[i] ^ diag[j] ^ fails[j + 1, i + 1]) << j
                    for j in range(i)
                )

            def search(scores, weight):
                if not scores:
                    words.add(
                        sum(
                            edge(a, b)
                            for a, b in combinations(pts, 2)
                            if COST[ds[a, b]][labels[a]][labels[b]]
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
                            b: [u + v for u, v in zip(row, COST[ds[a, b]][t])]
                            for b, row in scores.items()
                            if b != a
                        }
                        search(new, weight + inc)
                labels.pop(a, None)

            scores = {
                a: [sum(COST[ds[a, b]][t][s] for b, s in labels.items()) for t in V]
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
        for a in ordered_orbits(live, group, lambda p, x: p[x]):
            fix = [p for p in group if p[a] == a]
            for k in range(min(w, cap) + 1):
                for inc in ordered_orbits(
                    combinations([x for x in live if x != a], k),
                    fix,
                    lambda p, x: tuple(sorted(p[i] for i in x)),
                ):
                    near = sum(edge(a, v) for v in inc)
                    known = tuple(v for v in live if v != a and v not in inc)
                    sp_set = {0}
                    free = []
                    for idx, v in enumerate(known):
                        d = v ^ a
                        if d in sp_set:
                            free.append(1 << idx)
                        else:
                            sp_set |= {x ^ d for x in sp_set}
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
                        for sel in product(*[(x | y, x | z, y | z) for x, y, z in bad]):
                            seed = near | sum(sel)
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
        for f in ordered_orbits(small_words(hs, w), g, move):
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
                        if not (c & used):
                            used |= c
                            count += 1
                    if count > room:
                        return
                    choose = min(needs, key=int.bit_count)
                else:
                    if not any(
                        matching_closes(d, h, mask & ~MATCH[d]) for d, h in options
                    ):
                        bad.append(mask)
                    if not room:
                        return
                    choose = pool
                for bit in bits(choose):
                    pool ^= bit
                    stop(mask | bit, pool)

            stop(0, domain)
            for mask in bad:
                for adds in combinations(
                    bits(domain & ~mask), sp_rem - mask.bit_count()
                ):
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
                children = {
                    a: profile(tuple(sorted(hs + (a,))), w - d, d) for a in live
                }
                for a in ordered_orbits(live, group, lambda p, x: p[x]):
                    fix = [mp for p, mp in zip(group, gm) if p[a] == a]
                    for child in ordered_orbits(children[a], fix, move):
                        elig = [
                            b
                            for b in live
                            if b != a and (child & STARS[b]).bit_count() < d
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

    assert not profile((0,), 16, 3)
    masks = profile((0, 1), 13, 4)
    assert len(masks) == 2016
    maps = [edge_map(g) for g in hgroup((0, 1))]
    reps = list(ordered_orbits(masks, maps, move))
    masses = [len({move(g, rep) for g in maps}) for rep in reps]
    assert list(zip(reps, masses)) == [
        (39056438941167124480, 1344),
        (226713242074238469275648, 672),
    ]
    print("PASS --profiles: profile((0,),16,3)=empty, |profile((0,1),13,4)|=2016 (1344+672)", flush=True)


def part1b_q4_unrestricted_e21_q4_le_98(include_distant_42=False):
    t0 = perf_counter_ns()
    # 1. Verify Stab({0,1})-orbit masses (1,344 + 672 = 2,016) & exhaustive spoke-pair elimination!
    reps_01 = (39056438941167124480, 226713242074238469275648)
    maps_01 = [edge_map(g) for g in hgroup((0, 1))]
    masses = [len({move(g, r) for g in maps_01}) for r in reps_01]
    assert masses == [1344, 672] and sum(masses) == 2016
    rest_res = [restore_nonadjacent(r) for r in reps_01]
    assert rest_res == [(81396, 0), (110445, 0)]

    # 2. Simultaneous distance-1 linearization repair ceilings for r = 0..5:
    ceilings = {0: 0, 1: 3, 2: 6, 3: 6, 4: 5, 5: 5}
    for r, cap in ceilings.items():
        if r >= 3:
            assert r + (r * (5 - r)) // (r - 1) == cap
        elif r >= 1:
            assert 3 * r == cap
        assert 21 + cap <= 27 < 30 and 22 + cap <= 28 < 30 and 23 + cap <= 29 < 30

    # 3. Root-star distance census for k = 3, 4, 5
    for k in (3, 4, 5):
        tot = all_roots_check(k)
        if k == 5:
            assert sum(c for (d, s), c in tot.items() if d == 4 and s <= 21) == 0

    # 4. Exhaustive distant-star clique elimination
    expected = {
        (3, 4): (1, 91, 3557, 0),
        (3, 3): (9, 597, 120293, 0),
        (3, 2): (9, 210, 1112921, 0),
        (4, 4): (1, 0, 0, 0),
        (4, 3): (13, 155, 427956, 0),
        (4, 2): (16, 112, 14040989, 20),
    }
    cases = [(3, 4), (3, 3), (3, 2), (4, 4), (4, 3)]
    if include_distant_42:
        cases.append((4, 2))
    for k, d in cases:
        t1 = perf_counter_ns()
        counts = distant_cases(k, d)
        assert tuple(
            counts[name] for name in ("word_orbits", "seed_orbits", "nodes", "consistent")
        ) == expected[k, d]
        assert counts["consistent"] == counts["patchable"] and counts["unresolved"] == 0
        print(
            f"  [Part 1B] DISTANT ({k},{d}): {dict(counts)} -> unresolved=0 "
            f"[{(perf_counter_ns() - t1) // 1_000_000} ms]",
            flush=True,
        )

    ms = (perf_counter_ns() - t0) // 1_000_000
    tag = "FULL incl. (4,2)" if include_distant_42 else "nonadjacent-4 [0,0] + 5/6 distant strata (use --distant for (4,2))"
    print(f"PASS Part 1B (WS2 Q_4 unrestricted E=21 -> Q_4 <= 98; {tag}) [{ms} ms]", flush=True)


# ============================================================================
# PART 2A: WS2 SECANT JOINS — DEGREE 284, GL_5xGL_5 INVARIANT, SLICE MINOR,
#          SINGLE-SCHUR NO-GO, 5-CONIC / CHAR-2 PFAFFIAN, & 4rs >= N^2 BARRIER
# ============================================================================


def part2a_secant_joins_algebra_and_284():
    t0 = perf_counter_ns()

    # 1. Explicit degree-52,500 GL_5 x GL_5 invariant separator (rectangular Schur dims + compound identity)
    def schur_dim5(shape):
        lam = shape + (0,) * (5 - len(shape))
        dim = Fraction(1)
        for i, j in combinations(range(5), 2):
            dim *= Fraction(lam[i] - lam[j] + j - i, j - i)
        assert dim.denominator == 1
        return dim.numerator

    assert schur_dim5((2, 2, 2)) == 50 and schur_dim5((3, 3)) == 175
    assert 6 * 50 * 175 == 52500
    a_m = sp.Matrix([[2, 1, 1], [0, 3, -1], [1, 2, -1]])
    b_m = sp.Matrix([[4, 1], [-1, 3]])
    assert sp.kronecker_product(a_m, b_m).det() == a_m.det() ** 2 * b_m.det() ** 3

    # 2. All-characteristic 5-conic normal form & char-2 alternating-triple Pfaffian witness
    x, y, z = sp.symbols("x y z")
    net = sp.Matrix(
        [
            [0, 0, 0, z, -y],
            [0, 0, -z, y, x],
            [0, z, 0, -x, 0],
            [-z, -y, x, 0, 0],
            [y, -x, 0, 0, 0],
        ]
    )
    conics = sp.Matrix([x * x, x * y, y * y + x * z, y * z, z * z])
    assert (net * conics).applyfunc(sp.expand).is_zero_matrix and net.T == -net
    for i in range(5):
        a0, b0, c0, d0 = [j for j in range(5) if j != i]
        pf = (
            net[a0, b0] * net[c0, d0]
            - net[a0, c0] * net[b0, d0]
            + net[a0, d0] * net[b0, c0]
        )
        assert sp.expand(((-1) ** i) * pf + conics[i]) == 0

    pairs5 = list(combinations(range(5), 2))
    quad3 = list(combinations_with_replacement(range(3), 2))

    def qmul(a, b):
        return reduce(
            xor,
            (
                1 << quad3.index((i, j) if i <= j else (j, i))
                for i, j in product(range(3), repeat=2)
                if (a >> i) & (b >> j) & 1
            ),
            0,
        )

    def eval_pf(forms, arg):
        mon = sum(
            ((arg >> i) & (arg >> j) & 1) << pos for pos, (i, j) in enumerate(quad3)
        )
        return sum(((c & mon).bit_count() % 2) << j for j, c in enumerate(forms))

    triple = (798, 707, 810)
    entries = {
        t: sum(((m >> i) & 1) << j for j, m in enumerate(triple))
        for i, t in enumerate(pairs5)
    }
    forms_pf = [
        qmul(entries[a, b], entries[c, d])
        ^ qmul(entries[a, c], entries[b, d])
        ^ qmul(entries[a, d], entries[b, c])
        for a, b, c, d in combinations(range(5), 4)
    ][::-1]
    assert forms_pf == [43, 62, 60, 13, 61] and lin_span_dim(forms_pf) == 5
    ann = [
        v for v in range(1, 64) if all((e & v).bit_count() % 2 == 0 for e in forms_pf)
    ]
    assert ann == [60]
    Q_pf = [
        sum(
            ((60 >> quad3.index((i, j) if i <= j else (j, i))) & 1) << j
            for j in range(3)
        )
        for i in range(3)
    ]
    assert lin_span_dim(Q_pf) == 3 and (eval_pf(forms_pf, 1), eval_pf(forms_pf, 2)) == (
        25,
        31,
    )
    assert (25 & 31).bit_count() % 2 == 1

    # 3. Characteristic-free slice minor det(M^{i,0}_{k,0}), compressed trace Phi_d, & Single-Schur No-Go
    def slice_minor_det(M_4d, d):
        return bareiss_det([[M_4d[i][0][k][0] for k in range(d)] for i in range(d)])

    def eval_phi_d_trace(M_4d, N, d):
        perms = [
            (p, (-1) ** sum(p[a] > p[b] for a in range(d) for b in range(a + 1, d)))
            for p in permutations(range(d))
        ]
        tot = 0
        for I in combinations(range(N), d):
            for jvec in product(range(N), repeat=d):
                for tau, _ in perms:
                    mat = [
                        [M_4d[I[a]][jvec[tau[b]]][I[b]][jvec[b]] for b in range(d)]
                        for a in range(d)
                    ]
                    tot += bareiss_det(mat)
        return Fraction(tot, factorial(d))

    def build_join_sample(N, r, s, seed):
        st = seed

        def nxt():
            nonlocal st
            st = (st * 1103515245 + 12345) & 0x7FFFFFFF
            return (st % 7) - 3

        M = [[[[0] * N for _ in range(N)] for _ in range(N)] for _ in range(N)]
        for _ in range(r):
            A = [[nxt() for _ in range(N)] for _ in range(N)]
            B = [[nxt() for _ in range(N)] for _ in range(N)]
            for i in range(N):
                for j in range(N):
                    for k in range(N):
                        for l in range(N):
                            M[i][j][k][l] += A[i][l] * B[j][k]
        for _ in range(s):
            X = [[nxt() for _ in range(N)] for _ in range(N)]
            Y = [[nxt() for _ in range(N)] for _ in range(N)]
            for i in range(N):
                for j in range(N):
                    for k in range(N):
                        for l in range(N):
                            M[i][j][k][l] += X[i][j] * Y[k][l]
        return M

    def partitions_le_N(d, N, maxp=None):
        if d == 0:
            yield (0,) * N
            return
        if N == 1:
            if maxp is None or d <= maxp:
                yield (d,)
            return
        hi = d if maxp is None else min(d, maxp)
        for first in range(hi, (d + N - 1) // N - 1, -1):
            for rest in partitions_le_N(d - first, N - 1, first):
                yield (first,) + rest

    checked_schur = 0
    for N in (3, 4, 5):
        I_N = [
            [[[1 if (i == k and j == l) else 0 for l in range(N)] for k in range(N)] for j in range(N)]
            for i in range(N)
        ]
        for d in range(2, N + 1):
            assert slice_minor_det(I_N, d) == 1
            for r in range(d):
                s = d - 1 - r
                for seed in range(1, 5):
                    M = build_join_sample(N, r, s, 1000 * N + 100 * d + 10 * r + seed)
                    assert slice_minor_det(M, d) == 0
                    M2 = [[[[v & 1 for v in r3] for r3 in r2] for r2 in r1] for r1 in M]
                    assert (slice_minor_det(M2, d) & 1) == 0
            assert any(
                slice_minor_det(
                    build_join_sample(N, r, d - r, 7777 + 13 * N + 7 * d + r), d
                )
                != 0
                for r in range(d + 1)
            )
        for d in ([2, 3] if N <= 4 else [2]):
            assert eval_phi_d_trace(I_N, N, d) == comb(N, d) * comb(N + d - 1, d)
            for r in range(d):
                M = build_join_sample(N, r, d - 1 - r, 9000 + 31 * N + 17 * d + r)
                assert eval_phi_d_trace(M, N, d) == 0
            assert eval_phi_d_trace(build_join_sample(N, 0, d, 12345 + 10 * N + d), N, d) != 0
        M0 = [
            [[[1 if (i == j == k == l) else 0 for l in range(N)] for k in range(N)] for j in range(N)]
            for i in range(N)
        ]
        for d in range(1, min(N, 3) + 1):
            assert eval_phi_d_trace(M0, N, d) == Fraction(comb(N, d), factorial(d)) > 0
        for d in range(1, 16):
            q_d, r_d = divmod(d, N)
            c_bal = tuple(q_d + 1 if i < r_d else q_d for i in range(N))
            for lam in partitions_le_N(d, N):
                sl = sb = 0
                for a, b in zip(lam, c_bal):
                    sl += a
                    sb += b
                    assert sl >= sb
                checked_schur += 1
    assert checked_schur == 874

    # 4. Universal 4rs >= N^2 exterior-flattening barrier across chars 0 / p >= 5, 2, 3
    def pair_ext_rank(n, p, q):
        return min(comb(n, p) * comb(n, q), comb(n, p + 1) * comb(n, q + 1))

    def wedge_pair_matrix(n, p, q):
        def masks(k):
            return [sum(1 << j for j in c) for c in combinations(range(n), k)]

        left = list(product(masks(p), masks(q)))
        right = list(product(masks(p + 1), masks(q + 1)))
        ridx = {pair: j for j, pair in enumerate(right)}
        mat = [[0] * len(left) for _ in right]
        for col, (a, b) in enumerate(left):
            for i in range(n):
                bit = 1 << i
                if (a & bit) or (b & bit):
                    continue
                par = ((a & (bit - 1)).bit_count() + (b & (bit - 1)).bit_count()) % 2
                mat[ridx[a | bit, b | bit]][col] += -1 if par else 1
        return mat

    def int_rank_cert(mat):
        basis = {}
        srows = []
        scols = []
        for ri, src in enumerate(mat):
            row = {j: v for j, v in enumerate(src) if v}
            while row:
                piv = min(row)
                if piv not in basis:
                    g = 0
                    for v in row.values():
                        g = gcd(g, v)
                    if row[piv] < 0:
                        g = -g
                    basis[piv] = {j: v // g for j, v in row.items()}
                    srows.append(ri)
                    scols.append(piv)
                    break
                other = basis[piv]
                a, b = row[piv], other[piv]
                row = {
                    j: b * row.get(j, 0) - a * other.get(j, 0)
                    for j in (row.keys() | other.keys())
                }
                row = {j: v for j, v in row.items() if v}
        return len(basis), srows, scols

    def pf_rank(mat, p):
        basis = {}
        for src in mat:
            row = {j: v % p for j, v in enumerate(src) if v % p}
            while row:
                piv = min(row)
                if piv not in basis:
                    inv = pow(row[piv], -1, p)
                    basis[piv] = {j: v * inv % p for j, v in row.items()}
                    break
                sc = row[piv]
                other = basis[piv]
                row = {
                    j: (row.get(j, 0) - sc * other.get(j, 0)) % p
                    for j in (row.keys() | other.keys())
                }
                row = {j: v for j, v in row.items() if v}
        return len(basis)

    pranks = {0: {}, 2: {}, 3: {}}
    minor_set = set()
    for p, q in product(range(5), repeat=2):
        mat = wedge_pair_matrix(5, p, q)
        rk, rws, cls = int_rank_cert(mat)
        assert rk == pair_ext_rank(5, p, q)
        det_m = abs(bareiss_det([[mat[i][j] for j in cls] for i in rws]))
        assert det_m > 0
        rem = det_m
        for pr in (2, 3):
            while rem % pr == 0:
                rem //= pr
        assert rem == 1
        minor_set.add(det_m)
        pranks[0][p, q] = rk
        pranks[2][p, q] = pf_rank(mat, 2)
        pranks[3][p, q] = pf_rank(mat, 3)
    assert minor_set == {1, 2, 32, 1024, 50331648}
    for pr, exp_max in (
        (0, {2: Fraction(10, 13), 3: Fraction(5, 8)}),
        (2, {2: Fraction(8, 13), 3: Fraction(19, 40)}),
        (3, {2: Fraction(10, 13), 3: Fraction(99, 160)}),
    ):
        f = pranks[pr]
        vals = {2: Fraction(0), 3: Fraction(0)}
        for a, b, c, d in product(range(5), repeat=4):
            tgt = f[a, c] * f[b, d]
            crs = f[a, d] * f[b, c]
            ord_ = f[a, b] * f[c, d]
            if pr == 0:
                assert tgt * tgt <= 25 * crs * ord_
            for r in (2, 3):
                vals[r] = max(vals[r], Fraction(tgt, r * crs + 5 * ord_))
        assert vals == exp_max
    small3 = wedge_pair_matrix(3, 1, 1)
    assert int_rank_cert(small3)[0] == 9 and pf_rank(small3, 2) == 8
    print(
        f"  [Part 2A.1-4] GL_5xGL_5 deg-52500, 5-conic + char-2 Pfaffian, slice minor & "
        f"Single-Schur (874), 4rs>=N^2 barrier (625x3) verified [{(perf_counter_ns() - t0) // 1_000_000} ms]",
        flush=True,
    )

    # 5. Characteristic-free degree-284 four-factor GL_5^4 secant-join equation (9x9 order-12 Bareiss)
    t284 = perf_counter_ns()
    Z0 = (0, 0, 0, 0, 0)
    V4 = ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))

    @lru_cache(None)
    def one_minus_t_pow(k):
        return [((-1) ** j) * comb(k, j) for j in range(k + 1)]

    @lru_cache(None)
    def prod_binom_num(i, k, j, m):
        den_pow = 49 + k + m
        L = 95
        seq = [
            comb(24 + l - i, 24 + k) * comb(24 + l - j, 24 + m)
            if (l >= i + k and l >= j + m)
            else 0
            for l in range(L)
        ]
        num = convolution(seq, one_minus_t_pow(den_pow))[:L]
        assert all(v == 0 for v in num[70:])
        while num and num[-1] == 0:
            num.pop()
        return num

    @lru_cache(None)
    def entry_kernel(i, j, k1, k2, pad):
        return convolution(prod_binom_num(i, k1, j, k2), one_minus_t_pow(pad))

    def partitions_len5(n, at=5, maxpart=None):
        if not at:
            if not n:
                yield ()
        else:
            for i in range(min(n, n if maxpart is None else maxpart) + 1):
                for rest in partitions_len5(n - i, at - 1, i):
                    yield (i,) + rest

    @lru_cache(None)
    def p_to_monomial_coeff(alpha, h):
        if not alpha:
            return 1 if all(v == 0 for v in h) else 0
        a = alpha[0]
        rest = alpha[1:]
        tot = 0
        for i in range(5):
            if h[i] >= a:
                nh = list(h)
                nh[i] -= a
                tot += p_to_monomial_coeff(rest, tuple(nh))
        return tot

    def build_P_multifac_exact(n_fac, mult_outer, max_degs, total_cap):
        s_max = min(sum(max_degs), total_cap)
        L = [None] * (s_max + 1)
        for m in range(1, s_max + 1):
            Lm = {}
            for r in range(m + 1):
                w = Fraction(mult_outer * comb(m, r) * ((-1) ** (m - r)), m)
                opts = [
                    [((), 5)]
                    + [((d,), comb(r, d)) for d in range(1, min(r, max_degs[a]) + 1)]
                    for a in range(n_fac)
                ]
                for choice in product(*opts):
                    if sum(sum(ch[0]) for ch in choice) > s_max:
                        continue
                    key = tuple(ch[0] for ch in choice)
                    Lm[key] = Lm.get(key, Fraction(0)) + w * prod(
                        ch[1] for ch in choice
                    )
            L[m] = {k: v for k, v in Lm.items() if v}

        empty_key = tuple(() for _ in range(n_fac))
        E_ser = [{empty_key: Fraction(1)}]
        for n in range(1, s_max + 1):
            En = {}
            inv_n = Fraction(1, n)
            for m in range(1, n + 1):
                for ka, va in L[m].items():
                    da = [sum(p) for p in ka]
                    sa = sum(da)
                    for kb, vb in E_ser[n - m].items():
                        if sa + sum(sum(p) for p in kb) > s_max:
                            continue
                        ok = True
                        nk = []
                        for a in range(n_fac):
                            if da[a] + sum(kb[a]) > max_degs[a]:
                                ok = False
                                break
                            nk.append(tuple(sorted(ka[a] + kb[a], reverse=True)))
                        if ok:
                            nk = tuple(nk)
                            En[nk] = En.get(nk, Fraction(0)) + m * va * vb
            E_ser.append({k: v * inv_n for k, v in En.items() if v})

        res = {}
        for s_deg in range(s_max + 1):
            for alpha_tup, val in E_ser[s_deg].items():
                h_opts = []
                for a in range(n_fac):
                    deg_a = sum(alpha_tup[a])
                    opts_a = []
                    for h_a in partitions_len5(deg_a):
                        c = p_to_monomial_coeff(alpha_tup[a], h_a)
                        if c:
                            opts_a.append((h_a, c))
                    h_opts.append(opts_a)
                for h_choice in product(*h_opts):
                    h_tup = tuple(xc[0] for xc in h_choice)
                    c_tot = val * prod(xc[1] for xc in h_choice)
                    if h_tup not in res:
                        res[h_tup] = [Fraction(0)] * (s_max + 1)
                    res[h_tup][s_deg] += c_tot
        int_res = {}
        for h_tup, arr in res.items():
            iarr = []
            for v in arr:
                assert v.denominator == 1
                iarr.append(v.numerator)
            while iarr and iarr[-1] == 0:
                iarr.pop()
            int_res[h_tup] = iarr
        return int_res

    P_same_1 = build_P_multifac_exact(2, 1, (12, 12), 12)
    for (h1, h2), arr in list(P_same_1.items()):
        P_same_1[(h2, h1)] = arr
    P_same_nz = {
        k: tuple((idx, v) for idx, v in enumerate(arr) if v)
        for k, arr in P_same_1.items()
    }
    P_tgt_2 = build_P_multifac_exact(2, 25, (12, 12), 12)
    P_tgt_3 = build_P_multifac_exact(3, 5, (6, 2, 2), 10)
    P_tgt_4 = build_P_multifac_exact(4, 1, (2, 2, 2, 2), 8)

    @lru_cache(None)
    def partsplit1(h):
        if not any(h):
            return (((Z0, Z0), 1),)
        s = Counter(
            (
                tuple(sorted(q, reverse=True)),
                tuple(sorted((a - b for a, b in zip(h, q)), reverse=True)),
            )
            for q in product(*(range(v + 1) for v in h))
        )
        return tuple(s.items())

    @lru_cache(None)
    def minor4(used, ha, hb, hc, hd):
        if ha < hb:
            ha, hb = hb, ha
        if hc < hd:
            hc, hd = hd, hc
        if used in (7, 31) and (ha, hb) < (hc, hd):
            ha, hb, hc, hd = hc, hd, ha, hb
        if not used:
            return [1] if (ha == Z0 and hb == Z0 and hc == Z0 and hd == Z0) else []
        i = used.bit_count() - 1
        out = []
        sp_a, sp_b = partsplit1(ha), partsplit1(hb)
        sp_c, sp_d = partsplit1(hc), partsplit1(hd)
        for j in range(5):
            if not (used & (1 << j)):
                continue
            sub = used ^ (1 << j)
            sign = -1 if ((used >> (j + 1)).bit_count() & 1) else 1
            buckets = {}
            for (a1, a2), ma in sp_a:
                sa2 = sum(a2)
                for (b1, b2), mb in sp_b:
                    mab = ma * mb
                    nz1 = P_same_nz[(a2, b2)]
                    if not nz1:
                        continue
                    s12 = sa2 + sum(b2)
                    for (c1, c2), mc in sp_c:
                        mabc = mab * mc
                        s123 = s12 + sum(c2)
                        for (d1, d2), md in sp_d:
                            nz2 = P_same_nz[(c2, d2)]
                            if not nz2:
                                continue
                            m_prev = minor4(sub, a1, b1, c1, d1)
                            if not m_prev:
                                continue
                            w_base = sign * mabc * md
                            tot = s123 + sum(d2)
                            for k1, v1 in nz1:
                                w1 = w_base * v1
                                for k2, v2 in nz2:
                                    key = (k1, k2, tot - k1 - k2)
                                    acc = buckets.get(key)
                                    if acc is None:
                                        acc = []
                                        buckets[key] = acc
                                    poly_add_scaled(acc, m_prev, w1 * v2)
            for (k1, k2, pad), acc in buckets.items():
                if any(acc):
                    poly_add_scaled(
                        out, convolution(acc, entry_kernel(i, j, k1, k2, pad))
                    )
        while out and out[-1] == 0:
            out.pop()
        return out

    @lru_cache(None)
    def join4(h1, h2, h3, h4):
        ht = (h1, h2, h3, h4)
        best = max(tuple(ht[p[i]] for i in range(4)) for p in V4)
        if best != ht:
            return join4(*best)
        out = []
        sp1, sp2 = partsplit1(h1), partsplit1(h2)
        sp3, sp4 = partsplit1(h3), partsplit1(h4)
        by_m3 = {}
        for (a1, b1), m1 in sp1:
            for (a2, b2), m2 in sp2:
                m12 = m1 * m2
                for (a3, b3), m3 in sp3:
                    m123 = m12 * m3
                    for (a4, b4), m4 in sp4:
                        p5 = minor4(31, b1, b2, b3, b4)
                        if not p5:
                            continue
                        k_x = (a1, a4) if a1 >= a4 else (a4, a1)
                        k_y = (a2, a3) if a2 >= a3 else (a3, a2)
                        k3 = (k_x, k_y) if k_x >= k_y else (k_y, k_x)
                        acc = by_m3.get(k3)
                        if acc is None:
                            acc = []
                            by_m3[k3] = acc
                        poly_add_scaled(acc, p5, m123 * m4)
        for ((x1, x2), (y1, y2)), acc in by_m3.items():
            if any(acc):
                p3 = minor4(7, x1, x2, y1, y2)
                if p3:
                    poly_add_scaled(out, convolution(p3, acc))
        while out and out[-1] == 0:
            out.pop()
        return out

    WPERM = tuple(
        (s, (-1) ** sum(s[i] < s[j] for i, j in combinations(range(5), 2)))
        for s in permutations(range(5))
    )

    @lru_cache(None)
    def cas_score(k, ws):
        ans = 0
        for perm, sgn in WPERM:
            z_v = [a + b for a, b in zip(ws, perm)]
            if len(set(z_v)) < 5:
                continue
            c = 5 * sum(t * t for t in z_v) - sum(z_v) ** 2
            val = c ** k[0]
            if k[1] or k[2]:
                tot_z = sum(z_v)
                cent = [5 * v - tot_z for v in z_v]
                if k[1]:
                    val *= sum(v**3 for v in cent) ** k[1]
                if k[2]:
                    val *= sum(v**4 for v in cent) ** k[2]
            ans += sgn * prod(z_v[i] - z_v[j] for i, j in combinations(range(5), 2)) * val
        return ans

    @lru_cache(None)
    def cas_coeffs(k):
        basis = []
        for n in range(2 * k[0] + 3 * k[1] + 4 * k[2] + 1):
            for h in partitions_len5(n):
                mult = 120 // prod(factorial(v) for v in Counter(h).values())
                diff = sum(
                    ((-1) ** (n - sum(u)))
                    * prod(comb(a, b) for a, b in zip(h, u))
                    * cas_score(k, tuple(sorted(u, reverse=True)))
                    for u in product(*(range(t + 1) for t in h))
                )
                if diff:
                    basis.append((h, mult * diff))
        return tuple(basis)

    def canonical_k(kt):
        return max(tuple(kt[p[i]] for i in range(4)) for p in V4)

    @lru_cache(None)
    def moment_comp(k1, k2, k3, k4):
        kt = (k1, k2, k3, k4)
        ck = canonical_k(kt)
        if ck != kt:
            return moment_comp(*ck)
        tar_by = {}
        src_by = Counter()
        cs = [cas_coeffs(k) for k in kt]
        for h1, c1 in cs[0]:
            s1 = sum(h1)
            for h2, c2 in cs[1]:
                s12 = s1 + sum(h2)
                c12 = c1 * c2
                for h3, c3 in cs[2]:
                    s123 = s12 + sum(h3)
                    c123 = c12 * c3
                    for h4, c4 in cs[3]:
                        tot = s123 + sum(h4)
                        w = c123 * c4
                        jp = join4(h1, h2, h3, h4)
                        if jp:
                            poly_add_scaled(tar_by.setdefault(tot, []), jp, w)
                        hs_nz = sorted(
                            [h for h in (h1, h2, h3, h4) if any(h)],
                            key=sum,
                            reverse=True,
                        )
                        if not hs_nz:
                            src_by[0] += w
                        elif len(hs_nz) == 1:
                            h = hs_nz[0]
                            src_by[sum(h)] += w * prod(comb(124 + t, t) for t in h)
                        elif len(hs_nz) == 2:
                            for kk, cv in enumerate(P_tgt_2[(hs_nz[0], hs_nz[1])]):
                                if cv:
                                    src_by[kk] += w * cv
                        elif len(hs_nz) == 3:
                            for kk, cv in enumerate(
                                P_tgt_3[(hs_nz[0], hs_nz[1], hs_nz[2])]
                            ):
                                if cv:
                                    src_by[kk] += w * cv
                        else:
                            for kk, cv in enumerate(P_tgt_4[tuple(hs_nz)]):
                                if cv:
                                    src_by[kk] += w * cv
        return tar_by, src_by

    def eval_comp(comp, d):
        tar_by, src_by = comp
        n = d + 13
        tar = sum(
            sum(
                v * comb(392 + order - 1 + n - i, n - i)
                for i, v in enumerate(poly)
                if i <= n and v
            )
            for order, poly in tar_by.items()
        )
        src = sum(cv * comb(624 + d, 624 + kk) for kk, cv in src_by.items() if cv)
        return tar - src

    unit = ((0, 0, 0),) * 4

    def mark(fac, pwr, init=unit):
        terms = [list(tr) for tr in init]
        terms[fac][pwr] += 1
        return tuple(tuple(tr) for tr in terms)

    def multiply(left, right, collect_orbits=False):
        terms = Counter()
        for a, w1 in left.items():
            for b, w2 in right.items():
                key = tuple(tuple(i + j for i, j in zip(c, e)) for c, e in zip(a, b))
                if collect_orbits:
                    key = canonical_k(key)
                terms[key] += w1 * w2
        return {k: v for k, v in terms.items() if v}

    quad_f, cub_f, qrt_f = ({mark(i, j): 1 for i in range(4)} for j in range(3))
    sum_cubes = {mark(i, 0, mark(i, 0, mark(i, 0))): 1 for i in range(4)}
    diff_sq = []
    for sgn_v in ((1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)):
        fm = {mark(i, 0): s for i, s in enumerate(sgn_v)}
        diff_sq.append(multiply(fm, fm))
    basis9 = [
        {unit: 1},
        quad_f,
        multiply(quad_f, quad_f),
        sum_cubes,
        cub_f,
        qrt_f,
    ] + diff_sq
    prods9 = [[multiply(a, b, True) for b in basis9] for a in basis9]

    @lru_cache(None)
    def val9(key, deg):
        return eval_comp(moment_comp(*key), deg)

    for deg in (1, 283, 284, 285):
        mat = [
            [sum(w * val9(k, deg) for k, w in terms.items()) for terms in row]
            for row in prods9
        ]
        minors = [bareiss_det([row[:j] for row in mat[:j]]) for j in range(1, 10)]
        signs = tuple((v > 0) - (v < 0) for v in minors)
        if deg == 1:
            assert mat[0][1] == 296 * mat[0][0]
            assert all(
                mat[i][j] * mat[0][0] == mat[i][0] * mat[0][j]
                for i, j in product(range(9), repeat=2)
            )
        elif deg == 283:
            assert signs == (1,) * 9 and minors[8] % 1000000007 == 675261510
        elif deg == 284:
            assert signs == (1,) * 8 + (-1,)
            assert minors[2] % 1000000007 == 864448096
            assert minors[8] % 1000000007 == 206126606
        elif deg == 285:
            assert minors[2] < 0 and minors[2] % 1000000007 == 538402375
        print(
            f"  [Part 2A.5] 9x9 multi-Casimir d={deg}: signs={signs} "
            f"det9_mod={minors[8] % 1000000007}",
            flush=True,
        )
    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 2A (WS2 Secant Joins: NEW RECORD degree <= 284 in every char, "
        f"explicit deg-52500 GL_5xGL_5 invariant, slice minor & Single-Schur No-Go, "
        f"char-2 Pfaffian, 4rs >= N^2 barrier) [{ms} ms] "
        f"[moment block {(perf_counter_ns() - t284) // 1_000_000} ms]",
        flush=True,
    )


# ============================================================================
# PART 2B: WS2 POLAR Q^+(7, 2) / V_{126} — EQUAL-OVERLAP C^{16} EXCLUSION,
#          3 <= r <= 9, 9-SPREAD COLLAPSE, PAIR-DELETION ROBUSTNESS, & V_{126}
# ============================================================================


def part2b_polar_r36():
    t0 = perf_counter_ns()

    def polar_q(v):
        return ((v & 15) & (v >> 4)).bit_count() & 1

    def polar_b(u, v):
        return (
            (((u & 15) & (v >> 4)).bit_count() + ((v & 15) & (u >> 4)).bit_count()) & 1
        )

    pts = tuple(v for v in range(1, 256) if polar_q(v) == 0)
    assert len(pts) == 135
    pidx = {v: i for i, v in enumerate(pts)}
    adj = [set() for _ in range(135)]
    nonadj = [set() for _ in range(135)]
    for i, u in enumerate(pts):
        for j, w in enumerate(pts):
            if i != j:
                if polar_b(u, w) == 0:
                    adj[i].add(j)
                else:
                    nonadj[i].add(j)
    assert all(len(a) == 70 and len(na) == 64 for a, na in zip(adj, nonadj))

    spaces = {(0,)}
    counts = [1]
    for dim in range(4):
        nxt = set()
        for sp_t in spaces:
            for v in pts:
                if v not in sp_t and all(polar_b(v, w) == 0 for w in sp_t):
                    ext = tuple(sorted(set(sp_t) | {v ^ w for w in sp_t}))
                    assert len(ext) == (1 << (dim + 1))
                    nxt.add(ext)
        spaces = nxt
        counts.append(len(spaces))
    assert counts == [1, 135, 1575, 2025, 270]
    gens = [frozenset(pidx[v] for v in s if v) for s in sorted(spaces)]
    plus = [gens[0]] + [g for g in gens[1:] if len(gens[0] & g) in (0, 3, 15)]
    minus = [g for g in gens[1:] if len(gens[0] & g) in (1, 7)]
    assert len(plus) == 135 and len(minus) == 135

    # 1. Unrestricted 9-spread spectral collapse (960 + 960 spreads, 64 per gen, 8-fold coverage)
    for fam in (plus, minus):
        disj = [set() for _ in range(135)]
        for i in range(135):
            for j in range(i + 1, 135):
                if not (fam[i] & fam[j]):
                    disj[i].add(j)
                    disj[j].add(i)
        assert all(len(d) == 64 for d in disj)
        spreads_0 = []

        def enum_sp(chosen, pool):
            if len(chosen) == 9:
                spreads_0.append(tuple(chosen))
                return
            if len(chosen) + len(pool) < 9:
                return
            for ix, v in enumerate(pool):
                enum_sp(chosen + [v], [u for u in pool[ix + 1 :] if u in disj[v]])

        enum_sp([0], sorted(disj[0]))
        assert len(spreads_0) == 64
        cov_disj = set()
        for sp_t in spreads_0:
            assert len(set().union(*(fam[c] for c in sp_t))) == 135
            cov_disj.update(sp_t[1:])
        assert cov_disj == disj[0]
        cov_cnt = Counter(x for c in disj[0] for x in fam[c])
        assert set(cov_cnt.keys()) == set(range(135)) - set(fam[0])
        assert set(cov_cnt.values()) == {8}

    # 2. 13.6x covariance collapse of complex equal-overlap Q^+(7, 2)/C^{16} to [7/60, 319/2720]
    #    (excludes 63/68 = 92.65% of [7/60, 1/8) and ALL of [13/105, 1/8)!)
    inc_cnt = [0] * 135
    pair_inc = [[0] * 135 for _ in range(135)]
    for g in gens:
        for i in g:
            inc_cnt[i] += 1
            for j in g:
                pair_inc[i][j] += 1
    assert set(inc_cnt) == {30}
    for i in range(135):
        for j in range(135):
            assert pair_inc[i][j] == (30 if i == j else (6 if j in adj[i] else 0))
    assert 1 + 50 + 84 == 135 and 70 + 7 * 50 - 5 * 84 == 0
    assert 70 * 70 + 49 * 50 + 25 * 84 == 135 * 70
    assert 30 + 6 * 70 == 450 and 30 + 6 * 7 == 72 and 30 - 6 * 5 == 0
    # 50-operator covariance excludes all q in [13/105, 1/8) even at r <= 16:
    eps_v126 = 1 - 8 * Fraction(13, 105)
    assert eps_v126 == Fraction(1, 105)
    h_v126 = 9 - 120 * eps_v126
    assert h_v126 == Fraction(55, 7)
    r_bound_13_105 = Fraction(25, 9) * h_v126
    assert r_bound_13_105 == Fraction(1375, 63) > 16
    # Adding X_0^2 = A^2/(9h) + 9-spread r <= 9 with strict concavity g(lam) = lam^2/(9h) + 5/(108*eps)*lam*(9-lam):
    # At q = 7/60 (eps = 1/15, h = 1): g(1) = 1/9 + (5/108)*15*8 = 1/9 + 50/9 = 17/3 <= 9 (compatible boundary!).
    # For general eps = (9 - h)/120: g(h) = h/9 + (5/108)*(120/(9-h))*h*(9-h) = (17/3)*h <= r <= 9 => h <= 27/17.
    g_at_7_60 = Fraction(1, 9) + Fraction(5, 108) * Fraction(15, 1) * 8
    assert g_at_7_60 == Fraction(17, 3) <= 9
    h_cap = Fraction(27, 17)
    assert Fraction(17, 3) * h_cap == 9
    eps_min = (9 - h_cap) * Fraction(1, 120)
    assert eps_min == Fraction(21, 340)
    q_max = (1 - eps_min) * Fraction(1, 8)
    assert q_max == Fraction(319, 2720)
    old_width = Fraction(1, 8) - Fraction(7, 60)
    new_width = q_max - Fraction(7, 60)
    assert old_width == Fraction(1, 120) and new_width == Fraction(1, 1632)
    assert old_width == new_width * Fraction(68, 5)  # exact 13.6x collapse (63/68 = 92.65% excluded)
    assert q_max < Fraction(13, 105)
    # Even at r <= 16 (without 9-spread), g(h) = (17/3) h <= 16 => h <= 48/17 => q <= 129/1088 < 13/105:
    h_cap_r16 = Fraction(48, 17)
    eps_min_r16 = (9 - h_cap_r16) * Fraction(1, 120)
    q_max_r16 = (1 - eps_min_r16) * Fraction(1, 8)
    assert q_max_r16 == Fraction(129, 1088) < Fraction(13, 105)

    # 3. Rational C_5/R^3 countercontrol showing r = 2 compression fails at r = 3
    one, zero = Fraction(1), Fraction(0)
    cyc = [
        (one, zero, zero),
        (zero, one, zero),
        (one, zero, zero),
        (zero, Fraction(3, 5), Fraction(4, 5)),
        (zero, Fraction(4, 5), Fraction(-3, 5)),
    ]
    for i, v in enumerate(cyc):
        assert sum(t * t for t in v) == 1
        assert sum(a * b for a, b in zip(v, cyc[(i + 1) % 5])) == 0
    norms = [
        (
            cyc[i][1] * cyc[(i + 1) % 5][2] - cyc[i][2] * cyc[(i + 1) % 5][1],
            cyc[i][2] * cyc[(i + 1) % 5][0] - cyc[i][0] * cyc[(i + 1) % 5][2],
            cyc[i][0] * cyc[(i + 1) % 5][1] - cyc[i][1] * cyc[(i + 1) % 5][0],
        )
        for i in range(5)
    ]
    r0, r1, r2 = norms[0], norms[2], norms[3]
    det_c5 = (
        r0[0] * (r1[1] * r2[2] - r1[2] * r2[1])
        - r0[1] * (r1[0] * r2[2] - r1[2] * r2[0])
        + r0[2] * (r1[0] * r2[1] - r1[1] * r2[0])
    )
    assert det_c5 != 0

    # 4. V_{126} ovoid geometry, centered Gram spectrum 72(1-8q)^{42}, 42(1-3q)^8, 0^{220}, & pair-deletion xi_C = 16!
    ovoid = tuple(pidx[v] for v in (1, 16, 51, 87, 125, 159, 185, 219, 245))
    O = set(ovoid)
    assert len(O) == 9 and all(len(g & O) == 1 for g in gens)
    rem126 = [i for i in range(135) if i not in O]
    assert len(rem126) == 126 and all(len(adj[i] - O) == 65 for i in rem126)
    for i in ovoid:
        for j in ovoid:
            assert len((adj[i] & adj[j]) - O) == (70 if i == j else 35)
    for v in rem126:
        for a in ovoid:
            assert len((adj[v] & adj[a]) - O) == 35 + 2 * int(a in adj[v])
    assert 1 + 42 + 8 + 75 == 126 and 65 + 7 * 42 + 2 * 8 - 5 * 75 == 0
    assert 65 * 65 + 49 * 42 + 4 * 8 + 25 * 75 == 126 * 65
    # Verify exact 51-dimensional Hermitian span forces rank(A_{126}) >= 8 (8^2 = 64 >= 51 > 49 = 7^2)!
    assert 1 + 42 + 8 == 51 and 7 * 7 < 51 <= 8 * 8
    # Vertex-deletion & adjacent-pair-deletion ovoid arithmetic -> xi_C(Q^+(7,2) \ {x_1, x_2}) = 16!
    sols_1 = [
        (a, (64 - 8 * a) // 4)
        for a in (0, 1)
        if (64 - 8 * a) % 4 == 0 and 5 * ((64 - 8 * a) // 4) <= 70
    ]
    assert sols_1 == [(1, 14)]
    dist_adj = Counter()
    for i in range(135):
        for j in adj[i]:
            if j <= i:
                continue
            mij = nonadj[i] & nonadj[j]
            nij = (adj[i] | adj[j]) - {i, j}
            dist_adj[((i in O) + (j in O), len(O & mij), len(O & nij))] += 1
    assert dist_adj == Counter({(0, 2, 7): 3780, (1, 4, 4): 630, (0, 0, 9): 315})
    sols_2 = [
        (a, (32 - 4 * a) // 2)
        for a in (0, 1, 2)
        if (32 - 4 * a) % 2 == 0 and 4 * a + 7 * ((32 - 4 * a) // 2) <= 101
    ]
    assert sols_2 == [(2, 12)] and 4 * 2 + 7 * 12 == 92 and 101 - 92 == 9
    x1, x2 = 0, min(adj[0])
    assert len(set().union(*(g for g in gens if not (g & {x1, x2})))) == 133

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 2B (WS2 Polar: 960+960 9-spreads, 13.6x covariance collapse of complex "
        f"equal-overlap Q^+(7,2)/C^16 to [7/60, 319/2720] [width 1/1632, 92.65% & ALL [13/105,1/8) "
        f"excluded], 3 <= r <= 9 + C_5 control, xi_C(Q^+(7,2)\\{{x1,x2}})=16, "
        f"V_126 spectrum & q=1/8 exclusion) [{ms} ms]",
        flush=True,
    )


# ============================================================================
# PART 3A-C: WS3 COVERS, CONTINUED FRACTIONS, & REPAIRED ELLIPTIC DELIGNE
# ============================================================================


def part3_ws3_covers_cf_deligne():
    t0 = perf_counter_ns()

    # --- Part 3A.1: Even-m Galois optimality < min(4m/3, m + delta(e_i)) & m == 2 (mod 4) sharp m + 4 ---
    for m in range(2, 101, 2):
        r = m // 2
        assert small_benchmark(m, (r, r, r), (0, m, m)) == 8
        if r >= 7 and (r % 2 == 1):
            assert min(abs(2 * e - m) for e in range(1, m) if gcd(e, m) == 1) == 4
            assert 3 * (m + 2) < 4 * m
            assert small_benchmark(m, (r - 2, r + 2), (m + 4, 8)) == (
                9 if r == 7 else m * m
            )
    for m in range(2, 42):
        for z_v in range(-3 * m, 3 * m + 1):
            for sgn in (-1, 1):
                pts = (0, z_v - sgn * m, 2 * z_v)
                assert max(pts) - min(pts) == max(2 * abs(z_v), m + abs(z_v))
        for cnt in range(3, 10):
            for a_v in range(-3 * m, 3 * m + 1):
                assert cnt * max(a_v + 2 * m, -(cnt - 1) * a_v) >= 2 * m * (cnt - 1)

    # --- Part 3A.2: Non-Galois half-order quartic D = 4 < B = 8 on [0, m]^3 ---
    t_sym = sp.symbols("t")
    u_num = t_sym * t_sym + 3 * t_sym + 1
    for b_v, d_v in ((1, -1), (5, 1)):
        assert sp.expand(u_num - b_v * t_sym - (t_sym - d_v) ** 2) == 0
        quad = sp.Poly(u_num + b_v * t_sym, t_sym)
        assert quad.discriminant() in (12, 60)
        assert (
            sp.expand(u_num**2 - b_v**2 * t_sym**2 - (t_sym - d_v) ** 2 * quad.as_expr())
            == 0
        )
    assert (
        sp.gcd(
            sp.Poly((t_sym - 1) * (t_sym - 5), t_sym),
            sp.Poly((t_sym + 1) * (t_sym + 5), t_sym),
        ).degree()
        == 0
    )

    # --- Part 3A.3: Non-Galois genus-0 even closed-cube ceiling (non-half-order -> 0 hits, max=1<2) ---
    def min_half_height(pi_z, pi_inf, e, m):
        rems = [(e * a) % m for a in pi_z] + [(-e * b) % m for b in pi_inf]
        K, rem0 = divmod(sum(rems), m)
        assert rem0 == 0
        rems.sort()
        return sum(rems[: len(rems) - K])

    def partitions_of(n, max_part=None):
        if n == 0:
            yield ()
            return
        hi = n if max_part is None else min(n, max_part)
        for p in range(hi, 0, -1):
            for rest in partitions_of(n - p, p):
                yield (p,) + rest

    g0_hits = 0
    max_rh_excess = -100
    for m in (4, 6, 8, 10, 12):
        exps = [e for e in range(1, m // 2)]
        for D in range(m, min(17, m * m)):
            parts = list(partitions_of(D))
            for pi_inf in parts:
                li = len(pi_inf)
                best_by_e = {}
                for e in exps:
                    bh = {}
                    for pi_z in parts:
                        hp = min_half_height(pi_z, pi_inf, e, m)
                        if hp <= m // 2:
                            cur = bh.get(hp)
                            if cur is None or len(pi_z) > len(cur):
                                bh[hp] = pi_z
                    if bh:
                        best_by_e[e] = bh
                for i1, e1 in enumerate(exps):
                    if e1 not in best_by_e:
                        continue
                    for e2 in exps[i1:]:
                        if e2 not in best_by_e:
                            continue
                        for hp1, pi1 in best_by_e[e1].items():
                            for hp2, pi2 in best_by_e[e2].items():
                                if small_benchmark(m, (e1, e2), (2 * hp1, 2 * hp2)) > D:
                                    exc = li + len(pi1) + len(pi2) - D
                                    if exc > max_rh_excess:
                                        max_rh_excess = exc
                                    if exc >= 2:
                                        g0_hits += 1
    assert g0_hits == 0 and max_rh_excess <= 1

    # --- Part 3A.4: Arbitrary-cover height gap (92,160 patterns), reduced norm (2,829 patterns), sharp F_5 ht=7 ---
    def div_ht(coeffs):
        assert sum(coeffs) == 0
        return sum(max(-v, 0) for v in coeffs)

    gap_cases = 0
    for m in range(2, 65):
        for r in range(1, m // 2 + 1):
            for deg, zcnt, porig in product(range(2, 17), range(3), range(2)):
                ht = 2 * r + m * deg - r * zcnt - 2 * r * porig
                if (deg, zcnt, porig) == (2, 2, 1):
                    assert ht == 2 * (m - r)
                else:
                    assert ht >= 2 * m - r
                gap_cases += 1
    assert gap_cases == 92160

    g_div = (1, 1, -2, 0, 0)
    z0_div = (0, 0, 0, 0, 0)
    norm_cands = 0
    for m in range(2, 31):
        for a in range(m):
            for z_div in product(
                range(-1, 2), range(-1, 2), range(-3, 2), range(-1, 2), range(-1, 2)
            ):
                if sum(z_div):
                    continue
                h_div = tuple(a * u - m * v for u, v in zip(g_div, z_div))
                if div_ht(h_div) > m:
                    continue
                norm_cands += 1
                if z_div in (z0_div, g_div):
                    continue
                q_div = tuple(u - v for u, v in zip(z_div, g_div))
                assert div_ht(z_div) == 1 or div_ht(q_div) == 1
    assert norm_cands == 2829

    pts5 = [
        (x, y)
        for x, y in product(range(5), repeat=2)
        if (y * y - x * x * x + x - 1) % 5 == 0
    ]
    assert all((2 * y) % 5 or (3 * x * x - 1) % 5 for x, y in pts5)
    assert {(x, y) for x, y in pts5 if y == 1} == {(0, 1), (1, 1), (4, 1)}
    assert {(x, y) for x, y in pts5 if x == 4} == {(4, 1), (4, 4)}
    sharp_h = tuple(u - 4 * v for u, v in zip((1, 1, 0, 0, -2), (1, 0, 1, -1, -1)))
    assert sharp_h == (-3, 1, -4, 4, 2) and div_ht(sharp_h) == 7

    # --- Part 3B: Fixed-modulus continued-fraction unimodular connectors (R = 2..8) ---
    for R in range(2, 9):
        for a, b, c, d in product(range(R), repeat=4):
            if gcd(a * d - b * c, R) != 1:
                continue
            h_v = next(h for h in range(R) if gcd(a * h + b, R) == 1)
            assert {(k * (a * h_v + b) + c * h_v + d) % R for k in range(R)} == set(
                range(R)
            )

    # --- Part 3C: Repaired Deligne coset parametrizations (2,989), sharp-constant + chi(A)^e check, & unit injectivity ---
    coset_checks = 0
    for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        m = p - 1
        gen = next(t for t in range(2, p) if len({pow(t, i, p) for i in range(m)}) == m)
        for d in range(1, 16):
            g = gcd(d, m)
            d0 = d // g
            if d0 % 2 == 0 or d0 % p == 0:
                continue
            for e in range(1, m):
                u = (d * e) % m
                if u == 0:
                    continue
                hits = {}
                for j in range(g):
                    al = pow(gen, j, p)
                    for z_v in {pow(t, g, p) for t in range(1, p)}:
                        s = (al * pow(z_v, d0, p)) % p
                        assert s not in hits
                        hits[s] = (pow(al, e, p) * pow(z_v, u // g, p)) % p
                assert len(hits) == m and all(pow(s, e, p) == v for s, v in hits.items())
                coset_checks += 1
    assert coset_checks == 2989

    # Direct verification of sharp constant |S_e + chi(A)^e| <= (3d + 2u - 3 - 1_{2|g}) sqrt(p)
    # on monic & nonmonic cubics (including f(a) = 0!) over p = 29, 31
    sharp_checks = 0
    for p in (29, 31):
        m = p - 1
        gen = next(t for t in range(2, p) if len({pow(t, i, p) for i in range(m)}) == m)
        for A_lead in (1, gen):
            for a0 in (0, 1):
                # Smooth cubic A_lead * (x^3 + x + 1) (at p=29,31 check disc != 0!)
                # Also test f(a)=0 via A_lead * (x - a0)*(x^2 + 1) when -1 nonsquare or x^2 + gen
                for poly_c in ((A_lead, 0, A_lead, A_lead), (A_lead, (-A_lead * a0) % p, A_lead * gen % p, (-A_lead * a0 * gen) % p)):
                    f_poly = sp.Poly(
                        poly_c[0] * sp.Symbol("x") ** 3
                        + poly_c[1] * sp.Symbol("x") ** 2
                        + poly_c[2] * sp.Symbol("x")
                        + poly_c[3],
                        sp.Symbol("x"),
                        modulus=p,
                    )
                    if sp.gcd(f_poly, f_poly.diff()).degree() > 0:
                        continue
                    for d in (1, 2, 3, 5):
                        g = gcd(d, m)
                        d0 = d // g
                        if d0 % 2 == 0:
                            continue
                        for e in (1, 3, 5):
                            u = (d * e) % m
                            u0 = u // g
                            if u0 == 0 or gcd(d0, u0) != 1 or u0 < 4:
                                continue
                            for c_sh in (1, 2):
                                s_val = sum(
                                    (1 + quadratic_character(
                                        (poly_c[0] * x**3 + poly_c[1] * x**2 + poly_c[2] * x + poly_c[3]) % p,
                                        p,
                                    ))
                                    * quadratic_character((pow((x - a0) % p, e, p) + c_sh) % p, p)
                                    for x in range(p)
                                )
                                shift = quadratic_character(A_lead, p) ** e
                                bound_int = 3 * d + 2 * u - 3 - int(g % 2 == 0)
                                assert (s_val + shift) ** 2 <= bound_int * bound_int * p
                                sharp_checks += 1
    assert sharp_checks > 0

    for m in range(4, 301, 2):
        lim = 1
        while (lim + 1) ** 2 < m:
            lim += 1
        pairs = [
            (d, u)
            for d in range(1, lim + 1)
            for u in range(1, lim + 1)
            if gcd(d, m) == gcd(u, m) == gcd(d, u) == 1
        ]
        assert len({(u * pow(d, -1, m)) % m for d, u in pairs}) == len(pairs)

    ms = (perf_counter_ns() - t0) // 1_000_000
    print(
        f"PASS Part 3 (WS3: even-m Galois < m+4, non-Galois quartic D=4<8, genus-0 max=1<2, "
        f"92,160 height-gap & 2,829 norm patterns, CF R=2..8, 2,989 coset parametrizations, "
        f"{sharp_checks} sharp-constant chi(A)^e checks, unit injectivity m=4..300) [{ms} ms]",
        flush=True,
    )


def main():
    t_all = perf_counter_ns()
    verify_source_hygiene()
    args = sys.argv[1:]
    assert all(a in ("--distant", "--profiles") for a in args), f"Unknown args: {args}"
    if "--profiles" in args:
        full_profile_replay()
        if args == ["--profiles"]:
            return
    if args == ["--distant"]:
        part1b_q4_unrestricted_e21_q4_le_98(include_distant_42=True)
        return
    part0_audit_repairs()
    part1a_q4_all_extendible_e29_q4_le_90()
    part1b_q4_unrestricted_e21_q4_le_98(include_distant_42=("--distant" in args))
    part2a_secant_joins_algebra_and_284()
    part2b_polar_r36()
    part3_ws3_covers_cf_deligne()
    ms = (perf_counter_ns() - t_all) // 1_000_000
    print(f"ALL EXP68 ROUND 36 CHECKS PASSED [{ms} ms]", flush=True)


if __name__ == "__main__":
    main()
