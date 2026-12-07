#!/usr/bin/env python3
"""Exact certificates for Type-B pairs on V_126 (one-ray ovoid extension, Walsh-Fourier
rigidity, odd-parity obstruction on N_12, and m=216 invariant rational Gram-SDP primal).
Author: Cristian Bulgaru.

Labels are nine-bit subsets. A larger integer used as a set of labels has
bit x set for label x. All incidence ranks below are over the rationals.
"""

import ast
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import factorial, gcd
from pathlib import Path
from time import perf_counter_ns


X1, X2 = 0b000001111, 0b001110001
FULL = (1 << 9) - 1
V = tuple(x for x in range(512) if x.bit_count() == 4)
OVOID = frozenset(FULL ^ (1 << i) for i in range(9))
POINTS = set(V) | OVOID


def polar(x, y):
    return (x & y).bit_count() & 1


def quad(x):
    return (x.bit_count() // 2) & 1


def mask(labels):
    return sum(1 << x for x in labels)


def orbit(seed, permutations):
    seed = tuple(sorted(seed))
    seen = {seed}
    stack = [seed]
    while stack:
        block = stack.pop()
        for perm in permutations:
            image = tuple(sorted(perm[x] for x in block))
            if image not in seen:
                seen.add(image)
                stack.append(image)
    return seen


def transposition(i, j):
    change = (1 << i) | (1 << j)
    return {x: x ^ change if polar(x, change) else x for x in V}


def generator_blocks(symmetric_group):
    # The 14 affine planes of the eight labels of F_2^3, then relabel.
    first = [sum(1 << j for j in range(8) if polar(a, j) == bit)
             for a in range(1, 8) for bit in (0, 1)]
    blocks = sorted(orbit(first, symmetric_group))
    assert len(blocks) == 270
    for block in blocks:
        assert len(set(block)) == 14 and all(x in V for x in block)
        assert all(not polar(x, y) for x, y in combinations(block, 2))
    edges = Counter(pair for block in blocks for pair in combinations(block, 2))
    assert all(edges[x, y] == 6 * (1 - polar(x, y)) for x, y in combinations(V, 2))
    return blocks


def add_row(pivots, values):
    """Fraction-free elimination, with primitive tails to keep entries small."""
    row = list(values)
    for j, entry in enumerate(row):
        if not entry:
            continue
        if j not in pivots:
            pivots[j] = row[j:]
            return
        pivot = pivots[j]
        common = gcd(entry, pivot[0])
        a, b = pivot[0] // common, entry // common
        tail = [a * x - b * y for x, y in zip(row[j + 1:], pivot[1:])]
        common = gcd(*tail)
        row[j + 1:] = [x // common for x in tail] if common > 1 else tail


def rank(rows):
    pivots = {}
    for row in rows:
        add_row(pivots, row)
    return len(pivots)


def restore_centres(blocks):
    # The two star columns vanish on the avoiding rows and are independent.
    stars = Counter((X1 in c, X2 in c) for c in blocks)
    assert stars == {(False, False): 210, (True, False): 30, (False, True): 30}
    pivots = {}
    for broken, expected in ((False, 49), (True, 51)):
        for c in blocks:
            if (X1 in c or X2 in c) == broken:
                members = set(c)
                add_row(pivots, (int(x in members) for x in V))
        assert len(pivots) == expected
    print("Restoration: avoiding incidence rank 49, full rank 51, two independent star columns")


def trace_sdp(blocks):
    # Orbit representatives are two triples in an ordered cyclic partition.
    # Entries are (triple A, triple B, orbit size, integer multiplicity).
    certificate = (
        (7, 56, 18, 4), (7, 152, 36, 8), (14, 385, 2, 36),
        (19, 140, 36, 9), (22, 41, 36, 12), (22, 137, 36, 11),
        (19, 164, 72, 9), (22, 161, 72, 1), (22, 385, 18, 10),
        (50, 140, 36, 15),
    )
    swap_triples = {x: (x & 385) | ((x & 14) << 3) | ((x & 112) >> 3) for x in V}
    stabilizer = [transposition(i, j) for i, j in ((1, 2), (2, 3), (4, 5), (5, 6), (7, 8))]
    stabilizer.append(swap_triples)
    assert all({p[X1], p[X2]} == {X1, X2} for p in stabilizer)
    weights = {}
    for a, b, size, weight in certificate:
        c = FULL ^ a ^ b
        assert a.bit_count() == b.bit_count() == c.bit_count() == 3 and not a & b
        seed = [t | (1 << i) for t, nxt in ((a, b), (b, c), (c, a))
                for i in range(9) if (nxt >> i) & 1]
        images = orbit(seed, stabilizer)
        assert len(images) == size and weights.keys().isdisjoint(images)
        weights.update(dict.fromkeys(images, weight))

    multiplicity = 216
    rest = set(V) - {X1, X2}
    neighbors = {x: mask(y for y in V if y != x and not polar(x, y)) for x in V}
    neither = mask(y for y in rest if polar(y, X1) and polar(y, X2))
    both = neighbors[X1] & neighbors[X2]
    block_masks = [mask(c) for c in blocks]
    # numerator[x][y] is multiplicity times tr(P_x P_y) in the SDP.
    numerator = {x: Counter() for x in V}
    for o, weight in weights.items():
        word = mask(o)
        assert len(o) == 9 and all(polar(x, y) for x, y in combinations(o, 2))
        assert all((word & c).bit_count() == 1 for c in block_masks)
        assert not (X1 in o and X2 in o)
        assert all((word & neighbors[x]).bit_count() == (0 if x in o else 5) for x in V)
        assert (word & neither).bit_count() - (word & both).bit_count() == 4 * (X1 in o or X2 in o) - 1
        for x in o:
            for y in o:
                numerator[x][y] += weight
    assert sum(weights.values()) == 14 * multiplicity
    assert all(numerator[x][x] == multiplicity for x in V)
    assert sum(numerator[x][y] for x in rest for y in rest) == 1100 * multiplicity
    for centre in (X1, X2):
        adjacent = [y for y in V if (neighbors[centre] >> y) & 1]
        assert len(adjacent) == 65
        assert sum(numerator[x][y] for x in adjacent for y in adjacent) == 325 * multiplicity
    mass = {y: numerator[X1][y] + numerator[X2][y] for y in rest}
    line_masses = []
    for x in (X1, X2):
        pairs = {(y, x ^ y) for y in POINTS if y != x and not polar(y, x) and y < (x ^ y)}
        assert len(pairs) == 35
        line_masses.extend(mass.get(y, 0) + mass.get(z, 0) for y, z in pairs)
    assert max(mass.values()) < multiplicity and 9 * max(line_masses) == 2 * multiplicity
    print("Gram SDP: invariant rational primal, c=0, multiplicity 216, maximum marked-line mass 2/9")


def walsh_geometry(blocks):
    v, t = X1, X2
    space = tuple(z for z in range(512) if z.bit_count() % 2 == 0 and not (polar(z, v) or polar(z, t)))
    nonsingular = tuple(z for z in space if quad(z))
    singular = tuple(z for z in space if z and not quad(z))
    w = {z: t ^ z ^ (quad(z) * v) for z in space}
    assert (len(space), len(nonsingular), len(singular)) == (64, 28, 35)
    assert set(w.values()) == {x for x in POINTS if polar(x, v)}
    assert all(not polar(w[z], w[z ^ s]) for z in space for s in singular)
    planes = {tuple(sorted((a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)))
              for a, b, c in combinations(singular, 3)
              if a ^ b != c and not (polar(a, b) or polar(a, c) or polar(b, c))}
    assert len(planes) == 30 and set().union(*planes) == set(singular)
    charts = set()
    for plane in planes:
        through_v = {v} | {s ^ (bit * v) for s in plane for bit in (0, 1)}
        charts.add(tuple(sorted(through_v - OVOID)))
        linear = (0,) + plane
        for base in {min(z ^ s for s in linear) for z in space}:
            outside = {w[base ^ s] for s in linear}
            inside = {s ^ (polar(s, base) * v) for s in plane}
            charts.add(tuple(sorted((inside | outside) - OVOID)))
    assert charts == set(blocks)
    return space, nonsingular, singular, w, planes


def equal_product_groups(space, nonsingular, singular, planes):
    groups = []
    for d in space[1:]:
        pairs = [(a, a ^ d) for a in nonsingular if a < (a ^ d) and quad(a ^ d)]
        assert len(pairs) == 6
        edges = {p: set() for p in pairs}
        for plane in planes:
            if d in plane:
                continue
            for a, b in pairs:
                ell, = (s for s in plane if not (polar(a, s) or polar(b, s)))
                edges[a, b].add(tuple(sorted((a ^ ell, b ^ ell))))
        seen = {pairs[0]}
        stack = [pairs[0]]
        while stack:
            new = edges[stack.pop()] - seen
            seen.update(new)
            stack.extend(new)
        assert seen == set(pairs)

        columns = pairs + ([(0, d)] if quad(d) else [])
        rows = [[1 - 2 * polar(a, s) for a, _ in columns]
                for s in singular if not polar(d, s)]
        assert rank(rows) == len(columns) - 1
        if quad(d):
            kernel = [1] * 6 + [2]
        else:
            # Fix the first sign positive. The kernel consists of two triples.
            signs = ([1 - 2 * (i in neg) for i in range(6)] for neg in combinations(range(1, 6), 3))
            kernel = next(k for k in signs if all(sum(x * y for x, y in zip(k, r)) == 0 for r in rows))
        assert all(sum(x * y for x, y in zip(kernel, r)) == 0 for r in rows)
        for value in set(kernel[:6]):
            groups.append([p for p, k in zip(pairs, kernel) if k == value])
    assert Counter(map(len, groups)) == {6: 28, 3: 70}
    return groups


def fourier_signs(frequencies, groups):
    index = {x: i for i, x in enumerate(frequencies)}
    full_support = (1 << 28) - 1
    closure_rules = []
    log_rows = []
    for group in groups:
        pairs = [(index[a], index[b]) for a, b in group]
        pair_masks = [mask(p) for p in pairs]
        closure_rules.append((mask({i for p in pairs for i in p}), pair_masks))
        a, b = pairs[0]
        for c, d in pairs[1:]:
            row = [0] * 28
            row[a], row[b], row[c], row[d] = 1, 1, -1, -1
            log_rows.append(row)
    for pair in combinations(range(28), 2):
        active = mask(pair)
        previous = 0
        while previous != active:
            previous = active
            for target, sources in closure_rules:
                if target & ~active and any(active & p == p for p in sources):
                    active |= target
        assert active == full_support
    assert all(sum(r) == 0 for r in log_rows) and rank(log_rows) == 27

    pivots = {}
    for row in log_rows:
        eq = mask(i for i, x in enumerate(row) if x & 1)
        while eq:
            j = eq.bit_length() - 1
            if j not in pivots:
                pivots[j] = eq
                break
            eq ^= pivots[j]
    free = [j for j in range(28) if j not in pivots]
    assert len(free) == 8
    for packed in range(1 << len(free)):
        signs = mask(j for i, j in enumerate(free) if (packed >> i) & 1)
        for j, row in sorted(pivots.items()):
            signs |= polar(row, signs) << j
        yield signs


def quarter_support(v, six):
    return frozenset({v} | {y for y in V if polar(v, y) and not polar(six, y)})


def classify_anchor(blocks):
    space, frequencies, singular, w, planes = walsh_geometry(blocks)
    groups = equal_product_groups(space, frequencies, singular, planes)
    characters = [mask(i for i, a in enumerate(frequencies) if polar(z, a)) for z in space]
    profiles = [[28 - 2 * (ch ^ signs).bit_count() for ch in characters]
                for signs in fourier_signs(frequencies, groups)]
    profiles.extend([[sign * (1 - 2 * polar(z, a)) for z in space]
                     for a in frequencies for sign in (-1, 1)])
    assert len(profiles) == 312
    holes = [i for i, z in enumerate(space) if w[z] in OVOID]
    assert len(holes) == 4
    boolean, quarters = set(), set()
    for values in profiles:
        low = min(values)
        assert low < 0
        if any(values[i] != low for i in holes):
            continue
        # h(z) = (F(z) - low) / (-8*low). Use integer quarter units.
        units, remainders = zip(*(divmod(f - low, -2 * low) for f in values))
        assert not any(remainders)
        support = frozenset({X1} | {w[z] for z, h in zip(space, units) if h})
        if set(units) == {0, 4}:
            assert len(support) == 9 and all(polar(x, y) for x, y in combinations(support, 2))
            boolean.add(tuple(sorted(support)))
        else:
            assert set(units) == {0, 1} and len(support) == 33
            quarters.add(support)
    sixes = [n for n in range(512) if n.bit_count() == 6 and (n & X1) == X1]
    assert len(boolean) == 40 and len(quarters) == 10
    assert quarters == {quarter_support(X1, n) for n in sixes}
    print("Walsh: 63 connected difference graphs, 378 pair closures, 312 profiles, 40 ovoid + 10 quarter rows")
    return boolean


def exclude_quarters(blocks):
    x, n, y = X1, 63, 209
    first = quarter_support(x, n)
    assert (n & x) == x and y in first - {x}
    words = [mask(c) for c in blocks]
    empty, split = [], []
    for k in range(512):
        if k.bit_count() != 6 or (k & y) != y or polar(k, x):
            continue
        second = quarter_support(y, k)
        assert x in second
        joint = mask(first & second)
        traces = {word & joint for word in words}
        if 0 in traces:
            empty.append(k)
        else:
            singletons = [t for t in traces if t.bit_count() == 1]
            assert any((a | b) in traces for a, b in combinations(singletons, 2))
            if k == 467:
                assert {mask([43]), mask([360]), mask([43, 360])} <= traces
            split.append(k)
    assert empty == [243, 245, 249] and split == [467, 469, 473]
    print("Quarter rows excluded: 3 empty generator traces, 3 singleton + singleton = doubleton contradictions")


def parity(boolean, symmetric_group):
    candidates = orbit(min(boolean), symmetric_group)
    assert len(candidates) == 560
    assert {o for o in candidates if X1 in o} == boolean
    section = {x for x in V if not (polar(x, X1) or polar(x, X2))}
    assert len(section) == 33
    counts = Counter(len(section.intersection(o)) for o in candidates)
    assert all(k % 2 == 0 for k in counts)
    print(f"Parity: 33 common neighbors, ovoid intersection histogram {dict(sorted(counts.items()))}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    start = perf_counter_ns()
    source = Path(__file__).read_bytes()
    nodes = list(ast.walk(ast.parse(source)))
    assert not any(isinstance(n, ast.Div) for n in nodes)
    assert not any(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes)
    assert not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                   and n.func.id in {"float", "complex"} for n in nodes)
    print(f"SHA256={sha256(source).hexdigest()} | ast.Div=0 | float/complex literals and calls=0")
    assert len(V) == 126 and len(POINTS) == 135 and (X1 & X2).bit_count() == 1
    assert all(polar(x, y) for x, y in combinations(OVOID, 2))
    assert (set(V) - {X1, X2}) | OVOID == POINTS - {X1, X2}
    pairs = sum((x & y).bit_count() == 1 for x, y in combinations(V, 2))
    assert pairs == 2520 and pairs * 144 == factorial(9)
    symmetric_group = [transposition(i, i + 1) for i in range(8)]
    blocks = generator_blocks(symmetric_group)
    trace_sdp(blocks)
    restore_centres(blocks)
    boolean = classify_anchor(blocks)
    exclude_quarters(blocks)
    parity(boolean, symmetric_group)
    elapsed_ms = (perf_counter_ns() - start) // 1000000
    print(f"PASS | xi_C(V124) >= 15 | all 2520 Type-B pairs excluded | {elapsed_ms} ms")


if __name__ == "__main__":
    main()
