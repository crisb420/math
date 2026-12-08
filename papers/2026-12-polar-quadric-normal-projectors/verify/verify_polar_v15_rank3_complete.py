"""Standalone exact zero-float certificates for complete rank-3 elimination (4 <= r <= 9).

The split-set, Walsh-cover, and positive-family regression certificates are
self-contained with zero external data files loaded.
Run with assertions enabled in the ecc_math environment.
"""

import ast
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from pathlib import Path

from flint import fmpz_mat


LINE = frozenset((1, 2, 3))
FIELD = range(4)
NONZERO = range(1, 4)


def identity(d):
    return fmpz_mat([[int(i == j) for j in range(d)] for i in range(d)])


def source_gate():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in {"float", "complex"}
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", None))
            assert name not in {"float", "complex"}
    print("Source gate passed. No true division, float or complex literals or constructors.")


def quadratic(x):
    return (((x & 3) & (x >> 6)).bit_count() + bool(x & 12) + bool(x & 48)) & 1


def polar(x, y):
    return quadratic(x ^ y) ^ quadratic(x) ^ quadratic(y)


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def mask(sites):
    return sum(1 << x for x in sites)


def coordinates(x):
    return ((x >> 2) & 3, (x >> 4) & 3)


def character(a, r):
    return -1 if a and r and a != r else 1


def slot(x):
    r, c = coordinates(x)
    return 16 * ((x >> 6) - 1) + 4 * r + c


def geometry():
    points = tuple(x for x in range(1, 256) if not quadratic(x))
    spaces = {frozenset({0})}
    for _ in range(4):
        larger = set()
        for g in spaces:
            for x in points:
                coset = {x ^ y for y in g}
                if 0 not in coset and x == min(coset) and not any(map(quadratic, coset)):
                    larger.add(g | coset)
        spaces = larger
    gens = tuple(sorted((g - {0} for g in spaces), key=sorted))
    pairs = tuple(tuple(x for x in points if x >= 64 and slot(x) == i) for i in range(48))
    assert len(points) == 135 and len(gens) == 270 and all(len(g) == 15 for g in gens)
    assert all(len(p) == 2 and not polar(*p) for p in pairs)
    assert Counter(len(g & LINE) for g in gens) == {3: 6, 1: 72, 0: 192}
    return points, gens, pairs


def signed_incidence(points, gens, pairs):
    # Columns record the low twin minus the high twin. Odd rows occur in opposite pairs.
    cell_sites = [x for x in points if 3 < x < 64]
    data = {}
    for t in NONZERO:
        local = pairs[16 * (t - 1):16 * t]
        anchor = local[0][0] ^ local[0][1]
        assert anchor in LINE and all(a ^ b == anchor for a, b in local)
        singletons = [g for g in gens if g & LINE == {anchor}]
        assert len(singletons) == 24
        assert all(sum(a in g for g in singletons) == 6 for a, _ in local)
        assert all(sum(x in g for g in singletons) == 4 for x in cell_sites)
        groups = defaultdict(list)
        for g in singletons:
            diag = [(i, a) for i, (a, b) in enumerate(local) if a in g]
            assert all((a in g) == (b in g) for a, b in local)
            assert len({i // 4 for i, _ in diag}) == len({i % 4 for i, _ in diag}) == len(diag) == 4
            half = set(g) & set(cell_sites)
            shape = tuple(sorted({coordinates(x) for x in half}))
            assert len(half) == 6 and len(shape) == 3
            groups[shape].append((set(i for i, _ in diag), half))
        assert len(groups) == 6
        for shape, parallel in groups.items():
            assert len(parallel) == 4
            for a, b in shape:
                signs = [character(a, i // 4) * character(b, i % 4) for i in range(16)]
                multipliers = []
                for diag, _ in parallel:
                    values = {signs[i] for i in diag}
                    epsilon, = values
                    multipliers.append(epsilon)
                assert sum(multipliers) == 0
                assert [sum(v for v, (diag, _) in zip(multipliers, parallel) if i in diag)
                        for i in range(16)] == signs
                for x in cell_sites:
                    coeff = sum(v for v, (_, half) in zip(multipliers, parallel) if x in half)
                    signed_site = (-1) ** ((x & t).bit_count() & 1)
                    assert coeff == (2 * signed_site if coordinates(x) == (a, b) else 0)
        data[t] = local
    for s, t in combinations(NONZERO, 2):
        signs = []
        for p, pp in data[s]:
            row = []
            for q, qq in data[t]:
                assert polar(p, q) == polar(pp, qq) != polar(p, qq) == polar(pp, q)
                row.append(1 - 2 * polar(p, q))
            signs.append(row)
        hadamard = fmpz_mat(signs)
        gram = hadamard * hadamard.transpose()
        assert all(gram[i, j] == 16 * (i == j) for i, j in product(range(16), repeat=2))
    # Symmetry of the geometry, and the 30,6 star multiplicities used in the odd equations.
    gen_masks = {mask(g) for g in gens}
    twin = {a: b for a, b in pairs} | {b: a for a, b in pairs}
    assert all(mask(twin.get(x, x) for x in g) in gen_masks for g in gens)
    star = {x: mask(i for i, g in enumerate(gens) if x in g) for x in points}
    assert all(w.bit_count() == 30 for w in star.values())
    assert all((star[x] & star[y]).bit_count() == 6 * (1 - polar(x, y))
               for x, y in combinations(points, 2))
    rows = {tuple(int(a in g) - int(b in g) for a, b in pairs) for g in gens if not g & LINE}
    assert len(rows) == 192 and all(tuple(-v for v in row) in rows for row in rows)
    half_rows = sorted(row for row in rows if next(v for v in row if v) > 0)
    reduced, _, rank = fmpz_mat(half_rows).transpose().rref()
    pivots = [next(i for i in range(len(half_rows)) if reduced[j, i]) for j in range(rank)]
    assert rank == 16
    print("All singleton Fourier identities and three signed Hadamard matrices checked. Odd incidence rank 16.")
    return [half_rows[i] for i in pivots]


def strip(label):
    return {i for i in range(16) if i // 4 == label or 4 + i % 4 == label}


def split_sets(pairs, odd_rows):
    # Base 32 packs signed sums. A sum of three diagonal contributions has
    # absolute value at most 12 in each digit, so zero has no false encodings.
    options = []
    for t in range(3):
        local = pairs[16*t:16*(t+1)]
        cols = [sum(row[16*t+i] << (5*j) for j, row in enumerate(odd_rows)) for i in range(16)]
        by_sum = defaultdict(list)
        for a in range(8):
            for b in range(a, 8):
                single = sorted(strip(a) ^ strip(b))
                common = strip(a) & strip(b)
                fixed = mask(x for i in common for x in local[i])
                for orientation in product((0, 1), repeat=len(single)):
                    code = sum(cols[i] * (1-2*v) for i, v in zip(single, orientation))
                    word = fixed | mask(local[i][v] for i, v in zip(single, orientation))
                    by_sum[code].append(word)
        assert len(by_sum) == 4097 and sum(map(len, by_sum.values())) == 4104
        options.append(by_sum)
    sets = set()
    for i, left in options[0].items():
        for j, middle in options[1].items():
            right = options[2].get(-i-j)
            if right:
                sets.update(mask(LINE) | a | b | c for a, b, c in product(left, middle, right))
    assert len(sets) == 315904
    return sets


def line_stabilizers(points):
    maps = [{x: x ^ (polar(x, n) * n) for x in points} for n in range(1, 64) if quadratic(n)]
    def exchange(z):
        return ((z & 1) << 1) | (z >> 1)
    maps += [
        {x: (x & 60) | exchange(x & 3) | (exchange(x >> 6) << 6) for x in points},
        {x: x ^ ((x & 1) << 1) ^ ((x & 128) >> 1) for x in points},
        {x: (x & 195) | ((x & 12) << 2) | ((x & 48) >> 2) for x in points},
    ]
    for m in maps:
        assert set(m.values()) == set(points) and {m[x] for x in LINE} == LINE
        assert all(polar(m[x], m[y]) == polar(x, y) for x, y in combinations(points, 2))
    return [[1 << m.get(x, 0) for x in range(256)] for m in maps]


def orbit_representatives(remaining, maps):
    representatives = []
    while remaining:
        start = min(remaining)
        remaining.remove(start)
        queue = deque([start])
        size = 0
        while queue:
            sites = tuple(indices(queue.popleft()))
            size += 1
            for m in maps:
                image = sum(m[x] for x in sites)
                if image in remaining:
                    remaining.remove(image)
                    queue.append(image)
        representatives.append((start, size))
    assert len(representatives) == 26 and sum(n for _, n in representatives) == 315904
    return representatives


def walsh_catalog(points):
    """Reconstruct Paper A1's saturated-deletion anchor profiles from the equal-product equations."""
    v = 1
    t = next(y for y in points if polar(v, y))
    space = [z for z in range(256) if not polar(z, v) and not polar(z, t)]
    freq = [z for z in space if quadratic(z)]
    singular = [z for z in space if z and not quadratic(z)]
    assert (len(space), len(freq), len(singular)) == (64, 28, 35)
    walsh = fmpz_mat([[1 - 2*polar(a, z) for z in space] for a in space])
    assert walsh * walsh.transpose() == 64 * identity(64)
    lagrangians = {frozenset({0})}
    for _ in range(3):
        lagrangians = {g | {x ^ y for y in g} for g in lagrangians for x in singular
                       if x not in g and all(not polar(x, y) for y in g)}
    assert len(lagrangians) == 30
    assert set.union(set(), *lagrangians) == set(singular) | {0}
    def foreign_site(z):
        return t ^ z ^ (quadratic(z)*v)
    assert {foreign_site(z) for z in space} == {x for x in points if polar(x, v)}
    for g in lagrangians:
        assert {z for z in space if all(not polar(z, y) for y in g)} == g
        cosets = {frozenset(z ^ y for y in g) for z in space}
        assert len(cosets) == 8
        for coset in cosets:
            z = min(coset)
            sites = {foreign_site(y) for y in coset} | {y ^ (polar(y, z)*v) for y in g if y}
            assert sites <= set(points) and len(sites) == 15
            assert all(not polar(x, y) for x, y in combinations(sites, 2))
    product_groups = []
    magnitude_rows = []
    parity = {}
    for d in space[1:]:
        pairs = [(a, b) for a, b in combinations(freq, 2) if a ^ b == d]
        # Transport the real Gram correction along the unique common frequency shift.
        links = defaultdict(set)
        for g in lagrangians:
            if d in g:
                continue
            for a, b in pairs:
                ell, = [y for y in g if y and not polar(y, a) and not polar(y, b)]
                target = tuple(sorted((a ^ ell, b ^ ell)))
                assert target in pairs
                links[a, b].add(target)
        reached = {pairs[0]}
        stack = list(reached)
        while stack:
            new = links[stack.pop()] - reached
            reached.update(new)
            stack.extend(new)
        assert reached == set(pairs)
        columns = pairs + ([(0, d)] if quadratic(d) else [])
        mat = fmpz_mat([[1 - 2*polar(s, a) for a, _ in columns]
                        for s in singular if not polar(s, d)])
        vector, dim = mat.nullspace()
        assert len(pairs) == 6 and dim == 1
        groups = defaultdict(list)
        for i, (a, b) in enumerate(pairs):
            groups[int(vector[i, 0])].append((1 << freq.index(a)) | (1 << freq.index(b)))
        assert sorted(map(len, groups.values())) == ([6] if quadratic(d) else [3, 3])
        for group in groups.values():
            product_groups.append(tuple(group))
            for other in group[1:]:
                magnitude_rows.append([int(bool(group[0] & (1 << i))) - int(bool(other & (1 << i)))
                                       for i in range(len(freq))])
                word = group[0] ^ other
                while word:
                    pivot = word.bit_length() - 1
                    if pivot not in parity:
                        parity[pivot] = word
                        break
                    word ^= parity[pivot]
    free = sorted(set(range(28)) - parity.keys())
    assert len(free) == 8
    assert fmpz_mat(magnitude_rows).rank() == 27
    for i, j in combinations(range(28), 2):
        active = (1 << i) | (1 << j)
        previous = 0
        while previous != active:
            previous = active
            for group in product_groups:
                if any((active & pair) == pair for pair in group):
                    for pair in group:
                        active |= pair
        assert active == (1 << 28) - 1
    coefficients = []
    for packed in range(256):
        word = sum(1 << j for i, j in enumerate(free) if packed & (1 << i))
        for pivot, equation in sorted(parity.items()):
            if (equation & word).bit_count() & 1:
                word |= 1 << pivot
        coefficients.append([1 - 2*((word >> i) & 1) for i in range(28)])
    for i, sign in product(range(28), (-1, 1)):
        coefficients.append([sign * (j == i) for j in range(28)])
    characters = {t ^ z ^ (quadratic(z)*v): [1 - 2*polar(z, a) for a in freq] for z in space}
    profiles = []
    for coeff in coefficients:
        values = {y: sum(a*b for a, b in zip(coeff, row)) for y, row in characters.items()}
        low = min(values.values())
        assert low < 0
        profiles.append({v: Fraction(1)} | {y: Fraction(low - n, 8*low) for y, n in values.items() if n != low})
    assert len(profiles) == 312
    return profiles


def transported_catalog(points):
    prototype = walsh_catalog(points)
    catalog = {}
    quarter = Fraction(1, 4)
    for anchor in points:
        route = [1]
        if anchor != 1 and not polar(1, anchor):
            route.append(next(y for y in points if polar(1, y) and polar(anchor, y)))
        route.append(anchor)
        moves = [a ^ b for a, b in zip(route, route[1:]) if a != b]
        assert all(map(quadratic, moves))
        images = {}
        for x in points:
            y = x
            for n in moves:
                y ^= polar(y, n)*n
            images[x] = y
        assert images[1] == anchor and set(images.values()) == set(points)
        rows = []
        for p in prototype:
            used = mask(images[x] for x in p)
            ones = mask(images[x] for x in p if p[x] == 1)
            quarters = mask(images[x] for x in p if p[x] == quarter)
            rows.append((used, ones, quarters))
        catalog[anchor] = rows
    return catalog


def reciprocal_options(catalog, deleted, foreign):
    rows = {}
    for v, catalog_rows in catalog.items():
        if deleted & (1 << v):
            continue
        assert deleted & foreign[v]  # Pins the amplitude in the catalog.
        candidates = set()
        for used, ones, quarters in catalog_rows:
            if not used & deleted:
                assert used == ones | quarters
                candidates.add((ones, quarters))
        rows[v] = candidates
    while True:
        permitted = {v: {row for row in choices
                         if all(row in rows[y] for y in indices(row[0]))
                         and all(any(q & (1 << v) for _, q in rows[y]) for y in indices(row[1]))}
                     for v, choices in rows.items()}
        if permitted == rows:
            break
        rows = permitted
    return rows


def cover_count(uncovered, options):
    if not uncovered:
        return 1
    choices = min(([o for o in options[v] if o & uncovered == o] for v in indices(uncovered)), key=len)
    return sum(cover_count(uncovered ^ o, options) for o in choices)


def residual(catalog, deleted, foreign, gen_masks, size):
    assert all((g & deleted).bit_count() == 15-size for g in gen_masks)
    rows = reciprocal_options(catalog, deleted, foreign)
    assert len(rows) == 9*size
    shapes = Counter((a.bit_count(), b.bit_count()) for options in rows.values() for a, b in options)
    options = {v: {a for a, b in candidates if not b} for v, candidates in rows.items()}
    ovoids = set().union(*options.values())
    assert all(o.bit_count() == 9 and all((o & g).bit_count() == 1 for g in gen_masks) for o in ovoids)
    return shapes, cover_count(mask(rows), options)


def split_residuals(reps, catalog, foreign, gen_masks):
    linear = mask(x for x in catalog if coordinates(x)[1] == 0)
    assert all(quadratic(n) for n in (16, 32, 48))
    assert linear == mask(x for x in catalog if not polar(x, 16) and not polar(x, 32))
    assert reps[0] == (linear, 32)
    summary = []
    for i, (deleted, n) in enumerate(reps):
        shapes, covers = residual(catalog, deleted, foreign, gen_masks, 12)
        if i == 0:
            assert shapes == {(9, 0): 2160, (1, 32): 108} and covers == 6400
        else:
            assert set(shapes) == {(9, 0)} and covers == 0
        summary.append((n, shapes[9, 0], covers))
    print("26 marked split-set classes (class size, surviving ovoid rows, covers):", summary)


EIGHT_OVOIDS = (
    (24, 43, 56, 99, 106, 162, 168, 197, 205),
    (25, 41, 58, 118, 126, 178, 185, 192, 201),
    (26, 40, 59, 115, 120, 165, 173, 210, 216),
    (28, 44, 63, 113, 124, 179, 189, 198, 202),
    (27, 42, 57, 102, 108, 181, 188, 215, 220),
    (29, 46, 61, 100, 104, 163, 172, 195, 206),
    (30, 47, 60, 97, 110, 180, 184, 209, 223),
    (31, 45, 62, 116, 122, 164, 169, 212, 219),
)


def four_dimensional_residuals(points, catalog, foreign, gen_masks):
    # By exchanging coordinate planes and relabeling rows the occupied sector is r=1.
    # Check every two-column choice, including the 12 nonlinear choices with real covers.
    families = Counter()
    for columns in product(combinations(FIELD, 2), repeat=3):
        fixed = {x for x in points if x < 64 and (x in LINE or coordinates(x)[0] == 1)}
        active = {x for x in points if x >= 64 and coordinates(x)[1] in columns[(x >> 6)-1]}
        deleted = mask(fixed | active)
        shapes, covers = residual(catalog, deleted, foreign, gen_masks, 8)
        assert not (set(shapes) - {(9, 0)})
        directions = [i ^ j for i, j in columns]
        count = len(set(directions))
        if count == 1:
            direction = directions[0]
            signs = [character(direction, pair[0]) for pair in columns]
            assert all(character(direction, j) == eps for pair, eps in zip(columns, signs) for j in pair)
            compatible = signs[0]*signs[1] == signs[2]
            assert covers == (0 if compatible else 64)
            kind = "parallel linear" if compatible else "parallel nonlinear"
        else:
            assert covers == 0
            kind = f"{count} directions"
        families[kind, shapes[9, 0], covers] += 1
        if columns == ((0, 1), (0, 1), (2, 3)):
            covered = [x for o in EIGHT_OVOIDS for x in o]
            assert len(covered) == len(set(covered)) == 72 and mask(covered) == mask(points) ^ deleted
            assert all(all(polar(x, y) for x, y in combinations(o, 2)) for o in EIGHT_OVOIDS)
            assert all((mask(o) & g).bit_count() == 1 for o in EIGHT_OVOIDS for g in gen_masks)
    assert families == {("parallel linear", 0, 0): 12, ("parallel nonlinear", 576, 64): 12,
                        ("2 directions", 288, 0): 144, ("3 directions", 288, 0): 48}
    print("Four-dimensional mixing (type, ovoid rows, covers -> labeled patterns):", dict(families))


def witness_checks(points, gens, pairs):
    # Squared inner products are integers divided by the product of squared denominators.
    def dot(v, w):
        return sum(a*b for a, b in zip(v, w))

    def mass(pair):
        v, d = pair
        return Fraction(dot(v, v), d)

    def overlap(pair, other):
        v, d = pair
        w, e = other
        return Fraction(dot(v, w)**2, d*e)

    unit_1 = {1, 69, 75, 79, 198, 212, 228, 244}
    unit_2 = {2, 129, 135, 139, 205}
    halves = {64, 66, 142, 143, 195, 197, 201, 220, 236, 252}
    small = {x: ((1, 0, 0), 1) for x in unit_1} | {x: ((0, 1, 0), 1) for x in unit_2}
    small.update({x: ((0, 0, 1), 2) for x in halves})
    assert len(small) == 23
    assert Counter((2*len(g & unit_1), 2*len(g & unit_2), len(g & halves)) for g in gens) == {
        (2, 2, 0): 120, (2, 0, 2): 120, (0, 2, 2): 30}
    assert LINE & set(small) == {1, 2} and (197, 198) in pairs and 197 ^ 198 == 3
    trace = mass(small[197]) + mass(small[198])
    allowed_traces = {Fraction(m, 4)+k for m in range(3) for k in range(3-m)}
    assert trace == Fraction(3, 2) and trace not in allowed_traces
    basis = (15, 464, 3, 5, 80, 144, 39, 255)
    triples = ((0, 1, 2), (3, 4, 5), (6, 7, 8))
    colors = [{511 ^ (1 << i) for i in range(9)}]
    for step in (1, 2):
        colors.append({mask(group) | (1 << j) for i, group in enumerate(triples) for j in triples[(i+step)%3]})
    edges = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((1, 2), (0, 3)))
    bits = {57, 58, 60, 120, 184, 255, 312, 383, 447, 507, 509, 510}
    trines = {}
    for x in points:
        label = 0
        for i in indices(x):
            label ^= basis[i]
        for c, color in enumerate(colors):
            if label in color:
                i, j = edges[c][int(label in bits)]
                trines[x] = (tuple(int(i == k)-int(j == k) for k in FIELD), 3)
    assert len(trines) == 27 and all(mass(row) == Fraction(2, 3) for row in trines.values())
    normals = Counter()
    for block in [*gens, LINE]:
        vectors = [trines[x][0] for x in block if x in trines]
        selected = {i for v in vectors for i in FIELD if v[i]}
        assert len(selected) == len(vectors) == 3
        missing, = set(FIELD) - selected
        for i, j in product(FIELD, repeat=2):
            assert sum(v[i]*v[j] for v in vectors) == (3*int(i == j)-1 if i in selected and j in selected else 0)
        if block != LINE:
            normals[missing] += 1
    assert sorted(normals.values()) == [90, 90, 90]
    zero = ((0, 0, 0, 0), 1)
    for t in range(3):
        local = pairs[16*t:16*(t+1)]
        i = local[0][0] ^ local[0][1]
        traces = Counter()
        for a, b in local:
            trace = sum(mass(trines.get(y, zero)) +
                        overlap(trines[i], trines.get(y, zero))*Fraction(1, 1-mass(trines[i])) for y in (a, b))
            traces[trace] += 1
        assert traces == {0: 9, 1: 6, 2: 1}
    print("Witness 23 has forbidden twin trace 3/2. Witness 27 forces m=0 in each family.")


def full_block_signs(pairs):
    # At each pair of types the cross-matching parity differs from Q0(p+q)
    # by an arbitrary row bit and column bit. Check its rectangular differences.
    def middle_form(i):
        return (int(bool(i // 4)) + int(bool(i % 4))) & 1
    for s, t in combinations(range(3), 2):
        parity = [[polar(pairs[16*s+p][0], pairs[16*t+q][0]) ^ middle_form(p ^ q)
                   for q in range(16)] for p in range(16)]
        assert all(parity[p][q] == parity[p][0] ^ parity[0][q] ^ parity[0][0]
                   for p, q in product(range(16), repeat=2))
    # The nondegenerate quadratic form absorbs every affine correction, up to a constant.
    shifts = {tuple(middle_form(p ^ z) ^ middle_form(p) ^ middle_form(z) for p in range(16)) for z in range(16)}
    assert shifts == {tuple((p & a).bit_count() & 1 for p in range(16)) for a in range(16)}
    # For a diagonal entry and an off-diagonal entry separately, solve the
    # forced zeros with coefficients ordered C, A_1..A_3, B_1..B_3.
    for parity, expected in ((1, (-2, 1, 1, 1, 1, 1, 1)), (0, (0, 1, 1, 1, -1, -1, -1))):
        system = fmpz_mat([[1] + [character(a, i // 4) for a in NONZERO] +
                           [character(b, i % 4) for b in NONZERO] for i in range(16) if middle_form(i) == parity])
        assert system.rank() == 6 and system * fmpz_mat([[z] for z in expected]) == fmpz_mat(system.nrows(), 1)
    for a, b in product(NONZERO, repeat=2):
        mixed = [character(a, i // 4)*character(b, i % 4) for i in range(16)]
        # The mixed Fourier coefficient of G G* isolates exactly the indicated cross terms.
        for u, v in product(NONZERO, repeat=2):
            assert sum(x*character(u, i // 4)*character(v, i % 4) for i, x in enumerate(mixed)) == 16*(a == u and b == v)
        assert all(sum(mixed[4*r+c] for r in FIELD) == 0 for c in FIELD)
        assert all(sum(mixed[4*r+c] for c in FIELD) == 0 for r in FIELD)
    print("Double-quarter matching cocycles, Fourier isolation and both parity kernels checked.")


def sole_full_block():
    # Cross-sector inner products of two orthogonal H slots: e_a=X, f_b=-X.
    for r, c in product(NONZERO, repeat=2):
        equations = [[1]*6]
        for a, b in product(NONZERO, repeat=2):
            if character(a, r)*character(b, c) == -1:
                row = [0]*6
                row[a-1] = row[b+2] = 1
                equations.append(row)
        mat = fmpz_mat(equations)
        assert mat.rank() == 5 and mat*fmpz_mat([[1]]*3 + [[-1]]*3) == fmpz_mat(5, 1)
    for a in range(8):
        for b in range(a, 8):
            k = [int(p in strip(a)) + int(p in strip(b)) for p in range(16)]
            assert any(k[p] == k[q] == 0 and k[w] < 2 and
                       len({i // 4 for i in (p, q, w)}) == len({i % 4 for i in (p, q, w)}) == 3
                       for p, q in combinations(range(16), 2) for w in range(16))
    # An edge means an invertible off-diagonal block in this cell.
    def components(word):
        neighbors = [set() for _ in range(6)]
        for i in indices(word):
            a, b = i // 3, 3+i % 3
            neighbors[a].add(b)
            neighbors[b].add(a)
        pending = set(range(6))
        groups = []
        while pending:
            seed = pending.pop()
            group = {seed}
            stack = [seed]
            while stack:
                more = pending & neighbors[stack.pop()]
                pending -= more
                group |= more
                stack.extend(more)
            groups.append(group)
        return groups

    groups = {w: components(w) for w in range(512)}
    small = [w for w in groups if max(map(len, groups[w])) <= 4]
    classes = Counter()
    for s, t in product(small, repeat=2):
        if s | t != 511:
            continue
        assert not s & t
        shape = tuple(tuple(sorted(map(len, groups[w]))) for w in (s, t))
        classes[shape] += 1
        word, group = next((w, g) for w in (s, t) for g in groups[w] if len(g) == 4)
        rows = {a+1 for a in group if a < 3}
        cols = {b-2 for b in group if b >= 3}
        assert len(rows) == len(cols) == 2
        assert all(word & (1 << (3*(a-1)+b-1)) for a, b in product(rows, cols))
        a0, = set(NONZERO)-rows
        b0, = set(NONZERO)-cols
        for a, b in product(rows, cols):
            boundary = Counter((character(a, r)*character(b0, c), character(a0, r)*character(b, c))
                               for r, c in product(FIELD, repeat=2))
            assert boundary == dict.fromkeys(product((-1, 1), repeat=2), 4)
    assert classes == {((2, 4), (3, 3)): 9, ((3, 3), (2, 4)): 9}
    print("Sole full block: all 36 strip patterns, nine inner-product kernels, 18 sector-graph pairs excluded.")


def spare_table_census():
    counts = Counter()
    for entries in product((-1, 1), repeat=9):
        sig = {(a, b): entries[3*(a-1)+b-1] for a, b in product(NONZERO, repeat=2)}
        column_hits = []
        mixed_hits = []
        for r, c in product(FIELD, repeat=2):
            eig = {(a, b): character(a, r)*character(b, c) for a, b in sig}
            e2 = sum(all(sig[a, b] == -eig[a, b] for b in NONZERO) for a in NONZERO)
            f2 = sum(all(sig[a, b] == eig[a, b] for a in NONZERO) for b in NONZERO)
            f1 = sum(all(sig[a, b] == -eig[a, b] for a in NONZERO) for b in NONZERO)
            mixed_hits.append(e2 + f2)
            column_hits.append(f1 + f2)
        for label in range(8):
            target = [int(i not in strip(label)) for i in range(16)]
            counts[1, label] += int(target == column_hits)
            counts[2, label] += int(target == mixed_hits)
    assert all(counts[1, i] == (48 if i < 4 else 0) and counts[2, i] == 24 for i in range(8))
    print("Sole quarter family: 192 labeled spare sign tables in each of sector orientations a=1 and a=2.")


def one_family_lift(points, gens, pairs, sector_dimension):
    """Unnormalized rational rays, with metric diag(2,2,2,2,1,...,1)."""
    metric = (2,)*4 + (1,)*12
    axis = [tuple(int(i == j) for j in range(16)) for i in range(16)]
    def dot(v, w):
        return sum(d*a*b for d, a, b in zip(metric, v, w))

    rays = {x: axis[x-1] for x in LINE}
    assert sector_dimension in (1, 2)
    signs = (((1, 1, 1), (1, -1, -1), (-1, 1, -1)) if sector_dimension == 2 else
             tuple(tuple(character(a, b) for b in NONZERO) for a in NONZERO))
    for x in points:
        if not 3 < x < 64:
            continue
        a, b = coordinates(x)
        sign = 1 - 2*(x & 1)
        if (x & 2) == 0:
            rays[x] = tuple(u-sign*v for u, v in zip(axis[3+a], axis[6+b]))
        else:
            first = 9+a if sector_dimension == 2 else 9+b
            rays[x] = axis[first] if sign == signs[a-1][b-1] else axis[12+b]
    for i, (x, y) in enumerate(pairs[:16]):
        r, c = divmod(i, 4)
        quarter = list(axis[3])
        for a in NONZERO:
            quarter[3+a] = character(a, r)
            quarter[6+a] = character(a, c)
        rays[x] = tuple(quarter)
        if r == 0:
            rays[y] = axis[2*(c & 1)]
        else:
            if sector_dimension == 2:
                spare = [9+a for a in NONZERO if all(signs[a-1][b-1] == -character(a, r)*character(b, c) for b in NONZERO)]
            else:
                spare = [9+b for b in NONZERO if all(signs[a-1][b-1] == -character(a, r)*character(b, c) for a in NONZERO)]
            spare += [12+b for b in NONZERO if all(signs[a-1][b-1] == character(a, r)*character(b, c) for a in NONZERO)]
            j, = spare
            rays[y] = axis[j]
        assert dot(rays[x], rays[x]) == 8
        for j, k in product(range(4), repeat=2):
            entry = sum(Fraction(v[j]*metric[k]*v[k], dot(v, v)) for v in (rays[x], rays[y]))
            expected = Fraction(int(j == k == 3), 4) + int(r == 0 and j == k == 2*(c & 1))
            assert entry == expected
    assert len(rays) == 71 and all(dot(v, v) > 0 for v in rays.values())
    assert all(dot(rays[x], rays[y]) == 0 for x, y in combinations(rays, 2) if not polar(x, y))
    normals = Counter()
    for g in gens:
        if g <= rays.keys():
            j, = [j for j in range(4) if all(dot(axis[j], rays[x]) == 0 for x in g)]
            normals[j] += 1
    assert normals == {0: 12, 2: 12, 3: 6}
    print(f"Physical 71-site m=1 lift at a={sector_dimension}: all edges, 16 compressions, 30 generators, normal rank 3.")


def extra_constraints(points, gens):
    # Row ratios for two positive types with one-dimensional sectors.
    for signs in product((-1, 1), repeat=2):
        rows = [r for r in FIELD if tuple(character(a, r)*character(1, r) for a in (2, 3)) == signs]
        assert len(rows) == 1
    assert 4*2 < 2*6
    # Boundary sign fibers for a proper connected component among the six spare lines.
    for row_mask, col_mask in product(range(1, 8), repeat=2):
        rows = {a for a in NONZERO if row_mask & (1 << (a-1))}
        cols = {b for b in NONZERO if col_mask & (1 << (b-1))}
        boundary = [(a, b) for a, b in product(NONZERO, repeat=2) if (a in rows) != (b in cols)]
        if boundary:
            fibers = Counter(tuple(character(a, r)*character(b, c) for a, b in boundary)
                             for r, c in product(FIELD, repeat=2))
            assert max(fibers.values()) <= 2 < 2*(len(rows)+len(cols))
    for t1, t2 in product((-1, 1), repeat=2):
        products = [t1*a+t2*b for a, b in product((-1, 1), repeat=2)]
        assert sorted(products) == [-2, 0, 0, 2]
    assert 2*(4+4-1) < 2*12
    # Spare-line nonorthogonality for a full block plus a single block.
    for label in range(8):
        outside = sorted(set(range(16)) - strip(label))
        disjoint = [(p, q) for p, q in combinations(outside, 2) if p // 4 != q // 4 and p % 4 != q % 4]
        assert disjoint
        for p, q in disjoint:
            gram = sum(character(a, (p // 4) ^ (q // 4)) + character(a, (p % 4) ^ (q % 4)) for a in NONZERO)
            assert gram == -2
    # A six-point foreign set spans a binary minus six-space; its anisotropic plane supplies three extensions.
    assert sum(1 for x in range(64) if (x.bit_count()*(x.bit_count()-1)//2) % 2 == 0) == 28
    # Verify ovoid incidences and equality cases for the retained-exception covering bound on an example ovoid.
    holes = frozenset((23, 38, 54, 83, 86, 128, 134, 219, 223))
    assert all(polar(x, y) for x, y in combinations(holes, 2))
    assert all(len(g & holes) == 1 for g in gens)
    assert {sum(not polar(x, y) for y in holes) for x in set(points)-holes} == {5}
    lines = {frozenset((x, y, x ^ y)) for x, y in combinations(points, 2) if not polar(x, y)}
    hole_types = Counter()
    for line in lines:
        family = Counter()
        cell_holes = 0
        for y in holes-line:
            adjacent = [x for x in line if not polar(x, y)]
            if len(adjacent) == 3:
                cell_holes += 1
            else:
                x, = adjacent
                family[x] += 1
        hole_types[len(line & holes), cell_holes, tuple(sorted(family[x] for x in line))] += 1
    assert hole_types == {(1, 0, (0, 4, 4)): 315, (0, 3, (2, 2, 2)): 1260}
    for z in holes:
        assert sum(z in g for g in gens) == 30
        assert sum(not bool(g & (holes - {z})) for g in gens) == 30
        star = [g for g in gens if z in g]
        neighbors = [y for y in points if y != z and not polar(y, z)]
        assert len(neighbors) == 70 and all(sum(y in g for g in star) == 6 for y in neighbors)
        assert all(y not in holes for y in neighbors)
        for r, lower in ((3, 15), (4, 5)):
            assert 30*((1 << (5-r))-1) == 6*lower
    print("Spare-line boundary fibers, quarter-block capacities, six-point extensions and local rank-3/4 counts checked.")


def line_certificates(points, gens, pairs):
    cells = {x for x in points if 3 < x < 64}
    outside = set(points) - cells - LINE
    assert Counter((len(g & LINE), len(g & cells), len(g & outside)) for g in gens) == {
        (3, 12, 0): 6, (1, 6, 8): 72, (0, 3, 12): 192}
    all_cells = set(product(NONZERO, repeat=2))
    shapes = [{coordinates(x) for x in g & cells} for g in gens if LINE <= g]
    assert {frozenset(s) for s in shapes} == {
        frozenset(zip(NONZERO, p)) for p in permutations(NONZERO)}
    sector_patterns = {frozenset(i for i, bit in zip(sorted(all_cells), bits) if bit)
                       for bits in product(range(2), repeat=9)}
    surviving = {s for s in sector_patterns if all(len(s & diagonal) == 1 for diagonal in shapes)}
    assert surviving == {frozenset(i for i in all_cells if i[k] == a) for k in (0, 1) for a in NONZERO}
    for cell in all_cells:
        assert sum(coordinates(x) == cell for x in cells) == 4
    frequencies = {(a, 0) for a in NONZERO} | {(0, b) for b in NONZERO}
    for a, b in all_cells:
        assert {k for k in frequencies if (k[0] ^ a, k[1] ^ b) in frequencies} == {(a, 0), (0, b)}
    for t in NONZERO:
        local = pairs[16*(t-1):16*t]
        for i, (x, xx) in enumerate(local):
            anchor = x ^ xx
            assert {a for a in LINE if not polar(a, x)} == {anchor}
            for y in cells:
                a, b = coordinates(y)
                seen = character(a, i // 4)*character(b, i % 4)
                cell_sign = 1 - 2*((y & t).bit_count() & 1)
                assert polar(x, y) == polar(xx, y) == int(cell_sign != seen)
            for j, others in enumerate(local):
                if i != j:
                    adjacent = i // 4 != j // 4 and i % 4 != j % 4
                    assert all((not polar(v, w)) == adjacent for v in (x, xx) for w in others)
        diags = {tuple(i for i, (x, _) in enumerate(local) if x in g)
                 for g in gens if g & LINE == {anchor}}
        assert diags == {tuple(4*r+c for r, c in enumerate(p)) for p in permutations(FIELD)}
    for m in range(3):
        rank_arrays = {tuple(sum(i in strip(k) for k in labels) for i in range(16))
                       for labels in product(range(8), repeat=2-m)}
        assert len(rank_arrays) == (36, 8, 1)[m]
        if m == 0:
            assert Counter(row.count(1) for row in rank_arrays) == {0: 8, 6: 16, 8: 12}
    # Each difference is low minus high, including the sign for the conjugate generator.
    disjoint = [g for g in gens if not g & LINE]
    odd = fmpz_mat([[int(x in g) - int(y in g) for x, y in pairs] for g in disjoint])
    assert odd.nrows() == 192 and odd.ncols() == 48 and odd.rank() == 16
    gram = odd.transpose() * odd
    for i, j in product(range(48), repeat=2):
        if i // 16 == j // 16:
            expected = 48*int(i == j)
        else:
            expected = 12*(1 - 2*polar(pairs[i][0], pairs[j][0]))
        assert gram[i, j] == expected
    labels = [tuple(1 - 2*((s & t).bit_count() & 1) for s in FIELD) for t in FIELD]
    assert all(tuple(x*y for x, y in zip(labels[s], labels[t])) == labels[s ^ t]
               for s, t in product(FIELD, repeat=2))
    print("Exterior incidence: 192 by 48, rank 16. All three diagonal Gram blocks equal 48 I; cross blocks equal 12 epsilon.")


def matrix_unit(i, j):
    u = fmpz_mat(12, 12)
    u[i, j] = 1
    return u


def exchange_certificates():
    # Six exchange axes e1,e2,e3,f1,f2,f3, followed by six spare axes.
    # Allow either balanced spare sign in every cell, before testing slot tightness.
    cell_labels = list(product(NONZERO, repeat=2))
    sign_slots = {(a, b, d): mask(i for i in range(16)
                                  if -character(a, i // 4)*character(b, i % 4) == d)
                  for a, b in cell_labels for d in (-1, 1)}
    strips = {mask(strip(k)): k for k in range(8)}
    units = {(i, j): matrix_unit(i, j) for i, j in product(range(12), repeat=2)}
    valid = Counter()
    full = (1 << 16) - 1
    for dim in NONZERO:
        row_axes = {a: [a-1] for a in NONZERO}
        col_axes = {b: [b+2] for b in NONZERO}
        for k in NONZERO:
            (row_axes if dim >= 2 else col_axes)[k].append(k+5)
            (row_axes if dim == 3 else col_axes)[k].append(k+8)
        zero = fmpz_mat(12, 12)
        row_projs = {a: sum((units[i, i] for i in axes), zero) for a, axes in row_axes.items()}
        col_projs = {b: sum((units[i, i] for i in axes), zero) for b, axes in col_axes.items()}
        assert all(len(axes) == dim for axes in row_axes.values())
        assert all(len(axes) == 4-dim for axes in col_axes.values())
        spares = [sorted(i for i in row_axes[a] + col_axes[b] if i >= 6) for a, b in cell_labels]
        for signs in product((-1, 1), repeat=9):
            eligible = [full]*6
            for (a, b), (u, v), d in zip(cell_labels, spares, signs):
                eligible[u-6] &= sign_slots[a, b, d]
                eligible[v-6] &= sign_slots[a, b, -d]
            assert all(p.bit_count() == 2 for p in eligible)
            occupied = reduce(int.__or__, eligible)
            vacant = full ^ occupied
            if vacant not in strips:
                continue
            assert occupied.bit_count() == 12 and occupied == sum(eligible)
            valid[dim, strips[vacant]] += 1
            for (a, b), (u, v), d in zip(cell_labels, spares, signs):
                e, f = a-1, b+2
                s = -units[e, f] - units[f, e] + d*(units[u, u] - units[v, v])
                assert s == s.transpose() and sum(s[i, i] for i in range(12)) == 0
                assert s*s == row_projs[a] + col_projs[b]
                assert row_projs[a]*s*col_projs[b] == -units[e, f]
                assert col_projs[b]*s*row_projs[a] == -units[f, e]
    for k in range(8):
        assert [valid[dim, k] for dim in NONZERO] == [48*int(k<4), 24, 48*int(k>=4)]
    for i, j in product(range(6), repeat=2):
        if (i < 3) == (j < 3):
            k = 3 if i < 3 else 0
            assert units[i, k]*units[k, j] == units[i, j]
    # An unnormalized quarter vector and strip partner in metric diag(2,2,1^6).
    # Verify both restricted Grams for every slot and the coefficients of the
    # basis-independent squared-norm lower bound (the two variables are d^2 and |z|^2).
    for r, c in product(FIELD, repeat=2):
        q = (1, 0) + tuple(character(a, r) for a in NONZERO) + tuple(character(b, c) for b in NONZERO)
        partner = (0, 1) + (0,)*6
        metric = (2, 2) + (1,)*6
        norms = [sum(w*x*x for w, x in zip(metric, v)) for v in (q, partner)]
        assert norms == [8, 2] and all(x*y == 0 for x, y in zip(q, partner))
        k = [Fraction(sum(w*x*x for w, x in zip(metric[:2], v[:2])), n)
             for v, n in zip((q, partner), norms)]
        h = [Fraction(sum(x*x for x in v[2:]), n) for v, n in zip((q, partner), norms)]
        assert k == [Fraction(1, 4), 1] and h == [Fraction(3, 4), 0]
        assert (h[0]*k[0], h[0]*(k[1]-k[0])) == (Fraction(3, 16), Fraction(9, 16))
    print("Spare signs: 192 tables in each of the three sector orientations. All 576 yield all 36 exchange matrix units.")
    print("Each strip slot has K Gram diag(1/4,1), exchange Gram diag(3/4,0). Squared odd-block norm is at least 3/16.")


def transvections(points):
    maps = []
    for h in range(1, 256):
        if not quadratic(h):
            continue
        image = tuple(x ^ (polar(x, h)*h) for x in range(256))
        assert all(quadratic(image[x]) == quadratic(x) and image[image[x]] == x for x in range(256))
        assert all(image[x ^ (1 << k)] == image[x] ^ image[1 << k] for x in range(256) for k in range(8))
        assert {image[x] for x in points} == set(points)
        maps.append(image)
    return maps


def tuple_orbit(start, maps):
    reached = {start}
    stack = [start]
    while stack:
        sites = stack.pop()
        for m in maps:
            target = tuple(sorted(m[x] for x in sites))
            if target not in reached:
                reached.add(target)
                stack.append(target)
    return reached


def find_spread(uncovered, through):
    if not uncovered:
        return []
    first = (uncovered & -uncovered).bit_length() - 1
    for block in through[first]:
        if block & uncovered == block:
            rest = find_spread(uncovered ^ block, through)
            if rest is not None:
                return [block, *rest]
    return None


def dual_geometry(points, gens):
    size = len(gens)
    incidence = fmpz_mat([[int(x in g) for x in points] for g in gens])
    near = [{j for j, h in enumerate(gens) if len(g & h) == 7} for g in gens]
    assert all(len(js) == 15 for js in near)
    for g, js in zip(gens, near):
        hyperplanes = {g & gens[j] for j in js}
        assert len(hyperplanes) == 15
        assert {len(h & k & l) for h, k, l in combinations(hyperplanes, 3)} == {1, 3}
    adjacency = fmpz_mat([[int(j in js) for j in range(size)] for js in near])
    assert adjacency*incidence == 6*incidence + fmpz_mat(size, len(points), [1]*(size*len(points)))
    masks = [mask(g) for g in gens]
    spread = find_spread(mask(points), {x: [g for g in masks if g & (1 << x)] for x in points})
    assert spread is not None and len(spread) == 9
    assert sum(spread) == mask(points) and all(not (a & b) for a, b in combinations(spread, 2))
    # All nine-point ovoids are equivalent: eight of their points have
    # nonsingular binary polar Gram and their sum determines the ninth.
    ovoid = (23, 38, 54, 83, 86, 128, 134, 219, 223)
    assert reduce(xor, ovoid) == 0 and all(polar(x, y) for x, y in combinations(ovoid, 2))
    assert {reduce(xor, (ovoid[i] for i in indices(w)), 0) for w in range(256)} == set(range(256))
    mark = [next(x for x in ovoid if x in g) for g in gens]
    assert all(len(set(ovoid) & g) == 1 for g in gens)
    cross = [{j for j in js if mark[i] != mark[j]} for i, js in enumerate(near)]
    assert all(len(js) == 8 for js in cross)
    reached = {0}
    stack = [0]
    while stack:
        new = cross[stack.pop()] - reached
        reached.update(new)
        stack.extend(new)
    assert len(reached) == 270
    print("Dual adjacency times point-incidence is 6 times incidence plus all ones. A nine-spread checked.")
    print("Rank four: cross-star adjacency for an ovoid is connected on all 270 generators.")
    return near


def minor_mod_101(matrix):
    rows = [[int(matrix[i, j]) % 101 for j in range(matrix.ncols())] for i in range(matrix.nrows())]
    original_rows = list(range(len(rows)))
    columns = []
    for j in range(matrix.ncols()):
        k = len(columns)
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        columns.append(j)
        rows[k], rows[pivot] = rows[pivot], rows[k]
        original_rows[k], original_rows[pivot] = original_rows[pivot], original_rows[k]
        inverse = pow(rows[k][j], -1, 101)
        for i in range(k+1, len(rows)):
            if rows[i][j]:
                factor = rows[i][j]*inverse % 101
                rows[i][j:] = [(a-factor*b) % 101 for a, b in zip(rows[i][j:], rows[k][j:])]
    size = len(columns)
    minor = fmpz_mat([[matrix[i, j] for j in columns] for i in original_rows[:size]])
    residue = int(minor.det()) % 101
    assert residue
    return size, residue


def spread_equality(points, gens, near, z, intact, parent, maps):
    neighbors = {x for x in points if x != z and not polar(x, z)}
    residue = sorted(x for x in neighbors if x < (x ^ z))
    assert len(neighbors) == 70 and len(residue) == 35
    for x in residue:
        assert all((x in gens[i]) == ((x ^ z) in gens[i]) for i in intact)
    for x, y in combinations(residue, 2):
        assert (not polar(x, y)) == any({x, y} <= gens[i] for i in intact)
    spreads = [s for s in combinations(residue, 5) if all(polar(x, y) for x, y in combinations(s, 2))]
    assert len(spreads) == 56
    lifts = {tuple(sorted(x ^ (((w >> i) & 1)*z) for i, x in enumerate(s))) for s in spreads for w in range(32)}
    assert len(lifts) == 1792
    stabilizer = [m for m in maps if m[z] == z]
    classes = []
    while lifts:
        start = min(lifts)
        orbit = tuple_orbit(start, stabilizer)
        assert orbit <= lifts and len(orbit) == 896
        assert {reduce(xor, s) for s in orbit} == {reduce(xor, start)}
        classes.append(start)
        lifts.difference_update(orbit)
    assert len(classes) == 2 and {reduce(xor, s) for s in classes} == {0, z}
    all_stars = {x: {i for i, g in enumerate(gens) if x in g} for x in points}
    for marked in classes:
        marked = set(marked)
        assert all(len(gens[i] & marked) == 1 for i in intact)
        support = sorted(j for j, i in parent.items() if gens[j] & gens[i] & marked)
        assert len(support) == 120
        restricted = fmpz_mat([[int(j in js) - 6*int(i == j) for j in support] for i, js in enumerate(near)])
        ones = fmpz_mat([[1]]*270)
        assert restricted*fmpz_mat([[1]]*120) == 4*ones
        parity = reduce(xor, marked)
        rank = restricted.rank()
        lower, residue_mod = minor_mod_101(restricted)
        assert lower == rank
        centers = [x for x, star in all_stars.items() if star <= set(support)]
        if parity:
            assert rank == 120 and not centers
        else:
            assert rank == 117 and len(centers) == 4
            assert all(polar(x, y) for x, y in combinations(centers, 2))
            indicators = fmpz_mat([[int(j in all_stars[x]) for x in centers] for j in support])
            assert indicators.rank() == 4
            assert all(sum(indicators[i, k] for k in range(4)) == 1 for i in range(120))
            assert restricted*indicators == fmpz_mat(270, 4, [1]*1080)
            assert all(any(not (gens[i] & set(centers)) for i in all_stars[x])
                       for x in set(points) - set(centers))
        print(f"Five-neighbor equality, xor {parity}: 896 lifts, rank {rank} on 120 columns, minor mod 101 = {residue_mod}, complete stars {centers}.")


def rank_four_certificates(points, gens):
    near = dual_geometry(points, gens)
    maps = transvections(points)
    z = 1
    assert len(tuple_orbit((z,), maps)) == 135
    lines = {tuple(sorted((x, y, x ^ y))) for x, y in combinations(points, 2) if not polar(x, y)}
    assert len(lines) == 1575 and tuple_orbit(tuple(sorted(LINE)), maps) == lines
    intact = {i for i, g in enumerate(gens) if z in g}
    assert len(intact) == 30
    parent = {}
    for i in range(270):
        if i not in intact:
            p, = near[i] & intact
            parent[i] = p
    planes = {frozenset(x for x in range(8) if ((x & a).bit_count() & 1) == b)
              for a in range(1, 8) for b in range(2)}
    for i in intact:
        g = gens[i]
        off = sorted(near[i] - intact)
        assert len(off) == 8
        basis = [z]
        span = {0, z}
        for x in sorted(g):
            if x not in span:
                basis.append(x)
                span |= {x ^ y for y in span}
        assert len(basis) == 4 and len(span) == 16
        label = {j: sum(int(x not in gens[j]) << k for k, x in enumerate(basis[1:])) for j in off}
        assert set(label.values()) == set(range(8))
        assert {frozenset(label[j] for j in off if x in gens[j]) for x in g - {z}} == planes
        for j, k, l in combinations(off, 3):
            assert len(g & gens[j] & gens[k] & gens[l]) == 1
    rainbow = Counter()
    for colors in product(range(3), repeat=8):
        if len(set(colors)) == 3:
            rainbow[sum(len({colors[x] for x in p}) == 3 for p in planes)] += 1
    assert rainbow == {3: 168, 5: 1008, 6: 1680, 8: 1260, 9: 1680}
    spread_equality(points, gens, near, z, intact, parent, maps)
    print("AG(3,2) rainbow-plane histogram for all 5796 surjections:", sorted(rainbow.items()))


def main():
    source_gate()
    points, gens, pairs = geometry()
    odd_rows = signed_incidence(points, gens, pairs)
    line_certificates(points, gens, pairs)
    exchange_certificates()
    full_block_signs(pairs)
    sole_full_block()
    spare_table_census()
    for a in (1, 2):
        one_family_lift(points, gens, pairs, a)
    witness_checks(points, gens, pairs)
    extra_constraints(points, gens)
    reps = orbit_representatives(split_sets(pairs, odd_rows), line_stabilizers(points))
    catalog = transported_catalog(points)
    foreign = {x: mask(y for y in points if polar(x, y)) for x in points}
    gen_masks = [mask(g) for g in gens]
    split_residuals(reps, catalog, foreign, gen_masks)
    four_dimensional_residuals(points, catalog, foreign, gen_masks)
    rank_four_certificates(points, gens)
    print("PASS")


if __name__ == "__main__":
    main()
