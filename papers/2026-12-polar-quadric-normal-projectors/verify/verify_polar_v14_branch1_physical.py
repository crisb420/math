"""Exact pure-Python finite certificates for Branch-1 physical twin planes and eight-hole gaps. Run without -O."""

import ast
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


class ExactMat:
    """Pure-Python exact rational matrix (zero floating-point, zero ast.Div)."""
    def __init__(self, rows):
        self.rows = [[Fraction(v) for v in r] for r in rows]
        self.m = len(self.rows)
        self.n = len(self.rows[0]) if self.m else 0

    def nrows(self):
        return self.m

    def ncols(self):
        return self.n

    def __getitem__(self, idx):
        i, j = idx
        return self.rows[i][j]

    def __eq__(self, other):
        return self.m == other.m and self.n == other.n and self.rows == other.rows

    def transpose(self):
        return ExactMat([[self.rows[i][j] for i in range(self.m)] for j in range(self.n)])

    def __mul__(self, other):
        assert self.n == other.m
        return ExactMat([
            [sum(self.rows[i][k] * other.rows[k][j] for k in range(self.n)) for j in range(other.n)]
            for i in range(self.m)
        ])

    def rref(self):
        A = [row[:] for row in self.rows]
        m, n = self.m, self.n
        r = 0
        pivots = []
        for c in range(n):
            piv = None
            for i in range(r, m):
                if A[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            pv = A[r][c]
            inv_pv = Fraction(pv.denominator, pv.numerator)
            A[r] = [v * inv_pv for v in A[r]]
            for i in range(m):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
            pivots.append(c)
            r += 1
            if r == m:
                break
        return ExactMat(A), pivots, r

    def rank(self):
        _, _, r = self.rref()
        return r

    def nullspace(self):
        R, pivots, r = self.rref()
        piv_set = set(pivots)
        free = [c for c in range(self.n) if c not in piv_set]
        basis = []
        for fc in free:
            vec = [Fraction(0)] * self.n
            vec[fc] = Fraction(1)
            for row_idx, pc in enumerate(pivots):
                vec[pc] = -R.rows[row_idx][fc]
            # Scale to exact integers
            lcm = 1
            for v in vec:
                d = v.denominator
                g = lcm
                a, b = g, d
                while b:
                    a, b = b, a % b
                lcm = (lcm // a) * d
            basis.append([int(v * lcm) for v in vec])
        if not basis:
            return ExactMat([[0] for _ in range(self.n)]), 0
        cols = [[basis[k][i] for k in range(len(basis))] for i in range(self.n)]
        return ExactMat(cols), len(basis)


LINE = frozenset((1, 2, 3))
FIELD = range(4)
NONZERO = range(1, 4)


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
        hadamard = ExactMat(signs)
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
    reduced, _, rank = ExactMat(half_rows).transpose().rref()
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
    """Reconstruct saturated-deletion anchor profiles from the equal-product equations."""
    v = 1
    t = next(y for y in points if polar(v, y))
    space = [z for z in range(256) if not polar(z, v) and not polar(z, t)]
    freq = [z for z in space if quadratic(z)]
    singular = [z for z in space if z and not quadratic(z)]
    assert (len(space), len(freq), len(singular)) == (64, 28, 35)
    parity = {}
    for d in space[1:]:
        pairs = [(a, b) for a, b in combinations(freq, 2) if a ^ b == d]
        columns = pairs + ([(0, d)] if quadratic(d) else [])
        mat = ExactMat([[1 - 2*polar(s, a) for a, _ in columns]
                        for s in singular if not polar(s, d)])
        vector, dim = mat.nullspace()
        assert len(pairs) == 6 and dim == 1
        groups = defaultdict(list)
        for i, (a, b) in enumerate(pairs):
            groups[int(vector[i, 0].numerator)].append((1 << freq.index(a)) | (1 << freq.index(b)))
        assert sorted(map(len, groups.values())) == ([6] if quadratic(d) else [3, 3])
        for group in groups.values():
            for other in group[1:]:
                word = group[0] ^ other
                while word:
                    pivot = word.bit_length() - 1
                    if pivot not in parity:
                        parity[pivot] = word
                        break
                    word ^= parity[pivot]
    free = sorted(set(range(28)) - parity.keys())
    assert len(free) == 8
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
        system = ExactMat([[1] + [character(a, i // 4) for a in NONZERO] +
                           [character(b, i % 4) for b in NONZERO] for i in range(16) if middle_form(i) == parity])
        assert system.rank() == 6 and system * ExactMat([[z] for z in expected]) == ExactMat([[0] for _ in range(system.nrows())])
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
        mat = ExactMat(equations)
        assert mat.rank() == 5 and mat*ExactMat([[1]]*3 + [[-1]]*3) == ExactMat([[0] for _ in range(5)])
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


def main():
    source_gate()
    points, gens, pairs = geometry()
    odd_rows = signed_incidence(points, gens, pairs)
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
    print("PASS")


if __name__ == "__main__":
    main()
