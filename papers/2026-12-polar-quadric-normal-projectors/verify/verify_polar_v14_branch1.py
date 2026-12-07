"""Exact finite geometry for a saturated line in Q^+(7,2) (twin-pair normal form, 512 one-strip exclusions, and projected W-witnesses). Author: Cristian Bulgaru."""

import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def _frac_inv(x):
    return Fraction(x.denominator, x.numerator)


def _rref_fraction(rows):
    m = [[Fraction(v) for v in r] for r in rows]
    if not m:
        return m, []
    nrows, ncols = len(m), len(m[0])
    pivots = []
    r = 0
    for c in range(ncols):
        if r == nrows:
            break
        piv = next((i for i in range(r, nrows) if m[i][c]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = _frac_inv(m[r][c])
        m[r] = [v * inv for v in m[r]]
        for i in range(nrows):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [m[i][j] - f * m[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    return m, pivots


def _nullspace_rows(rows):
    m, pivots = _rref_fraction(rows)
    ncols = len(rows[0])
    piv_set = set(pivots)
    free = [c for c in range(ncols) if c not in piv_set]
    basis_cols = []
    for fc in free:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for r, pc in enumerate(pivots):
            vec[pc] = -m[r][fc]
        basis_cols.append(vec)
    return [tuple(col[i] for col in basis_cols) for i in range(ncols)], len(free)


def _solve_square_minus_one(tight_rows):
    d = len(tight_rows)
    aug = [list(r) + [Fraction(-1)] for r in tight_rows]
    m, pivots = _rref_fraction(aug)
    if pivots != list(range(d)):
        return None
    return [m[i][d] for i in range(d)]


def source_gate():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text())))
    divisions = sum(isinstance(node, ast.Div) for node in nodes)
    literals = sum(
        isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        for node in nodes
    )
    constructors = sum(
        isinstance(node, ast.Call)
        and getattr(node.func, "id", getattr(node.func, "attr", "")) in {"float", "complex"}
        for node in nodes
    )
    assert (divisions, literals, constructors) == (0, 0, 0)
    print("AST gate: ast.Div=0, float/complex literals=0, constructor calls=0")


LINE = frozenset((1, 2, 3))


def quadratic(x):
    s, row, col, t = x & 3, (x >> 2) & 3, (x >> 4) & 3, x >> 6
    return ((s & t).bit_count() + bool(row) + bool(col)) & 1


def polar(x, y):
    return quadratic(x ^ y) ^ quadratic(x) ^ quadratic(y)


def geometry():
    points = tuple(x for x in range(1, 256) if not quadratic(x))
    lines = {
        frozenset((x, y, x ^ y))
        for x, y in combinations(points, 2)
        if not quadratic(x ^ y)
    }
    spaces = lines
    for _ in range(2):
        larger = set()
        for space in spaces:
            for x in points:
                # Only the smallest representative of the added coset is needed.
                coset = {x} | {x ^ y for y in space}
                if 0 not in coset and x == min(coset) and all(not quadratic(y) for y in coset):
                    larger.add(space | coset)
        spaces = larger
    gens = tuple(sorted(spaces, key=sorted))
    assert (len(points), len(lines), len(gens)) == (135, 1575, 270)
    return points, lines, gens


def slot(x):
    return ((x >> 2) & 3, (x >> 4) & 3)


def twin(x):
    t = x >> 6
    return x ^ (((t & 1) << 1) | (t >> 1))


def line_geometry(points, gens):
    zero = {x for x in points if x < 64 and x not in LINE}
    exterior = set(points) - LINE - zero
    assert len(zero) == 36 and len(exterior) == 96
    assert Counter((len(g & LINE), len(g & zero), len(g & exterior)) for g in gens) == {
        (3, 12, 0): 6, (1, 6, 8): 72, (0, 3, 12): 192
    }
    for t in (1, 2, 3):
        family = {x for x in exterior if x >> 6 == t}
        anchor, = {z for z in LINE if not polar(z, min(family))}
        assert all(y ^ twin(y) == anchor for y in family)
        slots = {slot(y) for y in family}
        assert len(family) == 32 and len(slots) == 16
        for x, y in combinations(family, 2):
            r, c = slot(x)
            a, b = slot(y)
            assert (not polar(x, y)) == ((r, c) == (a, b) or (r != a and c != b))
        diagonals = []
        for g in gens:
            if g & LINE == {anchor}:
                diagonal = {slot(y) for y in g & family}
                assert len(diagonal) == len({r for r, c in diagonal}) == len({c for r, c in diagonal}) == 4
                assert all(twin(y) in g for y in g & family)
                diagonals.append(frozenset(diagonal))
            if not g & LINE:
                assert len(g & family) == len({slot(y) for y in g & family}) == 4
                singleton = (g & {z for z in g if not polar(z, anchor)}) | {anchor}
                singleton |= {z ^ anchor for z in singleton if z != anchor}
                assert singleton in gens and singleton & LINE == {anchor}
                assert singleton & family == (g & family) | {twin(y) for y in g & family}
        assert len(diagonals) == len(set(diagonals)) == 24
    for g in gens:
        if not g & LINE:
            conjugate = frozenset(twin(y) for y in g)
            assert conjugate in gens and conjugate != g and conjugate & g == g & zero
    print("Generators (line, zero-neighborhood, exterior): (3,12,0) x 6, (1,6,8) x 72, (0,3,12) x 192")
    print("Each exterior type has a 4 by 4 twin array and all 24 permutation diagonals.")
    return zero, exterior


def walsh_catalog(points):
    """Equal-product rule in the coordinates used here."""
    v = 1
    t = next(y for y in points if polar(v, y))
    space = [z for z in range(256) if not polar(z, v) and not polar(z, t)]
    freq = [z for z in space if quadratic(z)]
    sing = [z for z in space if z and not quadratic(z)]
    assert (len(space), len(freq), len(sing)) == (64, 28, 35)
    parity = {}
    for d in space[1:]:
        pairs = [(a, b) for a, b in combinations(freq, 2) if a ^ b == d]
        columns = pairs + ([(0, d)] if quadratic(d) else [])
        vector, dim = _nullspace_rows([[1 - 2 * polar(s, a) for a, b in columns] for s in sing if not polar(s, d)])
        assert len(pairs) == 6 and dim == 1
        groups = {}
        for i, (a, b) in enumerate(pairs):
            mask = (1 << freq.index(a)) | (1 << freq.index(b))
            groups.setdefault(vector[i][0], []).append(mask)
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
        coefficients.append([1 - 2 * ((word >> i) & 1) for i in range(28)])
    for i in range(28):
        for sign in (-1, 1):
            coefficients.append([sign * (j == i) for j in range(28)])
    characters = {t ^ z ^ (quadratic(z) * v): [1 - 2 * polar(z, a) for a in freq] for z in space}
    profiles = []
    for coeff in coefficients:
        values = {y: sum(a * b for a, b in zip(coeff, char)) for y, char in characters.items()}
        low = min(values.values())
        assert low < 0
        profiles.append({v: Fraction(1)} | {y: Fraction(low - val, 8 * low)
                                             for y, val in values.items() if val != low})
    assert len(profiles) == 312
    return profiles


def transport(points, anchor):
    via = [1]
    if anchor != 1 and not polar(1, anchor):
        via.append(next(y for y in points if polar(1, y) and polar(anchor, y)))
    via.append(anchor)
    moves = [x ^ y for x, y in zip(via, via[1:]) if x != y]
    assert all(quadratic(n) for n in moves)
    images = {}
    for v in points:
        w = v
        for n in moves:
            w ^= polar(w, n) * n
        images[v] = w
    assert images[1] == anchor and set(images.values()) == set(points)
    return images


def saturated_rows(points, deleted, catalog):
    """Rows as pairs of bitsets for values 1 and 1/4, after deletion."""
    rows = {}
    quarter = Fraction(1, 4)
    for v in set(points) - deleted:
        assert any(polar(v, y) for y in deleted)
        images = transport(points, v)
        forbidden = {x for x in points if images[x] in deleted}
        candidates = set()
        for prof in catalog:
            if forbidden.isdisjoint(prof):
                assert set(prof.values()) <= {1, quarter}
                candidates.add((sum(1 << images[x] for x in prof if prof[x] == 1),
                                sum(1 << images[x] for x in prof if prof[x] == quarter)))
        rows[v] = candidates
    return rows


def bit_sites(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def reciprocal(rows):
    while True:
        new = {}
        for v, options in rows.items():
            bit = 1 << v
            new[v] = {
                (ones, quarters) for ones, quarters in options
                if all((ones, quarters) in rows[y] for y in bit_sites(ones))
                and all(any(q & bit for _, q in rows[y]) for y in bit_sites(quarters))
            }
        if new == rows:
            return rows
        rows = new


def cover_count(uncovered, options):
    if not uncovered:
        return 1
    choices = min(([o for o in options[v] if o & uncovered == o]
                   for v in bit_sites(uncovered)), key=len)
    return sum(cover_count(uncovered ^ o, options) for o in choices)


def plane_pairing(a, b):
    return int(bool(a and b and a != b))


def characters_and_ranks(points):
    rows = range(4)
    nonzero = range(1, 4)
    for t, a, b in product(nonzero, repeat=3):
        coeff = {(r, c): (-1) ** (plane_pairing(a, r) ^ plane_pairing(b, c))
                 for r, c in product(rows, repeat=2)}
        cell = [x for x in points if x < 64 and slot(x) == (a, b)]
        for y in points:
            if y >> 6 == t:
                for x in cell:
                    sign = (-1) ** ((x & t).bit_count() & 1)
                    assert (not polar(x, y)) == (sign == coeff[slot(y)])
    for u, v in product(rows, repeat=2):
        assert sum((-1) ** plane_pairing(a, u ^ v) for a in nonzero) == (3 if u == v else -1)
    # Multiplication by the (a,b) character pairs only row a and column b
    # within the six nonconstant single-coordinate frequencies.
    axes = {(a, 0) for a in nonzero} | {(0, b) for b in nonzero}
    for a, b in product(nonzero, repeat=2):
        assert {k for k in axes if (k[0] ^ a, k[1] ^ b) in axes} == {(a, 0), (0, b)}
    for m, expected in ((0, {8: 12, 9: 16, 12: 8}), (1, {12: 8}), (2, {16: 1})):
        capacities = set()
        for labels in product(range(8), repeat=2 - m):
            capacities.add(tuple(sum(k == r or k == 4 + c for k in labels)
                                 for r, c in product(rows, repeat=2)))
        assert Counter(k.count(0) for k in capacities) == expected
    # The canonical two-dimensional quarter block has two identical scalar
    # Gram matrices, with these numerators over eight.
    for r, c, u, v in product(rows, repeat=4):
        gram8 = 2 + sum((-1) ** plane_pairing(a, r ^ u) + (-1) ** plane_pairing(a, c ^ v)
                        for a in nonzero)
        assert gram8 == 4 * (int(r == u) + int(c == v))
    print("All half-cell signs and Fourier shifts checked. Integer rank patterns for m=0,1,2: 36,8,1.")


def extreme_patterns():
    # For one four-dimensional occupied sector, enumerate multiplicities
    # of the eight common sign triples of its three balanced involutions.
    signs = list(product((1, -1), repeat=3))
    from itertools import combinations_with_replacement
    histograms = []
    for indices in combinations_with_replacement(range(8), 4):
        if any(sum(signs[i][j] for i in indices) for j in range(3)):
            continue
        histograms.append(Counter(signs[i] for i in indices))
    assert len(histograms) == 12
    one_sector = []
    for a in range(1, 4):
        patterns = []
        for hist in histograms:
            patterns.append(tuple(hist[tuple(-((-1) ** (plane_pairing(a, r) ^ plane_pairing(b, c)))
                                             for b in range(1, 4))]
                                  for r, c in product(range(4), repeat=2)))
        one_sector.append(patterns)
    valid = set()
    for x, y, z in product(*one_sector):
        k = tuple(2 - a - b - c for a, b, c in zip(x, y, z))
        if min(k) >= 0:
            row_only = all(k[4 * r + c] == k[4 * r] for r, c in product(range(4), repeat=2))
            col_only = all(k[4 * r + c] == k[c] for r, c in product(range(4), repeat=2))
            assert row_only or col_only
            valid.add(k)
    assert {k.count(0) for k in valid} == {8, 12}
    print("Extreme sectors: no crossed row-and-column rank pattern, zero-pair counts 8 or 12 per type.")


def components(vertices):
    pending = set(vertices)
    while pending:
        comp = {pending.pop()}
        while True:
            add = {x for x in pending if any(not polar(x, y) for y in comp)}
            if not add:
                break
            comp.update(add)
            pending -= add
        yield comp


def residual_supports(points, gens, deleted):
    sites = sorted(deleted)
    rows, dim = _nullspace_rows([[int(x in g) for x in sites] for g in gens])
    # Parametrize three times the weights by 1 + kernel*t. A vertex of the
    # bounded polytope has dim independent tight nonnegativity constraints.
    vertices = set()
    for tight in combinations(sorted(set(rows)), dim):
        param = _solve_square_minus_one(tight)
        if param is None:
            continue
        weights = [Fraction(1) + sum((a * param[j] for j, a in enumerate(row)), Fraction(0)) for row in rows]
        if min(weights) >= 0:
            vertices.add(frozenset(v for v, w in zip(sites, weights) if w))
    unions = {frozenset()}
    for vertex in vertices:
        unions |= {s | vertex for s in unions}
    unions.remove(frozenset())
    counts = Counter()
    for s in unions:
        if len(s) == 9:
            assert all(len(s & g) == 1 for g in gens)
            counts["integral"] += 1
        else:
            assert any(all(any(not polar(x, y) for x in comp) for y in set(points) - deleted)
                       for comp in components(s))
            counts["covers"] += 1
    return dim, len(vertices), len(unions), counts["integral"], counts["covers"]


def strip_cases(points, gens):
    choices = tuple(product(range(2), range(4)))
    types = Counter()
    for pattern in product(choices, repeat=3):
        axes, offsets = zip(*pattern)
        if len(set(axes)) > 1:
            kind = "mixed"
        else:
            kind = "linear" if offsets[0] ^ offsets[1] ^ offsets[2] == 0 else "parallel"
        types[kind] += 1
    assert types == {"linear": 32, "parallel": 96, "mixed": 384}
    catalog = walsh_catalog(points)
    for name, pattern, support_stats, initial, ovoid_rows in (
        ("parallel", ((0, 0), (0, 0), (0, 1)), (2, 3, 7, 0, 7),
         {(9, 0): 1800, (1, 32): 60, (2, 28): 48}, 1800),
        ("mixed", ((0, 0), (0, 0), (1, 0)), (4, 9, 75, 4, 71),
         {(9, 0): 1620, (1, 32): 72}, 1620),
    ):
        deleted = set(LINE) | {x for x in points if (t := x >> 6)
                                and slot(x)[pattern[t-1][0]] == pattern[t-1][1]}
        assert len(deleted) == 27 and all(len(g & deleted) == 3 for g in gens)
        assert residual_supports(points, gens, deleted) == support_stats
        rows = saturated_rows(points, deleted, catalog)
        assert Counter((a.bit_count(), b.bit_count()) for rs in rows.values() for a, b in rs) == initial
        rows = reciprocal(rows)
        assert Counter((a.bit_count(), b.bit_count()) for rs in rows.values() for a, b in rs) == {(9, 0): ovoid_rows}
        options = {v: {a for a, b in rs} for v, rs in rows.items()}
        for o in set.union(*options.values()):
            assert all(len(set(bit_sites(o)) & g) == 1 for g in gens)
        assert cover_count(sum(1 << v for v in rows), options) == 0
        print(f"{name}: support counts {support_stats}, Walsh rows {initial}, {ovoid_rows} reciprocal ovoid rows, zero covers.")
    linear = {x for x in points if slot(x)[0] == 0}
    assert len(linear) == 27 and all(len(g & linear) == 3 for g in gens)
    assert all(quadratic(x) for x in (4, 8, 12))
    assert linear == {x for x in points if not polar(x, 4) and not polar(x, 8)}
    print("Single-strip exclusions: 32 linear, 96 parallel nonlinear, 384 mixed.")


def projected_witness(points, lines, gens):
    unit0 = {1, 69, 75, 79, 198, 212, 228, 244}
    unit1 = {2, 129, 135, 139, 205}
    half2 = {64, 66, 142, 143, 195, 197, 201, 220, 236, 252}
    ovoid = {23, 38, 54, 83, 86, 128, 134, 219, 223}
    sets = (unit0, unit1, half2)
    assert all(s <= set(points) for s in (*sets, ovoid))
    assert sum(map(len, sets)) == len(set.union(*sets)) == 23
    assert ovoid.isdisjoint(set.union(*sets)) and all(len(g & ovoid) == 1 for g in gens)
    assert all(polar(x, y) for x, y in combinations(ovoid, 2))
    def diagonal2(block):
        return (2 * len(block & unit0), 2 * len(block & unit1), len(block & half2))
    resolutions = Counter(diagonal2(g) for g in gens)
    assert resolutions == {(2, 2, 0): 120, (2, 0, 2): 120, (0, 2, 2): 30}
    saturated = [l for l in lines if sorted(diagonal2(l)) == [0, 2, 2]]
    assert len(saturated) == 27 and LINE in saturated
    assert Counter(len(l & half2) for l in saturated) == {0: 20, 2: 7}
    assert sum(bool(l & ovoid) for l in saturated) == 4
    for l in saturated:
        assert all(not any(x in s for s in sets) for x in set(points) - l
                   if all(not polar(x, y) for y in l))
    line_types = Counter()
    for l in lines:
        z = {x for x in set(points) - l if all(not polar(x, y) for y in l)}
        line_types[len(l & ovoid), len(z - ovoid)] += 1
    assert line_types == {(1, 36): 315, (0, 33): 1260}
    print("Fractional W witness: support 23, three normal axes, 27 saturated lines (4 meeting the deleted ovoid, 23 disjoint).")
    one_side = {x for x in half2 if x == 64 or polar(x, 64)}
    assert len(one_side) == 5
    assert all((not polar(x, y)) == ((x in one_side) != (y in one_side))
               for x, y in combinations(half2, 2))
    assert all(2 * len(g & one_side) == len(g & half2) for g in gens)
    print("Replacing the ten half weights with five units preserves every generator matrix (support 18).")


def trine_witness(points, lines, gens):
    basis = (15, 464, 3, 5, 80, 144, 39, 255)
    labels = []
    for x in range(256):
        y = 0
        for j, b in enumerate(basis):
            if x & (1 << j):
                y ^= b
        assert y.bit_count() % 2 == 0 and quadratic(x) == (y.bit_count() // 2) % 2
        labels.append(y)
    assert len(set(labels)) == 256
    triples = ((0, 1, 2), (3, 4, 5), (6, 7, 8))
    colors = [{511 ^ (1 << i) for i in range(9)}]
    for step in (1, 2):
        colors.append({sum(1 << i for i in group) | (1 << j)
                       for k, group in enumerate(triples) for j in triples[(k + step) % 3]})
    support = set.union(*colors)
    ones = {57, 58, 60, 120, 184, 255, 312, 383, 447, 507, 509, 510}
    holes = {27, 29, 89, 102, 198, 326, 417, 424, 432}
    assert len(support) == 27 and ones <= support and support.isdisjoint(holes)
    assert all((a & b).bit_count() & 1 for a, b in combinations(holes, 2))
    edges = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((1, 2), (0, 3)))
    counts = Counter()
    for g in gens:
        sites = {labels[x] for x in g}
        assert len(sites & holes) == 1
        picked = []
        for j, color in enumerate(colors):
            y, = sites & color
            picked.append(edges[j][int(y in ones)])
        triangle = set().union(*picked)
        assert len(triangle) == len(set(picked)) == 3
        missing, = set(range(4)) - triangle
        counts[missing] += 1
        # 3 times the rank-two resolution is the triangle Laplacian.
        for i, j in product(range(4), repeat=2):
            entry = sum((int(a == i) - int(b == i)) * (int(a == j) - int(b == j)) for a, b in picked)
            assert entry == (3 * int(i == j) - 1 if i in triangle and j in triangle else 0)
    active = {x for x in points if labels[x] in support}
    assert list(components(active)) == [active]
    saturated = [l for l in lines if l <= active]
    assert len(saturated) == 18 and LINE in saturated and sorted(counts.values()) == [90, 90, 90]
    _, pivots = _rref_fraction([[4 * int(i == j) - 1 for j in range(4)] for i in counts])
    assert len(pivots) == 3
    print("All-fractional W witness: support 27, all nonzero masses 2/3, 18 saturated trine lines, three independent normals.")


if __name__ == "__main__":
    source_gate()
    pts, all_lines, generators = geometry()
    line_geometry(pts, generators)
    characters_and_ranks(pts)
    extreme_patterns()
    strip_cases(pts, generators)
    projected_witness(pts, all_lines, generators)
    trine_witness(pts, all_lines, generators)
