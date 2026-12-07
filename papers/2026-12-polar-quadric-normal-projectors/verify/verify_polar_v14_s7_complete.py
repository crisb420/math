"""Standalone exact certificate closing all residual seven-label matching orbits (888/888) and proving xi_C(Q^+(7,2)\\S_7) = 16. Author: Cristian Bulgaru."""

import ast
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd
from pathlib import Path

from flint import fmpz_mat


def source_gate():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text())))
    counts = (
        sum(isinstance(n, ast.Div) for n in nodes),
        sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes),
        sum(isinstance(n, ast.Call) and getattr(n.func, "id", getattr(n.func, "attr", ""))
            in {"float", "complex"} for n in nodes),
    )
    assert counts == (0, 0, 0)
    print("AST gate: ast.Div=0, float/complex literals=0, constructor calls=0")


def geometry():
    points = tuple(x for x in range(512) if x.bit_count() in (4, 8))
    spaces = {frozenset((0,))}
    for expected in (135, 1575, 2025, 270):
        larger = set()
        for space in spaces:
            for x in points:
                coset = {x ^ y for y in space}
                if x == min(coset) and all(y.bit_count() in (4, 8) for y in coset):
                    larger.add(space | coset)
        spaces = larger
        assert len(spaces) == expected
    return points, tuple(sorted((g - {0} for g in spaces), key=sorted))


def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n - 1):
        for a in range(max(p, default=-1) + 2):
            yield p + (a,)


def template(a, b):
    cells = {(a[i], b[j]) for i in range(6) for j in range(6) if i != j}
    rows, cols = sorted(set(a)), sorted(set(b))
    if 1 + len(cells) < 8:
        return None
    if any(sum(all((r, c) in cells for r in triple) for c in cols) >= 3
           for triple in combinations(rows, 3)):
        return None
    # The range of a fixed nonzero row or column difference identifies a plane.
    planes = []
    for r, s in combinations(rows, 2):
        planes.append({(k, c) for c in cols if (r, c) in cells and (s, c) in cells
                       for k in (r, s)})
    for c, d in combinations(cols, 2):
        planes.append({(r, k) for r in rows if (r, c) in cells and (r, d) in cells
                       for k in (c, d)})
    distinct = {frozenset((x, y)) for x, y in combinations(sorted(cells), 2)
                if x[0] == y[0] or x[1] == y[1]
                or ((x[0], y[1]) in cells and (y[0], x[1]) in cells)}
    for i, p in enumerate(planes):
        if not p:
            continue
        changed = True
        while changed:
            changed = False
            for j, q in enumerate(planes):
                if j != i and any(pair <= (p & q) for pair in distinct):
                    p.update(q)
                    q.clear()
                    changed = True
    return cells, distinct, [p for p in planes if p]


def physical_matchings(gens, dummy):
    # Physical hole labels are 0,...,6. The matching dummy is physically 7.
    # Interchange abstract label 'dummy' and 7 to choose its embedding.
    label = list(range(8))
    label[7], label[dummy] = label[dummy], label[7]
    ovoid = {511 ^ (1 << z): z for z in range(9)}
    rows = []
    for g in gens:
        o, = g & ovoid.keys()
        z = ovoid[o]
        if z >= 7:
            rows.append(None)
            continue
        matching = [(7, z)] + [tuple(i for i in range(7) if x & (1 << i))
                               for x in g if x.bit_count() == 4 and x & 384 == 384]
        pairs = tuple(sorted(tuple(sorted((label[u], label[v]))) for u, v in matching))
        assert len({i for pair in pairs for i in pair}) == 8
        rows.append(pairs)
    return rows


def matching_rows(gens, dummy):
    rows = []
    for pairs in physical_matchings(gens, dummy):
        if pairs is None:
            rows.append(None)
        else:
            partner = dict(pairs) | {v: u for u, v in pairs}
            rows.append("exception" if partner[0] == 1 else (partner[0] - 2, partner[1] - 2))
    assert rows.count(None) == 60 and rows.count("exception") == 30
    return rows


def canonical(p):
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in p)


def cases(dummy):
    ps = [p + (max(p) + 1,) for p in partitions(5)]
    perms = [p + (5,) for p in permutations(range(5)) if dummy == 7 or p[dummy - 2] == dummy - 2]
    unseen = {(a, b) for a in ps for b in ps}
    while unseen:
        a, b = min(unseen)
        orbit = set()
        for perm in perms:
            row = canonical(tuple(a[i] for i in perm))
            col = canonical(tuple(b[i] for i in perm))
            orbit.update(((row, col), (col, row)))
        assert orbit <= unseen
        unseen -= orbit
        yield a, b, len(orbit)


def trace_system(points, gens, tags, plane, distinct):
    holes = {511 ^ (1 << z) for z in range(7)}
    seen = {y: {t for g, t in zip(gens, tags) if y in g and t in plane}
            for y in points if y not in holes}
    alive = [y for y, incident in seen.items() if not any(pair <= incident for pair in distinct)]
    other = sorted({t for t in tags if t is not None and t not in plane}, key=str)
    matrix = [[int(y in g) for y in alive] + [int(t == h) for h in other] + [2 - int(t in plane)]
              for g, t in zip(gens, tags)]
    return matrix


def interval_contradiction(matrix):
    # Every unknown in this augmented system lies in [0,1].
    red, den, rank = fmpz_mat(matrix).rref()
    den = int(den)
    n = len(matrix[0]) - 1
    for i in range(rank):
        coeff = [int(red[i, j]) for j in range(n)]
        rhs = int(red[i, n])
        if rhs < sum(min(0, x) for x in coeff) or rhs > sum(max(0, x) for x in coeff):
            return True
    return False


def grid_sweep(points, gens, dummy):
    labels = matching_rows(gens, dummy)
    status = Counter()
    survivors = []
    for a, b, mult in cases(dummy):
        info = template(a, b)
        if info is None:
            status["count or grid"] += mult
            continue
        cells, distinct, planes = info
        tags = [t if t is None or t == "exception" else (a[t[0]], b[t[1]]) for t in labels]
        for plane in sorted(planes, key=len, reverse=True):
            if interval_contradiction(trace_system(points, gens, tags, plane, distinct)):
                status["plane trace"] += mult
                break
        else:
            status["unresolved"] += mult
            survivors.append((a, b, mult))
    return status, survivors


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def direction(vec):
    scale = gcd(*vec)
    if not scale:
        return ()
    if next(x for x in vec if x) < 0:
        scale = -scale
    return tuple(x // scale for x in vec)


class MatchingTable:
    def __init__(self, points, gens, mask, dummy):
        self.edges = [e for i, e in enumerate(combinations(range(7), 2)) if mask & (1 << i)]
        masks = [None if pairs is None else sum(1 << i for i, e in enumerate(self.edges) if e in pairs)
                 for pairs in physical_matchings(gens, dummy)]
        tags = sorted(set(masks) - {None})
        ids = {tag: i for i, tag in enumerate(tags)}
        self.vecs = [tuple((t >> i) & 1 for i in range(len(self.edges))) for t in tags]
        self.tag = [None if t is None else ids[t] for t in masks]
        self.planes = {frozenset(ids[t] for t in tags if t ^ (1 << i) in ids)
                       for i in range(len(self.edges))} - {frozenset()}
        holes = {511 ^ (1 << i) for i in range(7)}
        self.stars = [{t for g, t in zip(gens, self.tag) if x in g} for x in sorted(holes)]
        kept = sorted(set(points) - holes)
        self.seen = [{t for g, t in zip(gens, self.tag) if x in g and t is not None} for x in kept]
        pos = {x: j for j, x in enumerate(kept)}
        self.gens = [[pos[x] for x in g if x in pos] for g in gens]


def quotient(table, eqs):
    n = len(table.edges)
    if eqs:
        basis, dim = fmpz_mat(list(eqs)).nullspace()
        return [tuple(int(basis[i, j]) for j in range(dim)) for i in range(n)]
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def line_directions(vectors):
    x, *others = vectors
    return {d for y in others if (d := direction(difference(x, y)))}


def permitted_group(group, shapes):
    if len(group) == 1:
        return "single" in shapes
    labels = set().union(*group)
    if set.intersection(*(set(e) for e in group)):
        return len(group) <= shapes.get("star", 0)
    if len(group) == 2:
        return "matching" in shapes
    return len(group) == 3 and len(labels) == 3 and "triangle" in shapes


def gauge_directions(edge, shapes):
    forced = set()
    for anchor in range(8):
        tagged = defaultdict(set)
        for i, j in combinations([v for v in range(8) if v != anchor], 2):
            x = edge[tuple(sorted((anchor, i)))]
            y = edge[tuple(sorted((anchor, j)))]
            value = tuple(a - b - c for a, b, c in zip(edge[i, j], x, y))
            tagged[value].add((i, j))
        if any(not permitted_group(s, shapes) for s in tagged.values()):
            return None
        for (u, a), (v, b) in combinations(tagged.items(), 2):
            if not permitted_group(a | b, shapes):
                forced.add(direction(difference(u, v)))
    return forced


def root_closure(table, initial=(), branch=False, shapes=None):
    # All equations are rows in the original active-edge coefficient space.
    eqs = set(initial)
    while True:
        weights = quotient(table, eqs)
        dim = len(weights[0])
        if any(not any(v) for v in weights):
            return "inactive", eqs
        edge = {e: (0,) * dim for e in combinations(range(8), 2)}
        edge.update(zip(table.edges, weights))
        forbidden = {direction(v) for v in weights}
        if shapes:
            forced = gauge_directions(edge, shapes)
            if forced is None:
                return "support census", eqs
            forbidden.update(forced)
        for u, v in combinations(range(8), 2):
            differences = [difference(edge[tuple(sorted((u, j)))], edge[tuple(sorted((v, j)))])
                           for j in range(8) if j not in (u, v)]
            dirs = line_directions(differences)
            if not dirs:
                return "gauge", eqs
            if len(dirs) == 1:
                forbidden.update(dirs)
        coords = [tuple(sum(w[j] for bit, w in zip(row, weights) if bit) for j in range(dim))
                  for row in table.vecs]
        if len(set(coords)) <= 7:
            return "few", eqs
        for star in table.stars:
            dirs = line_directions([coords[i] for i in star])
            if not dirs:
                return "hole", eqs
            if len(dirs) == 1:
                forbidden.update(dirs)
        prev_size = len(eqs)
        representatives = {v: i for i, v in enumerate(coords)}
        endpoints = defaultdict(set)
        for x, i in representatives.items():
            directions = {}
            for y, j in representatives.items():
                if y == x:
                    continue
                d = direction(difference(x, y))
                if d in forbidden:
                    endpoints[d].update((i, j))
                if d in directions:
                    eqs.add(direction(difference(table.vecs[i], table.vecs[j])))
                directions[d] = j
        if len(eqs) != prev_size:
            continue
        affine = fmpz_mat([[1, *v] for v in coords])

        @lru_cache(maxsize=None)
        def hull(indices):
            if not indices:
                return indices
            kernel, nullity = fmpz_mat([[1, *coords[i]] for i in indices]).nullspace()
            test = affine * kernel
            return frozenset(i for i in range(len(coords)) if all(not test[i, j] for j in range(nullity)))

        @lru_cache(maxsize=None)
        def independent(indices):
            return any(direction(difference(coords[i], coords[j])) in forbidden
                       for i, j in combinations(indices, 2))

        plane_seeds = table.planes | {frozenset(s) for s in endpoints.values() if len(s) >= 3}
        planes = sorted({hull(p) for p in plane_seeds}, key=lambda p: (-len(p), sorted(p)))
        while True:
            meeting = next(((i, j) for i, j in combinations(range(len(planes)), 2)
                            if independent(planes[i] & planes[j])), None)
            if meeting is None:
                break
            i, j = meeting
            merged = hull(planes[i] | planes[j])
            planes = [p for k, p in enumerate(planes) if k not in meeting] + [merged]
        planes = [p for p in planes if not any(p < q for q in planes)]
        if any(len(p) == len(coords) for p in planes):
            return "plane", eqs
        zeros = []
        for seen in table.seen:
            z = hull(frozenset(seen))
            while True:
                new = hull(z.union(*(p for p in planes if not p <= z and independent(p & z))))
                if new == z:
                    break
                z = new
            zeros.append(z)
        for g, t in zip(table.gens, table.tag):
            common = frozenset.intersection(*(zeros[y] for y in g))
            if common and t is None:
                return "intact", eqs
            for j in common:
                if coords[j] != coords[t]:
                    eqs.add(direction(difference(table.vecs[j], table.vecs[t])))
            for p in planes:
                if sum(not p <= zeros[y] for y in g) < (2 if t is None else 1):
                    return "capacity", eqs
        if len(eqs) == prev_size:
            if branch:
                options = grid_alternatives(table, coords, forbidden)
                if options is not None:
                    return options, eqs
            return "unresolved", eqs


def grid_alternatives(table, coords, forbidden):
    examples = {x: j for j, x in enumerate(coords)}
    representatives = list(examples)
    shifts = defaultdict(dict)
    for i, x in enumerate(representatives):
        for j, y in enumerate(representatives):
            if i != j:
                shifts[difference(y, x)][i] = j
    available = [(d, ids, sum(1 << i for i in ids)) for d, ids in shifts.items() if len(ids) >= 3]
    best = None
    def subtract(i, j):
        return direction(difference(table.vecs[examples[representatives[i]]],
                                    table.vecs[examples[representatives[j]]]))
    for k, (d, origins, mask) in enumerate(available):
        for e, moved, other in available[k + 1:]:
            common = mask & other
            if common.bit_count() < 3:
                continue
            column_cost = sum(direction(w) not in forbidden for w in (d, e, difference(d, e)))
            if best is not None and column_cost >= len(best):
                continue
            sites = []
            while common:
                bit = common & -common
                sites.append(bit.bit_length() - 1)
                common ^= bit
            for i, j, h in combinations(sites, 3):
                pairs = ((i, j), (j, h), (i, h), (i, origins[i]), (i, moved[i]), (origins[i], moved[i]))
                options = {subtract(u, v) for u, v in pairs
                           if direction(difference(representatives[u], representatives[v])) not in forbidden}
                if best is None or len(options) < len(best):
                    best = sorted(options)
                    if len(best) <= 1:
                        return best
                if len(best) == column_cost:
                    break
    return best


def search(table, statistics, initial=(), limit=None, shapes=None):
    if limit is not None and statistics["nodes"] >= limit:
        return False
    statistics["nodes"] += 1
    result, eqs = root_closure(table, initial, branch=True, shapes=shapes)
    if isinstance(result, str):
        statistics[result] += 1
        return result != "unresolved"
    statistics["grid"] += 1
    return all(search(table, statistics, eqs | {option}, limit, shapes) for option in result)


def embedding_representatives(mask):
    edges = {e for i, e in enumerate(combinations(range(7), 2)) if mask & (1 << i)}
    images = [set() for _ in range(7)]
    for perm in permutations(range(7)):
        if all(tuple(sorted((perm[i], perm[j]))) in edges for i, j in edges):
            for i, j in enumerate(perm):
                images[i].add(j)
    return [7] + [i for i in range(7) if i == min(images[i])]


def two_star(points, gens):
    for dummy, expected in ((7, (377, 0)), (2, (373, 4))):
        counts, remaining = grid_sweep(points, gens, dummy)
        assert counts["count or grid"] == 2327 and sum(counts.values()) == 2704
        assert (counts["plane trace"], counts["unresolved"]) == expected
        for a, b, _ in remaining:
            assert len(set(zip(a, b))) < len(a)
        print(f"Orbit 1, dummy {dummy}: {counts['count or grid']} count/grid, "
              f"{counts['plane trace']} boxed trace, {counts['unresolved']} gauge.")
    assert root_closure(MatchingTable(points, gens, 2047, 0))[0] == "hole"


def certify_orbit(points, gens, number, mask, shapes=None):
    nodes = []
    for dummy in embedding_representatives(mask):
        statistics = Counter()
        assert search(MatchingTable(points, gens, mask, dummy), statistics, shapes=shapes)
        nodes.append((dummy, statistics["nodes"]))
    print(f"Orbit {number}, mask {mask}: all embedding classes excluded (abstract dummy, nodes) {nodes}")


def incidence_and_census(points, gens, masks):
    mats = physical_matchings(gens, 7)
    edges = list(combinations(range(8), 2))
    all_matrix = [[int(x in g) for x in points] for g in gens]
    intact = [r for r, m in zip(all_matrix, mats) if m is None]
    matching = [[int(m is not None and e in m) for e in edges] for m in mats]
    for j, (a, b) in enumerate(edges):
        x = (511 ^ (1 << a)) if b == 7 else (384 | (1 << a) | (1 << b))
        assert all(matching[i][j] == all_matrix[i][points.index(x)] for i in range(len(gens)))
    assert tuple(fmpz_mat(m).rank() for m in (all_matrix, intact, matching)) == (51, 30, 21)
    assert set(Counter(m for m in mats if m is not None).values()) == {2}
    for m in set(mats) - {None}:
        for h in range(8):
            ordinary = [e for e in m if h not in e]
            assert len(ordinary) == 3
            formal = Counter(tuple(sorted((h, i))) for i in range(8) if i != h)
            formal.update(ordinary)
            formal.subtract(tuple(sorted((h, i))) for e in ordinary for i in e)
            assert +formal == Counter(m) and not -formal
    print("Incidence ranks: all 51, intact 30, matching columns 21. All eight reanchoring identities verified.")

    def unlabelled(n):
        edges_n = set(combinations(range(n), 2))
        fixed_sum = 0
        for perm in permutations(range(n)):
            todo = edges_n.copy()
            cycles = 0
            while todo:
                e = next(iter(todo))
                while e in todo:
                    todo.remove(e)
                    e = tuple(sorted(perm[v] for v in e))
                cycles += 1
            fixed_sum += 1 << cycles
        return fixed_sum // factorial(n)

    assert (unlabelled(7), unlabelled(6)) == (1044, 156)
    labelled = sum((-1) ** k * comb(7, k) * (1 << comb(7 - k, 2)) for k in range(8))
    edge7 = list(combinations(range(7), 2))
    index = {e: i for i, e in enumerate(edge7)}
    checked = set()
    for mask in masks:
        absent = [e for i, e in enumerate(edge7) if not mask & (1 << i)]
        orbit = {sum(1 << index[tuple(sorted((perm[i], perm[j])))] for i, j in absent)
                 for perm in permutations(range(7))}
        assert checked.isdisjoint(orbit)
        checked |= orbit
    assert labelled == 1887284 and len(masks) == 14 and len(checked) == 1450
    assert labelled - len(checked) == 1885834 and 1044 - 156 - len(masks) == 874
    print("Earlier 874 orbits plus the 14 residual orbits: 888 orbits, 1887284 labelled supports.")


if __name__ == "__main__":
    source_gate()
    sites, generators = geometry()
    independent = ((2, 32767), (9, 375871), (13, 378879), (15, 393151), (18, 425983))
    first_shapes = ((6, 262143), (8, 375807), (11, 376831), (16, 393215))
    pair_shapes = ((21, 524287), (23, 1015807))
    last = 1048575
    all_masks = [2047, *(mask for _, mask in independent + first_shapes + pair_shapes), last, (1 << 21) - 1]
    incidence_and_census(sites, generators, all_masks)
    two_star(sites, generators)
    for orbit, edge_mask in independent:
        certify_orbit(sites, generators, orbit, edge_mask)
    last_shape = ((24, last),)
    for tranche, pending, shapes in (
        (first_shapes, first_shapes + pair_shapes + last_shape, {"single": 1, "star": 5, "matching": 1, "triangle": 1}),
        (pair_shapes, pair_shapes + last_shape, {"single": 1, "star": 2, "matching": 1}),
        (last_shape, last_shape, {"single": 1}),
    ):
        for _, mask in pending:
            missing = {e for i, e in enumerate(combinations(range(7), 2)) if not mask & (1 << i)}
            assert all(permitted_group(s, shapes) for k in range(1, len(missing) + 1)
                       for s in combinations(missing, k))
        for orbit, edge_mask in tranche:
            certify_orbit(sites, generators, orbit, edge_mask, shapes)
    print("All 13 independent residual orbits excluded. The complete support reduces to a proper one.")
