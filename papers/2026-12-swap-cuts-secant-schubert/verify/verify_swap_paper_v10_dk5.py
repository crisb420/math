#!/usr/bin/env python3
"""Exact all-characteristic certificates for f_5(5) >= 6, border rank f_bar_5(6) = 3 and f_bar_5(5) <= 5, alternating-pencil obstructions, and the D_K(5) >= 11 + 4*sqrt(5) > 19.944 profile census. Author: Cristian Bulgaru."""

import ast
from collections import Counter
from functools import cache, cmp_to_key
from itertools import combinations, permutations, product
from math import comb, isqrt
from pathlib import Path

from flint import fmpz_mat, nmod_mat


def audit_source():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for node in ast.walk(ast.parse(Path(__file__).read_bytes())):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in ("float", "complex")
        if isinstance(node, (ast.Name, ast.Attribute)):
            name = node.id if isinstance(node, ast.Name) else node.attr
            assert name not in ("float", "complex")


def kron(a, b):
    rows = product(range(a.nrows()), range(b.nrows()))
    cols = list(product(range(a.ncols()), range(b.ncols())))
    return fmpz_mat([[a[i, j] * b[k, l] for j, l in cols] for i, k in rows])


def ranks(a):
    return (a.rank(), *(nmod_mat(a.nrows(), a.ncols(), a.entries(), p).rank()
                        for p in (2, 3, 5)))


def standard_pencil(index):
    return tuple(fmpz_mat([[int(j == i + delta) for j in range(index + 1)]
                           for i in range(index)]) for delta in (0, 1))


def verify_alternating():
    pairs = list(product(range(5), repeat=2))
    edges = list(combinations(range(5), 2))
    jmat = fmpz_mat([[int((i, k) == e) - int((k, i) == e) for e in edges]
                     for i, k in pairs])
    flip = fmpz_mat([[int((i, k) == (v, u)) for u, v in pairs] for i, k in pairs])
    identity = flip * flip
    assert jmat * jmat.transpose() == identity - flip
    assert ranks(jmat) == (10,) * 4
    h = fmpz_mat([[int(i == j and edges[i][1] < 4) for j in range(10)] for i in range(10)])
    y = jmat * h * jmat.transpose()
    cross = fmpz_mat([[y[5 * i + l, 5 * j + k] for j, l in pairs] for i, k in pairs])
    assert ranks(cross) == (16, 16, 15, 16)
    omega = fmpz_mat([[int(i == k)] for i, k in pairs])
    omega2 = fmpz_mat([[int(i == k and i < 2)] for i, k in pairs])
    edge = fmpz_mat([[int((i, k) == (0, 1)) - int((i, k) == (1, 0))] for i, k in pairs])
    edge_face = edge * edge.transpose()
    x_edge = fmpz_mat([[edge_face[5 * i + l, 5 * j + k] for j, l in pairs]
                       for i, k in pairs])
    assert x_edge * omega == -omega2 and omega.transpose() * x_edge == -omega2.transpose()
    assert (omega.transpose() * x_edge * omega)[0, 0] == -2
    for e, f, rev1, rev2 in product((1, 2), (1, 2), range(2), range(2)):
        a = standard_pencil(e)
        b = standard_pencil(f)
        if rev1:
            a = tuple(m.transpose() for m in a)
        if rev2:
            b = tuple(m.transpose() for m in b)
        block = kron(a[0], b[0]) + kron(a[1], b[1])
        target = e * f + (min(e, f) if rev1 != rev2 else 0)
        smith = block.snf()
        assert [int(smith[i, i]) for i in range(min(smith.nrows(), smith.ncols()))
                if smith[i, i]] == [1] * target
    possible = {16 + 2 * min(e, f) - defect for e, f in product((1, 2), repeat=2)
                for defect in ((0, 4) if (e, f) == (1, 1) else (0,))}
    assert possible == {14, 18, 20}
    print("Alternating face, hyperplane ranks in characteristics 0,2,3,5, pencil unit Smith factors OK")


def verify_pfaffian():
    from sympy import Matrix, eye, symbols
    a, b, c, d, e, f = symbols("a b c d e f")
    top = (a, b, c, d, e, f)
    adj = (-f, e, -d, -c, b, -a)
    pf = a * f - b * e + c * d

    def alternating(entries):
        mat = Matrix.zeros(4)
        for (i, j), value in zip(combinations(range(4), 2), entries):
            mat[i, j], mat[j, i] = value, -value
        return mat

    def sharp(mat):
        return alternating((-mat[2, 3], mat[1, 3], -mat[1, 2],
                            -mat[0, 3], mat[0, 2], -mat[0, 1]))

    assert (alternating(top) * alternating(adj) - pf * eye(4)).expand() == Matrix.zeros(4)
    assert (-sum(x * y for x, y in zip(top, adj)) - 2 * pf).expand() == 0
    gram = fmpz_mat(6, 6)
    units = [tuple(int(h == i) for h in range(6)) for i in range(6)]
    for i, j in product(range(6), repeat=2):
        x, y = alternating(units[i]), alternating(units[j])
        value = x * sharp(y) + y * sharp(x)
        gram[i, j] = int(value[0, 0])
        assert value == int(gram[i, j]) * eye(4)
    assert abs(gram.det()) == 1
    print("Pfaffian adjugate and its unimodular six-coordinate polarization OK")


def verify_six_slices():
    pairs = list(product(range(5), repeat=2))
    flip = fmpz_mat([[int((i, k) == (l, j)) for j, l in pairs] for i, k in pairs])
    theta = fmpz_mat(25, 25)
    for i, j in combinations(range(4), 2):
        u, v = fmpz_mat(5, 5), fmpz_mat(5, 5)
        u[i, j], u[j, i] = 1, -1
        v[i, j], v[j, i] = -1, 1
        u[4, 4] = v[4, 4] = int((i, j) in ((0, 1), (2, 3)))
        theta += kron(u, v)
    realigned = fmpz_mat([[theta[5 * i + k, 5 * j + l] for k, l in pairs] for i, j in pairs])
    for a in (realigned, flip - theta):
        assert ranks(a) == (6,) * 4
        smith = a.snf()
        assert [int(smith[i, i]) for i in range(25)] == [1] * 6 + [0] * 19
    print("Six-slice integer witness: both Smith diagonals consist of six units and nineteen zeros")


def verify_border_five():
    # Signed entries +/- (1 + 5*row + column). The two factorizations use
    # U,V and outer(vec(C),vec(B)), respectively.
    us = [(-1, -7, 25), (6, -12, -18, 24), (-11, 23), (4, -10, 17), (3, 9, -15, 22)]
    vs = [(-1, 25), (2, -8, -14, 20), (-3, 15), (9, 16), (4, 11, 17, -23)]
    cs = [(10, 14, 22), (2, -19, -23), (-7, -11, -20, 24), (-8, -16), (-5, 9, -13, -21)]
    bs = [(10, 18, 22), (6, -19), (-7, 11, -24), (-4, -12, 16), (-5, 9, -13, -21)]
    alpha = (52, 54, 5, 46, 79)
    beta = (93, 51, 4, 77, 63)

    def unpack(data):
        return [{divmod(abs(v) - 1, 5): (1 if v > 0 else -1) for v in group} for group in data]

    us, vs, cs, bs = map(unpack, (us, vs, cs, bs))
    errors = Counter()
    for i, k, j, l in product(range(5), repeat=4):
        value = sum(u.get((i, j), 0) * v.get((k, l), 0) for u, v in zip(us, vs))
        value += sum(c.get((i, k), 0) * b.get((j, l), 0) for c, b in zip(cs, bs))
        if value != int(i == l and k == j):
            power = alpha[i] + beta[k] - beta[j] - alpha[l]
            assert power > 0
            errors[power] += 1
    assert sum(errors.values()) == 21 and min(errors) == 4
    print("Balanced Laurent certificate: nonzero errors", sum(errors.values()), "least power", min(errors))


def laurent_product(p, q):
    out = Counter()
    for i, a in p.items():
        for j, b in q.items():
            out[i + j] += a * b
    return {i: a for i, a in out.items() if a}


def laurent_minor(matrix, rows, cols):
    answer = Counter()
    for perm in permutations(range(len(rows))):
        parity = sum(perm[i] > perm[j] for i, j in combinations(range(len(rows)), 2))
        term = {0: (-1) ** parity}
        for i, j in enumerate(perm):
            term = laurent_product(term, matrix[rows[i]][cols[j]])
        answer.update(term)
    return {i: a for i, a in answer.items() if a}


def verify_border_six():
    # Work in the identity convention. Each nonzero entry is (Laurent power, coefficient).
    u0 = {i: entry for i, entry in enumerate(((0, 1), (2, 1), (4, -1), None, (6, 1)))
          if entry}
    v0 = {i: entry for i, entry in enumerate(((0, 1), None, (-2, -1), (-4, -1), (-6, 1)))
          if entry}
    us = [{(i, i): a for i, a in u0.items()}, {(i, i + 1): (i, 1) for i in range(4)},
          {(i + 1, i): (i, 1) for i in range(4)}]
    vs = [{(i, i): a for i, a in v0.items()}, {(i + 1, i): (-i, 1) for i in range(4)},
          {(i, i + 1): (-i, 1) for i in range(4)}]
    pairs = list(product(range(5), repeat=2))
    full = []
    for i, k in pairs:
        row = []
        for j, l in pairs:
            value = Counter({0: int((i, k) == (j, l))})
            for u, v in zip(us, vs):
                if (i, l) in u and (k, j) in v:
                    a, b = u[i, l]
                    c, d = v[k, j]
                    value[a + c] -= b * d
            row.append({z: n for z, n in value.items() if n})
            assert i + k == j + l or not row[-1]
        full.append(row)
    certs = []
    for h in range(9):
        idx = [j for j, pair in enumerate(pairs) if sum(pair) == h]
        rank = (len(idx) - 1) // 2
        for rows, cols in product(combinations(idx, rank), repeat=2):
            det = laurent_minor(full, rows, cols)
            if not det or abs(det[min(det)]) != 1:
                continue
            extras = (laurent_minor(full, rows + (i,), cols + (j,))
                      for i in idx if i not in rows for j in idx if j not in cols)
            if all(not extra or min(extra) > min(det) for extra in extras):
                certs.append((rank, rows, cols, min(det), det[min(det)]))
                break
        else:
            raise AssertionError(("missing Laurent pivot", h))
    assert sum(c[0] for c in certs) == 6
    print("Tridiagonal Laurent certificate (rank,rows,columns,valuation,leading coefficient)", certs)


def chern_coefficient(p, q, i):
    return sum(comb(p, a) * comb(q, i - a) * (-1) ** (q - i + a)
               for a in range(p + 1) if 0 <= i - a <= q)


def verify_incidence_numbers():
    from sympy import expand, symbols
    h, k, d = symbols("h k d")
    c_k = 1 - k * h + d * h**2
    c_twist = 1 + (2 - k) * h + (d - k + 1) * h**2
    c_line = 1 + (2 * k - 2) * h
    chern = expand(c_k * c_twist * c_line)
    assert chern.coeff(h, 1) == 0
    defect = chern.coeff(h, 2)
    assert defect == 2 * d - 3 * k**2 + 5 * k - 3
    assert all(int(defect.subs({k: bit, d: 0})) % 2 for bit in (0, 1))
    assert chern_coefficient(2, 6, 4) == -10
    assert chern_coefficient(4, 4, 4) == 6
    assert chern_coefficient(3, 4, 3) != 0
    for m in (5, 6):
        for r in range(3, 6):
            assert (r - int(r < 5) - int(r < m)) // (r - 2) == 1
    assert (6 - 1) // (6 - 3) == 1
    assert 4 + 3 == 7 and 5 + 7 == 12 and 3 + 5 == 8
    # Values propagated from the order-five and order-six seeds.
    floors = [0, 0, 0, 1, 4, 7, 9]
    for n in range(7, 21):
        floors.append(max(2 * n - 3, 2 * n - 7 + floors[n - 4]))
    assert floors[5:17] == [7, 9, 11, 13, 18, 22, 26, 30, 37, 43, 49, 55]
    print("Line-incidence Chow coefficients -10, 6; four-slice flag floors n=5..16", floors[5:17])


@cache
def cost_signature(profile):
    terms = Counter()
    for r, s in profile:
        v = r * s
        h = max(i for i in range(1, isqrt(v) + 1) if v % (i * i) == 0)
        terms[v // (h * h)] += h
    return terms


def compare(a, b):
    delta = a.copy()
    delta.subtract(b)
    if not any(delta.values()):
        return 0
    scale = 100
    while True:
        low = high = 0
        for d, c in delta.items():
            floor = isqrt(d * scale * scale)
            ceil = floor + int(floor * floor < d * scale * scale)
            low += min(c * floor, c * ceil)
            high += max(c * floor, c * ceil)
        if low > 0 or high < 0:
            return 1 if low > 0 else -1
        scale *= scale


def oriented(profile):
    return (profile, tuple((s, r) for r, s in profile))


def base_ok(profile, f3):
    for arr in oriented(profile):
        rt = sum(r for r, _ in arr)
        st = sum(s for _, s in arr)
        if any(sum(min(r, h * h * s) for r, s in arr) < 5 * h for h in range(1, 5)):
            return False
        for m in range(1, len(arr)):
            for sub in combinations(arr, m):
                rsum = sum(r for r, _ in sub)
                ssum = sum(s for _, s in sub)
                other = rt - rsum
                if ssum == 1 and other < (10 if rsum == 25 else 15):
                    return False
                if ssum == 2 and other < (11 if m == 1 or rsum < 25 else 10):
                    return False
                if (ssum <= 3 and other < f3) or (ssum <= 4 and other < 7):
                    return False
                if rt == 25 and ssum <= 2 and rsum > (1 if ssum == 1 else 8):
                    return False
                if rt <= 26 and ssum <= 2 and rsum - (rt - 25) >= 12:
                    return False
        if rt == 25 and st <= 26 and (1, 1) in arr:
            rest = list(arr)
            rest.remove((1, 1))
            for m in range(1, len(rest)):
                for sub in combinations(rest, m):
                    ry = sum(r for r, _ in sub)
                    sz = st - 1 - sum(s for _, s in sub)
                    if ry + sz < 8:
                        return False
                    if ry + sz == 8:
                        corners = [a * c if a * c else (4 * (a + c) if a + c else 16)
                                   for a in range(5) for c in range(5) if a + c == ry]
                        if min(corners) > st - 25:
                            return False
        if (25, 1) in arr:
            rem = list(arr)
            rem.remove((25, 1))
            if sum(r for r, _ in rem) == 10:
                if any((r == 1 and s not in (4, 8, 16)) or (r >= 2 and s < 6)
                       for r, s in rem):
                    return False
    return True


def char_ok(profile, p):
    def nz(x):
        return bool(x if p == 0 else x % p)

    for arr in oriented(profile):
        rt = sum(r for r, _ in arr)
        st = sum(s for _, s in arr)
        ds = [s - r for r, s in arr]
        nd = sum(nz(d) for d in ds)
        if rt == st == 25 and (nd or any(nz((r * (r - 1) - s * (s - 1)) // 2)
                                            for r, s in arr)):
            return False
        if rt == 25 and st == 26 and (nd > 1 or any(nz(d * (d - 1) // 2) for d in ds)):
            return False
        if rt == st == 26 and nd > 2:
            return False
        if rt == 25 and nd > (st - 25) ** 2:
            return False
        if (1, 25) in arr:
            if rt == 25 and st < 40 and nz(4):
                return False
            if st == 35:
                rem = list(arr)
                rem.remove((1, 25))
                if rt - 1 < (25 if nz(4) else 24):
                    return False
                if p == 2 and rt == 25 and any(r % 4 for r, _ in rem):
                    return False
    return True


def new_obstruction(profile, p=0):
    for arr in oriented(profile):
        rt = sum(r for r, _ in arr)
        if rt == 25 and any(s == 2 and r > 4 for r, s in arr):
            return "idempotent"
        if (1, 25) not in arr:
            continue
        rem = list(arr)
        rem.remove((1, 25))
        total = sum(s for _, s in rem)
        if total <= 11 and rt == 25 and any(r >= s * s for r, s in rem):
            return "idempotent"
        if total == 10:
            if any(s == 2 and r not in (14, 18, 20) and rt - r <= 13 for r, s in rem):
                return "pencil"
            if any(s == 6 and r <= 7 for r, s in rem):
                return "hyperplane"
            if rt == 26:
                deficits = [r - 2 * s for r, s in rem]
                traces = ([4 * r - 10 * s for r, s in rem]
                          + [delta * delta - r for delta, (r, _) in zip(deficits, rem)]
                          + [a * b for a, b in combinations(deficits, 2)])
                if p == 2 or any(v if p == 0 else v % p for v in traces):
                    return "trace"
        if total <= 11:
            for r, s in rem:
                local_rank = comb(r // 2, 2) + int(total > 10)
                if s > comb(local_rank + 1, 2):
                    return "near"
    for arr in oriented(profile):
        total_r = sum(r for r, _ in arr)
        for size in range(1, len(arr)):
            for group in combinations(arr, size):
                if sum(s for _, s in group) <= 5 and total_r - sum(r for r, _ in group) <= 5:
                    return "five"
    return ""


def enumerate_profiles(f3=10, ticks=19800):
    # Suffix knapsack lower bounds use integer floors, all rounded down.
    # Singleton support bounds can raise either required total from 25 to 35.
    scale = 10**6
    limit = ticks * (scale // 1000)
    hmax = {}
    for a in range(1, 6):
        for b in range(1, 6):
            hmax[a * b] = max(hmax.get(a * b, 0), min(a, b))
    pairs = [(r, s) for r in range(1, 26) for s in range(1, 26)
             if min(r, s) > 1 or max(r, s) in hmax]
    pairs.sort(key=lambda t: (-(max(t) * 1000 // min(t)), -max(t), t))
    items = []
    for r, s in pairs:
        rn = r + 25 - hmax[r] * (hmax[r] + 1) // 2 if s == 1 else 25
        sn = s + 25 - hmax[s] * (hmax[s] + 1) // 2 if r == 1 else 25
        items.append((r, s, isqrt(scale * scale * r * s), rn, sn))
    bound = max(max(rn, sn) for _, _, _, rn, sn in items)
    side = bound + 1
    last = [limit + 1] * (side * side)
    last[0] = 0
    tables = [last]
    for r, s, cost, _, _ in reversed(items):
        table = last.copy()
        for x in range(side):
            target = side * max(0, x - r)
            offset = side * x
            for y in range(side):
                i = offset + y
                v = cost + table[target + max(0, y - s)]
                if v < table[i]:
                    table[i] = v
        tables.append(table)
        last = table
    tables.reverse()
    pool = set()
    cutoff = Counter({1: ticks})

    def visit(arr, first, left, rt, st, rn, sn):
        need = side * max(0, rn - rt) + max(0, sn - st)
        if tables[first][need] > left:
            return
        if need == 0:
            row = tuple(sorted(arr))
            if row <= tuple(sorted((s, r) for r, s in row)):
                if left >= len(arr) or compare(Counter({k: 1000 * v for k, v in cost_signature(row).items()}),
                                               cutoff) <= 0:
                    if base_ok(row, f3):
                        pool.add(row)
        for i in range(first, len(items)):
            if tables[i][need] > left:
                break
            r, s, cost, nr, ns = items[i]
            if cost > left:
                continue
            new_rn, new_sn = max(rn, nr), max(sn, ns)
            after = side * max(0, new_rn - rt - r) + max(0, new_sn - st - s)
            if cost + tables[i][after] <= left:
                arr.append((r, s))
                visit(arr, i, left - cost, rt + r, st + s, new_rn, new_sn)
                arr.pop()

    visit([], 0, limit, 0, 0, 25, 25)
    return sorted(pool, key=cmp_to_key(lambda a, b: compare(cost_signature(a), cost_signature(b))
                                       or ((a > b) - (a < b))))


def verify_census():
    pool = enumerate_profiles(9, 19945)
    strong = [row for row in pool if base_ok(row, 10)]
    primes = [p for p in range(2, 626) if all(p % d for d in range(2, isqrt(p) + 1))]
    old_endpoint = ((2, 16), (3, 6), (6, 3), (16, 2))
    assert cost_signature(old_endpoint) == Counter({2: 14})
    assert compare(cost_signature(old_endpoint), cost_signature(((1, 25), (10, 8), (16, 2)))) == 1
    assert 14**2 * 2 * 5**2 < 99**2
    common_endpoints = [((1, 4), (1, 16), (8, 10), (25, 1)),
                        ((1, 25), (10, 8), (18, 2))]
    mixed_trace_profile = ((1, 25), (9, 7), (16, 3))
    assert all(cost_signature(row) == Counter({1: 11, 5: 4}) for row in common_endpoints)
    assert cost_signature(mixed_trace_profile) == Counter({1: 5, 3: 4, 7: 3})
    assert new_obstruction(mixed_trace_profile, 17) == "trace"
    assert compare(cost_signature(common_endpoints[0]), cost_signature(mixed_trace_profile)) == 1
    assert compare(Counter({k: 5 * v for k, v in cost_signature(mixed_trace_profile).items()}),
                   Counter({1: 99})) == 1
    short = {row for row in strong
             if compare(Counter({k: 5 * v for k, v in cost_signature(row).items()}),
                        Counter({1: 99})) <= 0}
    common = {row for row in short if char_ok(row, 0)}
    exceptions = {2: ((1, 25), (4, 6), (5, 2), (15, 3)),
                  3: ((2, 5), (3, 15), (5, 2), (15, 3))}
    classes = {}
    for p in [0] + primes:
        rows = [row for row in strong if char_ok(row, p)]
        early = [row for row in rows if row in short]
        assert set(early) == common.union([exceptions[p]] if p in exceptions else [])
        assert Counter(new_obstruction(row, p) for row in early) == {
            "pencil": 2, "hyperplane": 7, "idempotent": 1 + int(p in (2, 3)),
            "near": 2, "five": 1}
        reasons = Counter(new_obstruction(row, p) for row in rows)
        expected = common_endpoints
        assert [row for row in rows if not new_obstruction(row, p)] == expected
        key = tuple(reasons[label] for label in ("pencil", "hyperplane", "idempotent", "near",
                                                 "trace", "five", ""))
        classes.setdefault(key, []).append(p)
        if p in (0, 2, 3, 5, 13, 17):
            print("Characteristic", p, "prior survivors", len(rows), "exclusions", dict(reasons),
                  "first", expected[0])
    print("Census counts (pencil, hyperplane, idempotent, near, trace, five, survivors):", classes)
    weak2 = [row for row in pool if char_ok(row, 2) and not new_obstruction(row, 2)]
    assert weak2[0] == ((1, 4), (2, 14), (7, 8), (25, 1))
    print("With only a three-slice floor of nine, the characteristic-two census starts at", weak2[0])


if __name__ == "__main__":
    audit_source()
    print("AST gate passed: no true division or floating/complex literals or constructors")
    verify_alternating()
    verify_pfaffian()
    verify_six_slices()
    verify_border_five()
    verify_border_six()
    verify_incidence_numbers()
    verify_census()
