#!/usr/bin/env python3
"""Exact zero-float rank, Laurent, pencil, and profile certificates for D_K(5) > 20 (char != 7)."""
import ast
import sys
from collections import Counter, defaultdict
from functools import cache, cmp_to_key
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt
from pathlib import Path

from flint import fmpz_mat, nmod_mat, nmod_poly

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


def round98_obstruction(profile, p):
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


def enumerate_profiles(f3, ticks):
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



def round99_obstruction(profile, p):
    for arr in oriented(profile):
        rt = sum(r for r, _ in arr)
        if any(s == 2 and r in (16, 17) and rt - r <= 11 for r, s in arr):
            return "two slices"
        if (1, 25) not in arr:
            continue
        rem = list(arr)
        rem.remove((1, 25))
        total = sum(s for _, s in rem)
        if total > 11:
            continue
        if any(s == 1 and r > 20 for r, s in rem):
            return "one alternating factor"
        if total == 10 and any(r % 2 and (p == 2 or s == 2) for r,s in rem):
            return "alternating parity"
        if total == 10 and any(s == 2 and r == 14 and rt - r <= 13 for r, s in rem):
            return "rank fourteen"
        for size in (1, 2):
            for sub in combinations(rem, size):
                if sum(s for _, s in sub) <= 2:
                    outside = rt - 1 - sum(r for r, _ in sub)
                    if outside < 13 - int(p == 2):
                        return "isotropic three-plane"
    return ""


def integer_partitions(n, first=1):
    if n == 0:
        yield ()
    for v in range(first, n + 1):
        for rest in integer_partitions(n - v, v):
            yield (v,) + rest


def jordan_data(n, m, lower=((), ())):
    """Unordered eigenvalues, with an empty partition on a missing side."""
    if n == m == 0:
        yield ()
        return
    for a, b in product(range(n + 1), range(m + 1)):
        if a + b == 0:
            continue
        for u, v in product(integer_partitions(a), integer_partitions(b)):
            if (u, v) < lower:
                continue
            for other in jordan_data(n - a, m - b, (u, v)):
                yield ((u, v),) + other


def verify_two_slices():
    controls = defaultdict(list)
    for data in jordan_data(5, 5):
        h = sum(min(a, b) for u, v in data for a in u for b in v)
        if h not in (8, 9):
            continue
        if any(sum(u) + len(v) > 6 or sum(v) + len(u) > 6
               or len(u) * len(v) >= 6 for u, v in data):
            continue
        def has_moving_plane(partitions):
            blocks = [u for u in partitions if u]
            for i, u in enumerate(blocks):
                if len(u) < 2:
                    continue
                for j, v in enumerate(blocks):
                    if i != j and (len(blocks) > 2 or sum(v) > 1 or sum(u) - len(u) >= 2):
                        return True
            return False
        for side in (0, 1):
            if (max(len(pair[1 - side]) for pair in data) <= 2
                    and has_moving_plane([pair[side] for pair in data])):
                break
        else:
            controls[h].append(data)
    assert controls[9] == []
    assert controls[8] == [(((1,), (1, 1, 1, 1)), ((1, 1, 1, 1), (1,)))]
    print("Regular two-slice Jordan tests: nullities 9 and 8 leave 0 and 1 types before the rank-one perturbation test")


def matrix_rank_profile(mat):
    return tuple([mat.rank()] + [nmod_mat(mat.nrows(), mat.ncols(), mat.entries(), p).rank()
                                 for p in (2, 3, 5, 7)])


def verify_face():
    pairs = list(product(range(5), repeat=2))
    edges = list(combinations(range(5), 2))
    jmat = fmpz_mat([[int((i, k) == e) - int((k, i) == e) for e in edges]
                     for i, k in pairs])
    flip = fmpz_mat([[int((i, k) == (l, j)) for j, l in pairs] for i, k in pairs])
    omega = fmpz_mat([[int(i == k)] for i, k in pairs])
    ident = flip * flip
    form = jmat * jmat.transpose()
    cross = fmpz_mat([[form[5*i+l, 5*j+k] for j, l in pairs] for i, k in pairs])
    assert form == ident - flip
    assert cross == ident - omega * omega.transpose()
    pairs3 = list(product(range(3), repeat=2))
    gram = fmpz_mat([[int(i == l and k == j) - int(i == k and j == l)
                      for j, l in pairs3] for i, k in pairs3])
    smith = gram.snf()
    assert [int(smith[i, i]) for i in range(9)] == [1] * 8 + [2]
    assert matrix_rank_profile(gram) == (9, 8, 9, 9, 9)
    for e, f in product((1, 2), repeat=2):
        def forms(index):
            mats = [fmpz_mat(5, 5), fmpz_mat(5, 5)]
            for d, mat in enumerate(mats):
                for i in range(index):
                    row, col = 2 + i + d, i
                    mat[row, col], mat[col, row] = 1, -1
            if index == 1:
                mats[0][1, 4], mats[0][4, 1] = 1, -1
            return mats
        for mat in forms(e) + forms(f):
            assert all(mat[a,b] == 0 for a,b in product((2,3,4), repeat=2))
    print("Alternating sign and isotropic flag: Gram Smith factors 1^8,2; residual floors 13,12,13,13,13 in characteristics 0,2,3,5,7")


def verify_border():
    shifts = (0, 2, 3, 4)
    us = ((0,1,-1,-1,1), (1,-1,1,-1,1), (-1,-1,-1,1,1), (1,0,-1,-1,0))
    vs = ((1,1,-1,-1,0), (-1,1,0,-1,0), (-1,0,1,-1,-1), (1,-1,0,0,1))
    cs = ((-1,0,1,-1,0), (1,-1,1,1,0), (1,0,1,1,1), (1,1,1,0,1), (0,1,0,1,1))
    bs = ((-1,1,1,-1,0), (1,-1,1,0,0), (1,1,0,1,1), (0,1,0,0,1), (-1,0,1,1,1))
    alpha, beta = (7,5,0,7,0), (4,6,5,1,0)
    errors = Counter()
    for i,k,j,l in product(range(5), repeat=4):
        value = sum(u[i]*v[k] for d,u,v in zip(shifts, us, vs)
                    if (j-i) % 5 == (k-l) % 5 == d)
        h = (i+k) % 5
        if h == (j+l) % 5:
            value += cs[h][i]*bs[h][l]
        error = value - int(i == l and k == j)
        if error:
            weight = alpha[i] + beta[k] - beta[j] - alpha[l]
            assert weight > 0
            errors[weight, error] += 1
    assert min(k[0] for k in errors) == 1
    print("Integral (4,5) border witness, (exponent, error):", sorted(errors.items()))


def verify_cyclic_obstruction():
    # A row is the exponent vector for u[i,d] v[h-i,d] divided by c[h,i] b[h,l].
    relation = ((1,0,3,-1),(1,2,0,-1),(1,2,1,-1),(1,2,3,2),
                (1,4,1,1),(1,4,3,-1),(3,2,0,-1),(3,2,3,1),
                (3,4,0,1),(3,4,3,-1),(4,0,1,1),(4,0,3,-1),
                (4,2,1,-1),(4,2,3,1),(1,0,0,1))
    powers = Counter()
    for h,i,l,w in relation:
        k,d = (h-i) % 5, (h-i-l) % 5
        for key in (("u",i,d),("v",k,d)):
            powers[key] += w
        for key in (("c",h,i),("b",h,l)):
            powers[key] -= w
    assert not any(powers.values())
    assert [(h,i,l,w) for h,i,l,w in relation if i == l] == [(1,0,0,1)]
    triples = {tuple(sorted((a*h+b) % 5 for h in (1,3,4)))
               for a in range(1,5) for b in range(5)}
    assert len(triples) == comb(5,3)
    print("Cyclic five-slice unit relation: 14 off-diagonal entries force a forbidden diagonal entry")


def cyclic_layouts():
    """Affine relabelings act on two multisets with independent translations."""
    for ds in combinations_with_replacement(range(5), 5):
        if ds[0]:
            continue
        for hs in combinations_with_replacement(range(5), 6):
            if hs[0] or max(len(set(ds)), len(set(hs))) < 5:
                continue
            orbit = ((tuple(sorted((a*d+b) % 5 for d in ds)),
                      tuple(sorted((a*h+c) % 5 for h in hs)))
                     for a,b,c in product(range(1,5),range(5),range(5)))
            if (ds,hs) == min(orbit):
                yield ds,hs


def emit_cyclic_search(p):
    """Emit 22 exact finite-domain satisfiability problems, one per layout."""
    if p not in (2,3,5,7):
        raise ValueError("Choose 2, 3, 5 or 7")
    w = (p-1).bit_length()
    def bv(n, bits):
        return f"(_ bv{n} {bits})"
    def nonzero(x):
        return f"(distinct {x} {bv(0,w)})"
    def require(formula):
        print(f"(assert {formula})")
    for ds,hs in cyclic_layouts():
        print("(reset)")
        print("(set-logic QF_BV)")
        for family, degrees in (("u",ds),("v",ds),("c",hs),("b",hs)):
            for idx in range(len(degrees)):
                prior = []
                for i in range(5):
                    x = f"{family}{idx}_{i}"
                    typ = "Bool" if p == 2 else f"(_ BitVec {w})"
                    print(f"(declare-const {x} {typ})")
                    if p != 2:
                        require(f"(bvult {x} {bv(p,w)})")
                        if family in ("u","c"):
                            # Normalize the first nonzero coefficient of each factor.
                            choices = prior + [f"(= {x} {bv(0,w)})",f"(= {x} {bv(1,w)})"]
                            require("(or " + " ".join(choices) + ")")
                            prior.append(nonzero(x))
        if p != 2 and len(set(ds)) == 5:
            zeros = [f"(= {family}{d}_{i} {bv(0,w)})" for family in ("u","v")
                     for d,i in product(range(5),repeat=2)]
            require("(or " + " ".join(zeros) + ")")
        for h,i,l in product(range(5), repeat=3):
            d,k = (h-i-l) % 5,(h-i) % 5
            terms = [(f"u{j}_{i}",f"v{j}_{k}") for j,a in enumerate(ds) if a == d]
            terms += [(f"c{j}_{i}",f"b{j}_{l}") for j,a in enumerate(hs) if a == h]
            if p == 2:
                values = [f"(and {a} {b})" for a,b in terms] + ["false","false"]
                rhs = "true" if i == l else "false"
                require("(= (xor " + " ".join(values) + f") {rhs})")
                continue
            support = [f"(and {nonzero(a)} {nonzero(b)})" for a,b in terms]
            if i == l:
                require("(or " + " ".join(support+["false"]) + ")")
            else:
                for j,v in enumerate(support):
                    other = support[:j]+support[j+1:]+["false"]
                    require(f"(=> {v} (or " + " ".join(other) + "))")
            bits = max(w+1,(len(terms)*(p-1)**2).bit_length())
            products = []
            for a,b in terms:
                ext = f"(_ zero_extend {bits-w})"
                products.append(f"(bvmul ({ext} {a}) ({ext} {b}))")
            full = "(bvadd " + " ".join(products + [bv(0,bits)]*2) + ")"
            require(f"(= (bvurem {full} {bv(p,bits)}) {bv(int(i==l),bits)})")
        print("(check-sat)")


def verify_finite_observability():
    polynomials = {2:(1,0,0,1,0), 3:(1,0,0,0,2),
                   5:(1,0,0,0,4), 7:(1,0,0,0,3)}
    counts = []
    for p, coeffs in polynomials.items():
        poly = nmod_poly([*coeffs,1],p)
        assert poly.factor()[1] == [(poly,1)]
        tested = 0
        # The companion has ones on its subdiagonal and last column -coeffs.
        for vector in product(range(p),repeat=5):
            if not any(vector):
                continue
            row = vector
            entries = []
            for _ in range(5):
                entries.extend(row)
                end = -sum(c*x for c,x in zip(coeffs,row)) % p
                row = (*row[1:],end)
            assert nmod_mat(5,5,entries,p).rank() == 5
            tested += 1
        assert tested == p**5-1
        counts.append((p,tested))
    print("Irreducible normalized moment controls (field, nonzero rows)",counts)


def verify_rank_drop_obstruction():
    edges = list(combinations(range(4), 2))
    identity = fmpz_mat([[int(i == j) for j in range(4)] for i in range(4)])

    def alternating(entries):
        mat = fmpz_mat(4, 4)
        for (i, j), value in zip(edges, entries):
            mat[i, j], mat[j, i] = value, -value
        return mat

    # Each entry in the polynomial identities has separate degree at most two.
    for entries in product(range(3), repeat=6):
        a, b, c, d, e, f = entries
        pf = a*f - b*e + c*d
        dual = (-f, e, -d, -c, b, -a)
        assert alternating(entries) * alternating(dual) == pf * identity
        assert -sum(x*y for x, y in zip(entries, dual)) == 2*pf

    assert 2*comb(5, 2) - 5**2 == -5
    strata = [(dim, a, c) for dim, a, c in product(range(4), range(2, 6), range(2, 6))
              if a+c >= 5 and dim+9-a-c >= 6 and (dim < 3 or min(a, c) > 2)]
    assert strata == [(2, 2, 3), (2, 3, 2), (3, 3, 3)]
    print("Exact (5,6): Pfaffian contraction 2 versus 1; plane Chern coefficient 5; rank-drop strata", strata)


def verify_commutator_and_growth():
    # The unobservable two-space occupies the first two coordinates.
    # This integer companion example has two repeated hidden roots in every field.
    tmat = fmpz_mat([[1,1,1,0,0], [0,1,0,1,0], [0,0,0,1,0],
                     [0,0,0,0,1], [0,0,0,0,0]])
    row = fmpz_mat([[0,0,1,0,0]])
    rows = []
    for _ in range(5):
        rows.append(row.entries())
        row = row * tmat
    obs = fmpz_mat(rows)
    assert matrix_rank_profile(obs) == (3,3,3,3,3)

    # Integral coefficient computations in the Chow ring for (3,5).
    assert sum((-1)**(5-4+i) * comb(3,i) * comb(5,4-i) for i in range(4)) == 0
    # On P^4 x Gr(2,5), take (a-b) times c_2(L)^3 s_4(E).
    top = Counter()
    for i, j in product(range(4), repeat=2):
        for k in range(5):
            for m, n in product(range(k+1), range(5-k)):
                coef = comb(3,i)*comb(3,j)*comb(k,m)*comb(4-k,n)*(-1)**(4-m-n)
                power = (6-i-j+4-m-n, i+m, j+n)
                h, a, b = power
                top[h,a+1,b] += coef
                top[h,a,b+1] -= coef
    assert top[4,4,3] == 0
    # Coefficient identities behind the general-order inequalities.
    # Interpolation checks exceed the degrees of the two polynomial variables.
    for n,t in product(range(8),repeat=2):
        assert (2*(n*n-2*n+2)+t*t-t-(3*n-8)*(1+t)
                == (n-t)*(2*n-t-7)+12)
        assert 10*(n*n-2*n+2)-(3*n-8)*(5+3*n) == n*n-11*n+60
        assert (4*t*t+n*n-5*n+4-(3*n-8)*(1+t)
                == 4*t*t-3*n*t+n*n+8*t-8*n+12)
        assert (36*n*n-45*n*n+25*n*n+120*n-200*n+300
                == 16*n*n-80*n+300)
    print("Observability control, two zero Chow coefficients, and general-order polynomials verified")


def signature_text(profile):
    return "+".join(str(c) if d == 1 else f"{c}*sqrt({d})"
                    for d, c in sorted(cost_signature(profile).items()))


def verify_census():
    primes = [p for p in range(2, 626) if all(p % d for d in range(2, isqrt(p)+1))]
    characteristics = [0] + primes
    pool = enumerate_profiles(9, 20250)
    assert len(pool) == 2907
    strong = {a for a in pool if base_ok(a, 10)}
    twenty = Counter({1:20})
    below = {a for a in pool if compare(cost_signature(a), twenty) <= 0}
    survivors = defaultdict(list)
    weak = {}
    counts = defaultdict(list)
    by_field = {}
    charless = {a: round98_obstruction(a, 0) for a in pool}
    field_free = {a: why for a, why in charless.items() if why and why != "trace"}
    # A characteristic can change a trace decision. Re-evaluating the entire
    # predicate also keeps the exclusion labels in their original order.
    labels_at_twenty = {}
    for p in characteristics:
        count = [0,0,0,0]
        rows = []
        prior_twenty = []
        for a in pool:
            if a in field_free or not char_ok(a, p):
                continue
            if round98_obstruction(a,p):
                continue
            if a in strong:
                count[0] += 1
                if a in below:
                    count[1] += 1
                    prior_twenty.append(a)
            if round99_obstruction(a,p):
                continue
            weak.setdefault(p,a)
            if a in strong:
                rows.append(a)
                count[2] += 1
                count[3] += int(a in below)
                survivors[a].append(p)
        by_field[p] = rows
        counts[tuple(count)].append(p)
        labels_at_twenty[p] = tuple(prior_twenty)
    first = ((1,25),(9,7),(17,3))
    first_two = ((1,25),(6,7),(7,2),(12,2))
    first_three = ((1,25),(10,7),(15,3))
    weak_first = ((1,25),(8,7),(18,3))
    exceptional = [((1,1),(1,1),(1,1),(4,18),(18,4)),
                   ((1,1),(2,2),(4,18),(18,4)), ((3,3),(4,18),(18,4))]
    assert set(weak.values()) == {weak_first}
    assert [a for a in by_field[7] if a in below] == exceptional
    first_by_prime = {2:first_two, 3:first_three, 7:exceptional[0]}
    assert all(by_field[p][0] == first_by_prime.get(p,first) for p in characteristics)
    assert all(a not in below for p, rows in by_field.items() if p != 7 for a in rows)
    assert len(survivors) == 68
    assert cost_signature(first) == Counter({1:5,7:3,51:1})
    assert cost_signature(first_two) == Counter({1:5,42:1,14:1,6:2})
    assert cost_signature(first_three) == Counter({1:5,70:1,5:3})
    assert cost_signature(weak_first) == Counter({1:5,14:2,6:3})
    assert all(compare(cost_signature(a),twenty) == 1 for a in (first,first_two,first_three))
    assert all(cost_signature(a) == Counter({1:3,2:12}) for a in exceptional)
    assert len(set.union(*(set(v) for v in labels_at_twenty.values()))) == 14
    assert by_field[7][3] == first
    print("Census through 81/4: weak base",len(pool),"strong base",len(strong))
    for group, chars in sorted(counts.items()):
        print("Counts (prev to cutoff, prev to 20, current to cutoff, current to 20)", group,
              "characteristics", chars if len(chars)<20 else "generic including 0")
    for p in (0,2,3,5,7):
        print("Characteristic",p,"first",by_field[p][0],"weak first",weak[p])
    for a in pool:
        if a in survivors:
            fields = survivors[a]
            print("Profile",a,"cost",signature_text(a),"chars",
                  "all" if len(fields) == len(characteristics) else fields)
    digest = sha256(repr([(a, survivors[a]) for a in pool if a in survivors]).encode()).hexdigest()
    assert digest == "36edbc80b5708d3034258603e2a5bbd81935055d74687537f9149080eba42a9d"
    print("Sorted profile certificate SHA-256",digest)


if __name__ == "__main__":
    audit_source()
    if len(sys.argv) > 1:
        if len(sys.argv) != 3 or sys.argv[1] != "--cyclic-smt":
            raise ValueError("Expected --cyclic-smt followed by a prime")
        emit_cyclic_search(int(sys.argv[2]))
        sys.exit(0)
    assert len(list(cyclic_layouts())) == 22
    verify_face()
    verify_two_slices()
    verify_border()
    verify_rank_drop_obstruction()
    verify_commutator_and_growth()
    verify_cyclic_obstruction()
    verify_finite_observability()
    verify_census()
    print("PASS")
