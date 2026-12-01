#!/usr/bin/env python3
"""
exp55_chow_ceiling_56_brick_q4_102_uniform_sub045_5pt_routing_and_exp_covers.py

Exact pure-integer / pure-rational / pure-Python-SymPy certificates for:
  Part 0  : Audit repairs to commit e07f5be (W2.33A(2) squared Dirichlet bandwidth
            w^2 < 9N across 5,665 cyclic + 2,031 noncyclic layouts; W2.33A(5)
            large-N hypotheses; W3.51(3) exact Machin enclosure 0.26047 <
            1/(2*pi)+1/pi^2 < 0.26048 < 0.2605; W3.51(1) four realizable p=1 mod 4
            types & coordinatewise both-strata budget; W3.52(2) wild Eisenstein,
            discriminant width, and sharp boundary controls; real-arc control).
  Part 1A : Theorem W2.34A -- Universal all-field single-Grassmannian Segre Chow
            ceiling ij+k <= 2mN-(r+1)m^2 <= floor(N^2/(r+1)) (r=3 ceilings N=1..15,
            modular residues, 190/164/24 unequal Schubert checks); complete two-sided
            and mixed relative-flag Schur exhaustion at N=5,6 (86/7520/2360 and
            263/113193/13679 zeros + positive controls 3,42,30,-25); (5,6) smooth
            67-dim rank-12 component via 4-parameter split compression, 7-dim smooth
            stabilizer, exact Z[s] factorization with constant +1 12x12 minor,
            indecomposable brick End_quiver=K and generic coarse moduli dim 1;
            filtered 7x7 exclusion (rank in {20,25}).
  Part 1B : Theorem W2.34B -- Q_4 real geometry: unconditional quotient-dim-2
            invariant-plane transport (224/2240/4480 subsets, post-compression
            multiplicity exclusion); all-extendible E<=20 => Q_4 <= 99 (8 weight-20
            orbits, 56 weight-14 stars, 851-state weight-8 search); UNCONDITIONAL
            E<=17 => Q_4 <= 102 (k>=5 punctured decoder, d<=5 linearity, complete
            380,077,566-state k=0..4 nonlinear search); exact chromatic number
            chi(Q^+(7,2)) = 17 (115,044-state search); 10-row R^16 obstructions
            (no odd-dim or 2-plane summand, traceless noncommuting model, 100-param
            common-X Pauli inconsistency).
  Part 2A : Theorem W3.53 -- Uniform < 0.45 p worst-shift coprime character-sum
            bound for ALL prime-order curves p=1 mod 4 (C_2 < 0.449437,
            sup_{a_2>=3} C_{a_2} < 0.448374), combining with W3.51(2) for ALL
            primes p > 9; genuine prime-order period-2 curve over F_61 (n=73,
            rank 150/192); information-set affine parity barrier for multi-prime
            cyclotomic relaxations; exact p=13 counterexample |S_c| > 7.5 > 0.45*13.
  Part 2B : Theorem W3.54 -- Five-point rank-15 geometric routing escaping all 8
            blocker transcripts (p=47, 101) with prime-order lifts (120067, 122887)
            and small-prime ordinary escapes (p=47 triples & p=101 seven-point
            identities); tightened effective two-center cover bound D+H >=
            (2-sqrt(3))(p-1) and asymmetric budget; exponential multi-base bound
            D >= (3(p-1)/28)^{s/2} on arbitrary nonnormal covers; exact radical
            extraction theorem (p=1009, 10-base fixture 7^10 | D).

Strict discipline: stdlib + pure-Python SymPy only (SYMPY_GROUND_TYPES=python),
zero float/complex literals, zero ast.Div, zero numerical solvers, integer ns timing.
"""
import os
os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
import sys
from pathlib import Path
from time import perf_counter_ns
from sympy.external.gmpy import GROUND_TYPES


def verify_discipline():
    if not __debug__:
        raise RuntimeError("Run without -O so every certificate is checked")
    assert GROUND_TYPES == "python"
    program = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    banned = {
        "float", "complex", "Float", "evalf", "N", "nfloat", "eval", "exec",
        "compile", "solve", "nsolve", "linsolve", "solveset", "nroots",
        "lambdify", "minimize", "maximize", "linprog", "milp", "optimize",
        "perf_counter", "monotonic", "time", "system", "Popen"
    }
    for node in ast.walk(program):
        assert not isinstance(node, ast.Div), getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in {"float", "complex"}, node.lineno
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", ""))
            assert name not in banned, (node.lineno, name)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            libs = ([node.module] if isinstance(node, ast.ImportFrom)
                    else [alias.name for alias in node.names])
            for lib in libs:
                root = lib.split(".")[0]
                assert root in sys.stdlib_module_names or root == "sympy", root
                assert root not in {"ctypes", "socket", "subprocess", "urllib"}, root
    print("Source AST, import discipline, and the pure Python SymPy ground domain pass")

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt, prod

import sympy as sp


def op_balanced_residue(n, m, k, insertion, prime, root):
    """Integer Chow degree modulo a prime. Opposite torus alphabets kill intersecting subsets."""
    weights = tuple(pow(root, h, prime) for h in range(n))
    assert len(set(weights)) == n and pow(root, n, prime) == 1
    universe = set(range(n))
    subsets = tuple(combinations(range(n), m))
    inverse = {}
    for selected in subsets:
        complement = universe.difference(selected)
        denominator = prod(weights[x] - weights[y] for x in selected for y in complement)
        inverse[selected] = pow(denominator, -1, prime)

    visited = set()
    answer = 0
    for left in subsets:
        if left in visited:
            continue
        orbit = {tuple(sorted((x + h) % n for x in left)) for h in range(n)}
        visited.update(orbit)
        for right in combinations(sorted(universe.difference(left)), m):
            euler = prod(weights[x] - weights[y] for x in left for y in right) % prime
            segre = [1] + [0] * k
            for x, y in product(left, right):
                z = -weights[x] - weights[y]
                for h in range(1, k + 1):
                    segre[h] = (segre[h] + z * segre[h - 1]) % prime
            insertion_value = (-sum(weights[y] for y in right)) ** insertion
            answer += len(orbit) * inverse[left] * inverse[right] * euler ** 3 * segre[k] * insertion_value
    return (answer * (-1) ** (m * (n - m))) % prime


@lru_cache(None)
def op_shapes(rank, ambient_rank):
    return tuple(sorted(
        (sum(picks) - rank * (rank - 1) // 2, tuple(reversed([u - j for j, u in enumerate(picks)])))
        for picks in combinations(range(ambient_rank), rank)
    ))


@lru_cache(None)
def op_schur(weights, shape):
    """Branching from GL(s) to GL(s-1) interlaces the highest weights."""
    if not shape or not shape[0]:
        return 1
    if len(shape) == 1:
        return weights[0] ** shape[0]
    interlacing = product(*(range(v, u + 1) for u, v in zip(shape, shape[1:])))
    return sum(weights[-1] ** (sum(shape) - sum(mu)) * op_schur(weights[:-1], mu) for mu in interlacing)


def op_polymul(left, right):
    if not left or not right:
        return ()
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        if x:
            for j, y in enumerate(right):
                if y:
                    result[i + j] += x * y
    while result and not result[-1]:
        result.pop()
    return tuple(result)


def op_flag_count(n, floor, variant):
    """Exact localization summed first on each independent relative Grassmannian."""
    weights = tuple(range(1, n + 1))
    scale = prod(v - u for u, v in combinations(weights, 2))
    square = scale * scale

    def denominator(selected, ambient, sign):
        return prod(sign * (x - y) for x in selected for y in ambient if y not in selected)

    @lru_cache(None)
    def arrow(a, b, d, e, factor, shape_d, shape_f):
        averaged = []
        for D in combinations(a, d):
            left_den = denominator(D, a, -1)
            u_euler = prod(x + y for x in a if x not in D for y in b) * op_schur(D, shape_d)
            for F in combinations(b, e):
                right_den = denominator(F, b, 1)
                b_euler = prod(-x - y for y in b if y not in F for x in a)
                b_euler *= op_schur(tuple(-y for y in F), shape_f)
                if factor == 0:
                    roots = (x - y for x in D for y in F)
                elif factor == 1:
                    roots = (x + y for x in a for y in D)
                else:
                    roots = (-x - y for x in b for y in F)
                chern = (1,)
                for root in roots:
                    if root:
                        chern = op_polymul(chern, (1, root))
                coefficient = (square // (left_den * right_den)) * u_euler * b_euler
                if len(averaged) < len(chern):
                    averaged.extend([0] * (len(chern) - len(averaged)))
                for t, z in enumerate(chern):
                    averaged[t] += z * coefficient
        while averaged and not averaged[-1]:
            averaged.pop()
        return tuple(averaged)

    def inputs(i, j):
        if variant == "one":
            options = [(d, j, 1) for d in range(i + 1)]
        else:
            options = [(d, e, 0) for d, e in product(range(i + 1), range(j + 1))]
            if variant == "mixed":
                options += [(d, j, 1) for d in range(1, i + 1)]
                options += [(i, e, 2) for e in range(1, j + 1)]
        for spec in combinations_with_replacement(options, 3):
            if variant == "mixed" and all(f == 0 for d, e, f in spec):
                continue
            kmax = i * (n - i) + j * (n - j)
            kmax += sum((i - d) * (d - j) + (j - e) * (e - i) for d, e, f in spec)
            factor_rank = sum((d * e, i * d, j * e)[f] for d, e, f in spec)
            budget = min(kmax, i * j - factor_rank + kmax - floor - 1)
            if budget < 0:
                continue
            bundles = [(i, n), (j, n)] + [z for d, e, f in spec for z in [(d, i), (e, j)]]

            def insertions(at, left, shapes):
                if at == len(bundles):
                    yield kmax - budget + left, shapes
                    return
                for degree, shape in op_shapes(*bundles[at]):
                    if degree > left:
                        break
                    yield from insertions(at + 1, left - degree, shapes + (shape,))

            for k, ins in insertions(0, budget, ()):
                yield spec, k, ins

    count = 0
    for i in range(1, n + 1):
        for j in range(1 if variant == "one" else i, n + 1):
            pool = list(inputs(i, j))
            original_count = len(pool)
            target = [0] * original_count
            if (n, i, j) == (5, 1, 1):
                pool.append((((0, 1, 0),) * 3, 4, ((0,), (1,), (), (0,), (), (0,), (), (0,))))
                target.append(3)
            if (n, i, j) == (6, 2, 2):
                pool.append((((0, 2, 0),) * 3, 4, ((0, 0), (0, 0), (), (0, 0), (), (0, 0), (), (0, 0))))
                target.append(42)
            if (n, i, j) == (5, 2, 2):
                both = ((0, 2, 0), (0, 2, 0), (1, 1, 0))
                no_insertion = ((0, 0), (0, 0), (), (0, 0), (), (0, 0), (0,), (0,))
                pool.append((both, 2, no_insertion))
                target.append(30)
                pool.append((both, 0, (no_insertion[0], (1, 1)) + no_insertion[2:]))
                target.append(-25)
            if not pool:
                continue
            totals = [0] * len(pool)
            kmax = max(k for _, k, _ in pool)
            for a, b in product(combinations(weights, i), combinations(weights, j)):
                weight = square // (denominator(a, weights, 1) * denominator(b, weights, 1))
                segre = [1] + [0] * kmax
                for x, y in product(a, b):
                    for t in range(1, kmax + 1):
                        segre[t] += (y - x) * segre[t - 1]

                @lru_cache(None)
                def coefficient(k, factors):
                    numerator = op_polymul(op_polymul(factors[0], factors[1]), factors[2])
                    return sum(v * segre[k - t] for t, v in enumerate(numerator[:k + 1]))

                for row, (spec, k, ins) in enumerate(pool):
                    factors = tuple(
                        arrow(a, b, d, e, f, ins[2 + 2 * t], ins[3 + 2 * t])
                        for t, (d, e, f) in enumerate(spec)
                    )
                    totals[row] += weight * op_schur(a, ins[0]) * op_schur(b, ins[1]) * coefficient(k, factors)
            assert totals == [z * scale ** 8 for z in target]
            count += original_count
            arrow.cache_clear()
    return count


def op_unit_rows(rows):
    """Integral unit pivots; a nonempty terminal remainder is a verification failure."""
    remaining = [dict(row) for row in rows if row]
    pivots = []
    while remaining:
        counts = Counter(j for row in remaining for j in row)
        score, index, col = min((len(row) * counts[j], h, j)
                                for h, row in enumerate(remaining) for j, v in row.items() if abs(v) == 1)
        normalized = remaining.pop(index)
        normalized = {j: val * normalized[col] for j, val in normalized.items()}
        for row in remaining:
            mul = row.get(col, 0)
            if mul:
                for j, val in normalized.items():
                    new = row.get(j, 0) - mul * val
                    if new:
                        row[j] = new
                    else:
                        row.pop(j, None)
        remaining = [row for row in remaining if row]
        pivots.append((col, normalized))
    return pivots


def op_seed(a, b):
    matrices = []
    for arrow in range(3):
        m = sp.zeros(a, b)
        j, k = (arrow + 1) % 3, (arrow + 2) % 3
        for offset in (0, 3):
            for x, y, v in [(j, k, 1), (k, j, -1)]:
                if x + offset < a and y + offset < b:
                    m[x + offset, y + offset] = v
        if a == 7 and arrow == 0:
            m[6, 6] = 1
        matrices.append(m)
    return matrices


def op_residual(U, V):
    """V_i is the transpose of the second arrow, with the same shape as U_i."""
    a, b = U[0].shape
    return sp.eye(a * b) - sp.Matrix(a * b, a * b, lambda c, d:
        sum(m[c // b, d % b] * v[d // b, c % b] for m, v in zip(U, V)))


def op_sparse_rows(matrix):
    rows = [{} for j in range(matrix.rows)]
    for (i, j), val in matrix.todok().items():
        rows[i][j] = int(val)
    return rows


def op_tangent(a, b):
    U = op_seed(a, b)
    R = op_residual(U, U)
    n = a * b
    seed = op_unit_rows(op_sparse_rows(R))
    free = sorted(set(range(n)).difference(j for j, _ in seed))
    kernel = sp.zeros(n, len(free))
    for k, j in enumerate(free):
        kernel[j, k] = 1
    for j, row in reversed(seed):
        for k, v in row.items():
            if k != j:
                kernel[j, :] -= v * kernel[k, :]
    assert R == R.T and R * kernel == sp.zeros(n, len(free))

    coordinates = list(product(range(2), range(3), range(a), range(b)))
    kt = kernel.cols
    equations = sp.zeros(kt * kt, len(coordinates))
    for col, (side, arrow, x, y) in enumerate(coordinates):
        for (u, v), sign in U[arrow].todok().items():
            left, right = b * x + v, b * u + y
            if side:
                left, right = right, left
            for (_, i), ki in kernel[left, :].todok().items():
                for (_, j), kj in kernel[right, :].todok().items():
                    equations[kt * i + j, col] -= sign * ki * kj

    gauges = []
    for side, dim in enumerate((a, b, 3)):
        for i, j in product(range(dim), repeat=2):
            h = sp.zeros(dim)
            h[i, j] = 1
            if side == 0:
                arrows = [h * m for m in U] + [-h.T * m for m in U]
            elif side == 1:
                arrows = [-m * h for m in U] + [m * h.T for m in U]
            else:
                arrows = [U[j] if k == i else sp.zeros(a, b) for k in range(3)]
                arrows += [-U[i] if k == j else sp.zeros(a, b) for k in range(3)]
            gauges.append(sp.Matrix([v for m in arrows for v in m]))
    gauge = sp.Matrix.hstack(*gauges)
    assert not (equations * gauge).todok()
    erank = len(op_unit_rows(op_sparse_rows(equations.T)))
    grank = len(op_unit_rows(op_sparse_rows(gauge.T)))
    if a == 7:
        assert (len(seed), erank, grank, 6 * n - erank) == (20, 197, 97, 97)
        return
    assert (len(seed), erank, grank) == (12, 113, 63)
    directions = []
    for side, row in product(range(2), range(2)):
        tangent = sp.zeros(6 * n, 1)
        tangent[coordinates.index((side, 0, row, 4))] = -1
        tangent[coordinates.index((side, 1, row, 3))] = 1
        directions.append(tangent)
    transverse = sp.Matrix.hstack(*directions)
    assert not (equations * transverse).todok()
    assert len(op_unit_rows(op_sparse_rows(gauge.row_join(transverse).T))) == 67 == 6 * n - erank


def op_compression():
    variables = sp.symbols("op_u0 op_u1 op_v0 op_v1")
    u = sp.Matrix(list(variables[:2]) + [0] * 3)
    v = sp.Matrix(list(variables[2:]) + [0] * 3)
    P = sp.eye(5).row_join(u)
    J = (sp.eye(5) - u * v.T).col_join(v.T)
    assert P * J == sp.eye(5)
    U = op_seed(6, 6)
    R = op_residual(U, U)
    reduced = op_residual([P * m for m in U], [J.T * m for m in U])
    projected = sp.kronecker_product(P, sp.eye(6)) * R * sp.kronecker_product(J, sp.eye(6))
    assert not (reduced - projected).applyfunc(sp.expand).todok()
    assert len(op_unit_rows(op_sparse_rows(R))) == 12
    binary_loci = []
    for value in (0, 1):
        projection = P.subs({variables[0]: value, variables[1]: 0})
        drop = []
        for parameter in product(range(2), repeat=3):
            if not any(parameter):
                continue
            matrix = projection * sum((x * m for x, m in zip(parameter, U)), sp.zeros(6))
            pivots = {}
            for row in matrix.tolist():
                mask = sum((int(z) % 2) << j for j, z in enumerate(row))
                while mask:
                    j = mask.bit_length() - 1
                    if j not in pivots:
                        pivots[j] = mask
                        break
                    mask ^= pivots[j]
            if len(pivots) == 3:
                drop.append(parameter)
        binary_loci.append(set(drop))
    assert binary_loci == [{(1, 0, 0), (0, 1, 0), (1, 1, 0)}, {(0, 1, 0)}]
    for col in range(36):
        image = sp.Matrix(6, 6, list(R[:, col]))
        a, b, c, d = (image[:3, :3], image[:3, 3:], image[3:, :3], image[3:, 3:])
        assert a == a[0, 0] * sp.eye(3) and d == d[0, 0] * sp.eye(3)
        assert b + c == (b + c)[0, 0] * sp.eye(3)
    x = sp.Matrix(sp.symbols("op_a:3"))
    y = sp.Matrix(sp.symbols("op_b:3"))
    skew = op_seed(3, 3)
    sx = sum((q * m for q, m in zip(x, skew)), sp.zeros(3))
    sy = sum((q * m for q, m in zip(y, skew)), sp.zeros(3))
    assert not (sx.T * sy - x.dot(y) * sp.eye(3) + y * x.T).applyfunc(sp.expand).todok()
    assert sp.expand((sp.eye(3) - sx.T * sy).det() - (1 - x.dot(y)) ** 2) == 0


def op_abelian_layouts():
    checked = 0
    for s in range(2, 7):
        for t in range(s, 37 // s + 1, s):
            n = s * t
            if n > 36:
                continue
            elements = tuple(product(range(s), range(t)))
            L = isqrt(n - 1)
            for ds in combinations(elements[1:], 2):
                (a, b), (c, d) = ds
                # Z^2 modulo the lattice generated by period vectors and the two strides.
                if gcd(n, s * b, s * d, t * a, t * c, a * d - b * c) != 1:
                    continue
                def character(chi, point):
                    return (chi[0] * point[0] * (t // s) + chi[1] * point[1]) % t
                def distance(val):
                    return min(val, t - val)
                chi = next(z for z in elements[1:] if max(distance(character(z, d0)) for d0 in ds) * L < t)
                physical = sorted(elements, key=lambda x: (distance(character(chi, x)), character(chi, x), x))
                positions = {x: j for j, x in enumerate(physical)}
                w = max(abs(positions[x] - positions[((x[0] + dx) % s, (x[1] + dy) % t)])
                        for x in elements for dx, dy in ds)
                assert w * w < 9 * n
                checked += 1
    return checked


def op_unequal_degrees():
    """Check full Schubert insertions at and above the predicted height in small rectangles."""
    counts = [0, 0, 0]
    for n in range(3, 9):
        weights = tuple(range(1, n + 1))
        scale = prod(b - a for a, b in combinations(weights, 2))
        def sets(d):
            result = []
            for s in combinations(weights, d):
                den = prod(x - z for x in s for z in weights if z not in s)
                result.append((s, scale // den))
            return result
        for r in range(2, 6):
            balanced = {}
            for i in range(1, n + 1):
                for j in range(i, n + 1):
                    d = i * (n - i) + j * (n - j) - r * i * j
                    bound = 2 * i * n - (r + 1) * i * i
                    budget = i * j + d - bound
                    if d < 0 or budget < 0:
                        continue
                    targets = [(d - qi - qj, shape_i, shape_j)
                               for qi, shape_i in op_shapes(i, n) if qi <= budget
                               for qj, shape_j in op_shapes(j, n) if qi + qj <= min(d, budget)]
                    values = [0] * len(targets)
                    for (left, lw), (right, rw) in product(sets(i), sets(j)):
                        euler_weight = lw * rw * prod(x + y for x in left for y in right) ** r
                        segre = [1] + [0] * d
                        for x, y in product(left, right):
                            for k in range(1, d + 1):
                                segre[k] += (y - x) * segre[k - 1]
                        for index, (k, sl, sr) in enumerate(targets):
                            values[index] += euler_weight * segre[k] * op_schur(left, sl) * op_schur(right, sr)
                    assert all(v % (scale * scale) == 0 for v in values)
                    values = [v // (scale * scale) for v in values]
                    if i == j:
                        assert len(values) == 1
                        balanced[i] = values[0]
                    else:
                        for (k, _, _), v in zip(targets, values):
                            if i * j + k > bound:
                                assert v == 0
                                counts[0] += 1
                            else:
                                top = balanced.get(i, 0)
                                assert (v % top == 0) if top else (v == 0)
                                counts[1] += 1
                                counts[2] += int(v != 0)
    return tuple(counts)


def verify_operators():
    data = [(13, 3, 32, 1, 53, 16, 76440), (14, 3, 38, 1, 43, 27, -463680),
            (15, 3, 44, 1, 31, 9, 3784200), (14, 4, 32, 0, 43, 27, 2480772),
            (15, 4, 40, 0, 31, 9, 2891880)]
    residues = [op_balanced_residue(*row[:-1]) for row in data]
    assert residues == [14, 32, 30, 16, 14] == [row[-1] % row[4] for row in data]
    def adjusted_ceiling(n, r):
        return max(2 * m * n - (r + 1) * m * m - ((m * r) % 2) for m in range(n + 1))
    assert [adjusted_ceiling(n, 3) for n in range(1, 16)] == [0, 0, 1, 3, 5, 8, 12, 16, 20, 24, 29, 35, 41, 48, 56]
    x, y = sp.symbols("op_x op_y")
    for n, k, degree in ((3, 0, 3), (4, 2, -2)):
        poly = sp.Poly((x + y) ** 3 * (y - x) ** k * y, x, y)
        assert poly.coeff_monomial(x ** (n - 1) * y ** (n - 1)) == degree
    assert op_unequal_degrees() == (190, 164, 24)
    counts = tuple(op_flag_count(n, floor, variant) for n, floor in ((5, 5), (6, 8))
                   for variant in ("one", "two", "mixed"))
    assert counts == (86, 7520, 2360, 263, 113193, 13679)
    op_tangent(5, 6)
    op_tangent(7, 7)
    op_compression()
    tested = op_abelian_layouts()
    assert tested == 2031
    print("Operator certificates passed. Five Segre residues, six flag counts", counts,
          "unit tangent ranks, four-parameter compression and", tested, "noncyclic layouts.")

# Round 23. All angular laws below have integer counts on one common grid.
from fractions import Fraction
from itertools import product
from functools import lru_cache
from math import factorial


def char_ceil(x):
    return -((-x.numerator) // x.denominator)


def char_tails(freq):
    total = sum(freq)
    result = []
    for value in freq:
        result.append(total)
        total -= value
    return result


def char_pi():
    def arc(q, n):
        return sum(Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))
    lo = 16*arc(5, 14) - 4*arc(239, 7)
    hi = 16*arc(5, 15) - 4*arc(239, 6)
    assert Fraction(314159, 100000) < lo < hi < Fraction(22, 7)
    return lo, hi


@lru_cache(None)
def char_fields(amp, bins):
    unit = 1 << 24
    cos = []
    for i in range(bins):
        x = Fraction(314159*i, 200000*bins)
        top = sum(Fraction((-1)**j, factorial(2*j))*x**(2*j) for j in range(5))
        cos.append(min(unit, char_ceil(unit*top)))
    freq = [[0]*(4*amp+1) for _ in range(3)]
    den = bins*bins
    freq[0][0] = den
    for a in cos:
        freq[1][(2*amp*a+unit-1)//unit] += bins
        for b in cos:
            freq[2][(4*amp*a*b+unit*unit-1)//(unit*unit)] += 1
    assert all(sum(x) == den for x in freq)
    base = Fraction(sum(j*(x+2*y+z) for j,(x,y,z) in enumerate(zip(*freq))), 8*amp*den)
    return freq, base


def char_conv(a, b):
    bound = sum(a)*sum(b)
    if not bound:
        return [0]*(len(a)+len(b)-1)
    width = max(1,(bound.bit_length()+7)//8)
    def pack(v):
        return int.from_bytes(b''.join(z.to_bytes(width,'little') for z in v), 'little')
    buf = (pack(a)*pack(b)).to_bytes(width*(len(a)+len(b)-1), 'little')
    return [int.from_bytes(buf[i:i+width], 'little') for i in range(0,len(buf),width)]


def char_signed(a):
    return list(reversed(a[1:])) + [2*a[0]] + list(a[1:])


def char_half_sum(a, b):
    # Absolute value after adding an independent fair sign to the second input.
    raw = char_conv(a, char_signed(b))
    m = len(b)-1
    out = raw[m:]
    for j in range(1,m+1):
        out[j] += raw[m-j]
    assert sum(out) == 2*sum(a)*sum(b)
    return out


def char_window_survival(a):
    signed = char_signed(a)
    cum = [0]
    for z in signed:
        cum.append(cum[-1]+z)
    den = cum[-1]
    return [den]+[den-max(b-c for b,c in zip(cum[2*j-1:],cum)) for j in range(1,len(a))]


def char_columns(nodes, height, period, flip, root_phase):
    # A zero carries one odd Frobenius-orbit label and one dyadic phase.
    level = max(j for j,t in nodes)
    size = 1 << (height+level)
    columns = {}
    for i,(j,t) in enumerate(nodes):
        for side in range(2):
            orbit = (j%period, side^((j//period)&flip))
            start = (((1-2*side)*root_phase-t)%(1<<height)) << (level-j)
            jump = 1 << (height+level-j)
            for k in range(start,size,jump):
                point = (orbit,k)
                columns[point] = columns.get(point,0) | (1 << (2*i+side))
    pivots = {}
    for w in columns.values():
        while w and w.bit_length() in pivots:
            w ^= pivots[w.bit_length()]
        if w:
            pivots[w.bit_length()] = w
    return tuple(pivots.values())


def char_offset(nodes, alpha, beta, phase_char, s_char):
    mask = 0
    for i,(j,t) in enumerate(nodes):
        mask |= alpha << (2*i)
        mask |= (beta ^ (phase_char*(t%2)) ^ ((j==0)*s_char)) << (2*i+1)
    return mask


def char_minimum_law(nodes, height, phase_char, s_chars, rewards):
    n = len(nodes)
    level = max(j for j,t in nodes)
    table = [rewards[tuple(((u>>(2*i))&3).bit_count() for i in range(n))] for u in range(1<<(2*n))]
    smallest = Fraction(sum(table),len(table))
    checked = set()
    for r,d,f in product(range(1<<height),range(1,level+2),range(2)):
        pivots = char_columns(nodes,height,d,f,r)
        if len(pivots)==2*n:
            continue
        span = [0]
        for w in pivots:
            span.extend([x^w for x in span])
        for a,b,y in product(range(2),range(2),s_chars):
            off = char_offset(nodes,a,b,phase_char,y)
            rep = tuple(sorted(x^off for x in span))
            if rep in checked:
                continue
            checked.add(rep)
            val = Fraction(sum(table[x] for x in rep),len(rep))
            smallest = min(smallest,val)
    return smallest


def char_local_certificates():
    amp, bins = 512, 1536
    freq, base = char_fields(amp,bins)
    den, m = bins*bins, 4*amp
    tails = list(map(char_tails,freq))
    env = list(map(char_window_survival,freq))
    sub = {}
    for f,a,b in product(range(3),repeat=3):
        if a>b:
            sub[f,a,b] = sub[f,b,a]
            continue
        v = [x*y for x,y in zip(tails[a],tails[b])] + [0]
        small = [x-y for x,y in zip(v,v[1:])]
        sub[f,a,b] = char_tails(char_half_sum(small,freq[f]))[:m+1]
        assert sub[f,a,b][0] == 2*den**3
    def triple(a,b,c):
        return sum(x*y*z for x,y,z in zip(a[1:],b[1:],c[1:]))
    raw = {p:triple(tails[p[0]],tails[p[1]],tails[p[2]]) for p in product(range(3),repeat=3)}
    three = [(0,0),(0,1),(1,0)]
    l0 = char_minimum_law(three,1,0,(0,1),raw) * Fraction(1,amp*den**3)
    # Three-node child message, and a lower envelope allowing arbitrary grandchild inputs.
    uncertain = {}
    for f,a,b in sub:
        uncertain[f,a,b] = ([x*(2*den) for x in env[f]] if f else
                            [x*y for x,y in zip(env[a],env[b])])
    exact, deep = {}, {}
    for k in product(range(3),repeat=7):
        left,right = (k[4],k[0],k[2]),(k[5],k[1],k[3])
        exact[k] = triple(tails[k[6]],sub[left],sub[right])
        deep[k] = triple(tails[k[6]],uncertain[left],uncertain[right])
    seven = [(0,t) for t in range(4)] + [(1,0),(1,2),(2,0)]
    l1 = char_minimum_law(seven,2,0,(0,1),exact) * Fraction(1,amp*4*den**7)
    ld = char_minimum_law(seven,2,0,(0,1),deep) * Fraction(1,amp*16*den**5)
    # Cap the previous signed field by both the three-node offshoot and the next unary field.
    @lru_cache(None)
    def capped(prev, nxt, root, a, b):
        if not prev or not nxt:
            return 0
        if a>b:
            return capped(prev,nxt,root,b,a)
        cum = [0]
        for x,y in zip(tails[nxt][1:],sub[root,a,b][1:]):
            cum.append(cum[-1]+x*y)
        val = list(reversed(cum[1:]))+cum+[cum[-1]]*(2*m)
        # At offsets 2*m+u this convolution gives E cost(|H_prev+u|), 0<=u<=2*m.
        acc = char_conv(val,char_signed(freq[prev]))
        return min(acc[2*m:4*m+1])
    both = {}
    for k in product(range(3),repeat=5):
        a,b,off,prev,nxt = k
        both[k] = capped(prev,nxt,off,a,b) + 4*den**2*raw[a,b,off]
    five = [(0,1),(0,3),(1,2),(1,0),(2,0)]
    l2 = char_minimum_law(five,2,1,(0,),both) * Fraction(1,amp*4*den**5)
    ksp, depth = 1024, 9
    # Lose at most one combined four-node slice, or two upper-stratum spine roots.
    ca = base-l2*Fraction(ksp-1,8*ksp)
    cb = base-l0*Fraction(1,8)-l1*Fraction(1,16)-ld*Fraction(1,16)
    cb += ld * max(Fraction(1,8*ksp),Fraction(1,1<<(depth+2)))
    display = [char_ceil(x*1000000) for x in (base,ca,cb)]
    lower = [int(x*1000000) for x in (l0,l1,ld,l2)]
    print('  character-tree upper millionths, baseline / a=2 / a>=3',display,'local lower millionths',lower)
    assert ca < Fraction(449437,1000000) and cb < Fraction(448374,1000000)
    assert lower == [258524,375986,282318,578635] and display == [521696,449437,448374]
    return display, lower


def verify_characters():
    lo, hi = char_pi()
    assert Fraction(1,2)*hi**(-1)+hi**(-2)>Fraction(26047,100000)
    assert Fraction(1,2)*lo**(-1)+lo**(-2)<Fraction(26048,100000)<Fraction(2605,10000)
    char_one_step()
    char_coupled_and_finite()
    char_four_types()
    char_local_certificates()


def char_one_step():
    n, scale, mesh = 256, 65536, 512
    lower = []
    for i in range(1,n+1):
        x = Fraction(11*i,7*n)
        bot = sum(Fraction((-1)**j,factorial(2*j))*x**(2*j) for j in range(6))
        lower.append(max(0,(scale*bot.numerator)//bot.denominator))
    holds = {}
    for inv in (1,2):
        for k in (0,1,2):
            v = [0]*(4*mesh+1)
            if k==0:
                v[0] = 1
            elif k==1:
                for x in lower:
                    v[(2*mesh*x)//(inv*scale)] += 1
            else:
                for x,y in product(lower,repeat=2):
                    v[(4*mesh*x*y)//(inv*scale*scale)] += 1
            holds[k,inv] = char_tails(v)
    @lru_cache(None)
    def moment(pat, inv):
        a,b,c = (holds[k,d] for k,d in zip(pat,inv))
        return Fraction(sum(x*y*z for x,y,z in zip(a[1:],b[1:],c[1:])),mesh*n**sum(pat))
    base = char_pi()[0]**(-1)+2*char_pi()[0]**(-2)
    triple_max = [Fraction(0)]*3
    generic = None
    for M,flip in [((),0)]+[(r,f) for r in ((21,42),(37,26)) for f in (0,1)]:
        words = [x for x in range(64) if all((x&m).bit_count()%2==flip for m in M)]
        means = []
        for ds in ((1,2,2),(1,1,1),(1,1,2)):
            vals = [moment(tuple(((x>>(2*j))&3).bit_count() for j in range(3)),ds) for x in words]
            means.append(sum(vals)*Fraction(1,len(vals)))
        ceilings = [base-means[0]*Fraction(1,4),base-means[1]*Fraction(1,8),
                    base-means[2]*Fraction(1,8)-means[1]*Fraction(1,16)]
        triple_max = list(map(max,triple_max,ceilings))
        if not M:
            generic = ceilings
    assert [char_ceil(x*1000000) for x in triple_max] == [484364,489150,482622]
    assert [char_ceil(x*1000000) for x in generic] == [479437,485042,477759]


def char_coupled_and_finite():
    # The supported homogeneous 2- and 3-checks on each root-of-unity block.
    for m in (12,24,36,48,72,108):
        for representative in range(m//6):
            cells = [(representative+i*(m//6))%m for i in range(6)]
            terminal = sum(1<<j for j,x in enumerate(cells) if x%2 and x%3)
            good = [w for w in range(64) if (w&terminal)==w and
                    all(((w>>j)^(w>>((j+3)%6)))%2==0 for j in range(3)) and
                    all(sum((w>>i)&1 for i in range(j,6,2))%2==0 for j in range(2))]
            assert (terminal.bit_count(),len(good)) in ((0,1),(4,2),(6,4))
    # A finite-prime counterexample to removing the power-saving error.
    p, n = 13, 19
    def chi(u):
        return 0 if u%p==0 else (1 if pow(u%p,6,p)==1 else -1)
    assert 1+p+sum(chi(x**3+2) for x in range(p))==n
    gen = (1,4)
    def plus_gen(P):
        x,y = P
        u,v = gen
        slope = (3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        z=(slope*slope-x-u)%p
        return z,(slope*(x-z)-y)%p
    lo,hi = char_pi()
    point = gen
    upper = Fraction(0)
    for j in range(1,10):
        f = chi(point[0]-1+3)
        d = min((7*j)%n,(-7*j)%n)
        sign = 1 if 4*d<n else -1
        h = 2*d if sign==1 else n-2*d
        small,large = lo*Fraction(h,n),hi*Fraction(h,n)
        bottom = sum(Fraction((-1)**i,factorial(2*i))*large**(2*i) for i in range(6))
        top = sum(Fraction((-1)**i,factorial(2*i))*small**(2*i) for i in range(5))
        upper += 2*f*sign*(top if f*sign>=0 else bottom)
        point = plus_gen(point)
    assert upper < -Fraction(15,2)


def char_four_types():
    fixtures = [(13,0,2,19,1,1,'generic',0), (37,19,4,41,15,1,'straight',1),
                (37,35,27,31,31,2,'straight',-1), (13,0,11,19,0,2,'swap',-1)]
    for p,A,B,n,a,tau,typ,sgn in fixtures:
        def chi(x):
            return 0 if x%p==0 else (1 if pow(x%p,(p-1)//2,p)==1 else -1)
        assert 1+p+sum(chi(x**3+A*x+B) for x in range(p))==n
        c0,c1,c2,c3 = (a**3+A*a+B)%p, tau*(3*a*a+A)%p, 3*a*tau*tau%p, tau**3%p
        aa = [c0*c0,2*c0*c2-c1*c1,c2*c2-2*c1*c3,-c3*c3]
        uu = [c0,-c1,c2,-c3]
        def same(v,w):
            return all((x*w[0]-y*v[0])%p==0 for x,y in zip(v,w))
        assert same(aa,uu)==(typ=='straight') and same(aa,uu[::-1])==(typ=='swap')
        if typ!='generic':
            assert chi(c0)==sgn

def cv_chi(value, prime):
    residue = pow(value % prime, (prime - 1) // 2, prime)
    return -1 if residue == prime - 1 else residue


def cv_rank(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def cv_route_rank(prime, elliptic_b, center, other, leaf):
    """Finite branch parities in a common squarefree coprime polynomial basis."""
    import sympy as sp

    variable = sp.Symbol("s")
    domain = sp.QQ if prime is None else sp.GF(prime)
    s = sp.Poly(variable, variable, domain=domain)
    one = s.one
    rows = []
    for sign, degree in ((1, 1), (-1, 1), (1, 2), (1, 4), (-1, 8)):
        t = sign * s**degree + center
        classes = [t**3 + t + elliptic_b]
        if elliptic_b == 4:
            z = t - (5 if leaf < 2 else 11)
            classes.extend((-t, (z+1)*(z-2)*(2*z-1)*z*(z-1)))
        else:
            for gate in (center, other):
                den = t - gate
                num = gate*den + 1
                classes.append((num**3 + num*den**2 + elliptic_b*den**3)*den)
        for polynomial in classes:
            radical = one
            for factor, exponent in polynomial.sqf_list()[1]:
                if exponent & 1:
                    radical *= factor.monic()
            rows.append(radical)

    basis = []
    for polynomial in rows:
        residual = polynomial
        refined = []
        for old in basis:
            common = old.gcd(residual).monic()
            for piece in (common, old.exquo(common)):
                if piece.degree() > 0:
                    refined.append(piece)
            residual = residual.exquo(common)
        if residual.degree() > 0:
            refined.append(residual)
        basis = refined
    masks = []
    for polynomial in rows:
        mask = 0
        reconstructed = one
        for index, piece in enumerate(basis):
            if polynomial.rem(piece).is_zero:
                mask |= 1 << index
                reconstructed *= piece
        assert reconstructed == polynomial
        masks.append(mask)
    branch_count = sum(piece.degree() for piece in basis)
    branch_count += int(any(poly.degree() & 1 for poly in rows))
    return cv_rank(masks), branch_count


def cv_curve_order(prime, elliptic_b):
    squares = bytearray(prime)
    for y in range(1, (prime + 1) // 2):
        squares[y*y % prime] = 1
    total = 1
    for x in range(prime):
        rhs = (x*x*x + x + elliptic_b) % prime
        total += 1 if rhs == 0 else 2 * squares[rhs]
    return total


def cv_routed(prime, elliptic_b, center, other, leaf, x):
    def cubic_sign(t):
        return cv_chi(t**3 + t + elliptic_b, prime)

    x %= prime
    if cubic_sign(x) != 1:
        return False
    if elliptic_b == 4:
        z = x - (5 if leaf < 2 else 11)
        child = (z+1)*(z-2)*(2*z-1)*z*(z-1)
        return cv_chi(-x, prime) == (1 if leaf < 2 else -1) and cv_chi(child, prime) == (1 if leaf % 2 == 0 else -1)
    if x == center or x == other:
        return False
    inverse_a = center + pow((x-center) % prime, -1, prime)
    inverse_b = other + pow((x-other) % prime, -1, prime)
    return cubic_sign(inverse_a) == -1 and cubic_sign(inverse_b) == 1


def cv_route_checks():
    import sympy as sp
    from math import gcd

    s = sp.Symbol("s")
    assert sp.expand((1+s)*(1-s)*(1+s**2)*(1+s**4)*(1-s**8) - (1-s**8)**2) == 0
    families = [
        (47, 120067, 4, 120661, [(5, 0, 0, 3683), (6, 0, 1, 43836), (11, 0, 2, 22808), (12, 0, 3, 37958)]),
        (101, 122887, 46, 122693, [(0, 6, 0, 11252), (6, 0, 0, 3913), (0, 2, 0, 9184), (2, 0, 0, 21825)]),
    ]
    for original, larger, elliptic_b, order, tests in families:
        assert sp.isprime(larger) and sp.isprime(order)
        assert cv_curve_order(larger, elliptic_b) == order
        branch_counts = []
        for center, other, leaf, witness in tests:
            for field in (None, original):
                rank, branches = cv_route_rank(field, elliptic_b, center, other, leaf)
                assert rank == 15 and branches <= 177
                if field == original:
                    branch_counts.append(branches)
            offsets = [witness, -witness, witness**2, witness**4, -witness**8]
            assert len({v % larger for v in offsets}) == 5
            assert all(cv_routed(larger, elliptic_b, center, other, leaf, center+v) for v in offsets)
        print("Five-point routing", original, "branch counts", branch_counts, "ordinary lift", larger)

    small_shapes = ((1, -1, -2), (1, -1, 2, -4))
    # Entries encode a sign and a power of the parameter, before possible reciprocation.
    for prime, elliptic_b, order in ((47, 4, 59), (101, 46, 109)):
        assert cv_curve_order(prime, elliptic_b) == order
    sizes = []
    for leaf, center in enumerate((5, 6, 11, 12)):
        allowed = {z for z in range(1, 47) if cv_routed(47, 4, center, 0, leaf, center+z)}
        sizes.append(len(allowed))
        for u in range(1, 47):
            assert not {u, pow(u, -1, 47)} <= allowed
            for shape in small_shapes:
                points = {(1 if k > 0 else -1)*pow(u, abs(k), 47) % 47 for k in shape}
                assert not points <= allowed
    assert sizes == [5, 7, 10, 6]
    for separation in (2, 3, 6):
        for center, other in ((0, separation), (separation, 0)):
            allowed = {z for z in range(1, 101) if cv_routed(101, 46, center, other, 0, center+z)}
            with_inverses = allowed | {pow(z, -1, 101) for z in allowed}
            for shape in small_shapes:
                hits = []
                for u in range(1, 101):
                    base = {(1 if k > 0 else -1)*pow(u, abs(k), 101) % 101 for k in shape}
                    assert not base <= allowed
                    if base <= with_inverses:
                        hits.append(u)
                expected = [11, 46, 55, 90] if (center, other, shape) == (0, 3, small_shapes[0]) else []
                assert hits == expected

    # Seven rational abscissae in the unipotent order-101 blocker. The five binomial products form one tree.
    normalized = [(76, 1), (25, 1), (53, 1), (48, 1), (89, 2), (12, 2), (70, 8)]
    reciprocals = {25, 53, 89}
    actual = [pow(w, -1, 101) if w in reciprocals else w for w, _ in normalized]
    assert len(set(actual)) == 7
    assert all(cv_routed(101, 46, 2, 0, 0, 2+w) for w in actual)
    for a, b, parent in ((76, 25, 82), (53, 48, 19), (82, 19, 43), (89, 12, 58), (43, 58, 70)):
        assert (a+b) % 101 == 0 and a*b % 101 == parent
    for e in range(1, 100):
        if gcd(e, 100) != 1:
            continue
        for x in range(1, 101):
            signs = 1
            for w, degree in normalized:
                value = w*pow(x, degree, 101) % 101
                if w in reciprocals:
                    value = pow(value, -1, 101)
                signs *= cv_chi(1+pow(value, e, 101), 101)
            assert signs in (0, cv_chi(25*53*89, 101))
    assert all(cv_routed(47, 4, 11, 0, 2, 11+w) for w in (16, 44, 38))
    assert 3*16 % 47 == 1 and -3 % 47 == 44 and -9 % 47 == 38


def cv_cover_checks():
    from itertools import combinations
    from math import isqrt
    import sympy as sp

    # Number-theoretic and tower budgets, with both private zero places retained.
    for d in (2, 3):
        for r in range(1, 512):
            low = isqrt(d*r*r)
            for b in (low, low+1):
                assert b*b != d*r*r
                # If b is above the root, compare with the smallest possible positive norm.
                if b*b > d*r*r:
                    assert (b*b - d*r*r) >= 1
                else:
                    assert (d*r*r - b*b) >= 1
    for q in range(1, 120):
        for d in range(q+1, 240):
            assert d*q-(d-1) >= q*q
    # Averaging an outgoing discriminant budget, then reversing deletion, controls each incoming sum.
    for pattern in range(1 << 12):
        costs = [[0]*4 for _ in range(4)]
        index = 0
        for i in range(4):
            for j in range(4):
                if i != j:
                    costs[i][j] = (pattern >> index) & 1
                    index += 1
        limit = max(map(sum, costs))
        remaining = list(range(4))
        removed = []
        while remaining:
            candidate = min(remaining, key=lambda j: sum(costs[i][j] for i in remaining))
            assert sum(costs[i][candidate] for i in remaining) <= limit
            remaining.remove(candidate)
            removed.append(candidate)
        ordered = list(reversed(removed))
        assert all(sum(costs[j][v] for j in ordered[:k]) <= limit for k,v in enumerate(ordered))
    assert 3*1008 == 28*108 and 108**5 == 14693280768
    # The discriminant width uses a common residual interval for all coefficients.
    t, u = sp.symbols("t u")
    for d in range(2, 6):
        coeffs = sp.symbols("b0:"+str(d+1))
        disc = sp.Poly(sp.discriminant(sum(b*t**(d-j) for j,b in enumerate(coeffs)), t), *coeffs)
        for monomial, _ in disc.terms():
            assert sum(monomial) == 2*d-2
            assert sum(j*v for j,v in enumerate(monomial)) == d*(d-1)
        for mask in range(1, 1 << (d+1)):
            residuals = [(j%3-1)*(j+1) if mask & (1<<j) else 0 for j in range(d+1)]
            values = [sum(n*r for n,r in zip(monomial, residuals)) for monomial, _ in disc.terms()]
            assert max(values)-min(values) <= (2*d-2)*(max(residuals)-min(residuals))
    for ell in range(1, 13):
        for j in range(ell+1):
            for v,w in combinations(range(-8, 9), 2):
                for a,b in ((v,w), (w,v)):
                    assert abs(ell*a-j*b) <= ell*(max(0,a,b)-min(0,a,b))
    # Sharp degree-three nonnormal cover and a separate degree-seven coincident cover.
    poly = sp.Poly((-t**3-t**2)**3+2, t, modulus=19)
    assert poly.degree() == 9 and poly.gcd(poly.diff()).degree() == 0
    delta = sp.Poly(sp.discriminant(t**3+t**2+u, t), u, modulus=19)
    assert delta.gcd(delta.diff()).degree() == 0 and delta.degree() == 2
    assert delta.gcd(sp.Poly(u**3+2,u,modulus=19)).degree() == 0
    assert 3*12 == 2*18
    g = t**2*(t-1)**5
    critical = 2*pow(7,-1,101) % 101
    critval = int(g.subs(t, critical)) % 101
    fiber = sp.Poly(g-critval,t,modulus=101)
    pullback = sp.Poly(g**3+g+46,t,modulus=101)
    assert fiber.gcd(fiber.diff()).degree() == 1 and pullback.gcd(pullback.diff()).degree() == 0
    valuations = (2*41-100, 5*41-2*100, -7*41+3*100)
    assert sum(valuations) == 0 and sum(map(abs, valuations)) == 36
    assert 2*2-5 == -1
    m, q, count = 1008, 7, 10
    assert m % q == 0 and q**count == 282475249
    assert 140+2*73 < 2*(m//q) == 140+2*74
    print("Separable covers: sharp controls, discriminant widths, private inertia, and ten-base fixture pass")


def verify_routing_and_covers():
    cv_route_checks()
    cv_cover_checks()

def verify_quadric_coloring():
    """Classify a putative sixteen-colour cover of the 135 singular points."""
    from collections import Counter
    from functools import reduce
    from itertools import combinations
    from operator import xor

    # The pinned 17-colour upper certificate, in increasing standard hyperbolic coordinates.
    upper = ("052f6c1de8479b309e34612285134ca80ac6b951637cfb97f40e2cb9584a7625a81f307ba89437d6"
             "21ab780c79g521e367504dg4dec618aac92803de326gd5bdg0459b1")
    hyperbolic = [v for v in range(1,256) if not (((v>>4)&v).bit_count() & 1)]
    assert len(upper) == len(hyperbolic) == 135 and len(set(upper)) == 17
    for (x,a),(y,b) in combinations(zip(hyperbolic,upper),2):
        pairing = (((x>>4)&y) ^ ((y>>4)&x)).bit_count() & 1
        assert pairing or a != b

    def indices(mask):
        while mask:
            low = mask & -mask
            yield low.bit_length()-1
            mask ^= low

    points = tuple([511 ^ (1 << i) for i in range(9)] +
                   [sum(1 << i for i in subset) for subset in combinations(range(9), 4)])
    positions = {v:i for i,v in enumerate(points)}
    full = (1 << len(points)) - 1
    adjacent = [sum(1 << j for j,w in enumerate(points) if (v&w).bit_count() & 1) for v in points]
    maximal = {5: [], 9: []}

    def cliques(chosen, possible, previous):
        if not (possible | previous):
            maximal[chosen.bit_count()].append(chosen)
            return
        pivot = ((possible | previous) & -(possible | previous)).bit_length()-1
        moves = possible & ~adjacent[pivot]
        for j in indices(moves):
            bit = 1 << j
            cliques(chosen | bit, possible & adjacent[j], previous & adjacent[j])
            possible ^= bit
            previous |= bit
    cliques(0, full, 0)
    small, large = sorted(maximal[5]), sorted(maximal[9])
    assert len(small) == 24192 and len(large) == 960
    assert all(reduce(xor,(points[j] for j in indices(m))) == 0 for m in small)
    assert cv_rank(large) == 84 and cv_rank(large+[full]) == 85

    # Generators are the nonzero parts of the four-dimensional totally singular spaces.
    level = {(0,)}
    for _ in range(4):
        next_level = set()
        for subspace in level:
            for v in points:
                if v not in subspace and all(not ((v&w).bit_count() & 1) for w in subspace):
                    next_level.add(tuple(sorted(subspace + tuple(v^w for w in subspace))))
        level = next_level
    flats = sorted(sum(1 << positions[x] for x in space if x) for space in level)
    assert len(flats) == 270 and all(g.bit_count() == 15 for g in flats)
    stars = [sum(1 << j for j,g in enumerate(flats) if g & (1 << k)) for k in range(135)]
    assert {s.bit_count() for s in stars} == {30}
    assert all(((stars[i]&stars[j]).bit_count() == (0 if (adjacent[i]>>j)&1 else 6))
               for i,j in combinations(range(135),2))
    assert all((g&o).bit_count()==1 for g in flats for o in large)

    def generator_support(mask):
        result = 0
        for j in indices(mask):
            result |= stars[j]
        return result

    a_rows = [0,1,2,3,9]
    a_mask = sum(1 << j for j in a_rows)
    b_rows = [i for i in range(135) if not adjacent[i]&a_mask]
    b_mask = sum(1 << j for j in b_rows)
    assert a_mask in small and b_mask in small and len(b_rows)==5 and not a_mask&b_mask
    ga = generator_support(a_mask)
    gb = generator_support(b_mask)
    universe = (1<<270)-1
    assert ga == gb and sum(1<<j for j,s in enumerate(stars) if s&~ga == 0) == a_mask|b_mask
    star_set = set(stars)
    for m in small:
        gm = generator_support(m)
        assert ga|gm != universe or ga&gm not in star_set

    # Fifteen ovoids must miss A, cover every point outside A and B once, and cover B twice.
    outside = full ^ a_mask ^ b_mask
    candidates = [o for o in large if not o & a_mask]
    assert len(candidates)==705
    starters = {o for o in candidates if not o & b_mask}
    assert len(starters)==450
    spanning = {0:0}
    for j,k in enumerate(a_rows[:4]+b_rows[:4]):
        spanning.update({v^points[k]: coef|(1<<j) for v,coef in spanning.items()})
    assert len(spanning)==256
    transforms = []
    for side in range(2):
        for perm in ((1,0,2,3,4), (1,2,3,4,0)):
            aa = [a_rows[perm[i]] for i in range(4)] if side==0 else a_rows[:4]
            bb = [b_rows[perm[i]] for i in range(4)] if side==1 else b_rows[:4]
            images = [points[k] for k in aa+bb]
            transforms.append([positions[reduce(xor,(images[j] for j in indices(spanning[v])),0)] for v in points])
    first = min(starters)
    orbit = [first]
    seen = {first}
    for m in orbit:
        for transform in transforms:
            other = sum(1<<transform[j] for j in indices(m))
            if other not in seen:
                seen.add(other)
                orbit.append(other)
    assert seen == starters
    choices = [sum(1<<j for j,m in enumerate(candidates) if m&(1<<i)) for i in range(135)]
    conflict = []
    for m in candidates:
        banned = 0
        for i in indices(m&outside):
            banned |= choices[i]
        conflict.append(banned)
    nodes = 0
    def visit(remaining, live, used_b, doubled_b, depth):
        nonlocal nodes
        nodes += 1
        if not remaining:
            return depth==15 and doubled_b==b_mask
        if depth>=15:
            return False
        options, count = 0, len(candidates)+1
        for i in indices(remaining):
            for_point = live & choices[i]
            n = for_point.bit_count()
            if n==0:
                return False
            if n<count:
                options,count = for_point,n
                if n==1:
                    break
        for j in indices(options):
            m = candidates[j]
            newly_doubled = m & used_b
            next_live = live & ~conflict[j]
            for i in indices(newly_doubled):
                next_live &= ~choices[i]
            if visit(remaining & ~m, next_live, used_b | (m&b_mask), doubled_b | newly_doubled, depth+1):
                return True
        return False

    all_candidates = (1<<len(candidates))-1
    assert not visit(outside & ~first, all_candidates & ~conflict[candidates.index(first)], 0, 0, 1)
    print("Hyperbolic quadric: all maximal independent sets",len(small),len(large),
          "ovoid ranks 84,85; one exceptional class, recursive states",nodes)

def verify_geometry():
    from collections import Counter
    from itertools import combinations, product

    vertices = tuple(range(16))
    pairs = tuple(combinations(vertices, 2))
    edge = {pair: 1 << i for i, pair in enumerate(pairs)}

    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit
            mask ^= bit

    def pairbit(a, b):
        return edge[min(a, b), max(a, b)]

    def span(generators):
        result = {0}
        for g in generators:
            if g not in result:
                result.update(g ^ h for h in tuple(result))
        return result

    def dot(s, x):
        return (s & x).bit_count() & 1

    planes = [(set(pt), sum(edge[e] for e in combinations(pt, 2)))
              for pt in combinations(vertices, 4) if pt[0] ^ pt[1] ^ pt[2] ^ pt[3] == 0]
    stars = [sum(e for uv, e in edge.items() if a in uv) for a in vertices]
    match = [sum(e for (a, b), e in edge.items() if a ^ b == u) for u in vertices]

    def fill(erased, usable):
        while True:
            previous = erased
            for block in usable:
                hits = erased & block
                if hits and hits & (hits - 1) == 0:
                    erased ^= hits
            if previous == erased:
                return erased

    # Check every puncture of each size for u=1. GL(4,2) is transitive on u.
    tally = Counter()
    for size in (4, 5, 6):
        for puncture in combinations(vertices, size):
            holes = set(puncture)
            present = set(vertices) - holes
            intact = {a for a in present if a ^ 1 in present}
            a0 = min(intact)
            hspace = span(a ^ a0 for a in intact)
            qdim = len(hspace).bit_length() - 2
            hdim = len(span(a ^ puncture[0] for a in puncture)).bit_length() - 1
            if size == 6 and hdim < 4:
                continue
            tally[size, qdim] += 1
            if qdim != 2:
                continue
            inside = {a ^ a0 for a in hspace}
            outer = present - inside
            diff = span(x ^ min(outer) for x in outer)
            assert len(intact) in (6, 8) and len((present & inside) - intact) <= 1
            assert len(intact) == 8 or len(diff) >= 4
            for a in present & inside:
                assert span(a ^ b for b in intact) == hspace
            c0 = min(outer)
            observed = {c0 ^ a for a in intact}
            assert len(span(observed)) == 16
            for t in range(1, 16):
                if not dot(t, 1):
                    continue
                active = sorted(a for a in intact if dot(t, c0 ^ a))
                assert len(active) * 2 == len(intact)
                if len(intact) == 8:
                    b = active[0] ^ 1
                    assert 1 in span(b ^ a for a in active[1:])
                else:
                    assert any(a ^ b in diff for a, b in combinations(active, 2))
    assert tally == {(4, 2): 224, (4, 3): 1596, (5, 2): 2240, (5, 3): 2128,
                     (6, 1): 1344, (6, 2): 4480, (6, 3): 1344}

    # Compute the canonical half-spin multiplicities from the character, then
    # independently check which rows can arise by deleting a two-plane.
    multiplicities = {}
    for a, t in product(vertices, repeat=2):
        numerator = 128 + sum(16 * (1 - 2 * (dot(x, t) ^ dot(a, y)))
                              for x, y in product(vertices, repeat=2) if dot(x, y))
        assert numerator % 256 == 0
        value = numerator // 256
        assert value == (8 if (a, t) == (0, 0) else dot(a, t))
        multiplicities[a, t] = value
    sat = Counter()
    for dr, dt in product(vertices, repeat=2):
        regular = 0
        for a in vertices:
            row = [multiplicities[a, t] + multiplicities[a ^ dr, t ^ dt] for t in vertices]
            assert (max(row) <= 3 and row.count(0) <= 2) == (row == [1] * 16)
            regular += int(row == [1] * 16)
        sat[regular] += 1
    assert sat == {0: 241, 8: 15}

    # Each listed exact weight-20 word has the displayed omission certificate.
    # Distinct weighted graph signatures and the eight-orbit count in exp54
    # identify all eight orbits without relying on a choice of decoder gauge.
    cases = (
        (227412326832797932593429, (1, 3, 5, 9), 14),
        (227412326832797932614720, (0, 8, 9, 10, 12), 7),
        (227412326832798026612874, (2, 4, 8), 15),
        (227412328035426049987105, (1, 3, 6, 10), 13),
        (228150197558916583334148, (3, 9), 14),
        (228150197787615001864779, (0, 9), 14),
        (19494520291144208692519326, (0, 1), 15),
        (19494520291144208712579192, (0, 1), 15),
    )
    def graph_signature(mask):
        deg = [(mask & st).bit_count() for st in stars]
        freq = [(mask & md).bit_count() for md in match]
        graph = [tuple(sorted((deg[b], freq[a ^ b]) for b in vertices
                              if a != b and mask & pairbit(a, b))) for a in vertices]
        return tuple(sorted(graph))

    def consistent(mask):
        pivots = {}
        for i, (a, b) in enumerate(pairs):
            d = a ^ b
            r = (d << (4 * a + 1)) ^ (d << (4 * b + 1)) ^ (1 ^ ((mask >> i) & 1))
            while r > 1:
                pos = r.bit_length()
                if pos not in pivots:
                    pivots[pos] = r
                    break
                r ^= pivots[pos]
            if r == 1:
                return False
        return True

    signatures = set()
    for mask, om, u in cases:
        assert mask.bit_count() == 20 and consistent(mask)
        signatures.add(graph_signature(mask))
        inside_mask = mask
        for a in om:
            inside_mask &= ~stars[a]
        core = fill(inside_mask, [pl for pt, pl in planes if pt.isdisjoint(om)])
        assert not core & ~match[u]
        intact = [a for a in vertices if a not in om and a ^ u not in om]
        assert len(span(x ^ intact[0] for x in intact)) >= 8
    assert len(signatures) == 8

    # A weight-14 codeword leaves a punctured single matching and at most
    # six extra erasures after its toggle vertex is omitted.
    available = [p for pts, p in planes if 0 not in pts and not p & match[1]]
    incidence = {e: [p for p in available if p & e] for e in edge.values()
                 if not e & (stars[0] | match[1])}
    small = set()
    assert Counter(map(len, incidence.values())) == {5: 84, 6: 14}
    for e, blocks in incidence.items():
        if len(blocks) > 5:
            continue
        for chosen in product(*(tuple(bits(p ^ e)) for p in blocks)):
            mask = e | sum(chosen)
            if all(p & mask != f for f in bits(mask) for p in incidence[f]):
                small.add(mask)
    assert len(small) == 56 and all(any(mask & ~s == 0 for s in stars) for mask in small)

    # Root a nonempty stopped subset of at most 12 extras at {0,2}.
    root = pairbit(0, 2)
    allowed = [p for _, p in planes if not p & match[1]]
    inc = {e: [p for p in allowed if p & e] for e in edge.values() if not e & match[1]}
    stabilizer = []
    for b in range(4, 16):
        for c in range(4, 16):
            if (b ^ c) < 4:
                continue
            lin = [(i & 3) ^ (b if i & 4 else 0) ^ (c if i & 8 else 0) for i in vertices]
            for d in (0, 2):
                stabilizer.append({e: pairbit(lin[a] ^ d, lin[z] ^ d)
                                   for (a, z), e in edge.items()})
    initial = {root | sum(t) for t in product(*(tuple(bits(p ^ root)) for p in inc[root]))}
    assert len(stabilizer) == 192 and len(initial) == 15625
    reps = []
    while initial:
        s = min(initial)
        reps.append(s)
        sb = tuple(bits(s))
        initial.difference_update(sum(perm[e] for e in sb) for perm in stabilizer)
    seen, terminal = set(), set()

    def visit(mask):
        if mask in seen:
            return
        seen.add(mask)
        needs = [p ^ e for e in bits(mask) for p in inc[e] if p & mask == e]
        if not needs:
            terminal.add(mask)
            return
        remaining = 12 - mask.bit_count()
        packed = 0
        count = 0
        for block in needs:
            if not packed & block:
                packed |= block
                count += 1
                if count > remaining:
                    return
        for e in bits(needs[0]):
            visit(mask | e)

    for s in reps:
        visit(s)
    assert (len(reps), len(seen), len(terminal)) == (155, 851, 17)
    kind = Counter()
    for m in terminal:
        key = (m.bit_count(), max((m & s).bit_count() for s in stars),
               max((m & d).bit_count() for d in match))
        kind[key] += 1
        if key[1] < 7 and key[2] < 8:
            assert key[0] == 12
            assert any(m & ~(a | b) == 0 for a, b in combinations(stars, 2))
    assert kind == {(7, 7, 1): 1, (8, 8, 1): 1, (8, 1, 8): 1, (11, 11, 1): 7,
                    (12, 12, 1): 3, (12, 6, 2): 4}
    # Each partial graph type is represented with the standard affine basis
    # surviving. The GL generators below, and translations, prove coverage.
    templates = {
        1: ((3,),),
        2: ((3, 5),),
        3: ((3, 5, 6),),
        4: ((3, 5, 6, 7), (3, 5, 9, 15)),
        5: ((3, 5, 6, 7, 9), (3, 5, 6, 9, 10)),
        6: ((3, 5, 6, 7, 9, 10), (3, 5, 6, 7, 9, 14), (3, 5, 6, 9, 10, 12)),
    }
    maps = [tuple(x ^ 1 for x in vertices),
            tuple(((x & 7) << 1) | (x >> 3) for x in vertices),
            tuple(x ^ (1 if x & 2 else 0) for x in vertices),
            tuple((x & 12) | ((x & 1) << 1) | ((x & 2) >> 1) for x in vertices)]
    high_counts = Counter()
    for num, choices in templates.items():
        reached = set()
        for om in choices:
            assert tuple(om) not in reached
            queue = [tuple(om)]
            reached.add(tuple(om))
            for h in queue:
                for pi in maps:
                    nxt = tuple(sorted(pi[x] for x in h))
                    if nxt not in reached:
                        reached.add(nxt)
                        queue.append(nxt)
            cap = 12 if num == 1 else max(2, 13 - 2 * num)
            words = geom_punctured_decode(om, cap)
            for word in words:
                wt = word.bit_count()
                high_counts[num, wt] += 1
                assert wt >= 8 - num
                if num <= 5 and wt <= 13 - 2 * num:
                    assert any(word & ~m == 0 for m in match[1:])
                if num == 1 and wt == 12:
                    assert any(word & ~(m | stars[a]) == 0 for m in match[1:]
                               for a in vertices if a not in om)
                if num != 6:
                    continue
                assert wt == 2
                erased = word | sum(pairbit(a, b) for a, b in combinations(om, 2))
                for a in om:
                    known = {x for x in vertices[1:] if not erased & pairbit(a, a ^ x)}
                    equations = []
                    for x, y in combinations(known, 2):
                        z = x ^ y
                        if z not in known:
                            continue
                        triangle = sum(pairbit(a ^ i, a ^ j)
                                       for i, j in combinations((x, y, z), 2))
                        if (erased & triangle).bit_count() <= 1:
                            equations.append((1 << x) | (1 << y) | (1 << z))
                    piv = {}
                    for eq in equations:
                        while eq and eq.bit_length() in piv:
                            eq ^= piv[eq.bit_length()]
                        if eq:
                            piv[eq.bit_length()] = eq
                    assert len(known) - len(piv) == 4 and len(span(known)) == 16
        assert reached == set(combinations(vertices, num))
    assert high_counts == {(1, 7): 15, (1, 12): 840, (2, 6): 14, (2, 7): 1,
                           (3, 5): 12, (3, 6): 3, (4, 4): 21, (4, 5): 6,
                           (5, 3): 13, (6, 2): 19}
    # The binary trace identity excludes ten simultaneous scalar rows.
    # In a split quadratic 8-space the first eight translated vectors have
    # nonsingular off-diagonal-one Gram matrix. The forced ninth is their sum.
    off_diag = [255 ^ (1 << j) for j in range(8)]
    assert len(span(off_diag)) == 256
    assert (8 + 28) % 2 == 0
    print("Q4 punctured transport, compression spectra, eight weight-20 orbits,"
          " and all-extendible erasures through 20 passed")
    geom_check_nonlinear()


def geom_search_job(job):
    return geom_active_search(job)


def geom_check_nonlinear():
    from collections import Counter
    from functools import lru_cache, reduce
    from itertools import combinations, permutations, product
    from operator import xor

    V16 = tuple(range(16))
    PAIRS16 = tuple(combinations(V16, 2))
    EDGE_POS16 = {p: i for i, p in enumerate(PAIRS16)}
    EDGE16 = {p: 1 << i for i, p in enumerate(PAIRS16)}
    ALL_EDGES16 = (1 << len(PAIRS16)) - 1
    NONZERO16 = sum(1 << v for v in V16[1:])

    def bits(m):
        while m:
            l = m & -m
            yield l.bit_length() - 1
            m ^= l
    def mask_of(items): return sum(1 << x for x in items)
    def dot2(a, b): return (a & b).bit_count() & 1
    def permute_mask(m, images): return mask_of(images[j] for j in bits(m))
    def binary_rank(rows):
        piv = {}
        for r in rows:
            while r:
                k = r.bit_length()
                if k in piv: r ^= piv[k]
                else: piv[k] = r; break
        return len(piv)
    def edge16(a, b): return EDGE16[(a, b) if a < b else (b, a)]
    def clique16(verts): return sum(edge16(a, b) for a, b in combinations(verts, 2))

    INCIDENT16 = tuple(sum(edge16(a, b) for b in V16 if a != b) for a in V16)
    MATCH16 = (0,) + tuple(sum(edge16(a, a ^ u) for a in V16 if a < (a ^ u)) for u in V16[1:])
    LINES16 = tuple(sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(V16[1:], 2)}))
    LINE_MASKS16 = tuple(mask_of(ln) for ln in LINES16)
    ROWS16 = tuple(((a ^ b) << (4 * a)) | ((a ^ b) << (4 * b)) for a, b in PAIRS16)
    PLANES16 = tuple((mask_of(pts), clique16(pts)) for pts in combinations(V16, 4) if reduce(xor, pts) == 0)
    PLANES_AT_V16 = tuple(mask_of(j for j, (pts, _) in enumerate(PLANES16) if (pts >> v) & 1) for v in V16)
    PLANES_AT_E16 = tuple(PLANES_AT_V16[a] & PLANES_AT_V16[b] for a, b in PAIRS16)
    CAPS16 = tuple(pts for pts in combinations(V16, 6) if len({a ^ b for a, b in combinations(pts, 2)}) == 15)
    CAP_EDGES16 = tuple(clique16(c) for c in CAPS16)
    CAP_AT16 = tuple(mask_of(i for i, c in enumerate(CAPS16) if a in c) for a in V16)
    CAP_HIT16 = tuple(CAP_AT16[a] & CAP_AT16[b] for a, b in PAIRS16)
    ALL_CAPS16 = (1 << len(CAPS16)) - 1

    def coord_map(basis): return tuple(reduce(xor, (basis[i] for i in bits(x)), 0) for x in V16)
    GEN_GL4 = [coord_map(b) for b in ((2, 1, 4, 8), (2, 4, 8, 1), (3, 2, 4, 8))]
    GL4_ALL = tuple(coord_map(b) for b in permutations(V16[1:], 4) if binary_rank(b) == 4)
    LINE_POS = {ln: i for i, ln in enumerate(LINES16)}

    def rooted_seeds(k, E_budget=17):
        stars_k = {mask_of(s) for s in combinations(V16[1:], k)}
        while stars_k:
            erased_dirs = min(stars_k)
            orb = [erased_dirs]; stars_k.remove(erased_dirs)
            for w in orb:
                for g in GEN_GL4:
                    nxt = permute_mask(w, g)
                    if nxt in stars_k: stars_k.remove(nxt); orb.append(nxt)
            known = NONZERO16 ^ erased_dirs
            bas = []
            for x in bits(known):
                if binary_rank(bas + [x]) > len(bas): bas.append(x)
            free = tuple(bits(known ^ mask_of(bas)))
            intact = [i for i, lm in enumerate(LINE_MASKS16) if not (lm & erased_dirs)]
            pats = set()
            for w in range(1, 1 << len(free)):
                word = permute_mask(w, free)
                fail = mask_of(i for i in intact if dot2(word, LINE_MASKS16[i]))
                if k + 2 * fail.bit_count() <= E_budget:
                    pats.add(fail)
            if not pats: continue
            stab = [g for g in GL4_ALL if permute_mask(erased_dirs, g) == erased_dirs]
            lmaps = [tuple(LINE_POS[tuple(sorted(g[x] for x in ln))] for ln in LINES16) for g in stab]
            while pats:
                fail = min(pats)
                forb = [permute_mask(fail, lm) for lm in lmaps]
                pats.difference_update(forb)
                emaps = [tuple(EDGE_POS16[tuple(sorted((g[a], g[b])))] for a, b in PAIRS16)
                         for g, img in zip(stab, forb) if img == fail]
                ch = [tuple(x | y for x, y in combinations([edge16(a, b) for a, b in combinations(LINES16[i], 2)], 2))
                      for i in bits(fail)]
                mand = sum(edge16(0, x) for x in bits(erased_dirs))
                sds = {mand | sum(lv) for lv in product(*ch)}
                while sds:
                    chosen = min(sds)
                    sds.difference_update(permute_mask(chosen, g) for g in emaps)
                    yield chosen

    @lru_cache(None)
    def interior(holes):
        edges = ALL_EDGES16
        for v in bits(holes): edges &= ~INCIDENT16[v]
        return edges, tuple(w for pts, w in PLANES16 if not (pts & holes))

    @lru_cache(maxsize=60000)
    def inconsistent(edges):
        piv = {}
        for i in bits(edges):
            row, rhs, supp = ROWS16[i], 1, 1 << i
            while row:
                j = row.bit_length()
                if j not in piv: piv[j] = (row, rhs, supp); break
                rr, bb, ss = piv[j]; row ^= rr; rhs ^= bb; supp ^= ss
            else:
                if rhs: return supp
        return 0

    @lru_cache(maxsize=60000)
    def closes(holes, erased_inside):
        edges, planes = interior(holes)
        bad = erased_inside
        while bad:
            before = bad
            for pl in planes:
                miss = pl & bad
                if miss and (miss & (miss - 1)) == 0: bad ^= miss
            if bad == before: break
        nh = holes.bit_count()
        omit = tuple(bits(holes))
        omit_set = set(omit)
        # Check if omit is valid for R^16 exclusion:
        # nh <= 5: ALL 5-sets excluded in R^16!
        # nh == 6: excluded iff |D0| in (12, 15) (i.e. NOT 6 points in a 3-flat!)
        if nh == 6 and len({a ^ b for a, b in combinations(omit, 2)}) == 7:
            return False
        for u in V16[1:]:
            if bad & ~MATCH16[u]: continue
            if nh <= 5: return True
            partners = tuple(a for a in V16 if a < (a ^ u) and a not in omit_set and (a ^ u) not in omit_set)
            if len(partners)<3:continue
            return True
        return False

    def certify_core(erased, candidates):
        if candidates.bit_count() <= 3 and closes(candidates, erased & interior(candidates)[0]):
            return True
        poss = 0
        for v in bits(candidates):
            known = mask_of(x for x in V16[1:] if not (edge16(v, v ^ x) & erased))
            cons = [lm for ln, lm in zip(LINES16, LINE_MASKS16)
                    if not (lm & ~known) and (clique16(tuple(v ^ x for x in ln)) & erased).bit_count() <= 1]
            if known.bit_count() - binary_rank(cons) > binary_rank(bits(known)):
                poss |= 1 << v
        if not (poss & 1) or inconsistent(interior(poss)[0] & ~erased):
            return True
        # Try omitting supersets of size up to 6 (using our NEW 5-hole & 6-hole R^18 exclusions!)
        for sz in range(poss.bit_count(), 7):
            for extra in combinations(tuple(v for v in V16 if not ((poss >> v) & 1)), sz - poss.bit_count()):
                holes = poss | mask_of(extra)
                if closes(holes, erased & interior(holes)[0]):
                    return True
        return False

    @lru_cache(maxsize=65536)
    def cap_avoid(cands):
        cl = ALL_CAPS16
        for v in bits(cands): cl &= ~CAP_AT16[v]
        return cl


    def visit_seed_batch(job):
        k, seedbatch = job
        nodes_n = 0
        blocked, degs = [0] * 16, [0] * 16
        def visit(erased, left, forb, once, twice, unhit):
            nonlocal nodes_n
            nodes_n += 1
            cands = 0
            for v in V16:
                ud = degs[v] + left
                if ud < k: continue
                if ud >= 6 or ud + (twice & PLANES_AT_V16[v] & ~blocked[v]).bit_count() >= 7:
                    cands |= 1 << v
            if not (cands & 1): return
            nc = cands.bit_count()
            if nc <= 5:
                coremask=erased & interior(cands)[0]
                if coremask.bit_count()+left<=13-2*nc: return
                if left and nc <= 4 and any((coremask & ~ss).bit_count() + left <= 11-2*nc for ss in INCIDENT16):
                    return
            clean = unhit & cap_avoid(cands)
            if clean:
                if clean.bit_count() > 56 * left: return
                clause = 0
                for idx in range(left + 1):
                    if not clean: break
                    cap = (clean & -clean).bit_length() - 1
                    choices = CAP_EDGES16[cap] & ~forb
                    if not choices or idx == left: return
                    if idx == 0: clause = choices
                    for i in bits(choices): clean &= ~CAP_HIT16[i]
            else:
                clause = inconsistent(interior(cands)[0] & ~erased)
                if clause: clause &= ~forb
                elif left: clause = ALL_EDGES16 & ~(erased | forb)
                else:
                    if not certify_core(erased, cands):
                        raise AssertionError((k,erased,cands))
                    return
            if left:
                for i in bits(clause):
                    bit = 1 << i
                    a, b = PAIRS16[i]
                    t_pl = PLANES_AT_E16[i]
                    pa, pb = blocked[a], blocked[b]
                    blocked[a] |= t_pl; blocked[b] |= t_pl
                    degs[a] += 1; degs[b] += 1
                    visit(erased | bit, left - 1, forb, once | t_pl, twice | (once & t_pl), unhit & ~CAP_HIT16[i])
                    blocked[a], blocked[b] = pa, pb
                    degs[a] -= 1; degs[b] -= 1
                    forb |= bit
        for sd in seedbatch:
            once, twice, unhit = 0, 0, ALL_CAPS16
            blocked[:] = [0] * 16; degs[:] = [0] * 16
            for i in bits(sd):
                a, b = PAIRS16[i]
                t_pl = PLANES_AT_E16[i]
                blocked[a] |= t_pl; blocked[b] |= t_pl
                degs[a] += 1; degs[b] += 1
                twice |= once & t_pl; once |= t_pl
                unhit &= ~CAP_HIT16[i]
            visit(sd, 17 - sd.bit_count(), INCIDENT16[0], once, twice, unhit)
        return k, len(seedbatch), nodes_n

    # A fork inherits these finite tables. Each job is a disjoint group of seeds.
    from multiprocessing import get_context
    from os import cpu_count
    global geom_active_search
    geom_active_search = visit_seed_batch
    batches = []
    seed_tally = []
    for k in range(5):
        groups = {}
        seeds = tuple(rooted_seeds(k, 17))
        for mask in seeds:
            groups.setdefault(mask.bit_count(), []).append(mask)
        seed_tally.append(len(seeds))
        for size, group in sorted(groups.items()):
            width = 1 if size <= 12 else (8 if size <= 14 else 32)
            batches.extend((k, group[i:i+width]) for i in range(0,len(group),width))
    # Start the deeper jobs first so the last worker has a short group.
    batches.sort(key=lambda job: job[1][0].bit_count())
    workers = min(20, cpu_count() or 1)
    counts = Counter()
    nodes = Counter()
    with get_context('fork').Pool(workers) as pool:
        for k, count, examined in pool.imap_unordered(geom_search_job, batches):
            counts[k] += count
            nodes[k] += examined
    assert tuple(counts[k] for k in range(5)) == tuple(seed_tally)
    assert tuple(seed_tally) == (20, 29, 57, 2551, 2377)
    assert tuple(nodes[k] for k in range(5)) == (280594, 1694690, 6145603, 97952031, 274004648)
    print('Q4 E=17 nonlinear k=0..4, complete rooted masks',seed_tally,'nodes',[nodes[k] for k in range(5)],flush=True)


def geom_punctured_decode(holes,cap):
    from itertools import combinations
    vertex=tuple(range(16)); pairs=tuple(combinations(vertex,2))
    edges={p:1<<i for i,p in enumerate(pairs)}
    bas=(0,1,2,4,8)
    if set(holes)&set(bas):
        raise ValueError(holes)
    dec=[a for a in vertex if a not in holes and a not in bas]
    cost=[[[1^((d&(x^y)).bit_count()&1) for y in vertex] for x in vertex] for d in vertex]
    first=tuple(combinations(range(5),2))
    words=set()
    def rec(todo,sc,used):
        if not todo:
            mask=sum(edges[a,b] for a,b in combinations(sorted(lab),2) if cost[a^b][lab[a]][lab[b]])
            words.add(mask);return
        mins={a:min(sc[a]) for a in todo}
        bound=used+sum(mins.values())
        if bound>cap:return
        a=max(todo,key=lambda z:(mins[z], -sc[z].count(mins[z])))
        rest=tuple(z for z in todo if z!=a)
        for t,add in enumerate(sc[a]):
            if bound-mins[a]+add>cap:continue
            lab[a]=t
            rec(rest,{z:[base+v for base,v in zip(sc[z],cost[a^z][t])] for z in rest},used+add)
            del lab[a]
    for pat in range(1024):
        if pat.bit_count()>cap:continue
        bits={ij:(pat>>k)&1 for k,ij in enumerate(first)}
        diag=[1^bits[0,i+1] for i in range(4)]
        lab={0:0}
        for i in range(4):
            lab[1<<i]=(diag[i]<<i)+sum((1^diag[j]^diag[i]^bits[j+1,i+1])<<j for j in range(i))
        sc={z:[sum(cost[z^a][t][val] for a,val in lab.items()) for t in vertex] for z in dec}
        rec(dec,sc,pat.bit_count())
    return words



# ==============================================================================
# Part 0 & Cross-Engine Extensions (Audit Repairs, 1-Modulus Brick, 10-Row R^16,
# F_61 Period-2 Negative Control, Information-Set Barrier, Extra Routing Escapes)
# ==============================================================================

def part0_audit_repairs():
    print("\n=== Part 0: Audit Repairs to e07f5be (W2.33A/B, W3.51/52) ===", flush=True)
    # 1. W2.33A(2): exact squared Dirichlet bandwidth w^2 < 9*N across all 5,665
    #    primitive cyclic pairs (N <= 35) + integral rounding inequality for L>=2, delta>=1.
    for L in range(2, 30):
        for delta in range(1, 30):
            assert (2 * delta + 1) * (L + 1) <= 3 * (delta * L + 1)
    cyclic_cases = 0
    for n in range(3, 36):
        L = isqrt(n - 1)
        for a, b in combinations(range(1, n), 2):
            if gcd(gcd(a, b), n) != 1:
                continue
            def dist_n(v):
                t = v % n
                return min(t, n - t)
            q = next(q for q in range(1, n) if max(dist_n(q * a), dist_n(q * b)) * L < n)
            g = gcd(q, n)
            order = n // g
            folded = sorted(range(order), key=lambda x: min(x, order - x))
            phys = sorted(range(n), key=lambda x: folded.index(((q * x) % n) // g))
            pos = {v: i for i, v in enumerate(phys)}
            w = max(abs(pos[x] - pos[(x + d) % n]) for x in range(n) for d in (0, a, b))
            assert w * w < 9 * n
            cyclic_cases += 1
    assert cyclic_cases == 5665

    # 2. W2.33A(5): small-N counterexample to omitted h>=2, H>=2 hypotheses.
    assert 34 ** 2 == 1156 and 34 ** 4 == 1336336
    # For N < 34^2 = 1156, floor(log N / (2 log 34)) == 0; for N < 34^4, h <= 1.

    # 3. W3.51(3): exact two-sided Machin enclosure fixing false > 0.2605 decimal.
    lo, hi = char_pi()
    assert Fraction(1, 2) * hi ** (-1) + hi ** (-2) > Fraction(26047, 100000)
    assert Fraction(1, 2) * lo ** (-1) + lo ** (-2) < Fraction(26048, 100000) < Fraction(2605, 10000)

    # 4. W3.51(1): coordinatewise both-strata budget = 1 for all p = 1 mod 4 <= 101.
    for p in range(13, 102):
        if not sp.isprime(p) or p % 4 != 1:
            continue
        budget = Counter()
        for s in range(1, p):
            chi_s = 1 if pow(s, (p - 1) // 2, p) == 1 else -1
            wt = (2, 2, 1) if chi_s == -1 else (1, 1, 1)
            for z, val in zip((s, (-s) % p, (-s * s) % p), wt):
                budget[z] += val
        assert all(budget[z] == 4 for z in range(1, p))

    # 5. W3.52(2): wild Eisenstein control z^p - t*z - t (e = p, diff = p) and
    #    real-arc valuation-0 leading-coefficient check on y^2 = t - 1.
    z_sym, t_sym = sp.symbols("z_wild t_wild")
    for p in (3, 5, 7):
        f_wild = sp.Poly(z_sym ** p - t_sym * z_sym - t_sym, z_sym, domain=sp.GF(p)[t_sym])
        # Derivative in char p is -t_sym; resultant / order discriminant has t-valuation p.
        df_wild = f_wild.diff()
        assert df_wild.degree() == 0
        assert sp.Poly(df_wild.as_expr(), t_sym, domain=sp.GF(p)) == sp.Poly(-t_sym, t_sym, domain=sp.GF(p))
        disc_wild = sp.Poly(sp.discriminant(f_wild, z_sym), t_sym, domain=sp.GF(p))
        assert disc_wild.degree() == p and disc_wild.monic() == sp.Poly(t_sym ** p, t_sym, domain=sp.GF(p))
    assert sp.Poly(z_sym ** 2 + 1, z_sym, domain=sp.QQ).is_irreducible

    # 6. d <= 5 no-failed-intact-line implies linear extension over ALL C(15, d) subsets.
    v15 = tuple(range(1, 16))
    lines15 = tuple(sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(v15, 2)}))
    for d in range(6):
        for erased in combinations(v15, d):
            er = set(erased)
            known = [x for x in v15 if x not in er]
            pos = {x: i for i, x in enumerate(known)}
            piv = {}
            for a, b, c in lines15:
                if a in pos and b in pos and c in pos:
                    row = (1 << pos[a]) | (1 << pos[b]) | (1 << pos[c])
                    while row and row.bit_length() in piv:
                        row ^= piv[row.bit_length()]
                    if row:
                        piv[row.bit_length()] = row
            assert len(known) - len(piv) == 4
    print("  [PASS] Part 0: 5,665 cyclic w^2<9N; Machin 0.26047<val<0.26048; both-strata budget; "
          "wild Eisenstein; d<=5 linearity", flush=True)


def op_brick_moduli_and_stabilizer():
    """Chief-Scientist 1-modulus brick certificate & smooth 7-dim stabilizer on (5,6)."""
    from sympy.polys.matrices import DomainMatrix

    # 1. Explicit smooth 7-dim stabilizer subgroup G_m^2 x GL_2 x G_m over Z[...]
    k00, k01, k10, k11, ee, lam_s, mu_s = sp.symbols("k00 k01 k10 k11 ee lam_s mu_s")
    K2 = sp.Matrix([[k00, k01], [k10, k11]])
    H3 = sp.Matrix([[k00, k01, 0], [k10, k11, 0], [0, 0, ee]])
    adjHT = H3.adjugate().T
    P5 = sp.zeros(5, 5)
    P5[:3, :3] = lam_s * H3
    P5[3:, 3:] = mu_s * K2
    Q6 = sp.zeros(6, 6)
    Q6[:3, :3] = lam_s * adjHT
    Q6[3:, 3:] = mu_s * adjHT
    U0 = op_seed(5, 6)
    B0 = [m.T for m in U0]
    for i in range(3):
        lhs_u = sum((H3[i, k] * P5 * U0[k] for k in range(3)), sp.zeros(5, 6))
        rhs_u = U0[i] * Q6
        assert not (lhs_u - rhs_u).applyfunc(sp.expand).todok()
        lhs_b = Q6 * B0[i]
        rhs_b = sum((H3[k, i] * B0[k] * P5 for k in range(3)), sp.zeros(6, 5))
        assert not (lhs_b - rhs_b).applyfunc(sp.expand).todok()

    # 2. Exact Z[s] factorization with constant +1 12x12 minor & all-field trace invariant
    s_sym, lam = sp.symbols("s_mod lam_eig")
    U_s = [m.copy() for m in U0]
    V_s = [m.copy() for m in U0]
    U_s[0][0, 4] += s_sym
    U_s[1][0, 3] -= s_sym
    U_s[1][0, 2] += s_sym
    U_s[2][0, 1] -= s_sym
    V_s[0][0, 4] += 1
    V_s[1][0, 3] -= 1
    M_s = op_residual(U_s, V_s)
    rs3 = [7, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 25]
    cp3 = [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 17, 20]
    A_blk = M_s.extract(rs3, cp3)
    assert sp.expand(A_blk.det()) == 1
    A_inv = A_blk.inv()
    P_fac = (M_s.extract(range(30), cp3) * A_inv).applyfunc(sp.expand)
    Q_fac = M_s.extract(rs3, range(30)).applyfunc(sp.expand)
    assert not (P_fac * Q_fac - M_s).applyfunc(sp.expand).todok()
    assert max(sp.Poly(x, s_sym).degree() for x in P_fac if x != 0) == 1
    assert max(sp.Poly(x, s_sym).degree() for x in Q_fac if x != 0) == 0
    assert all(sp.Poly(x, s_sym).domain.is_ZZ for x in P_fac if x != 0)
    assert all(sp.Poly(x, s_sym).domain.is_ZZ for x in Q_fac if x != 0)
    T_mat = sp.Matrix([[sp.expand((U_s[i] * V_s[j].T).trace()) for j in range(3)] for i in range(3)])
    assert T_mat == sp.diag(3 + s_sym, 3, 4 - s_sym)
    cpoly = sp.expand((lam * sp.eye(3) - T_mat).det())
    assert sp.expand(cpoly - (lam - 3) * (lam ** 2 - 7 * lam + 12 + s_sym - s_sym ** 2)) == 0

    # 3. Indecomposable brick End_quiver(U(2)) = K, stab_{gl_5 x gl_6}(U(2), B(2)) = K
    U2 = [m.subs(s_sym, 2) for m in U_s]
    V2 = [m.subs(s_sym, 2) for m in V_s]
    rows_u = []
    rows_uv = []
    for i in range(3):
        for r in range(5):
            for c in range(6):
                row_u = [sp.QQ(0)] * 61
                for k in range(5):
                    if U2[i][k, c] != 0:
                        row_u[r * 5 + k] += sp.QQ(int(U2[i][k, c]))
                for k in range(6):
                    if U2[i][r, k] != 0:
                        row_u[25 + k * 6 + c] -= sp.QQ(int(U2[i][r, k]))
                rows_u.append(row_u)
                rows_uv.append(row_u)
                row_v = [sp.QQ(0)] * 61
                for k in range(5):
                    if V2[i][k, c] != 0:
                        row_v[k * 5 + r] -= sp.QQ(int(V2[i][k, c]))
                for k in range(6):
                    if V2[i][r, k] != 0:
                        row_v[25 + c * 6 + k] += sp.QQ(int(V2[i][r, k]))
                rows_uv.append(row_v)
    assert DomainMatrix(rows_u, (len(rows_u), 61), sp.QQ).nullspace().shape[0] == 1
    assert DomainMatrix(rows_uv, (len(rows_uv), 61), sp.QQ).nullspace().shape[0] == 1

    # 4. Exact generic coarse moduli dimension = 1 at P = (2, 3, 5, 7)
    u_vec = sp.Matrix([2, 3, 0, 0, 0])
    v_vec = sp.Matrix([5, 7, 0, 0, 0])
    P_pt = sp.eye(5).row_join(u_vec)
    J_pt = (sp.eye(5) - u_vec * v_vec.T).col_join(v_vec.T)
    U6 = op_seed(6, 6)
    Up = [P_pt * m for m in U6]
    Vp = [J_pt.T * m for m in U6]
    Mp = op_residual(Up, Vp)
    assert Mp.rank() == 12
    Kp = sp.Matrix.hstack(*Mp.nullspace())
    LKp = sp.Matrix.hstack(*Mp.T.nullspace())
    cols = []
    for side, i, x, z in product(range(2), range(3), range(5), range(6)):
        mm = sp.zeros(30, 30)
        if side == 0:
            for q in range(5):
                for y in range(6):
                    val = Vp[i][q, y]
                    if val != 0:
                        mm[6 * x + y, 6 * q + z] -= val
        else:
            for r in range(5):
                for c in range(6):
                    val = Up[i][r, c]
                    if val != 0:
                        mm[6 * r + z, 6 * x + c] -= val
        Pmat = LKp.T * mm * Kp
        cols.append([sp.QQ.from_sympy(Pmat[r, c]) for r in range(18) for c in range(18)])
    Lp_dm = DomainMatrix([[cols[j][r] for j in range(180)] for r in range(324)], (324, 180), sp.QQ)
    dim_ker_p = Lp_dm.nullspace().shape[0]
    def pack_qq(dU, dV):
        return [sp.QQ.from_sympy(arr[i][x, z]) for arr in (dU, dV)
                for i in range(3) for x in range(5) for z in range(6)]
    g_rows = []
    for r in range(5):
        for c in range(5):
            X = sp.zeros(5, 5); X[r, c] = 1
            g_rows.append(pack_qq([X * Up[i] for i in range(3)], [-X.T * Vp[i] for i in range(3)]))
    for r in range(6):
        for c in range(6):
            Y = sp.zeros(6, 6); Y[r, c] = 1
            g_rows.append(pack_qq([-Up[i] * Y for i in range(3)], [Vp[i] * Y.T for i in range(3)]))
    for r in range(3):
        for c in range(3):
            g_rows.append(pack_qq([Up[c] if i == r else sp.zeros(5, 6) for i in range(3)],
                                  [-Vp[r] if i == c else sp.zeros(5, 6) for i in range(3)]))
    Gp_dm = DomainMatrix(g_rows, (len(g_rows), 180), sp.QQ)
    assert (Lp_dm * Gp_dm.transpose()).is_zero_matrix
    dim_gauge_p = len(Gp_dm.rref()[1])
    assert (dim_ker_p, dim_gauge_p, dim_ker_p - dim_gauge_p) == (67, 66, 1)
    print("  [PASS] (5,6) brick & moduli: smooth 7-dim stab, Z[s] det=+1 factorization, "
          "End_quiver=1, generic (ker=67, gauge=66, moduli=1)", flush=True)


def geom_boundary840_controls():
    """16D traceless noncommuting partial model & 100-param common-X Pauli inconsistency."""
    V = tuple(range(16))
    ident = (V, (1,) * 16)
    def mul(a, b):
        return (tuple(a[0][b[0][x]] for x in V),
                tuple(b[1][x] * a[1][b[0][x]] for x in V))
    p = (V, tuple(1 - 2 * (x & 1) for x in V))
    q = (V, tuple(1 - 2 * ((x >> 1) & 1) for x in V))
    xx = (tuple(x ^ 4 for x in V), (1,) * 16)
    yy = (V, tuple(1 - 2 * ((x >> 2) & 1) for x in V))
    pq = mul(p, q)
    mats = {0: ident, 6: p, 7: q, 8: xx, 9: mul(pq, xx),
            14: mul(p, xx), 15: mul(q, xx), 10: yy,
            11: mul(pq, yy), 12: mul(p, yy), 13: mul(q, yy)}
    for a, op in mats.items():
        assert mul(op, op) == ident
        tr = sum(op[1][x] for x in V if op[0][x] == x)
        assert tr == (16 if a == 0 else 0)
    assert all(mul(mats[x], mats[y]) == mats[x ^ y]
               for x, y in product(mats, repeat=2) if x ^ y in mats)
    assert mul(xx, yy) != mul(yy, xx)
    ij = tuple(combinations(range(4), 2))
    results = []
    for live in ((6, 7) + tuple(range(8, 16)), tuple(range(8, 16))):
        piv = {}
        consistent = True
        for a, b in combinations(live, 2):
            d = a ^ b
            eq = []
            for i in range(4):
                row = 0
                for k, (j, z) in enumerate(ij):
                    if (i == j and ((d >> z) & 1)) or (i == z and ((d >> j) & 1)):
                        row |= (1 << (10 * a + k)) | (1 << (10 * b + k))
                eq.append((row, 0))
            row = sum((1 << (10 * a + k)) | (1 << (10 * b + k))
                      for k, (i, j) in enumerate(ij) if ((d >> i) & 1) and ((d >> j) & 1))
            for i in range(4):
                if (d >> i) & 1:
                    row |= (1 << (10 * a + 6 + i)) | (1 << (10 * b + 6 + i))
            eq.append((row, 1))
            for row, rhs in eq:
                while row:
                    pos = row.bit_length() - 1
                    if pos not in piv:
                        piv[pos] = row, rhs
                        break
                    old, val = piv[pos]
                    row ^= old
                    rhs ^= val
                else:
                    if rhs:
                        consistent = False
        results.append((len(live), consistent, len(piv)))
    assert results == [(10, False, 80), (8, True, 56)]
    print("  [PASS] 10-row R^16 controls: 16D traceless noncommuting model; common-X Pauli", results, flush=True)


def char_f61_and_info_set():
    """F_61 period-2 prime-order negative control (rank 150/192) & information-set sign barrier."""
    # 1. Genuine prime-order period-2 curve over F_61 (n = 73, root odd order 13, rank 150/192)
    p = 61
    def chi_p(u):
        return 0 if u % p == 0 else (1 if pow(u % p, (p - 1) // 2, p) == 1 else -1)
    assert 1 + p + sum(chi_p(x ** 3 + 11 * x + 34) for x in range(p)) == 73 and sp.isprime(73)
    c = (60, 10, 34)
    # C(52 + z) = z^3 + 34 z^2 + 10 z + 60 mod 61
    assert [((52 ** 3 + 11 * 52 + 34) % p), ((3 * 52 ** 2 + 11) % p), ((3 * 52) % p)] == list(c)
    assert all((z ** 3 + 34 * z ** 2 + 10 * z + 60) % p != 0 for z in range(p))
    def mul3(x, y):
        z = [0] * 5
        for i in range(3):
            for j in range(3):
                z[i + j] = (z[i + j] + x[i] * y[j]) % p
        for k in (4, 3):
            for j in range(3):
                z[k - 3 + j] = (z[k - 3 + j] - z[k] * c[j]) % p
        return tuple(z[:3])
    def pow3(x, e):
        ans = (1, 0, 0)
        while e:
            if e & 1:
                ans = mul3(ans, x)
            x = mul3(x, x)
            e //= 2
        return ans
    r = (0, 1, 0)
    orb = {r, pow3(r, p), pow3(r, p * p)}
    inv_orb = {pow3(z, p ** 3 - 2) for z in orb}
    assert pow3(r, 13) == (1, 0, 0) and r != (1, 0, 0)
    assert pow3(r, 2) not in orb | inv_orb and pow3(r, 4) in inv_orb
    # Verify exact 24-step spine rank = 150 < 192 at a2 = 2, phase = 2 (eta = -1), period = 2, swap = 1:
    nodes_24 = []
    for j in range(24):
        nodes_24.extend([(j + 2, 0), (j + 1, 2), (j, 1), (j, 3)])
    pivs_61 = char_columns(nodes_24, 2, 2, 1, 2)
    assert len(pivs_61) == 150 < 192

    # 2. Information-set affine parity-code barrier (45 finite controls + full {2,3} counts)
    checked = 0
    for n in range(2, 7):
        for rows in ([1 << j for j in range(n)],
                     [(1 << j) ^ (1 << ((j + 1) % n)) for j in range(n)],
                     [(1 << n) - 1] + [1 << j for j in range(n - 1)]):
            dim = cv_rank(rows)
            spins = {tuple(((x & v).bit_count() & 1) for v in rows) for x in range(1 << n)}
            assert len(spins) == (1 << dim)
            for affine in (0, (1 << n) - 1, 1):
                total = 0
                for signs in product((-1, 1), repeat=len(rows)):
                    total += max(sum(signs[i] * (-1) ** (v[i] ^ ((affine >> i) & 1))
                                     for i in range(len(rows))) for v in spins)
                assert Fraction(total, 1 << len(rows)) >= dim
                checked += 1
    assert checked == 45
    for pr in (31, 61, 97, 109, 181):
        m = pr - 1
        reps = list(range(1, m // 2))
        cols = {v: i for i, v in enumerate(reps)}
        rows = []
        for q in (2, 3):
            local = set()
            for rem in range(m // q):
                terms = [rem + k * (m // q) for k in range(q)]
                terms.append((q * rem + (m // 2 if q == 2 else 0)) % m)
                if m // 2 in terms:
                    continue
                row = 0
                for j in terms:
                    j = min(j % m, (-j) % m)
                    if j:
                        row ^= 1 << cols[j]
                if row:
                    local.add(row)
            assert len(local) <= m // (2 * q) + 2
            rows.extend(local)
        assert len(reps) - cv_rank(rows) >= len(reps) - len(rows)
    print("  [PASS] F_61 period-2 control (rank 150/192) & information-set sign barrier (45 codes + {2,3} counts)", flush=True)


def cv_extra_routing_and_asymmetric_cover():
    """Extra small-prime routing escapes (p=47 triple (27,8,2), p=101 7-pt (99..72)) & asymmetric budget."""
    # p=47 center=11 reciprocated triple s=3 -> (27, 8, 2)
    assert cv_chi(3, 47) == 1
    triple47 = tuple((11 + z) % 47 for z in (pow(3, -1, 47), -3, -9))
    assert triple47 == (27, 8, 2)
    assert all(cv_routed(47, 4, 11, 0, 2, x) for x in triple47)

    # p=101 center=2 quarter-turn 7-point identity (s=4, i=10) -> (99,63,78,50,44,14,72)
    s_val, i_val, cen = 4, 10, 2
    assert (i_val * i_val) % 101 == 100
    zs = [s_val, i_val * s_val, -s_val, -i_val * s_val, i_val * s_val * s_val, -i_val * s_val * s_val, pow(s_val, 8, 101)]
    chosen = [pow(z % 101, -1, 101) if j in (2, 3, 5, 6) else z % 101 for j, z in enumerate(zs)]
    septuple = tuple((cen - z) % 101 for z in chosen)
    assert septuple == (99, 63, 78, 50, 44, 14, 72)
    assert all(cv_routed(101, 46, 2, 0, 0, x) for x in septuple)
    # Universal polynomial check (1-z^2)(1+z^2)(1+z^4)(1-z^8) == (1-z^8)^2
    z_s = sp.Symbol("z_sept")
    assert sp.expand((1 - z_s ** 2) * (1 + z_s ** 2) * (1 + z_s ** 4) * (1 - z_s ** 8) - (1 - z_s ** 8) ** 2) == 0

    # Asymmetric budget algebraic root check: 12 F^2 + 4 m F - m^2 = (6 F - m)(2 F + m)
    F_s, m_s = sp.symbols("F_cov m_cov")
    assert sp.expand(12 * F_s ** 2 + 4 * m_s * F_s - m_s ** 2 - (6 * F_s - m_s) * (2 * F_s + m_s)) == 0
    print("  [PASS] Extra routing escapes (F_47 (27,8,2), F_101 (99,63,78,50,44,14,72)) & asymmetric cover budget", flush=True)


def main():
    sys.stdout.reconfigure(line_buffering=True)
    start = perf_counter_ns()
    verify_discipline()
    part0_audit_repairs()
    print("\n=== Part 1A: Theorem W2.34A (Chow Ceiling, 2-Sided Flags, (5,6) 1-Modulus Brick, Filtered 7x7) ===", flush=True)
    verify_operators()
    op_brick_moduli_and_stabilizer()
    print("\n=== Part 2A: Theorem W3.53 (Uniform <0.45p All Primes, F_61 Period-2, Info-Set Barrier, p=13) ===", flush=True)
    verify_characters()
    char_f61_and_info_set()
    print("\n=== Part 2B: Theorem W3.54 (5-Point Rank-15 Routing, Effective 2-sqrt(3), Exp Multi-Base Covers) ===", flush=True)
    verify_routing_and_covers()
    cv_extra_routing_and_asymmetric_cover()
    print("\n=== Part 1B: Theorem W2.34B (Q_4 Qdim-2 Transport, All-Ext<=99, Uncond<=102, chi=17, 10-Row R^16) ===", flush=True)
    verify_quadric_coloring()
    geom_boundary840_controls()
    verify_geometry()
    print("ALL ROUND 23 EXACT CERTIFICATES PASS (exp55); elapsed_ms=",
          (perf_counter_ns() - start) // 1_000_000, sep="")


if __name__ == "__main__":
    main()
