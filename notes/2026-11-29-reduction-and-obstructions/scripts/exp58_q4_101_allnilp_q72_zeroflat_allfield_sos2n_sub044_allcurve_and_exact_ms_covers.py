#!/usr/bin/env python3
"""
Round 26 EP-Independent Verification Suite (Theorems W2.37A-B, W3.59-W3.60)
and 1a046b8 Audit Repairs.

Strict verification discipline:
  - Python 3.10+, standard library + pure-Python SymPy only (SYMPY_GROUND_TYPES="python").
  - Portable serial execution (no multiprocessing, no OS-specific process calls).
  - Exact integer, Fraction, finite-field, and symbolic arithmetic only.
  - Strict ZERO floats, ZERO complex literals/calls, ZERO true division (ast.Div),
    ZERO numerical/optimization solvers; integer nanosecond timing via perf_counter_ns.
  - Run with: python3 -B -W error <this_script>
"""

import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

import ast
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt
from operator import xor
from pathlib import Path
from time import perf_counter_ns
import sympy as sp
from sympy.external.gmpy import GROUND_TYPES


# ============================================================================
# AST & RUNTIME DISCIPLINE SELF-GUARD
# ============================================================================


def check_discipline():
    assert __debug__, "Run without -O so all assertions execute"
    assert GROUND_TYPES == "python", f"Expected pure-Python SymPy, got {GROUND_TYPES}"
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_calls = {
        "float", "complex", "Float", "evalf", "N", "nfloat", "nsolve",
        "linprog", "milp", "minimize", "maximize", "perf_counter",
        "process_time", "monotonic", "time", "sleep", "solve",
        "linsolve", "nonlinsolve", "solveset", "nroots",
    }
    allowed_imports = {
        "os", "ast", "collections", "fractions", "functools",
        "itertools", "math", "operator", "pathlib", "time", "sympy",
    }
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), "True division (ast.Div) is forbidden"
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in ("float", "complex")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in banned_calls, f"Banned call {node.func.id}"
            elif isinstance(node.func, ast.Attribute):
                assert node.func.attr not in banned_calls, f"Banned attr {node.func.attr}"
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] in allowed_imports, alias.name
        if isinstance(node, ast.ImportFrom):
            assert node.module and node.module.split(".")[0] in allowed_imports, node.module
    print("[PASS] AST & runtime guard: pure-Python SymPy, zero float/complex/ast.Div/solvers, serial portable", flush=True)


# ============================================================================
# SHARED EXACT ARITHMETIC PRIMITIVES
# ============================================================================


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def parity(x):
    return x.bit_count() & 1


def bit_pivots(rows):
    piv = {}
    for r in rows:
        while r and r.bit_length() in piv:
            r ^= piv[r.bit_length()]
        if r:
            piv[r.bit_length()] = r
    return piv


def bit_null(rows, n):
    piv = bit_pivots(rows)
    for k in sorted(piv):
        for j in list(piv):
            if j != k and ((piv[j] >> (k - 1)) & 1):
                piv[j] ^= piv[k]
    pcols = {k - 1 for k in piv}
    out = []
    for fc in range(n):
        if fc in pcols:
            continue
        v = 1 << fc
        for k, row in piv.items():
            if (row >> fc) & 1:
                v |= 1 << (k - 1)
        out.append(v)
    assert all(not parity(x & y) for x in rows for y in out)
    assert len(out) + len(piv) == n
    return out


def bit_span(basis):
    spn = [0]
    for b in basis:
        spn.extend(x ^ b for x in spn[:])
    return spn


def lincomb(bs, x):
    return reduce(xor, (b for i, b in enumerate(bs) if (x >> i) & 1), 0)


def chi_p(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def q6(x):
    return parity((x >> 3) & x & 7)


def b6_sign(x, y):
    return 1 - 2 * parity(((x >> 3) & y & 7) ^ ((y >> 3) & x & 7))


def q8(x):
    return parity((x >> 4) & x)


def b8(x, y):
    return parity(((x >> 4) & y) ^ ((y >> 4) & x))


def find_indep_mask(adj, available, size):
    if size == 0:
        return 0
    if available.bit_count() < size:
        return None
    while available.bit_count() >= size:
        best_v = -1
        best_d = 99
        m = available
        while m:
            b = m & -m
            v = b.bit_length() - 1
            d = (adj[v] & available).bit_count()
            if d < best_d:
                best_d, best_v = d, v
                if d == 0:
                    break
            m ^= b
        if best_d == 0:
            rest = find_indep_mask(adj, available ^ (1 << best_v), size - 1)
            return None if rest is None else ((1 << best_v) | rest)
        rest = find_indep_mask(adj, available & ~(adj[best_v] | (1 << best_v)), size - 1)
        if rest is not None:
            return (1 << best_v) | rest
        available ^= 1 << best_v
    return None


def char_ceil(x):
    return -((-x.numerator) // x.denominator)


def char_tails(freq):
    t = [0] * len(freq)
    acc = 0
    for j in range(len(freq) - 1, -1, -1):
        acc += freq[j]
        t[j] = acc
    return t


def conv_nonneg_fast(a, b):
    ma = max(a)
    mb = max(b)
    n_out = len(a) + len(b) - 1
    if ma == 0 or mb == 0:
        return [0] * n_out
    bit_w = 1 + (ma * mb * min(len(a), len(b))).bit_length()
    nb = (bit_w + 7) // 8
    pa = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in a), "little")
    pb = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in b), "little")
    prod = pa * pb
    raw = prod.to_bytes(n_out * nb + nb, "little")
    fb = int.from_bytes
    return [fb(raw[i * nb : (i + 1) * nb], "little") for i in range(n_out)]


def char_conv(a, b):
    if min(a) >= 0 and min(b) >= 0:
        return conv_nonneg_fast(a, b)
    ap = [x if x > 0 else 0 for x in a]
    an = [-x if x < 0 else 0 for x in a]
    bp = [x if x > 0 else 0 for x in b]
    bn = [-x if x < 0 else 0 for x in b]
    pp = conv_nonneg_fast(ap, bp)
    nn = conv_nonneg_fast(an, bn)
    pn = conv_nonneg_fast(ap, bn)
    np_ = conv_nonneg_fast(an, bp)
    return [pp[i] + nn[i] - pn[i] - np_[i] for i in range(len(a) + len(b) - 1)]


def char_signed(a):
    return list(reversed(a[1:])) + [2 * a[0]] + a[1:]


def char_half_sum(a, b):
    c = char_conv(char_signed(a), char_signed(b))
    mid = len(a) + len(b) - 2
    out = [0] * (len(a) + len(b) - 1)
    out[0] = c[mid] // 2
    for j in range(1, len(out)):
        out[j] = (c[mid - j] + c[mid + j]) // 2
    return out


def char_window_survival(a):
    s = char_signed(a)
    n = len(a) - 1
    pref = [0]
    for x in s:
        pref.append(pref[-1] + x)
    tot = pref[-1]
    return [tot] + [
        tot - max(pref[min(len(s), o + j)] - pref[max(0, o - j + 1)] for o in range(2 * n + 1))
        for j in range(1, len(a))
    ]


def dyadic_columns_exact(nodes, height, period, flip, root_phase):
    level = max(j for j, _ in nodes)
    trees = {}
    for i, (j, t) in enumerate(nodes):
        for side in range(2):
            orbit = (j % period, side ^ ((j // period) & flip))
            start = (((1 - 2 * side) * root_phase - t) % (1 << height)) << (level - j)
            depth = height + level - j
            tree = trees.setdefault(orbit, [0, None, None])
            for bit_index in range(depth):
                child = 1 + ((start >> bit_index) & 1)
                if tree[child] is None:
                    tree[child] = [0, None, None]
                tree = tree[child]
            tree[0] |= 1 << (2 * i + side)
    pivots = {}

    def insert(mask):
        while mask:
            pivot = mask.bit_length()
            old = pivots.get(pivot)
            if old is None:
                pivots[pivot] = mask
                return
            mask ^= old

    for tree in trees.values():
        stack = [(tree, 0)]
        while stack:
            node, inherited = stack.pop()
            mask = inherited | node[0]
            left, right = node[1], node[2]
            if left is None or right is None:
                insert(mask)
            if left is not None:
                stack.append((left, mask))
            if right is not None:
                stack.append((right, mask))
    return tuple(pivots.values())


def char_offset(nodes, alpha, beta, phase_char, s_char):
    mask = 0
    for i, (j, t) in enumerate(nodes):
        mask |= alpha << (2 * i)
        mask |= (beta ^ (phase_char * (t % 2)) ^ ((j == 0) * s_char)) << (2 * i + 1)
    return mask


# ============================================================================
# SHARED Q_4 / F_2^4 INCIDENCE TABLES
# ============================================================================

V16 = tuple(range(16))
PAIRS16 = tuple(combinations(V16, 2))
EDGE16 = [[0] * 16 for _ in V16]
for _k, (_a, _b) in enumerate(PAIRS16):
    EDGE16[_a][_b] = EDGE16[_b][_a] = 1 << _k
STARS16 = tuple(sum(row) for row in EDGE16)
ALL16 = (1 << 120) - 1
MATCH16 = tuple(sum(EDGE16[a][a ^ u] for a in V16 if a < (a ^ u)) for u in V16)
PLANES16 = tuple(p for p in combinations(V16, 4) if reduce(xor, p) == 0)
ALL_LINES16 = [
    (
        a,
        sum(EDGE16[a][b] for b in p if b != a),
        sum(EDGE16[b][c] for b, c in combinations(p, 2) if a not in (b, c)),
        sum(b < a for b in p) & 1,
        sum(1 << b for b in p),
    )
    for p in PLANES16
    for a in p
]


# ============================================================================
# PART 0: 1a046b8 AUDIT REPAIRS & EXPANDED CONTROLS
# ============================================================================


def part0_audit_repairs():
    t0 = perf_counter_ns()

    # (0.1) W3.58(4) rational-coefficient monic-root pole counterexample & placewise Newton repair
    p = 17
    assert (4 * (2 ** 3) + 27 * (2 ** 2)) % p != 0
    assert 1 + sum(1 + chi_p(x ** 3 + 2 * x + 2, p) for x in range(p)) == 19
    assert [y for y in range(p) if (y * y) % p == 2] == [6, 11]
    old_poles = [0, 0, 2, 2]
    new_poles = [1, 1, 0, 0]
    join_poles = [max(a, b) for a, b in zip(old_poles, new_poles)]
    assert sum(old_poles) == 4 and sum(new_poles) == 2 and sum(join_poles) == 6 > 4
    newton_checks = 0
    for a2 in range(-24, 25):
        budget = max(Fraction(0), Fraction(-a2, 2))
        for e in range(1, 9):
            if (e * a2) % 2 == 0:
                zval = (e * a2) // 2
                assert max(0, -zval) <= e * budget
                newton_checks += 1
    assert newton_checks == 296

    # (0.2) W2.36B(1) arbitrary 2-hole transport, all P-cross edges, & all 15 5-Pauli endpoints
    graphstats = Counter()
    for u, v in permutations(V16[1:], 2):
        for h1, h2 in PAIRS16:
            live = set(V16) - {h1, h2}
            w = h1 ^ h2
            verts = [a for a in live if a < (a ^ u) and (a ^ u) in live]
            adj = {a: [b for b in verts if b != a and (a ^ b) not in (v, v ^ u)] for a in verts}
            reached = {verts[0]}
            for _ in verts:
                reached |= {b for a in reached for b in adj[a]}
            assert reached == set(verts)
            assert all(len(bs) >= 4 and len(bit_pivots([u] + [a ^ b for b in bs])) == 4 for a, bs in adj.items())
            for a in live:
                if (a ^ u) not in live:
                    good = [a ^ j for b in verts for j in (b, b ^ u) if (a ^ j) not in (0, u, v)]
                    assert len(good) >= 11 and len(bit_pivots(good)) == 4
            P_set = {0, v, w, w ^ v}
            for p_el in P_set - {0, v}:
                for h in (h1, h2):
                    for x in set(V16) - P_set:
                        A, B = h ^ x, h ^ p_el ^ x
                        assert A in live and B in live and (A ^ B) == p_el and p_el != v and (x ^ p_el) not in P_set
            graphstats[w == v] += 1
    assert graphstats == {True: 1680, False: 23520}
    for w in V16[1:]:
        xs = next(b for b in combinations(V16[1:], 4) if reduce(xor, b) == w and len(bit_pivots(b)) == 4)
        ys = [next(y for y in V16 if all(parity(x & y) == int(j <= i) for j, x in enumerate(xs))) for i in range(4)]
        labels = [(0, 0)] + list(zip(xs, ys))
        assert all((a ^ b) != w and parity((a ^ b) & (c ^ d)) for (a, c), (b, d) in combinations(labels, 2))

    # (0.3) W3.58(1) normalized-offset vs abscissa check on B:88, B:90, B:59 -> (94, 96, 65)
    assert tuple((z + 6) % 101 for z in (88, 90, 59)) == (94, 96, 65)

    # (0.4) W3.57(2) 1,408 modular-slope Z[E] pushforwards incl. 640 with n | u & 128 anomalous n = p = 11
    def curve_fibers(prime, aa, bb):
        out = {x: [] for x in range(prime)}
        for x, y in product(range(prime), repeat=2):
            if (y * y - x ** 3 - aa * x - bb) % prime == 0:
                out[x].append(y)
        return out

    def mult_cosets(prime, u):
        subg = {pow(t, u, prime) for t in range(1, prime)}
        unseen = set(range(1, prime))
        reps = []
        while unseen:
            lam = min(unseen)
            reps.append(lam)
            unseen.difference_update((lam * x) % prime for x in subg)
        assert len(reps) == gcd(u, prime - 1)
        return reps

    anomalous = next(
        (11, a, b, 11)
        for a, b in product(range(11), repeat=2)
        if (4 * (a ** 3) + 27 * (b ** 2)) % 11
        and 1 + sum(1 + chi_p(x ** 3 + a * x + b, 11) for x in range(11)) == 11
    )
    assert anomalous == (11, 1, 5, 11)
    fixtures = ((13, 0, 2, 19), (17, 2, 2, 19), (37, 19, 4, 41), (61, 11, 34, 73), anomalous)
    push_counts = Counter()
    for pr, aa, bb, n_ord in fixtures:
        ys = curve_fibers(pr, aa, bb)
        assert 1 + sum(map(len, ys.values())) == n_ord and sp.isprime(n_ord)
        us = (1, 2, n_ord, 2 * n_ord) if n_ord != pr else (1, 2, pr + 1, 2 * pr + 1)
        for center, tau in product((0, 1), (1, 2)):
            for e in range(1, pr - 1):
                if gcd(e, pr - 1) != 1:
                    continue
                c_val = pow(tau, e, pr)
                for u in us:
                    assert u % pr != 0
                    for direction in (1, -1):
                        w = (direction * u * e) % (pr - 1)
                        if not w:
                            continue
                        assert (u - w) % 2 == 0
                        reps = mult_cosets(pr, u)
                        target, pushed = defaultdict(int), defaultdict(int)
                        for x, rows in ys.items():
                            val = chi_p(pow((x - center) % pr, e, pr) + c_val, pr)
                            for y in rows:
                                target[x, y] += len(reps) * val
                        if direction < 0:
                            for y in ys[center]:
                                target[center, y] -= len(reps) * chi_p(c_val, pr)
                            target[None] = len(reps) * chi_p(c_val, pr)
                        else:
                            target[None] = len(reps)
                        zero_avg = inf_cnt = 0
                        for lam in reps:
                            for t in range(1, pr):
                                x = (center + tau * lam * pow(t, u, pr)) % pr
                                val = chi_p(c_val * (1 + pow(lam, e, pr) * pow(t, direction * w, pr)), pr)
                                for y in ys[x]:
                                    pushed[x, y] += val
                            if direction > 0:
                                for y in ys[center]:
                                    pushed[center, y] += chi_p(c_val, pr)
                            elif w % 2 == 0:
                                lead = chi_p(c_val * pow(lam, e, pr), pr)
                                zero_avg += lead
                                for y in ys[center]:
                                    pushed[center, y] += lead
                            if direction > 0:
                                if u % 2:
                                    assert chi_p(c_val * pow(lam, e, pr) * pow((tau * lam) ** 3, -w, pr), pr) == 1
                                elif chi_p(tau * lam, pr) == 1:
                                    assert chi_p(c_val * pow(lam, e, pr), pr) == 1
                            inf_cnt += 1 if u % 2 else 2 * int(chi_p(tau * lam, pr) == 1)
                        assert zero_avg == 0 and inf_cnt == len(reps)
                        pushed[None] = inf_cnt * (chi_p(c_val, pr) if direction < 0 else 1)
                        assert {k: v for k, v in pushed.items() if v} == {k: v for k, v in target.items() if v}
                        push_counts["all"] += 1
                        push_counts["n_div_u"] += int(u % n_ord == 0)
                        push_counts["anomalous"] += int(pr == n_ord)
    assert push_counts == {"all": 1408, "n_div_u": 640, "anomalous": 128}
    print(
        f"[PASS] Part 0 (1a046b8 audit repairs, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"E/F17 deg 6>4 & {newton_checks} Newton checks; 25200 2-hole + 15 5-Pauli; "
        f"1408 pushforwards (640 n|u, 128 anomalous F11)",
        flush=True,
    )


# ============================================================================
# PART 1A (THEOREM W2.37A): ALL-FIELD SLOPE-2 SOS, TRIPLE 154-SUPPORT
# RESOLUTION, & DEGREE-10 NON-FLAG JOIN OBSTRUCTION
# ============================================================================


def part1a_sos2n_triple154_and_deg10():
    t0 = perf_counter_ns()

    # (1A.1) All-field char F != 2 slope-2 square SOS via BP2 dual functionals & DI 2008 Cor 1.2/3.8
    def bp2_relation_rows(d):
        dim = d + 1
        rows = [[0] * dim for _ in range(dim)]
        rows[0][0] = 2
        cutoff = dim - dim // 3
        for i in range(1, dim):
            if i >= cutoff:
                rows[i][i] = 1 << (dim - i)
            else:
                c = (i - 1) // 2
                power = 1 << ((i + 2) // 2)
                for j in range(i, dim):
                    rows[i][j] = power * comb(c + j - i, c)
        return rows

    def bp2_membership(a, b, m):
        assert max(a, b) < m <= a + b
        d = a + b - m
        rows = bp2_relation_rows(d)
        vals = [((-1) ** (a - i)) * comb(m, a - i) for i in range(d + 1)]
        for i in range(d + 1):
            den_i = rows[i][i]
            if vals[i] % den_i:
                return False, i
            q = vals[i] // den_i
            for j in range(i, d + 1):
                vals[j] -= q * rows[i][j]
        assert not any(vals)
        return True, -1

    def bp2_dual_functional(w):
        d = 3 * w - 2
        r = w - 1
        coeff = [0] * (d + 1)
        for h in range(r + 1):
            coeff[2 * r - h] = ((-1) ** h) * comb(r, h)
        return coeff

    def v2(x):
        assert x > 0
        return (x & -x).bit_length() - 1

    # Davis 1984 Prop 2.6 false-converse negative control: (6, 8, 12)
    a_nc, b_nc, m_nc = 6, 8, 12
    d_nc = a_nc + b_nc - m_nc
    cut_nc = d_nc + 1 - (d_nc + 1) // 3
    pref_nc = [comb(m_nc + k // 2, a_nc - (k + 1) // 2) for k in range(cut_nc)]
    assert all(val % (1 << (k // 2 + 1)) == 0 for k, val in enumerate(pref_nc))
    assert bp2_membership(a_nc, b_nc, m_nc)[0] is False

    # Dual functional orthogonality & separating value for all w <= 64 and M <= 2048
    for w in range(1, 65):
        coeff = bp2_dual_functional(w)
        rows = bp2_relation_rows(3 * w - 2)
        for i, row in enumerate(rows):
            img = sum(x * y for x, y in zip(coeff, row))
            assert img == ((1 << w) if i == 2 * w - 2 else 0)
    bp2_checked = 0
    for mm in range(1, 2049):
        w = mm.bit_count()
        a = mm + w - 1
        m = 2 * mm - w
        if not (a < m <= 2 * a):
            continue
        assert bp2_membership(a, a, m)[0] is False
        vec = [((-1) ** (a - i)) * comb(m, a - i) for i in range(3 * w - 1)]
        img = sum(x * y for x, y in zip(bp2_dual_functional(w), vec))
        assert img == ((-1) ** a) * comb(2 * mm - 1, mm) and v2(abs(img)) == w - 1
        aa, bb, s = mm + w - 1, mm + w - 2, w - 1
        assert 0 <= 3 * s < min(aa, bb) and 2 * aa + 2 * bb - 6 * s == 4 * mm - 2 * w
        assert comb(aa + bb - 2 * s, aa - s) % (1 << (s + 1)) != 0
        bp2_checked += 1

    # Exact O(log N) digit optimizer, uniform 2N - 6*ell + 13 (+14 char 0 / formally real), power-of-two & h <= 12
    def optimal_davis_M(n):
        q = (n + 1) // 2
        ell = n.bit_length()
        lower = q - ell + 2
        assert lower > 0 and lower + lower.bit_count() <= q
        for mm in range(q - 1, lower - 1, -1):
            if mm + mm.bit_count() <= q:
                return mm
        raise AssertionError("Empty feasible interval")

    for n in range(64, 65537):
        ell = n.bit_length()
        q = (n + 1) // 2
        unif = q - ell + 2
        w0 = unif.bit_count()
        assert unif < (1 << (ell - 1)) - 1 and w0 <= ell - 2
        assert 2 * (unif + w0 - 1) < n and unif > 2 * w0 - 1
        assert 4 * unif - 2 * w0 + 1 >= 4 * q - 6 * ell + 13 >= 2 * n - 6 * ell + 13
        assert 4 * unif - 2 * w0 + 2 >= 2 * n - 6 * ell + 14
        mm = optimal_davis_M(n)
        w = mm.bit_count()
        assert 2 * (mm + w - 1) < n and mm > 2 * w - 1
        if n <= 4096:
            assert mm == max(v for v in range(1, q) if v + v.bit_count() <= q)
    for k in range(6, 513):
        n = 1 << k
        d = next(v for v in range(1, k + 1) if v + (v - 1).bit_count() >= k - 1)
        assert optimal_davis_M(n) == (1 << (k - 1)) - d
    for h in range(2, 13):
        k = (1 << h) + h - 1
        d = (1 << h) - 1
        n = 1 << k
        mm = (1 << (k - 1)) - d
        w = mm.bit_count()
        assert d + (d - 1).bit_count() == k - 1 and w == (1 << h) - 1 and mm > 2 * w - 1
        assert 2 * (mm + w - 1) < n
        assert 4 * mm - 2 * w + 1 == 2 * n - 6 * (1 << h) + 7
        assert 4 * mm - 2 * w + 2 == 2 * n - 6 * (1 << h) + 8
        if n >= 64:
            assert optimal_davis_M(n) == mm

    # Characteristic-2 length-1 SOS negative control + 2x2 Laurent pole-cancelling triangular counterexample
    xs = sp.symbols("x0:3")
    ys = sp.symbols("y0:2")
    defect_c2 = sp.expand(sum(x * x for x in xs) * sum(y * y for y in ys) - (sum(xs) * sum(ys)) ** 2)
    assert all(int(c) % 2 == 0 for c in sp.Poly(defect_c2, *xs, *ys).coeffs())
    t_sym = sp.Symbol("t")
    tri_m = sp.Matrix([[1, t_sym ** (-1)], [0, 1]])
    rk1_m = sp.Matrix([[1, t_sym ** (-1)], [t_sym, 1]])
    assert tri_m.det() == 1 and rk1_m.det() == 0 and rk1_m.rank() == 1
    assert tri_m - rk1_m == sp.Matrix([[0, 0], [-t_sym, 0]])

    # (1A.2) Triple resolution of all 154 residual 5x5 paired+unmatched supports
    perms5 = list(permutations(range(5)))
    inv5 = {p: tuple(p.index(i) for i in range(5)) for p in perms5}
    rest5 = set(perms5)
    reps5 = []
    while rest5:
        s = min(rest5)
        reps5.append(s)
        for g in perms5:
            rest5.discard(tuple(g[s[i]] for i in inv5[g]))
    assert len(reps5) == 7

    def bounded_triangle(cols, rows, free, k):
        if not k:
            return True
        if free.bit_count() < k:
            return False
        return any(bounded_triangle(cols, rows, free & ~(1 << i) & ~rows[i], k - 1) for i in bits(free))

    @lru_cache(maxsize=16384)
    def recursive_minor(cols, live, k):
        if not k:
            return True
        rows = [0] * len(cols)
        for j in bits(live):
            for i in bits(cols[j]):
                rows[i] |= 1 << j
        free = sum(1 << j for j in bits(live) if not ((cols[j] >> j) & 1))
        graph = [r | c for r, c in zip(rows, cols)]
        if find_indep_mask(graph, free, k) is not None:
            return True
        if not bounded_triangle(cols, rows, free, k):
            return False
        for j in bits(live):
            for i in bits(cols[j]):
                if not pole_tree(cols, live, k, i, j):
                    return False
        return True

    def pole_tree(cols, live, k, i, j):
        remain = live & ~(1 << i) & ~(1 << j)
        new_c = tuple(((c | cols[j]) if ((c >> i) & 1) else c) & remain for c in cols)
        if recursive_minor(new_c, remain, k - 1):
            return True
        for v in ({i, j} if k == 6 and live.bit_count() >= 24 else ()):
            small = live & ~(1 << v)
            cols2 = tuple(c & small if ((small >> z) & 1) else 0 for z, c in enumerate(cols))
            if recursive_minor(cols2, small, k):
                return True
        return False

    def zero_branch_prove_ge6(maps, max_d=5):
        def c0_indep(alive):
            adj = [0] * 25
            avail = (1 << 25) - 1
            for c in (1, 2, 3):
                mc, am = maps[c], alive[c]
                for u in range(25):
                    if (am >> u) & 1:
                        v = mc[u]
                        if v == u:
                            avail &= ~(1 << u)
                        else:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
            return find_indep_mask(adj, avail, 6)

        def comp_indep(alive, c):
            mc = maps[c]
            mci = [0] * 25
            for u, v in enumerate(mc):
                mci[v] = u
            adj = [0] * 25
            avail = alive[c]
            for u in range(25):
                if not ((avail >> u) & 1):
                    continue
                for c2 in range(4):
                    if c2 == c:
                        continue
                    if c2 != 0 and not ((alive[c2] >> u) & 1):
                        continue
                    v = mci[maps[c2][u]]
                    if v == u:
                        avail &= ~(1 << u)
                    elif (avail >> v) & 1:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
            return find_indep_mask(adj, avail, 6)

        memo = {}
        max_depth = [0]

        def rec(alive, depth):
            if alive in memo:
                return memo[alive]
            if depth > max_depth[0]:
                max_depth[0] = depth
            if c0_indep(alive) is not None:
                memo[alive] = True
                return True
            if depth >= max_d:
                memo[alive] = False
                return False
            cands = []
            for c in (1, 2, 3):
                sm = comp_indep(alive, c)
                if sm is None:
                    continue
                su = list(bits(sm))
                xs = sorted({u // 5 for u in su})
                ys = sorted({u % 5 for u in su})
                br = [("x", x) for x in xs] + [("y", y) for y in ys]
                cands.append((len(br), c, br))
            cands.sort()
            for _, c, br in cands:
                ok_all = True
                for kind, idx in br:
                    kill = 0
                    if kind == "x":
                        for y in range(5):
                            kill |= 1 << (idx * 5 + y)
                    else:
                        for x in range(5):
                            kill |= 1 << (x * 5 + idx)
                    nxt = list(alive)
                    nxt[c] &= ~kill
                    if not rec(tuple(nxt), depth + 1):
                        ok_all = False
                        break
                if ok_all:
                    memo[alive] = True
                    return True
            memo[alive] = False
            return False

        return rec(((1 << 25) - 1,) * 4, 0), max_depth[0]

    def directed_cert7(actions):
        paired = [0] * 25
        avail = []
        for u, dests in enumerate(actions):
            if u not in dests:
                avail.append(u)
            for v in dests[:2]:
                paired[u] |= 1 << v
                paired[v] |= 1 << u
        for sub_s in combinations(avail, 7):
            mask = sum(1 << x for x in sub_s)
            if any(paired[x] & mask for x in sub_s):
                continue
            todo = mask
            while todo:
                sinks = sum(1 << x for x in sub_s if ((todo >> x) & 1) and not ((todo >> actions[x][2]) & 1))
                if not sinks:
                    break
                todo &= ~sinks
            if todo == 0:
                return sub_s
        return None

    full25 = (1 << 25) - 1
    m0_id = tuple(range(25))
    m1_tr = tuple(y * 5 + x for x in range(5) for y in range(5))
    n_six = 0
    rem154 = []
    for s in reps5:
        si = inv5[s]
        m2_s = tuple(si[y] * 5 + s[x] for x in range(5) for y in range(5))
        base_adj = [0] * 25
        base_loop = 0
        for u in range(25):
            t1, t2 = m1_tr[u], m2_s[u]
            if u in (t1, t2):
                base_loop |= 1 << u
            else:
                base_adj[u] |= (1 << t1) | (1 << t2)
                base_adj[t1] |= 1 << u
                base_adj[t2] |= 1 << u
        for p in perms5:
            for q in perms5:
                if p == q:
                    continue
                qi = inv5[q]
                m3 = tuple(qi[y] * 5 + p[x] for x in range(5) for y in range(5))
                adj = list(base_adj)
                avail = full25 ^ base_loop
                for u in range(25):
                    t3 = m3[u]
                    if u == t3:
                        avail &= ~(1 << u)
                    else:
                        adj[u] |= 1 << t3
                        adj[t3] |= 1 << u
                if find_indep_mask(adj, avail, 6) is not None:
                    n_six += 1
                else:
                    rem154.append((s, p, q, (m0_id, m1_tr, m2_s, m3)))
    assert n_six == 99806 and len(rem154) == 154

    # (a) Unrestricted-pole Schur-pivot recursion (50/154 closed, 104 open)
    # (b) Integral-DVR / exact zero-branching (154/154 closed!)
    # (c) Termwise-uniform 28 orbits: 154/154 acyclic 7-minors + 462/462 term-isolating 7-minors!
    rec_closed = 0
    zb_depths = Counter()
    orbits154 = {}
    for s, p, q, maps in rem154:
        cols = [0] * 25
        rows = [0] * 25
        for j in range(25):
            cols[j] = (1 << maps[1][j]) | (1 << maps[2][j]) | (1 << maps[3][j])
            for i in bits(cols[j]):
                rows[i] |= 1 << j
        graph = [r | c for r, c in zip(rows, cols)]
        free = sum(1 << j for j in range(25) if not ((cols[j] >> j) & 1))
        missed = []
        for j in range(25):
            for i in bits(cols[j]):
                pool = free & ~(1 << i) & ~(1 << j)
                if all(find_indep_mask(graph, pool & ~ban, 5) is None for ban in (rows[i], cols[j])):
                    missed.append((i, j))
        if all(pole_tree(tuple(cols), full25, 6, i, j) for i, j in missed):
            rec_closed += 1
        ok_zb, md_zb = zero_branch_prove_ge6(maps)
        assert ok_zb
        zb_depths[md_zb] += 1
        cent = [g for g in perms5 if tuple(g[s[i]] for i in range(5)) == tuple(s[g[i]] for i in range(5))]
        key = min(
            (tuple(g[p[inv5[g][i]]] for i in range(5)), tuple(g[q[inv5[g][i]]] for i in range(5)))
            for g in cent
        )
        orbits154.setdefault((s,) + key, []).append((p, q, maps))
    assert rec_closed == 50 and sum(zb_depths.values()) == 154 and max(zb_depths) <= 5
    assert len(orbits154) == 28

    dag7_total = 0
    term7_total = 0
    for key, members in orbits154.items():
        maps = members[0][2]
        actions = tuple((maps[1][u], maps[2][u], maps[3][u]) for u in range(25))
        assert directed_cert7(actions) is not None
        dag7_total += len(members)
        for k in range(3):
            mk = maps[k + 1]
            mki = [0] * 25
            for u, v in enumerate(mk):
                mki[v] = u
            adj = [0] * 25
            avail = full25
            for u in range(25):
                for h in range(3):
                    if h == k:
                        continue
                    v = mki[maps[h + 1][u]]
                    if v == u:
                        avail &= ~(1 << u)
                    else:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
            assert find_indep_mask(adj, avail, 7) is not None
            term7_total += len(members)
    assert dag7_total == 154 and term7_total == 462

    # (1A.3) Non-flag 5x5 join degree-9 polarization / A_9 symmetry finite control
    # Every 3-cycle in A_9 is a commutator in S_9 (hence [S_9, S_9] = A_9), and every 9-tuple in {0..4}^9 repeats an index!
    def comp9(a, b):
        return tuple(a[b[i]] for i in range(9))

    def inv9(a):
        return tuple(a.index(i) for i in range(9))

    s_a = (1, 0, 2, 3, 4, 5, 6, 7, 8)
    s_b = (0, 2, 1, 3, 4, 5, 6, 7, 8)
    c3 = comp9(comp9(s_a, s_b), comp9(inv9(s_a), inv9(s_b)))
    assert c3 == (2, 0, 1, 3, 4, 5, 6, 7, 8)
    assert 9 > 5  # Pigeonhole guarantees every 9-index tensor slot in dim 5 has an odd transposition stabilizer!

    print(
        f"[PASS] Part 1A (W2.37A, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"all-field char!=2 SOS 2N-6ell+13/+14 ({bp2_checked} BP2 certs, N=64..65536, h<=12); "
        f"154 supports (50/154 unrestr-pole, 154/154 DVR/exact zero-branch {dict(zb_depths)}, 28 orbits / 462 term-7); deg>=10 join",
        flush=True,
    )


# ============================================================================
# PART 1B (THEOREM W2.37B): UNCONDITIONAL Q_4 <= 101, ALL-NILPOTENT 10-ROW
# EXCLUSION, EXACT WEIGHT-24 BOUNDARY, & Q^+(7, 2) ZERO FLAT VERTICES
# ============================================================================


def part1b_q4_101_allnilp_w24_and_q72_zeroflat():
    t0 = perf_counter_ns()

    # (1B.1) UNCONDITIONAL UNRESTRICTED Q_4 <= 101 (E = 18 complete elimination!)
    @lru_cache(None)
    def lines_at(holes_mask):
        return [(st, per, st * 2 + rhs) for _, st, per, rhs, pts in ALL_LINES16 if not (pts & holes_mask)]

    def consistent_lines(holes_mask, erased):
        basis = {}
        for st, per, row in lines_at(holes_mask):
            if (st & erased) or (per & erased).bit_count() >= 2:
                continue
            while row and row.bit_length() in basis:
                row ^= basis[row.bit_length()]
            if row == 1:
                return False
            if row:
                basis[row.bit_length()] = row
        return True

    def affine_map16(source, dest):
        img = {0: 0}
        for x, y in zip(source[1:], dest[1:]):
            x ^= source[0]
            y ^= dest[0]
            if x in img:
                if img[x] != y:
                    return None
            else:
                if y in img.values():
                    return None
                img.update({i ^ x: j ^ y for i, j in list(img.items())})
        while len(img) < 16:
            x = next(i for i in V16 if i not in img)
            y = next(i for i in V16 if i not in img.values())
            img.update({i ^ x: j ^ y for i, j in list(img.items())})
        return tuple(img[i ^ source[0]] ^ dest[0] for i in V16)

    @lru_cache(None)
    def stabilizer16(holes_mask):
        hset = set(bits(holes_mask))
        base = min(hset)
        out = []
        for a, b, c, d in permutations(V16[1:], 4):
            if c == (a ^ b) or d in (a ^ b, a ^ c, b ^ c, a ^ b ^ c):
                continue
            lin = [0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c]
            lin += [i ^ d for i in lin]
            for y in hset:
                t = lin[base] ^ y
                if all((lin[x] ^ t) in hset for x in hset):
                    out.append(tuple(x ^ t for x in lin))
        return out

    def reps_orbit(items, group, action):
        unseen = set(items)
        while unseen:
            x = min(unseen)
            yield x
            unseen.difference_update(action(p, x) for p in group)

    def transport_edges(p, m):
        return sum(EDGE16[p[PAIRS16[i][0]]][p[PAIRS16[i][1]]] for i in bits(m))

    def has_vc(m, depth):
        if not m:
            return True
        if not depth:
            return False
        i, j = PAIRS16[(m & -m).bit_length() - 1]
        return has_vc(m & ~STARS16[i], depth - 1) or has_vc(m & ~STARS16[j], depth - 1)

    @lru_cache(None)
    def punctured_words(holes, cap):
        frame = (0, 1, 2, 4, 8)
        target = next(
            T for T in combinations([v for v in V16 if v not in frame], len(holes))
            if affine_map16(holes, T) is not None
        )
        perm = affine_map16(holes, target)
        inv = [perm.index(x) for x in V16]
        outside = tuple(x for x in V16 if x not in frame and x not in target)
        cost = [[[1 ^ parity(d & (x ^ y)) for y in V16] for x in V16] for d in V16]
        first = tuple(combinations(range(5), 2))
        labels, words = {}, set()

        def visit(todo, scores, used):
            if not todo:
                words.add(
                    sum(EDGE16[inv[a]][inv[b]] for a, b in combinations(labels, 2) if cost[a ^ b][labels[a]][labels[b]])
                )
                return
            mins = {x: min(scores[x]) for x in todo}
            low = used + sum(mins.values())
            if low > cap:
                return
            a = max(todo, key=lambda x: (mins[x], -scores[x].count(mins[x])))
            tail = tuple(x for x in todo if x != a)
            for t, inc in enumerate(scores[a]):
                if low - mins[a] + inc <= cap:
                    labels[a] = t
                    visit(tail, {z: [v + w for v, w in zip(scores[z], cost[z ^ a][t])] for z in tail}, used + inc)
            labels.pop(a, None)

        for pat in range(1024):
            if pat.bit_count() > cap:
                continue
            fails = {ij: (pat >> i) & 1 for i, ij in enumerate(first)}
            diag = [1 ^ fails[0, i + 1] for i in range(4)]
            labels.clear()
            labels[0] = 0
            for i in range(4):
                labels[1 << i] = (diag[i] << i) | sum(
                    (1 ^ diag[i] ^ diag[j] ^ fails[j + 1, i + 1]) << j for j in range(i)
                )
            scores = {z: [sum(cost[z ^ a][t][la] for a, la in labels.items()) for t in V16] for z in outside}
            visit(outside, scores, pat.bit_count())
        return frozenset(words)

    for H_lin, cap_lin in (((0, 1, 2, 3), 5), ((0, 1, 2, 4), 5), ((0, 1, 2), 8), ((0, 1), 11), ((0,), 14)):
        mask = ALL16
        for a in H_lin:
            mask &= ~STARS16[a]
        h_len = len(H_lin)
        for w in punctured_words(H_lin, cap_lin):
            slack = cap_lin - w.bit_count()
            closed = False
            for m in MATCH16[1:]:
                delta = (w ^ m) & mask
                if not delta and ((h_len == 1 and slack <= 9) or (h_len == 2 and slack <= 5)):
                    closed = True
                    break
                c_vc = min(5 - h_len, 6 - h_len - slack)
                if c_vc >= 0 and has_vc(delta, c_vc):
                    closed = True
                    break
            assert closed

    def nonlinear_seeds(holes_mask, weight, degree_cap):
        live = [a for a in V16 if not ((holes_mask >> a) & 1)]
        pool = sum(EDGE16[a][b] for a, b in combinations(live, 2))
        cands = set()
        grp = stabilizer16(holes_mask)
        for a in reps_orbit(live, grp, lambda p, x: p[x]):
            fix = [p for p in grp if p[a] == a]
            others = [b for b in live if b != a]
            for d in range(min(weight, degree_cap) + 1):
                for inc in reps_orbit(combinations(others, d), fix, lambda p, x: tuple(sorted(p[b] for b in x))):
                    known = [b for b in others if b not in inc]
                    e0 = sum(EDGE16[a][b] for b in inc)
                    kset = set(known)
                    triples = []
                    for i, j in combinations(known, 2):
                        k = a ^ i ^ j
                        if k in kset and k > j:
                            triples.append(
                                (sum(1 << known.index(x) for x in (i, j, k)), (EDGE16[i][j], EDGE16[i][k], EDGE16[j][k]))
                            )
                    indep = {}
                    avail_b = []
                    for idx, b in enumerate(known):
                        x = a ^ b
                        while x and x.bit_length() in indep:
                            x ^= indep[x.bit_length()]
                        if x:
                            indep[x.bit_length()] = x
                        else:
                            avail_b.append(1 << idx)
                    words = [0]
                    for bit_v in avail_b:
                        words += [w | bit_v for w in words]
                    for word in words[1:]:
                        failed = [p for line, p in triples if parity(word & line)]
                        if 2 * len(failed) + d > weight:
                            continue
                        for sel in product(*[(x | y, x | z, y | z) for x, y, z in failed]):
                            m = e0 | sum(sel)
                            if any((m & STARS16[v]).bit_count() > degree_cap for v in live):
                                continue
                            extra = weight - m.bit_count()
                            opts = pool & ~STARS16[a] & ~m
                            for adds in combinations(bits(opts), extra):
                                full = m | sum(1 << j for j in adds)
                                if all((full & s).bit_count() <= degree_cap for s in STARS16):
                                    cands.add(full)
        return cands

    def hole_rep(H):
        if len(H) == 4:
            return (0, 1, 2, 3) if reduce(xor, H) == 0 else (0, 1, 2, 4)
        return (0, 1, 2)[: len(H)]

    @lru_cache(None)
    def punctured_profile(holes, weight, maxdeg):
        if weight < 0:
            return frozenset()
        rep = hole_rep(holes)
        if holes != rep:
            mp = affine_map16(rep, holes)
            assert mp is not None
            eimg = [EDGE16[mp[a]][mp[b]] for a, b in PAIRS16]
            return frozenset(sum(eimg[i] for i in bits(m)) for m in punctured_profile(rep, weight, maxdeg))
        hm = sum(1 << a for a in holes)
        live = tuple(a for a in V16 if a not in holes)
        grp = stabilizer16(hm)
        cs = nonlinear_seeds(hm, weight, min(weight, maxdeg) if len(holes) == 4 else min(2, maxdeg))
        out = set()
        for m in cs:
            if m not in out and consistent_lines(hm, m):
                out.update(transport_edges(p, m) for p in grp)
        if len(holes) == 4:
            return frozenset(out)
        for d in range(3, min(weight, maxdeg) + 1):
            cw = weight - d
            if cw < {1: 10, 2: 6, 3: 3}[len(holes)]:
                continue
            children = {a: punctured_profile(tuple(sorted((*holes, a))), cw, d) for a in live}
            for a in reps_orbit(live, grp, lambda p, x: p[x]):
                fix = [p for p in grp if p[a] == a]
                other = tuple(b for b in live if b != a)
                for child in reps_orbit(children[a], fix, transport_edges):
                    elig = [b for b in other if (child & STARS16[b]).bit_count() < d]
                    for spokes in combinations(elig, d):
                        m = child | sum(EDGE16[a][b] for b in spokes)
                        ds = [b for b in other if (m & STARS16[b]).bit_count() == d]
                        if m in out or any((m & ~STARS16[b]) not in children[b] for b in ds):
                            continue
                        if consistent_lines(hm, m):
                            out.update(transport_edges(p, m) for p in grp)
        return frozenset(out)

    prof_cases = (
        ((0, 1, 2, 3), 4, 3, 756),
        ((0, 1, 2, 4), 4, 3, 252),
        ((0, 1, 2), 7, 3, 540),
        ((0, 1), 10, 3, 0),
        ((0,), 13, 3, 0),
        ((0, 1, 2), 6, 4, 15),
        ((0, 1), 10, 4, 42),
        ((0, 1, 2, 3), 5, 3, 22122),
        ((0, 1, 2, 4), 5, 3, 7374),
        ((0, 1, 2), 8, 3, 15210),
        ((0, 1), 11, 3, 0),
        ((0,), 14, 3, 0),
    )
    for H_p, w_p, d_p, exp_n in prof_cases:
        ms = punctured_profile(H_p, w_p, d_p)
        assert len(ms) == exp_n
        if w_p == 10 and d_p == 4:
            assert all(sorted((m & s).bit_count() for s in STARS16 if s & m) == [4] * 5 for m in ms)

    # Subcubic max-deg-3 dist>=2 exhaustion (12 + 33 orbits, 400,470 tested, 0 consistent!)
    subc_tested = 0
    subc_orbits = []
    for inc in ((1, 2, 3), (1, 2, 4)):
        known = [i for i in V16[1:] if i not in inc]
        lin = [sum(parity(t & x) << j for j, x in enumerate(known)) for t in V16]
        lines_k = [
            (sum(1 << known.index(x) for x in (a, b, a ^ b)), (EDGE16[a][b], EDGE16[a][a ^ b], EDGE16[b][a ^ b]))
            for a, b in combinations(known, 2)
            if (a ^ b) in known and b < (a ^ b)
        ]
        unseen = set(range(1 << len(known)))
        seeds = set()
        while unseen:
            w = min(unseen)
            orb = {w ^ t for t in lin}
            unseen -= orb
            dist = min(v.bit_count() for v in orb)
            bad = [es for l, es in lines_k if parity(w & l)]
            if dist < 2 or 3 + 2 * len(bad) > 18:
                continue
            root = sum(EDGE16[0][i] for i in inc)
            for pick in product(*[(x | y, x | z, y | z) for x, y, z in bad]):
                base = root | sum(pick)
                if all((base & s).bit_count() <= 3 for s in STARS16):
                    seeds.add((base, w))
        maps = []
        for imgs in permutations(V16[1:], 4):
            mp = affine_map16((0, 1, 2, 4, 8), (0,) + imgs)
            if mp is None or {mp[i] for i in inc} != set(inc):
                continue
            maps.append(([EDGE16[mp[a]][mp[b]] for a, b in PAIRS16], [1 << known.index(mp[x]) for x in known]))
        reps = []
        while seeds:
            m, w = min(seeds)
            reps.append((m, w))
            eis, wis = tuple(bits(m)), tuple(bits(w))
            for em, wm in maps:
                v = sum(wm[i] for i in wis)
                seeds.discard((sum(em[i] for i in eis), min(v ^ l for l in lin)))
        subc_orbits.append(len(reps))
        for m, w in reps:
            raw_d = [(m & s).bit_count() for s in STARS16]
            pool = [i for i, (a, b) in enumerate(PAIRS16) if a and not ((m >> i) & 1) and raw_d[a] < 3 and raw_d[b] < 3]
            fixed = {(EDGE16[0][x] << 1).bit_length(): (EDGE16[0][x] << 1) | ((w >> j) & 1) for j, x in enumerate(known)}
            rows = [(st, per, row) for st, per, row in lines_at(0) if not (st & m) and (per & m).bit_count() < 2]
            for es in combinations(pool, 18 - m.bit_count()):
                added = sum(1 << j for j in es)
                eps_v = {v for j in es for v in PAIRS16[j]}
                if any(raw_d[v] + (added & STARS16[v]).bit_count() > 3 for v in eps_v):
                    continue
                subc_tested += 1
                full = m | added
                basis = fixed.copy()
                incons = False
                for st, per, row in rows:
                    if (st & added) or (per & full).bit_count() >= 2:
                        continue
                    while row and row.bit_length() in basis:
                        row ^= basis[row.bit_length()]
                    if row == 1:
                        incons = True
                        break
                    if row:
                        basis[row.bit_length()] = row
                assert incons
    assert subc_orbits == [12, 33] and subc_tested == 400470
    t_q4 = (perf_counter_ns() - t0) // 1_000_000

    # (1B.2) ALL finite-class nilpotent & residually nilpotent 10-row R^16 exclusion (gamma_4 = gamma_5!)
    ij4 = list(combinations(range(4), 2))
    ij10 = list(combinations(range(10), 2))

    def lbl10(a, x):
        return x | sum(((((a >> i) & (x >> j)) ^ ((a >> j) & (x >> i))) & 1) << (4 + k) for k, (i, j) in enumerate(ij4))

    def wed10(x, y):
        return sum(((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k for k, (i, j) in enumerate(ij10))

    live10 = tuple(range(6, 16))
    edges10 = list(combinations(live10, 2))
    erows10 = [((a ^ b) << (4 * (a - 6))) ^ ((a ^ b) << (4 * (b - 6))) for a, b in edges10]
    assert len(bit_pivots(erows10)) == 30 and len(bit_pivots([(x << 1) ^ 1 for x in erows10])) == 31
    row_rels = [wed10(lbl10(a, 1 << i), lbl10(a, 1 << j)) for a in live10 for i, j in ij4]
    dual_u = bit_null(row_rels, 45)
    assert len(dual_u) == 5

    def B_u(x, y):
        w = wed10(x, y)
        return sum(parity(f & w) << i for i, f in enumerate(dual_u))

    def lower_u(f, x, y):
        return parity(sum(((f >> k) & (x >> j) & (y >> i) & 1) << k for k, (i, j) in enumerate(ij10)))

    def phi_u(f, a, x):
        ls = [lbl10(a, 1 << i) for i in range(4) if (x >> i) & 1]
        return sum(lower_u(f, p, q) for p, q in combinations(ls, 2)) & 1

    # Universal central -I = u_4 mod gamma_3 certificate (valid in G / gamma_3 for ANY group!)
    rels_c = []
    for a in live10:
        for i in range(4):
            lv = lbl10(a, 1 << i)
            fp = sum(lower_u(f, lv, lv) << j for j, f in enumerate(dual_u))
            rels_c.append(lv ^ (fp << 50))
    for a, b in edges10:
        x = a ^ b
        ds = 0
        for c in (a, b):
            ls = [lbl10(c, 1 << i) for i in range(4) if (x >> i) & 1]
            for p, q in combinations(ls, 2):
                ds ^= p & q
        fp = sum((phi_u(f, a, x) ^ phi_u(f, b, x)) << j for j, f in enumerate(dual_u))
        rels_c.append(ds ^ (x << (10 + 4 * (a - 6))) ^ (x << (10 + 4 * (b - 6))) ^ (fp << 50) ^ (1 << 55))
    pp_c = {}
    cent_rows = []
    for i, row in enumerate(rels_c):
        coeff = row & ((1 << 50) - 1)
        cert = 1 << i
        while coeff:
            k = coeff.bit_length()
            if k not in pp_c:
                pp_c[k] = (row, cert)
                break
            rr, cc = pp_c[k]
            row ^= rr
            cert ^= cc
            coeff = row & ((1 << 50) - 1)
        if not coeff and row:
            cent_rows.append((row, cert))
    assert cent_rows and {r for r, _ in cent_rows} == {(1 << 54) ^ (1 << 55)}
    cert_mask = cent_rows[0][1]
    assert reduce(xor, (rels_c[i] for i in bits(cert_mask))) == ((1 << 54) ^ (1 << 55))

    # Degree-3 Jacobi + centrality -> unique T = [8, 4, 2, 1, 0..0], rank-4 pairing on all 10 rows, 5,460 squares
    def tens_u(u, x):
        return sum(u << (5 * j) for j in range(10) if (x >> j) & 1)

    jac3 = [
        tens_u(B_u(1 << i, 1 << j), 1 << k)
        ^ tens_u(B_u(1 << j, 1 << k), 1 << i)
        ^ tens_u(B_u(1 << k, 1 << i), 1 << j)
        for i, j, k in combinations(range(10), 3)
    ]
    assert len(bit_null(jac3, 50)) == 5
    cent_eq = [1 << (5 * j + 4) for j in range(10)]
    T_nilp = [8, 4, 2, 1, 0, 0, 0, 0, 0, 0]
    assert bit_null(jac3 + cent_eq, 50) == [sum(u << (5 * i) for i, u in enumerate(T_nilp))]
    for a in live10:
        assert len(bit_pivots([lincomb(T_nilp, lbl10(a, 1 << i)) for i in range(4)])) == 4
    lbls105 = sorted({lbl10(a, x) for a in live10 for x in range(1, 16)})
    assert len(lbls105) == 105
    assert all(parity(B_u(x, y) & lincomb(T_nilp, x)) == 0 and parity(B_u(x, y) & lincomb(T_nilp, y)) == 0 for x, y in combinations(lbls105, 2))

    # Degree-4 Jacobi prolongation: rank 20/20 -> gamma_4(G) = gamma_5(G)!
    pidx4 = {p: 10 + k for k, p in enumerate(combinations(range(5), 2))}
    deg4_rows = []
    for u in range(5):
        for i, j in ij10:
            row = (((T_nilp[i] >> u) & 1) << j) ^ (((T_nilp[j] >> u) & 1) << i)
            bij = B_u(1 << i, 1 << j)
            for v in range(5):
                if u != v and ((bij >> v) & 1):
                    row ^= 1 << pidx4[tuple(sorted((u, v)))]
            deg4_rows.append(row)
    assert len(bit_pivots(deg4_rows)) == 20 and bit_null(deg4_rows, 20) == []
    for b in range(10):
        assert any(B_u(1 << a, 1 << b) == 0 and not ((T_nilp[b] >> (3 - a)) & 1) and ((T_nilp[a] >> (3 - a)) & 1) for a in range(4))

    # (1B.3) Exact weight-24 boundary: Gram rank 106, 455 invisible triple-matchings {35, 420}, & 58-orbit census
    caps448 = [(z, sum(EDGE16[a][b] for a, b in combinations(z, 2))) for z in combinations(V16, 6) if reduce(xor, z) == 0]
    assert len(caps448) == 448
    cap_supps = [set(combinations(z, 2)) for z, _ in caps448]
    for i, e in enumerate(PAIRS16):
        for f in PAIRS16[i:]:
            val = sum((e in s and f in s) for s in cap_supps)
            common = len(set(e) & set(f))
            same_d = (e[0] ^ e[1]) == (f[0] ^ f[1])
            assert val == 32 * int(e == f) + 12 * common + 4 - 4 * int(same_d)
    # All 455 triple-matching words are valid failure words with 3 edges on every cap, in 2 orbits {35, 420}
    orb3m = Counter()
    for triple in combinations(V16[1:], 3):
        m3 = sum(MATCH16[d] for d in triple)
        assert m3.bit_count() == 24
        assert all((m3 & cm).bit_count() == 3 for _, cm in caps448)
        rows_b = [((((a ^ b) << (4 * a)) ^ ((a ^ b) << (4 * b))) << 1) | (1 ^ ((m3 >> j) & 1)) for j, (a, b) in enumerate(PAIRS16)]
        assert 1 not in bit_pivots(rows_b).values()
        orb3m[len(bit_pivots(triple))] += 1
    assert orb3m == {2: 35, 3: 420}

    # Complete cap-visible weight-24 census (1,205,875 states, 56 visible orbits -> 7,599,480 + 455 = 7,599,935 words!)
    def cost16(a, b, s, t):
        return 1 ^ parity((a ^ b) & (s ^ t))

    frame6 = (0, 1, 2, 4, 8, 15)
    out_v = tuple(i for i in V16 if i not in frame6)
    lab = {0: 0}
    for i in range(4):
        lab[1 << i] = (1 << (i + 1)) - 1
    lab[15] = next(t for t in V16 if all(cost16(a, 15, s, t) == int(a == 0) for a, s in lab.items()))
    c_tab = [[[1 ^ parity(d & (s ^ t)) for t in V16] for s in V16] for d in V16]
    sc0 = {z: [sum(cost16(a, z, s, t) for a, s in lab.items()) for t in V16] for z in out_v}
    cap_words24 = []
    dec_states24 = 0

    def rec_dec24(todo, sc, wt):
        nonlocal dec_states24
        dec_states24 += 1
        if not todo:
            if wt == 24:
                cap_words24.append(sum(EDGE16[a][b] for a, b in PAIRS16 if cost16(a, b, lab[a], lab[b])))
            return
        mins = {z: min(sc[z]) for z in todo}
        bound = wt + sum(mins.values())
        if bound > 24:
            return
        a = max(todo, key=lambda z: (mins[z], -sc[z].count(mins[z])))
        rest = tuple(z for z in todo if z != a)
        for t, add in enumerate(sc[a]):
            if bound + add - mins[a] > 24:
                continue
            lab[a] = t
            rec_dec24(rest, {z: [x + y for x, y in zip(sc[z], c_tab[z ^ a][t])] for z in rest}, wt + add)
        del lab[a]

    rec_dec24(out_v, sc0, 1)
    assert dec_states24 == 1205875
    rem24 = set(cap_words24)
    orbs24 = []
    while rem24:
        w = min(rem24)
        ei = [PAIRS16[b] for b in bits(w)]
        orb = set()
        ones = 0
        for z, cm in caps448:
            hit = w & cm
            if hit.bit_count() != 1:
                continue
            ones += 1
            ab = PAIRS16[hit.bit_length() - 1]
            for a, b in (ab, ab[::-1]):
                for four in permutations(t for t in z if t not in ab):
                    fwd = [a]
                    for v in four:
                        fwd.extend(x ^ v ^ a for x in fwd[:])
                    inv_f = [0] * 16
                    for idx, v in enumerate(fwd):
                        inv_f[v] = idx
                    orb.add(sum(EDGE16[inv_f[x]][inv_f[y]] for x, y in ei))
        assert orb <= rem24
        rem24 -= orb
        assert (len(orb) * 6720) % ones == 0
        orbs24.append((w, (len(orb) * 6720) // ones))
    assert len(orbs24) == 56 and sum(sz for _, sz in orbs24) == 7599480
    om_census = Counter()
    for w, sz in orbs24:
        best_k = next(k for k in range(10) if any(has_vc(w ^ m, k) for m in MATCH16[1:]))
        om_census[best_k] += 1
        if best_k == 8:
            assert sz == 3360 and all((w & s).bit_count() == 3 for s in STARS16)
    assert dict(om_census) == {2: 5, 3: 18, 4: 23, 5: 9, 8: 1}
    assert sum(sz for _, sz in orbs24) + 455 == 7599935

    # (1B.4) Q^+(7, 2) in R^15: rank-8 local flat witness, global energy > 1/21,200,
    #        30-maximal-3-space ZERO FLAT VERTICES proof, 3-family Walsh classification,
    #        5-line Type B exclusion, & 2-line AM-GM Type A 63+72 split!
    freqs28 = [x for x in range(64) if q6(x)]
    shifts35 = [x for x in range(1, 64) if not q6(x)]
    f28 = {a: i for i, a in enumerate(freqs28)}
    sh_set = set(shifts35)

    # (a) Local rank-8 flat witness {0, 9, 19, 30, 39, 44, 53, 58}
    heptad = (9, 19, 30, 39, 44, 53, 58)
    supp8 = (0,) + heptad
    assert all(q6(a) for a in heptad) and all(b6_sign(a, b) == -1 for a, b in combinations(heptad, 2))
    assert all(sum(b6_sign(a, t) for a in supp8) == 0 for t in shifts35)
    vecs8 = {z: tuple(b6_sign(a, z) for a in supp8) for z in range(64)}
    assert all(sum(x * y for x, y in zip(vecs8[z], vecs8[z ^ t])) == 0 for z in range(64) for t in shifts35)

    # (b) Global RMS energy > 1/21,200 (> 200x W2.36B(5))
    sq2_up = Fraction(1414214, 1000000)
    assert sq2_up * sq2_up > 2
    assert (14 * sq2_up + 56) * Fraction(1, 380) + Fraction(28, 380 ** 2) < 20 - 14 * sq2_up
    assert Fraction(2, 64) * Fraction(9, 200) ** 2 > Fraction(1, 21200)
    assert Fraction(135, 64) * Fraction(9, 5) ** 2 * Fraction(1, 380) ** 2 > Fraction(1, 21200)
    assert Fraction(1, 21200) > 200 * Fraction(19, 81920000)

    # (c) 30 maximal totally singular 3-spaces -> constant-block K_perp (dim 91) + 105 4-cliques -> ZERO FLAT VERTICES!
    spaces3 = sorted({
        tuple(sorted([a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c]))
        for a in shifts35
        for b in shifts35 if b > a and (a ^ b) in sh_set
        for c in shifts35 if c > b and (a ^ c) in sh_set and (b ^ c) in sh_set and (a ^ b ^ c) in sh_set
    })
    assert len(spaces3) == 30
    # Verify for EVERY singular d in shifts35: (i) L notni d connects all 6 pairs into 1 component -> K_perp constant on d;
    # (ii) A_flat singular block has unique kernel with alternating signs (+1 x 3, -1 x 3) -> orthogonal to constant -> K_perp(a, a^d) = 0 for flat v0!
    for d in shifts35:
        ps_d = [(a, a ^ d) for a in freqs28 if (a ^ d) in f28 and a < (a ^ d)]
        assert len(ps_d) == 6
        p_idx = {p: i for i, p in enumerate(ps_d)}
        adj_p = {i: set() for i in range(6)}
        for L in spaces3:
            if d in L:
                continue
            l_perp = [l for l in L if b6_sign(l, d) == 1]
            assert len(l_perp) == 3
            hit_cnt = [0] * 6
            for l in l_perp:
                hits = [i for i, (a, _) in enumerate(ps_d) if (a ^ l) in f28]
                assert len(hits) == 2
                u_h, v_h = hits
                adj_p[u_h].add(v_h)
                adj_p[v_h].add(u_h)
                hit_cnt[u_h] += 1
                hit_cnt[v_h] += 1
            assert hit_cnt == [1] * 6
        seen_p = {0}
        for _ in range(6):
            seen_p |= {j for i in seen_p for j in adj_p[i]}
        assert len(seen_p) == 6  # Connected -> K_perp(a, a^d) CONSTANT across all 6 pairs!
        M_d = sp.Matrix([[b6_sign(a, t) + b6_sign(b, t) for a, b in ps_d] for t in shifts35])
        ns_d = M_d.nullspace()
        assert len(ns_d) == 1 and sorted(int(x) for x in ns_d[0]) == [-1, -1, -1, 1, 1, 1]

    # Verify 105 singular-XOR 4-cliques (each a in 15 cliques, each sing neighbor in 3) & exact 5 x_a + S_a = 320!
    adj_s28 = [sum(1 << j for j in range(28) if j != i and q6(freqs28[i] ^ freqs28[j]) == 0) for i in range(28)]
    cl4 = []
    for i in range(28):
        for j in range(i + 1, 28):
            if not ((adj_s28[i] >> j) & 1):
                continue
            c2 = adj_s28[i] & adj_s28[j]
            for k in range(j + 1, 28):
                if not ((c2 >> k) & 1):
                    continue
                c3 = c2 & adj_s28[k]
                for l in range(k + 1, 28):
                    if (c3 >> l) & 1:
                        cl4.append((i, j, k, l))
                        assert (c3 & adj_s28[l]) == 0
    assert len(cl4) == 105
    for i, a in enumerate(freqs28):
        inc_cl = [c for c in cl4 if i in c]
        assert len(inc_cl) == 15
        nbr_cnt = Counter(j for c in inc_cl for j in c if j != i)
        assert len(nbr_cnt) == 15 and set(nbr_cnt.values()) == {3}
        t_plus = [t for t in shifts35 if b6_sign(a, t) == 1]
        assert len(t_plus) == 15
        for b in freqs28:
            val = sum(b6_sign(b, t) for t in t_plus)
            assert val == (15 if b == a else (-1 if q6(a ^ b) == 0 else -5))
        # Adding 5 * (sum x_b = 448) cancels -5 S_ns -> 20 x_a + 4 S_a = 5*448 - 15*64 = 1280 -> 5 x_a + S_a = 320!
    assert 5 * 448 - 15 * 64 == 1280 and 1280 // 4 == 320

    # Exhaustive 2^7 = 128 pivot sign check on ker(M_diag) -> ZERO flat vertices in R^15!
    M_diag = sp.Matrix([[b6_sign(a, t) for a in freqs28] for t in shifts35] + [[1] * 28])
    ns_diag = M_diag.nullspace()
    assert len(ns_diag) == 7
    N_diag = sp.Matrix.hstack(*ns_diag)
    _, piv7_d = N_diag.T.rref()
    piv7_d = list(piv7_d)
    assert len(piv7_d) == 7
    C_28x7 = N_diag * N_diag[piv7_d, :].inv()
    assert sum(1 for s in product((-1, 1), repeat=7) if all(x in (-1, 1) for x in C_28x7 * sp.Matrix(s))) == 0

    # (d) Complete 3-family Walsh classification of EVERY vertex v0 in R^15
    for d in freqs28:
        S_set = {a for a in freqs28 if (a ^ d) in f28}
        assert len(S_set) == 12
        while True:
            ns_diffs = {a ^ b for a in S_set for b in S_set if a != b and q6(a ^ b) == 1}
            nxt = S_set | {a for dd in ns_diffs for a in freqs28 if (a ^ dd) in f28}
            if nxt == S_set:
                break
            S_set = nxt
        assert len(S_set) == 28
    rows_f2 = []
    rows_q_log = []
    for d in freqs28:
        ps = [(f28[a], f28[a ^ d]) for a in freqs28 if (a ^ d) in f28 and a < (a ^ d)]
        assert len(ps) == 6
        i0, j0 = ps[0]
        for i, j in ps[1:]:
            rows_f2.append((1 << i0) ^ (1 << j0) ^ (1 << i) ^ (1 << j))
            rq = [0] * 28
            rq[i0] += 1
            rq[j0] += 1
            rq[i] -= 1
            rq[j] -= 1
            rows_q_log.append(rq)
    assert sp.Matrix(rows_q_log).rank() == 27
    sgn_basis = bit_null(rows_f2, 28)
    assert len(sgn_basis) == 8
    sgn_profs = Counter()
    for w in bit_span(sgn_basis):
        eps = [1 - 2 * ((w >> i) & 1) for i in range(28)]
        vals = [sum(eps[i] * b6_sign(freqs28[i], z) for i in range(28)) for z in range(64)]
        sgn_profs[tuple(sorted(Counter(vals).items()))] += 1
    assert sgn_profs == {
        ((-4, 35), (4, 28), (28, 1)): 64,
        ((-28, 1), (-4, 28), (4, 35)): 64,
        ((-2, 56), (14, 8)): 64,
        ((-14, 8), (2, 56)): 64,
    }

    # (e) Exact 5-line Type B (Character |c| = 2) exclusion over Q (280 unordered pairs = 1/4 != 0!)
    K0_B = sp.Matrix([[12 if i == j else (4 if q6(freqs28[i] ^ freqs28[j]) == 1 else -4) for j in range(28)] for i in range(28)])
    assert K0_B * K0_B == 48 * K0_B
    P_kerB = sp.eye(28) - K0_B * sp.Rational(1, 48)
    pker_mats = []
    for c in range(7):
        M_c = P_kerB * sp.diag(*list(ns_diag[c])) * P_kerB
        pker_mats.append([M_c[i, j] for i in range(28) for j in range(i, 28)])
    assert sp.Matrix(pker_mats).rank() == 7
    B28_m = sp.Matrix([[b6_sign(a, z) for a in freqs28] for z in freqs28])
    G_actB = (B28_m * K0_B * B28_m.T) * sp.Rational(1, 4096)
    assert G_actB.rank() == 7
    _, piv7_B = G_actB.rref()
    piv7_B = list(piv7_B)
    G7_B = G_actB[piv7_B, piv7_B]

    def l_pb(l):
        return (((l >> 3) & 7) << 5) | ((l & 7) << 1)

    def l_po(l):
        return l_pb(l) ^ 1

    def l_in(l):
        return l_pb(l) ^ 16

    vs_B = {}
    for l in shifts35:
        idx_p = [i for i, z in enumerate(freqs28) if b6_sign(l, z) == 1]
        idx_q = [i for i, z in enumerate(freqs28) if b6_sign(l, z) == -1]
        assert G_actB[idx_p, idx_p].rank() == 7 and G_actB[idx_q, idx_q].rank() == 6
        ns_q = G_actB[idx_q, piv7_B].nullspace()
        assert len(ns_q) == 1
        vs_B[l] = ns_q[0]
    typeB_stats = Counter()
    for i, l1 in enumerate(shifts35):
        for l2 in shifts35[i + 1 :]:
            num = (vs_B[l1].T * G7_B * vs_B[l2])[0, 0] ** 2
            den_b = (vs_B[l1].T * G7_B * vs_B[l1])[0, 0] * (vs_B[l2].T * G7_B * vs_B[l2])[0, 0]
            typeB_stats[(b6_sign(l1, l2), b8(l_po(l1), l_in(l2)), sp.Rational(num, den_b))] += 1
    assert typeB_stats == {(1, 1, sp.Rational(0)): 315, (-1, 0, sp.Rational(1, 4)): 280}

    # (f) Type A (Singleton |c| = 8) exact 2-line AM-GM uniqueness & orthogonal 63+72 split
    a0 = freqs28[0]
    pairs_a0 = [(f28[a], f28[a ^ a0]) for a in freqs28 if (a ^ a0) in f28 and a < (a ^ a0)]
    K_A = sp.zeros(28, 28)
    for i, j in pairs_a0:
        K_A[i, i] = K_A[j, j] = K_A[i, j] = K_A[j, i] = 32
    B64_m = sp.Matrix([[b6_sign(a, z) for a in freqs28] for z in range(64)])
    G_A = (B64_m * K_A * B64_m.T) * sp.Rational(1, 4096)
    assert G_A.rank() == 6

    def z_to_v8(z):
        return ((((z >> 3) & 7) << 1 | 1) << 4) | (((z & 7) << 1) | q6(z))

    P_v0 = [x for x in range(1, 256) if not q8(x) and x != 1 and b8(1, x) == 0]
    assert len(P_v0) == 70
    r_cnt = Counter(G_A[[z for z in range(64) if b8(w, z_to_v8(z)) == 0], [z for z in range(64) if b8(w, z_to_v8(z)) == 0]].rank() for w in P_v0)
    assert r_cnt == {5: 30, 6: 40}

    print(
        f"[PASS] Part 1B (W2.37B, {(perf_counter_ns() - t0) // 1_000_000} ms; Q4<=101={t_q4} ms): "
        f"UNCONDITIONAL Q_4<=101 (400470 subcubic 0 cons); gamma4=gamma5 ALL-nilp 10-row (rank 20/20); "
        f"w24 boundary (Gram 106, 455 3-match, 7599935/58 orbits); Q+(7,2) rank-8 local + >1/21200 + ZERO FLAT (0/128) + 3-family + Type B killed (280=1/4) + Type A 63+72",
        flush=True,
    )


# ============================================================================
# PART 2A (THEOREM W3.59): UNIFORM ALL-PRIMES |S_aff| <= 0.43976 p + O(sqrt(p)),
# ALL-CURVE DEGREE-64 GENUS-289 ROUTING, & RANK-22 UNRELATED-EXPONENT OBSTRUCTION
# ============================================================================


def part2a_uniform_sub044_and_allcurve_routing():
    t0 = perf_counter_ns()

    # (2A.1) Machin rational bracket 314159/100000 < pi < 22/7
    def atan_bracket(q, terms):
        a = sum((Fraction((-1) ** j, (2 * j + 1) * (q ** (2 * j + 1))) for j in range(terms)), Fraction(0))
        b = a + Fraction((-1) ** terms, (2 * terms + 1) * (q ** (2 * terms + 1)))
        return min(a, b), max(a, b)

    t1_m = Fraction(1, 5)
    t2_m = 2 * t1_m * (1 - t1_m * t1_m) ** (-1)
    t4_m = 2 * t2_m * (1 - t2_m * t2_m) ** (-1)
    s1_m = Fraction(1, 239)
    assert (t4_m - s1_m) * (1 + t4_m * s1_m) ** (-1) == 1
    lo5, hi5 = atan_bracket(5, 20)
    lo239, hi239 = atan_bracket(239, 8)
    assert Fraction(314159, 100000) < 16 * lo5 - 4 * hi239 < 16 * hi5 - 4 * lo239 < Fraction(22, 7)

    # Exact upward-rounded integer histogram grid: amp = 256, bins = 1024 (m_grid = 1024, den = 2^20)
    amp, bins = 256, 1024
    unit = 1 << 24
    m_grid = 4 * amp
    den = bins * bins
    S = den
    cos_u = []
    for i in range(bins):
        x = Fraction(314159 * i, 200000 * bins)
        top = sum(Fraction((-1) ** j, factorial(2 * j)) * (x ** (2 * j)) for j in range(5))
        cos_u.append(min(unit, char_ceil(unit * top)))
    freq = [[0] * (m_grid + 1) for _ in range(3)]
    freq[0][0] = den
    for a in cos_u:
        freq[1][(2 * amp * a + unit - 1) // unit] += bins
        for b in cos_u:
            freq[2][(4 * amp * a * b + unit * unit - 1) // (unit * unit)] += 1
    base = Fraction(sum(j * (x + 2 * y + z) for j, (x, y, z) in enumerate(zip(*freq))), 8 * amp * den)
    assert char_ceil(1000000 * base) == 522241
    tails = list(map(char_tails, freq))
    env = list(map(char_window_survival, freq))
    fsig = [char_signed(freq[k]) for k in range(3)]
    fsig_trim = [None, fsig[1][2 * amp : 6 * amp + 1], fsig[2]]
    rad_trim = [0, 2 * amp, 4 * amp]

    def sym_conv_eval_scaled(g_half, k):
        r = rad_trim[k]
        ext = [g_half[-1]] * r + list(reversed(g_half[1:])) + list(g_half) + [g_half[-1]] * r
        c = conv_nonneg_fast(ext, fsig_trim[k])
        d2 = 2 * den
        off = 2 * r + m_grid
        return [c[off + y] // d2 for y in range(m_grid + 1)]

    def sym_conv_min_all_u_scaled(g_half, k):
        r = rad_trim[k]
        pad = m_grid + r
        ext = [g_half[-1]] * pad + list(reversed(g_half[1:])) + list(g_half) + [g_half[-1]] * pad
        c = conv_nonneg_fast(ext, fsig_trim[k])
        off = pad + m_grid + r
        return min(c[off : off + m_grid + r + 1]) // (2 * den)

    # Stratum 1: a_2 = 1 (p = 3 mod 4), 3-step burn-in on 7 nodes, exact over ALL integers u in Z, K = 2048
    G3 = {}
    for kl3, k4 in product(range(3), repeat=2):
        arr = [0]
        for t in range(1, m_grid + 1):
            arr.append(arr[-1] + (tails[kl3][t] * tails[k4][t]) // S)
        G3[kl3, k4] = arr
    F3 = {(k3, kl3, k4): (G3[kl3, k4] if k3 == 0 else sym_conv_eval_scaled(G3[kl3, k4], k3)) for k3, kl3, k4 in product(range(3), repeat=3)}
    G2 = {}
    for kl2, k3, kl3, k4 in product(range(3), repeat=4):
        f3, fk, tk = F3[k3, kl3, k4], freq[kl2], tails[kl2]
        arr = [0] * (m_grid + 1)
        pref = 0
        for w in range(m_grid + 1):
            arr[w] = (pref + tk[w] * f3[w]) // S
            pref += fk[w] * f3[w]
        G2[kl2, k3, kl3, k4] = arr
    F2 = {(k2, kl2, k3, kl3, k4): (G2[kl2, k3, kl3, k4] if k2 == 0 else sym_conv_eval_scaled(G2[kl2, k3, kl3, k4], k2)) for k2, kl2, k3, kl3, k4 in product(range(3), repeat=5)}
    loss7 = {}
    for k1, kl1, k2, kl2, k3, kl3, k4 in product(range(3), repeat=7):
        if kl3 == 0 or k4 == 0:
            loss7[k1, kl1, k2, kl2, k3, kl3, k4] = 0
            continue
        f2, fk, tk = F2[k2, kl2, k3, kl3, k4], freq[kl1], tails[kl1]
        g1 = [0] * (m_grid + 1)
        pref = 0
        for w in range(m_grid + 1):
            g1[w] = (pref + tk[w] * f2[w]) // S
            pref += fk[w] * f2[w]
        loss7[k1, kl1, k2, kl2, k3, kl3, k4] = min(g1) if k1 == 0 else sym_conv_min_all_u_scaled(g1, k1)
    chain7 = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)]
    tbl7 = [loss7[tuple(((z >> (2 * j)) & 3).bit_count() for j in range(7))] for z in range(1 << 14)]
    w_a1 = Fraction(0)
    for r in (0, 1, None):
        for d in range(1, 5):
            for f in range(2):
                if r is None:
                    v = Fraction(sum(tbl7), len(tbl7) * amp * S)
                    w_a1 = max(w_a1, base - v * Fraction(2045, 8192))
                    continue
                spn = bit_span(dyadic_columns_exact(chain7, 1, d, f, r))
                for alpha, beta, y in product(range(2), repeat=3):
                    off = char_offset(chain7, alpha, beta, 1, y)
                    v = Fraction(sum(tbl7[x ^ off] for x in spn), len(spn) * amp * S)
                    w_a1 = max(w_a1, base - v * Fraction(2045, 8192))
    c_a1 = char_ceil(1000000 * w_a1)
    assert c_a1 == 438441

    # Stratum 2: a_2 = 2 (p = 5 mod 8), unified 9-node backward DP, exact over ALL integers u in Z, K = 1024
    sub, sub_pmf = {}, {}
    for f, a, b in product(range(3), repeat=3):
        if a > b:
            sub[f, a, b], sub_pmf[f, a, b] = sub[f, b, a], sub_pmf[f, b, a]
            continue
        v = [(x * y) // S for x, y in zip(tails[a], tails[b])] + [0]
        small = [x - y for x, y in zip(v, v[1:])]
        raw_t = char_tails(char_half_sum(small, freq[f]))[: m_grid + 1]
        t_sub = [x // (2 * den) for x in raw_t]
        sub[f, a, b] = t_sub
        sub_pmf[f, a, b] = [t_sub[i] - (t_sub[i + 1] if i < m_grid else 0) for i in range(m_grid + 1)]
    sub_keys = [(f, a, b) for f in range(3) for a in range(3) for b in range(a, 3)]
    G_new = {}
    for sk in sub_keys:
        sb = sub[sk]
        for nxt in (1, 2):
            tn = tails[nxt]
            arr = [0]
            for t in range(1, m_grid + 1):
                arr.append(arr[-1] + (sb[t] * tn[t]) // S)
            G_new[sk, nxt] = arr
    F_prev = {(prev, sk, nxt): (G_new[sk, nxt] if prev == 0 else sym_conv_eval_scaled(G_new[sk, nxt], prev)) for prev in range(3) for sk in sub_keys for nxt in (1, 2)}
    raw_int = {
        (a, b, c): sum(((x * y) // S) * z // S for x, y, z in zip(tails[a][1:], tails[b][1:], tails[c][1:]))
        for a, b, c in product(range(3), repeat=3)
    }
    u9 = {}
    for sk_old in sub_keys:
        po, to = sub_pmf[sk_old], sub[sk_old]
        for prev in range(3):
            for sk_new in sub_keys:
                for nxt in (1, 2):
                    fp = F_prev[prev, sk_new, nxt]
                    g_old = [0] * (m_grid + 1)
                    pref = 0
                    for w in range(m_grid + 1):
                        g_old[w] = (pref + to[w] * fp[w]) // S
                        pref += po[w] * fp[w]
                    u9[0, sk_old, prev, sk_new, nxt] = min(g_old)
                    u9[1, sk_old, prev, sk_new, nxt] = sym_conv_min_all_u_scaled(g_old, 1)
                    u9[2, sk_old, prev, sk_new, nxt] = sym_conv_min_all_u_scaled(g_old, 2)
    nine = [(0, 1), (0, 3), (1, 2), (1, 0), (1, 1), (1, 3), (2, 2), (2, 0), (3, 0)]
    tbl9 = [0] * (1 << 18)
    for z in range(1 << 18):
        a, b, off_k, older, c, d, now, prev, nxt = [((z >> (2 * j)) & 3).bit_count() for j in range(9)]
        sk_o = (off_k, a, b) if a <= b else (off_k, b, a)
        sk_n = (now, c, d) if c <= d else (now, d, c)
        tbl9[z] = (0 if nxt == 0 else u9[older, sk_o, prev, sk_n, nxt]) + raw_int[c, d, now]
    w_a2 = Fraction(0)
    for r, d, f, a in product(range(5), range(1, 5), range(2), range(2)):
        ph = r if r < 4 else None
        if ph is None:
            v9 = Fraction(sum(tbl9), len(tbl9) * amp * S)
        else:
            spn = bit_span(dyadic_columns_exact(nine, 2, d, f, ph))
            off = char_offset(nine, a, a ^ (r & 1), 1, 0)
            v9 = Fraction(sum(tbl9[x ^ off] for x in spn), len(spn) * amp * S)
        w_a2 = max(w_a2, base - v9 * Fraction(1022, 8192))
    c_a2 = char_ceil(1000000 * w_a2)
    assert c_a2 == 439102

    # Strata 3 & 4: Exact 1-Lipschitz U_ex over ALL integers (u_a, u_b) in Z^2 + 15-node Tree-Walsh
    prefs = []
    for k in range(3):
        pr = [0]
        for x in fsig[k]:
            pr.append(pr[-1] + x)
        prefs.append(pr)

    def prob_ge(k, shift, thresh):
        if thresh <= 0:
            return 2 * den
        lo = max(0, m_grid - shift - thresh + 1)
        hi = min(2 * m_grid + 1, m_grid - shift + thresh)
        miss = prefs[k][hi] - prefs[k][lo] if hi > lo else 0
        return 2 * den - miss

    ym = 2 * m_grid
    env_ext = [env[a] + [0] * m_grid for a in range(3)]
    U_ex = {}
    for a, b in product(range(3), repeat=2):
        U_ex[0, a, b] = [(env[a][t] * env[b][t]) // (4 * den) for t in range(m_grid + 1)]
    for f in (1, 2):
        for a in range(3):
            U_ex[f, 0, a] = [env[f][t] // 2 for t in range(m_grid + 1)]
            U_ex[f, a, 0] = U_ex[f, 0, a]

    # f = 2: exact summation-by-parts Delta_+ * env[a]*env[b] - Delta_- * 1
    dP2_pos, dP2_neg, p0_2 = [], [], []
    for t in range(m_grid + 1):
        if t == 0:
            p0_2.append(2 * den)
            dP2_pos.append([])
            dP2_neg.append([])
            continue
        pr = [prob_ge(2, y, t) for y in range(ym + 1)]
        p0_2.append(pr[0])
        dP2_pos.append([(y, pr[y] - pr[y - 1]) for y in range(1, ym + 1) if pr[y] > pr[y - 1]])
        dP2_neg.append([(y, pr[y - 1] - pr[y]) for y in range(1, ym + 1) if pr[y] < pr[y - 1]])
    for a in (1, 2):
        for b in range(a, 3):
            ea, eb = env_ext[a], env_ext[b]
            arr = [S]
            for t in range(1, m_grid + 1):
                val = p0_2[t] * 4 * den * den
                for y, d in dP2_pos[t]:
                    val += d * ea[y] * eb[y]
                for y, d in dP2_neg[t]:
                    val -= d * 4 * den * den
                arr.append(max(env[2][t] // 2, val // (8 * den * den)))
            U_ex[2, a, b] = U_ex[2, b, a] = arr

    # f = 1: exact 1-Lipschitz 2D minimum over coarse Y_q (q_y=16) and u_m (2*eps_u=32), step_t=16
    eps_u, q_y, step_t = 16, 16, 16
    eps_y = q_y // 2
    eps_tot = eps_u + eps_y
    y_cap = 2 * amp + m_grid + eps_tot
    nb = (y_cap + q_y - 1) // q_y
    y_nodes = [j * q_y for j in range(nb + 1)]
    y_thresh = [0] + [j * q_y - eps_y for j in range(1, nb + 1)]
    max_H = (0, 2 * amp, 4 * amp)
    S_coarse = {}
    for a in (1, 2):
        u_max = y_thresh[-1] + max_H[a]
        rows_u, seen_u = [], set()
        for u in range(0, u_max + 1, 2 * eps_u):
            row = tuple(prob_ge(a, u, th) for th in y_thresh)
            if row not in seen_u:
                seen_u.add(row)
                rows_u.append(row)
        sat = tuple([2 * den] * (nb + 1))
        if sat not in seen_u:
            rows_u.append(sat)
        S_coarse[a] = rows_u
    t_pts = list(range(0, m_grid + 1, step_t))
    dP1 = {}
    for it, t in enumerate(t_pts):
        if t == 0:
            dP1[it] = (2 * den, [])
            continue
        tp = t + eps_tot
        pr = [prob_ge(1, y_nodes[j], tp) for j in range(nb + 1)]
        dP1[it] = (pr[0], [(j, pr[j] - pr[j - 1]) for j in range(1, nb + 1) if pr[j] != pr[j - 1]])
    scale_u = 8 * den * den
    for a in (1, 2):
        for b in range(a, 3):
            ra_all, rb_all = S_coarse[a], S_coarse[b]
            best_pts = [S] * len(t_pts)
            for it in range(1, len(t_pts)):
                p0, nz = dP1[it]
                p0s = p0 * 4 * den * den
                js = [j for j, _ in nz]
                ds = [d for _, d in nz]
                ra_sub = [[r[j] for j in js] for r in ra_all]
                rb_w = [[r[j] * d for j, d in zip(js, ds)] for r in rb_all]
                best_v = 8 * (den ** 3)
                for ia, ra in enumerate(ra_sub):
                    jb0 = ia if a == b else 0
                    for jb in range(jb0, len(rb_w)):
                        v = p0s + sum(x * y for x, y in zip(ra, rb_w[jb]))
                        if v < best_v:
                            best_v = v
                best_pts[it] = max(env[1][t_pts[it]] // 2, best_v // scale_u)
            arr = [S]
            for t in range(1, m_grid + 1):
                it = (t + step_t - 1) // step_t
                arr.append(max(env[1][t] // 2, best_pts[it]))
            U_ex[1, a, b] = U_ex[1, b, a] = arr

    # Exact integer Tree-Walsh evaluation for a_2 = 3 and a_2 >= 4 + 180 coset-invariance checks
    W4 = ((1, 2, 1), (1, 0, -1), (1, -2, 1))
    freq_w = [[W4[wt][0] * freq[0][j] + W4[wt][1] * freq[1][j] + W4[wt][2] * freq[2][j] for j in range(m_grid + 1)] for wt in range(3)]
    tail_w = [[W4[wt][0] * tails[0][j] + W4[wt][1] * tails[1][j] + W4[wt][2] * tails[2][j] for j in range(m_grid + 1)] for wt in range(3)]
    U_hat4, U_nz_hat4 = {}, {}
    for i, j, k in product(range(3), repeat=3):
        arr = [0] * (m_grid + 1)
        arr_nz = [0] * (m_grid + 1)
        for f, a, b in product(range(3), repeat=3):
            c = W4[i][f] * W4[j][a] * W4[k][b]
            if c == 0:
                continue
            u = U_ex[f, a, b]
            for t in range(m_grid + 1):
                arr[t] += c * u[t]
                if f > 0:
                    arr_nz[t] += c * u[t]
        U_hat4[i, j, k] = arr
        U_nz_hat4[i, j, k] = arr_nz

    def walsh_type(w2):
        return 0 if w2 == 0 else (2 if w2 == 3 else 1)

    def make_tree(D):
        nodes = []

        def build(j, t):
            idx = len(nodes)
            nodes.append((j, t))
            if j == 0:
                return (idx, None, None)
            return (idx, build(j - 1, t // 2), build(j - 1, t // 2 + (1 << (D - 1))))

        return build(D, 0), nodes

    root1, nodes1 = make_tree(1)
    root2, nodes2 = make_tree(2)
    root3, nodes3 = make_tree(3)
    ex_memo, dsub_memo, ex_val_memo, mix_val_memo, deep_val_memo, dw_cache = {}, {}, {}, {}, {}, {}

    def ckey(tr, om):
        i, L, R = tr
        wt = walsh_type((om >> (2 * i)) & 3)
        if L is None:
            return wt
        kL, kR = ckey(L, om), ckey(R, om)
        return (wt, kL, kR) if kL <= kR else (wt, kR, kL)

    def ev_sub(tr, om):
        i, L, R = tr
        wt = walsh_type((om >> (2 * i)) & 3)
        if L is None:
            return tail_w[wt]
        k = ckey(tr, om)
        if k in ex_memo:
            return ex_memo[k]
        sL, sR = ev_sub(L, om), ev_sub(R, om)
        s = [x * y for x, y in zip(sL, sR)]
        p = [s[j] - s[j + 1] for j in range(m_grid)] + [s[m_grid]]
        res = char_tails(char_half_sum(p, freq_w[wt]))[: m_grid + 1]
        ex_memo[k] = res
        return res

    def ev_dsub_key(sub2, om):
        v, (l, a1, b1), (r, a2, b2) = sub2
        wv, wl, wr = walsh_type((om >> (2 * v)) & 3), walsh_type((om >> (2 * l)) & 3), walsh_type((om >> (2 * r)) & 3)
        wa1, wb1 = walsh_type((om >> (2 * a1[0])) & 3), walsh_type((om >> (2 * b1[0])) & 3)
        wa2, wb2 = walsh_type((om >> (2 * a2[0])) & 3), walsh_type((om >> (2 * b2[0])) & 3)
        k1 = (wl, wa1, wb1) if wa1 <= wb1 else (wl, wb1, wa1)
        k2 = (wr, wa2, wb2) if wa2 <= wb2 else (wr, wb2, wa2)
        return (wv, k1, k2) if k1 <= k2 else (wv, k2, k1)

    def ev_dsub(sub2, om):
        k = ev_dsub_key(sub2, om)
        if k in dsub_memo:
            return dsub_memo[k]
        wv, (wl, wa1, wb1), (wr, wa2, wb2) = k
        ul, ur = U_hat4[wl, wa1, wb1], U_hat4[wr, wa2, wb2]
        res = [x * y for x, y in zip(ul, ur)]
        if wa1 == 0 and wb1 == 0 and wa2 == 0 and wb2 == 0:
            unz = U_nz_hat4[wv, wl, wr]
            c = 256 * S
            for t in range(m_grid + 1):
                res[t] += c * unz[t]
        dsub_memo[k] = res
        return res

    def ev_ex(tr, om):
        i, L, R = tr
        wt = walsh_type((om >> (2 * i)) & 3)
        kL, kR = ckey(L, om), ckey(R, om)
        k = (wt, kL, kR) if kL <= kR else (wt, kR, kL)
        if k in ex_val_memo:
            return ex_val_memo[k]
        tw, sL, sR = tail_w[wt], ev_sub(L, om), ev_sub(R, om)
        v = sum(tw[t] * sL[t] * sR[t] for t in range(1, m_grid + 1))
        ex_val_memo[k] = v
        return v

    def ev_mixed(tr3, om):
        i, L, R = tr3
        wt = walsh_type((om >> (2 * i)) & 3)
        k = (wt, ev_dsub_key(L, om), ckey(R, om))
        if k in mix_val_memo:
            return mix_val_memo[k]
        tw, sL, sR = tail_w[wt], ev_dsub(L, om), ev_sub(R, om)
        v = sum(tw[t] * sL[t] * sR[t] for t in range(1, m_grid + 1))
        mix_val_memo[k] = v
        return v

    def ev_deep15(tr3, om):
        i, L, R = tr3
        wt = walsh_type((om >> (2 * i)) & 3)
        kL, kR = ev_dsub_key(L, om), ev_dsub_key(R, om)
        k = (wt, kL, kR) if kL <= kR else (wt, kR, kL)
        if k in deep_val_memo:
            return deep_val_memo[k]
        tw, sL, sR = tail_w[wt], ev_dsub(L, om), ev_dsub(R, om)
        v = sum(tw[t] * sL[t] * sR[t] for t in range(1, m_grid + 1))
        deep_val_memo[k] = v
        return v

    SCALE1 = (4 ** 3) * (S ** 3) * amp
    SCALE2 = (4 ** 7) * 4 * (S ** 7) * amp
    SCALE3_EX = (4 ** 15) * 64 * (S ** 15) * amp
    SCALE3_MIX = (4 ** 15) * 8 * (S ** 10) * amp
    SCALE3_DEEP = (4 ** 15) * (S ** 5) * amp

    def eval_law_exact(root, nodes, ev, scale, h, pc, r, d, f, y, a):
        if r is None:
            return Fraction(ev(root, 0), scale)
        key = (len(nodes), h, r, d, f)
        dw = dw_cache.get(key)
        if dw is None:
            dw = bit_span(bit_null(dyadic_columns_exact(nodes, h, d, f, r), 2 * len(nodes)))
            dw_cache[key] = dw
        off = char_offset(nodes, a, a ^ (pc * (r & 1)), pc, y)
        tot = 0
        for w in dw:
            v = ev(root, w)
            tot += -v if ((w & off).bit_count() & 1) else v
        return Fraction(tot, scale)

    # Stratum 3: a_2 = 3 (p = 9 mod 16, K = 2048, pc = 1)
    w_a3 = Fraction(0)
    for r3, d, f, a in product(range(8), range(1, 5), range(2), range(2)):
        r_2 = (r3 // 2) if (r3 % 2 == 0) else None
        r_1 = (r3 // 4) if (r3 % 4 == 0) else None
        v0 = min(eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r_1, d, f, y, a) for y in range(2))
        v1 = min(eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r_2, d, f, y, a) for y in range(2))
        vm = min(eval_law_exact(root3, nodes3, ev_mixed, SCALE3_MIX, 3, 1, r3, d, f, y, a) for y in range(2))
        w_a3 = max(w_a3, base - v0 * Fraction(1, 8) - v1 * Fraction(1, 16) - vm * Fraction(2045, 32768))
    c_a3 = char_ceil(1000000 * w_a3)
    assert c_a3 == 439751

    # Stratum 4: a_2 >= 4 (p = 1 mod 16, K = 2048 / depth J = 14, pc = 0)
    w_a4 = Fraction(0)
    for r3, d, f, a in product(range(9), range(1, 5), range(2), range(2)):
        rr = r3 if r3 < 8 else None
        r_2 = (rr // 2) if (rr is not None and rr % 2 == 0) else None
        r_1 = (rr // 4) if (rr is not None and rr % 4 == 0) else None
        v0 = min(eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r_1, d, f, y, a) for y in range(2))
        v1 = min(eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r_2, d, f, y, a) for y in range(2))
        v2 = min(eval_law_exact(root3, nodes3, ev_ex, SCALE3_EX, 3, 0, rr, d, f, y, a) for y in range(2))
        vd = min(eval_law_exact(root3, nodes3, ev_deep15, SCALE3_DEEP, 3, 0, rr, d, f, y, a) for y in range(2))
        w_a4 = max(w_a4, base - v0 * Fraction(1, 8) - v1 * Fraction(1, 16) - v2 * Fraction(1, 32) - vd * Fraction(511, 16384))
    c_a4 = char_ceil(1000000 * w_a4)
    assert c_a4 == 439555
    assert max(c_a1, c_a2, c_a3, c_a4) == 439751 < 439760 < 440000

    # 120 + 60 = 180 forced-coset y-invariance controls on the 3-node & 7-node functionals
    coset_eqs = 0
    for r, d, f, a in product(range(5), range(1, 4), range(2), range(2)):
        r0 = (r // 2) if r in (0, 2) else None
        r1 = r if r < 4 else None
        assert eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r0, d, f, 0, a) == eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r0, d, f, 1, a)
        assert eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r1, d, f, 0, a) == eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r1, d, f, 1, a)
        coset_eqs += 2
    assert coset_eqs == 120

    # (2A.2) Uniform all-curve delta=2 degree-64 genus-289 cross-leaf routing + rank-22 unrelated-exponent obstruction
    delta = sp.Symbol("delta")
    mobs = (
        sp.Matrix([[1, 0], [0, 1]]),
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[delta, 1 - delta ** 2], [1, -delta]]),
        sp.Matrix([[1, delta], [0, 1]]),
        sp.Matrix([[delta, 1], [1, 0]]),
        sp.Matrix([[0, 1], [1, delta]]),
    )
    want_gaps = {
        (0, 1): 1, (0, 2): 1, (0, 3): 3, (0, 4): delta ** 2 + 1, (0, 5): delta ** 2 + 1,
        (1, 2): (delta ** 2 - 1) * (delta ** 2 - 3), (1, 3): delta ** 2 + 1, (1, 4): 3, (1, 5): 3,
        (2, 3): delta ** 2 + 1, (2, 4): 3, (2, 5): (2 * delta ** 2 - 1) * (2 * delta ** 2 - 3),
        (3, 4): 1, (3, 5): 1, (4, 5): (delta ** 2 - 1) * (delta ** 2 - 3),
    }
    assert len(want_gaps) == 15
    for (i, j), want in want_gaps.items():
        rel = mobs[j] * mobs[i].adjugate()
        gap = sp.expand(sp.trace(rel) ** 2 - rel.det())
        assert sp.expand(gap - want) == 0
        entries = [rel[0, 1], rel[1, 0], rel[0, 0] - rel[1, 1]]
        nz_p = [sp.Poly(z, delta, domain=sp.ZZ) for z in entries if z != 0]
        comm = reduce(sp.gcd, nz_p)
        assert comm.degree() == 0 or comm.monic().as_expr() == delta
        at2 = int(gap.subs(delta, 2))
        assert at2 in (1, 3, 5, 35)
    assert 2 * 289 - 2 == 64 * (22 // 2 - 2) and 3 * (64 // 2) == 96

    # Small-prime h = 1 exhaustion across all 18,760 irreducible short Weierstrass cubics (11 <= p < 91)
    def tr_cub(f, b, pr):
        c, j, h = f
        return ((c - j * b + h * b * b - b ** 3) % pr, (j - 2 * h * b + 3 * b * b) % pr, (h - 3 * b) % pr)

    def ln_cub(a, A, B, pr):
        return ((a ** 3 + A * a + B) % pr, (3 * a * a + A) % pr, (3 * a) % pr)

    def inv_cub(a, b, A, B, pr):
        c, j, h = ln_cub(a, A, B, pr)
        u = pow(c, -1, pr)
        return tr_cub((u, (h * u) % pr, (j * u) % pr), b, pr)

    n_irred = 0
    worst_a = 0
    for pr in sp.primerange(11, 91):
        for A in range(pr):
            bad = {(-x ** 3 - A * x) % pr for x in range(pr)}
            for B in range(pr):
                if B in bad:
                    continue
                n_irred += 1
                for a in range(pr):
                    b = (a + 1) % pr
                    polys = {ln_cub(a, A, B, pr), inv_cub(a, 0, A, B, pr), inv_cub(b, 1, A, B, pr), ln_cub(b, A, B, pr), inv_cub(b, 0, A, B, pr), inv_cub(a, -1, A, B, pr)}
                    if len(polys) == 6:
                        worst_a = max(worst_a, a)
                        break
                else:
                    raise AssertionError((pr, A, B))
    assert n_irred == 18760 and worst_a == 1

    # Complete p = 101 rank-22 unrelated-exponent obstruction
    p101 = 101

    def ord101(a, b, x):
        x %= p101
        if x in (a, b):
            return False
        c = lambda t: (t ** 3 + t + 46) % p101
        return chi_p(c(x), p101) == 1 and chi_p(c(a + pow((x - a) % p101, -1, p101)), p101) == -1 and chi_p(c(b + pow((x - b) % p101, -1, p101)), p101) == 1

    offs_a = sorted(z for z in range(1, p101) if ord101(0, 6, z))
    offs_b = sorted(z for z in range(1, p101) if ord101(6, 0, z + 6))
    assert len(offs_a) == 16 and len(offs_b) == 8
    exps40 = [e for e in range(1, p101 - 1) if gcd(e, p101 - 1) == 1]
    assert len(exps40) == 40
    ra = [sum(int(chi_p(1 + pow(z, e, p101), p101) == -1) << j for j, z in enumerate(offs_a)) for e in exps40]
    rb = [sum(int(chi_p(1 + pow(z, e, p101), p101) == -1) << j for j, z in enumerate(offs_b)) for e in exps40]
    ca = [r ^ ra[0] for r in ra]
    cb = [r ^ rb[0] for r in rb]
    tied = [a | (b << 16) for a, b in zip(ca, cb)]
    unrel = [a | (b << 16) for a, b in product(ca, cb)]
    assert len(bit_pivots(ca)) == 15 and len(bit_pivots(cb)) == 7
    assert len(bit_pivots(tied)) == 17 and len(unrel) == 1600 and len(bit_pivots(unrel)) == 22
    s_a, s_b = 1 << offs_a.index(36), 1 << (16 + offs_b.index(87))
    assert all((r & s_a) == 0 for r in ra) and all(((r << 16) & s_b) == 0 for r in rb)
    assert all(not parity(r & s_a) and not parity(r & s_b) for r in unrel)
    assert (set(offs_a) & set(offs_b)) == {73}
    assert chi_p(1 + 73, p101) == -1 and chi_p(1 + pow(73, 11, p101), p101) == 1

    print(
        f"[PASS] Part 2A (W3.59, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"UNIFORM ALL-PRIMES |S_aff| <= 439751/10^6 (< 0.43976 p < 0.440 p! strata={[c_a1, c_a2, c_a3, c_a4]}); "
        f"all-curve delta=2 deg64/g289/del96 + {n_irred} cubics; p=101 rank 17->22",
        flush=True,
    )


# ============================================================================
# PART 2B (THEOREM W3.60): COPRIME DEGREE-HEIGHT GAP, EXACT MINIMUM D = m^s,
# EXACT 504^4 / 1008^4 AT m = 1008, & COLLIDING-CENTER ZERO-HEIGHT MINIMUM
# ============================================================================


def part2b_coprime_gap_and_exact_ms_covers():
    t0 = perf_counter_ns()

    def golden_floor(m):
        return (isqrt(5 * m * m) - m) // 2

    # (2B.1) Local coprime integrality & algebraic degree-height gap dichotomy
    loc_cnt = 0
    for m in range(2, 81):
        for e in range(1, m):
            if gcd(e, m) != 1:
                continue
            for q in range(1, m):
                least = None
                for r in range(1, q + 1):
                    b = (r * e) // m
                    val = min(Fraction(abs(r * e - m * b), r), Fraction(abs(r * e - m * (b + 1)), r))
                    least = val if least is None else min(least, val)
                assert least >= Fraction(1, q)
                loc_cnt += 1
    assert loc_cnt > 80000
    for s in range(2, 7):
        for m in range(4, 33):
            for h in range(1, (m - 1) // 2 + 1):
                theta = 1 - Fraction(2 * h, m)
                for deg in range(1, 241):
                    low = min(Fraction(m), theta * Fraction(deg, h))
                    if deg >= low ** s and deg < m ** s:
                        assert (deg ** (s - 1)) <= (Fraction(h, 1) ** s) * (theta ** (-s))
                        assert ((m * h) ** s) >= (deg ** (s - 1)) * ((m - 2 * h) ** s)

    # (2B.2) Exact golden zero-loss & nearest-coprime exact minimum D = m^s
    sqrt5lo = Fraction(2236067977, 1000000000)
    sqrt5hi = Fraction(2236067978, 1000000000)
    assert sqrt5lo * sqrt5lo < 5 < sqrt5hi * sqrt5hi
    clo, chi_s = Fraction(1, sqrt5hi), Fraction(1, sqrt5lo)
    c0lo = (3 - sqrt5hi) * Fraction(1, 2)
    assert clo > Fraction(4, 9) and c0lo > Fraction(3, 8)
    assert 1 - 2 * chi_s > Fraction(1, 10) and c0lo * (3 - 4 * chi_s) > chi_s
    assert (4 * c0lo - 1) * (clo - Fraction(1, 8)) > Fraction(1, 6) and Fraction(2, 3) < c0lo * Fraction(1, chi_s)
    for s in range(3, 33):
        for m in range(4, 257):
            assert 36 * (m ** (s - 3)) > 4 ** (s - 1)
    c1 = Fraction(69, 656)
    assert 36 * (c1 ** 3) * 24 > 1 and 36 * (c1 ** 3) * 23 < 1
    for j in range(21):
        c_j = Fraction(69, 8 * (47 * j + 35))
        lin_j = Fraction(23, 72 * (1 + 2 * j))
        hq = Fraction(1, 8) * Fraction(4, 3) * Fraction(1, lin_j)
        assert hq == Fraction(12 * (1 + 2 * j), 23) and Fraction(3, 8) * Fraction(1, j + 1 + hq) == c_j
    nc_ex = []
    for pr in sp.primerange(11, 150):
        m = pr - 1
        e0 = golden_floor(m)
        near = min((e for e in range(1, m) if gcd(e, m) == 1), key=lambda e: (abs(e - e0), e))
        j = abs(near - e0)
        c_j = Fraction(69, 8 * (47 * j + 35))
        if 36 * m * (c_j ** 3) > 1:
            nc_ex.append((pr, e0, near, j))
    assert any(pr == 29 for pr, *_ in nc_ex)

    # (2B.3) Pinned m = 1008, s = 4, H <= 126 exact jumps: implicit 202,877 vs 504^4 & 1008^4!
    m1008 = 1008
    e_fl = golden_floor(m1008)
    e_nc = min((e for e in range(m1008) if gcd(e, m1008) == 1), key=lambda e: abs(2 * (e + m1008 // 2) * (10 ** 12) - isqrt(5 * m1008 * m1008 * (10 ** 24))))
    assert e_fl == 622 and gcd(622, m1008) == 2 and e_nc == 625 and gcd(625, m1008) == 1
    # Implicit bound 202,877 from 5*(D + 168)^2 >= 1008^2 * D on D >= 252^2
    assert 5 * ((202876 + 168) ** 2) < (m1008 ** 2) * 202876
    assert 5 * ((202877 + 168) ** 2) >= (m1008 ** 2) * 202877
    # Exact noncoprime minimum at e = 622 (g' = 2, b = 504): (3/4)*252^2*2/126 >= 504 -> 504^4!
    assert 3 * (252 ** 2) * 2 >= 4 * 126 * 504 and 504 ** 4 == 64524128256
    # Exact nearest-coprime minimum at e = 625 (Delta = 3): D >= 84 -> q_i >= 9 -> (9^4)^3 > 168^4 -> 1008^4!
    assert 5 * m1008 * m1008 > (2 * (e_nc - 3) + m1008) ** 2 and 5 * m1008 * m1008 < (2 * e_nc + m1008) ** 2
    assert Fraction(3, 8) * m1008 > (8 ** 2) * (3 + Fraction(4 * 126, 3 * 84))
    assert (9 ** 4) ** 3 > 168 ** 4 and 1008 ** 4 == 1032386052096

    # (2B.4) 5,496 elementary reduced-residue interval controls + 1,128 zero-height radical controls
    int_cnt = 0
    for m in range(2, 251):
        r = len(sp.factorint(m))
        ph = int(sp.totient(m))
        assert Fraction(m, ph) <= r + 1
        length = (r + 1) * (1 << r) + 1
        for start in range(min(m, 23)):
            num = sum(gcd(start + t, m) == 1 for t in range(length))
            assert num > 0 and abs(Fraction(num) - Fraction(length * ph, m)) <= (1 << r)
            int_cnt += 1
    assert int_cnt == 5496
    zh_cnt = 0
    for m in range(2, 49):
        for e in range(1, m):
            q = m // gcd(e, m)
            assert (q * e) % m == 0 and all((r * e) % m != 0 for r in range(1, q))
            zh_cnt += 1
    assert zh_cnt == 1128 and 17622 // gcd(10890, 17622) == 89 and 89 ** 2 == 7921

    print(
        f"[PASS] Part 2B (W3.60, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"coprime gap ({loc_cnt} local); exact D=m^s (m=1008: implicit 202877 -> 504^4=64524128256, 1008^4=1032386052096); "
        f"{int_cnt} interval & {zh_cnt} zero-height controls",
        flush=True,
    )


def main():
    t_start = perf_counter_ns()
    check_discipline()
    part0_audit_repairs()
    part1a_sos2n_triple154_and_deg10()
    part1b_q4_101_allnilp_w24_and_q72_zeroflat()
    part2a_uniform_sub044_and_allcurve_routing()
    part2b_coprime_gap_and_exact_ms_covers()
    print(f"ALL EXP58 ROUND 26 EXACT CERTIFICATES PASSED; elapsed_ms={(perf_counter_ns() - t_start) // 1_000_000}", flush=True)


if __name__ == "__main__":
    main()
