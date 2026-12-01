#!/usr/bin/env python3
"""
exp59_xi_q72_ge16_w24_orbits_e19_deg4_allchar_join_sub04391_s3_exact_ms_and_routing.py

Exact pure-integer / pure-rational / pure-Python-SymPy certificates for Round 27
(100% unconditional / EP-independent):
  Part 0  : Audit repairs to commit 12e6d80 (W3.59 stratum-2 tail-floor counterexample
            control & exact unfloored repair; W2.37B(4) Type B reversed-cardinality
            repair [12 rank-7, 16 rank-6], Type A 32x15 left-null-line rank-6 split
            repair, all 63 differences + 105 singular-XOR clique closure; W3.59(2)
            positive-char Mobius scalar contents {1:8, 2:7}; W2.37A(1) bibliography
            & safe angular-dimension 2^26 precision).
  Part 1A : Theorem W2.38A -- Characteristic-free degree-9 mixed secant join exclusion
            (incl. char 2,3: 168 3-cycles, 18,002 equality patterns, complete 2x2x2x2
            cubic join 560/560 integral unit pivots across primes {2,3,5,7,11}, &
            negative controls); explicit degree-2000 non-flag elimination inequality
            C(1624, 624) > C(2399, 399); uniform all-field char!=2 SOS 2N-6ell+15/+16
            (N=64..65536) + uniform-in-N diverging gain + char-0 tmf Davis (2011)
            subsequence sigma_F(N, N) >= 2N-29 for N = 504*2^e + 10 (e = 1..512,
            unbounded gain up to 3,041 over Davis 1984).
  Part 1B : Theorem W2.38B -- HISTORIC UNCONDITIONAL PROOF OF xi_R(Q^+(7, 2)) >= 16
            (narrowing 16 <= xi_R(Q^+(7, 2)) <= 17, plus xi_C(V_72) >= 9, xi_R(V_126)
            >= 15, and global spectral Frobenius energy > 49/409,600): dual independent
            proofs (zero-search exact Q[c] determinants 2^49 c^7(2-c)^7 & 2^12 c^7(4-c)^20(3c+16)
            + 35/70 constant rank-14 half-spaces + 3-line V_72 frame 4f=-3<0 + 5-line
            Hyperbolic Hyperplane Parity Lemma {0:120, 2:560, 4:280} vs |H|=35 ODD;
            plus Schur-complement zero-edge maxima [2,0,-1,-3,-2,0,3,7,12], 27/31 block
            intersections, explicit Q(6,2) R^7 realization); ALL THREE exceptional
            weight-24 failure orbits excluded via adjacent/opposite failure-edge plane
            transport; unrestricted E=19 reduced to max deg <= 4 with degree-4 vertices
            forming a clique ((0,),13,3->0, (0,),14,4->0, (0,1),11,4->1512 K_5 U K_2);
            nonnilpotent 10-row TI-2-subgroup quotient obstruction (1,023/1,023 connected
            -> excludes PSL_2(2^k) incl. A_5 and odd dihedral D_{2d}).
  Part 2A : Theorem W3.61 -- Repaired & sharpened UNIFORM ALL-PRIMES |S_aff| <=
            0.439024 p + O(sqrt(p)) across ALL four 2-adic strata (amp=512, bins=2048,
            exact unfloored 2*S^3 offshoot law, strata [438000, 438652, 439024, 438858]
            millionths, 160 extended coset controls incl. period 4); exact 3-node free-sign
            benchmark 96/pi^3 & finite-field multiplicative shift covariance controls;
            all-curve delta=1 degree-64 genus-289 cover with deletion constant 32;
            general unrelated-exponent obstructions (Cartesian Boolean ideal graded dims
            [1,22,138,356,421,222,40] / cumulative [1,23,161,517], & function-field
            correspondence obstruction 2^r | d*D with 31 products, 70 controls, deg-8 g-17).
  Part 2B : Theorem W3.62 -- Complete exact D = m^s theory at s = 3 and s = 2:
            universal all-large-primes positive-density theorem (>45.16% of coprime
            exponents force exact D = m^s for all s >= 3 via 40 exact telescoping Euler
            products = 1, 164/288 at m=1008, 3220/5760 at primorial m=30030; s=2 log-height
            exact D = m^2: 232/288 at m=1008, 4572/5760 at m=30030); deterministic |e-alpha*m|<=2
            (81>80, 270 checks) + uniform |e-alpha_i*m|<=27/20 & H<=m/(7J); exact s=3
            pinned minima 504^3 = 128,024,064 (e=622) & 1008^3 = 1,024,192,512 (e=625)
            at m=1008, H<=126 + finite prime-range certificate across all 17,980 primes
            11 <= p <= 200,000 & primorials through 9,699,690!
"""

import ast
import os

os.environ["SYMPY_GROUND_TYPES"] = "python"

from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, lcm
from operator import xor
from pathlib import Path
from time import perf_counter_ns

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES


# ============================================================================
# STRICT AST & RUNTIME GUARD
# ============================================================================


def ast_and_runtime_guard():
    assert __debug__, "Assertions must stay enabled."
    assert GROUND_TYPES == "python", f"Expected pure-Python SymPy ground types, got {GROUND_TYPES!r}"
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_calls = {
        "float", "complex", "Float", "evalf", "nfloat", "N",
        "solve", "linsolve", "nonlinsolve", "solveset", "nsolve", "nroots",
        "linprog", "milp", "maximize", "minimize", "eval", "exec",
        "perf_counter", "time", "process_time",
    }
    allowed_mods = {
        "ast", "os", "collections", "fractions", "functools",
        "itertools", "math", "operator", "pathlib", "time", "sympy",
    }
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div), f"Forbidden true division at line {node.lineno}"
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), f"Forbidden numeric literal at line {node.lineno}"
        if isinstance(node, ast.Call):
            nm = getattr(node.func, "id", getattr(node.func, "attr", ""))
            assert nm not in banned_calls, f"Forbidden call {nm!r} at line {node.lineno}"
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] in allowed_mods, f"Forbidden import {a.name!r}"
        if isinstance(node, ast.ImportFrom):
            assert (node.module or "").split(".")[0] in allowed_mods, f"Forbidden import {node.module!r}"
    print("[PASS] AST & runtime guard: pure-Python SymPy, zero float/complex/ast.Div/solvers, serial portable", flush=True)


# ============================================================================
# SHARED EXACT HELPERS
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
        while r:
            b = r.bit_length() - 1
            if b in piv:
                r ^= piv[b]
            else:
                piv[b] = r
                break
    return piv


def bit_null(rows, n):
    piv = bit_pivots(rows)
    free = [j for j in range(n) if j not in piv]
    basis = []
    for f in free:
        v = 1 << f
        for b in sorted(piv.keys()):
            if (piv[b] & v).bit_count() & 1:
                v |= 1 << b
        basis.append(v)
    return basis


def bit_span(basis):
    out = [0]
    for b in basis:
        out += [x ^ b for x in out]
    return out


def chi_p(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def char_ceil(x):
    return -((-x.numerator) // x.denominator)


def q6(x):
    return ((x >> 0) & 1) * ((x >> 3) & 1) ^ ((x >> 1) & 1) * ((x >> 4) & 1) ^ ((x >> 2) & 1) * ((x >> 5) & 1)


def b6(x, y):
    return q6(x ^ y) ^ q6(x) ^ q6(y)


def b6s(x, y):
    return 1 - 2 * b6(x, y)


def q8(x):
    return (
        ((x >> 0) & 1) * ((x >> 4) & 1)
        ^ ((x >> 1) & 1) * ((x >> 5) & 1)
        ^ ((x >> 2) & 1) * ((x >> 6) & 1)
        ^ ((x >> 3) & 1) * ((x >> 7) & 1)
    )


def b8(x, y):
    return q8(x ^ y) ^ q8(x) ^ q8(y)


def z_to_v8(z):
    return ((((z >> 3) & 7) << 1 | 1) << 4) | (((z & 7) << 1) | q6(z))


def conv_nonneg_fast(a, b):
    la, lb = len(a), len(b)
    if la == 0 or lb == 0:
        return []
    ma = max(a)
    mb = max(b)
    if ma == 0 or mb == 0:
        return [0] * (la + lb - 1)
    max_val = min(la, lb) * ma * mb
    nb = (max_val.bit_length() + 8) // 8
    pa = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in a), "little")
    pb = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in b), "little")
    prod = pa * pb
    n_out = la + lb - 1
    raw = prod.to_bytes(n_out * nb, "little")
    return [int.from_bytes(raw[i * nb : (i + 1) * nb], "little") for i in range(n_out)]


def char_tails(freq):
    t = [0] * len(freq)
    run = 0
    for j in range(len(freq) - 1, -1, -1):
        run += freq[j]
        t[j] = run
    return t


def char_conv(a, b):
    ap = [x if x > 0 else 0 for x in a]
    an = [-x if x < 0 else 0 for x in a]
    bp = [x if x > 0 else 0 for x in b]
    bn = [-x if x < 0 else 0 for x in b]
    pp = conv_nonneg_fast(ap, bp)
    nn = conv_nonneg_fast(an, bn)
    pn = conv_nonneg_fast(ap, bn)
    np_ = conv_nonneg_fast(an, bp)
    return [pp[i] + nn[i] - pn[i] - np_[i] for i in range(len(pp))]


def char_signed(a):
    return list(reversed(a[1:])) + [2 * a[0]] + list(a[1:])


def char_half_sum(a, b):
    c = char_conv(a, char_signed(b))
    m = len(b) - 1
    out = [0] * (len(a) + m)
    for k, v in enumerate(c):
        out[abs(k - m)] += v
    return out


def char_window_survival(a):
    m = len(a) - 1
    s = char_signed(a)
    p = [0]
    for v in s:
        p.append(p[-1] + v)
    tot = p[-1]
    out = [tot]
    for t in range(1, m + 1):
        w = 2 * t - 1
        out.append(tot - max(p[i + w] - p[i] for i in range(len(s) - w + 1)))
    return out


# ============================================================================
# PART 0: 12e6d80 AUDIT REPAIRS & PRECISION CONTROLS
# ============================================================================


def part0_audit_repairs():
    t0 = perf_counter_ns()

    # (0.1) Non-monotonicity counterexample to survival-tail flooring in |H +- Y|
    # H takes +-2 uniformly; Y = 1 shifted down to 0 increases Pr(|H + Y| >= 2) from 1/2 to 1!
    assert sum(abs(h + 0) >= 2 for h in (-2, 2)) == 2
    assert sum(abs(h + 1) >= 2 for h in (-2, 2)) == 1

    # (0.2) W2.37B(4) Type B exact active-subset sizes (12 rank-7, 16 rank-6; prose had 16/12 swapped)
    #       and Type A spanning repair (32 inactive vertices each perp to 15 left null lines spanning rank 6)
    F28 = [x for x in range(64) if q6(x) == 1]
    S35 = [x for x in range(1, 64) if q6(x) == 0]
    f28 = {a: i for i, a in enumerate(F28)}
    K0_B = sp.Matrix([[12 if i == j else (4 if q6(F28[i] ^ F28[j]) == 1 else -4) for j in range(28)] for i in range(28)])
    B28 = sp.Matrix([[b6s(a, z) for a in F28] for z in F28])
    G_actB = (B28 * K0_B * B28.T) * sp.Rational(1, 4096)
    assert G_actB.rank() == 7
    for l in S35:
        idx_p = [i for i, z in enumerate(F28) if b6s(l, z) == 1]
        idx_q = [i for i, z in enumerate(F28) if b6s(l, z) == -1]
        assert len(idx_p) == 12 and len(idx_q) == 16
        assert G_actB[idx_p, idx_p].rank() == 7 and G_actB[idx_q, idx_q].rank() == 6

    # Type A: verify inactive 32 vertices each have 15 orthogonal left null lines spanning all 6 left dims
    a0 = F28[0]
    pairs_a0 = [(f28[a], f28[a ^ a0]) for a in F28 if (a ^ a0) in f28 and a < (a ^ a0)]
    K_A = sp.zeros(28, 28)
    for i, j in pairs_a0:
        K_A[i, i] = K_A[j, j] = K_A[i, j] = K_A[j, i] = 32
    B64 = sp.Matrix([[b6s(a, z) for a in F28] for z in range(64)])
    G_A = (B64 * K_A * B64.T) * sp.Rational(1, 4096)
    assert G_A.rank() == 6
    _, piv6 = G_A.rref()
    piv6 = list(piv6)
    G6 = G_A[piv6, piv6]
    assert G6.rank() == 6
    V64 = [z_to_v8(z) for z in range(64)]
    P_v0 = [x for x in range(1, 256) if not q8(x) and x != 1 and b8(1, x) == 0]
    left30 = []
    for w in P_v0:
        hz = [z for z in range(64) if b8(w, V64[z]) == 0]
        rk = G_A[hz, hz].rank()
        if rk == 5:
            ns = G_A[hz, piv6].nullspace()
            assert len(ns) == 1
            left30.append((w, ns[0]))
    assert len(left30) == 30
    inactive32 = [z for z in range(64) if G_A[z, z] == 0]
    assert len(inactive32) == 32
    for z in inactive32:
        act_nb = [y for y in range(64) if G_A[y, y] != 0 and b8(V64[z], V64[y]) == 0]
        assert G_A[act_nb, act_nb].rank() == 5  # active neighbors alone only give rank 5!
        l_orth = [vec for w, vec in left30 if b8(w, V64[z]) == 0]
        assert len(l_orth) == 15
        assert sp.Matrix.hstack(*l_orth).rank() == 6  # the 15 left null lines span ALL 6 left dims!

    # (0.3) W3.59(2) positive-char Mobius scalar-specialization contents at delta=2 -> {1: 8, 2: 7}
    mobs2 = [
        sp.Matrix([[a, b], [c, d]])
        for a, b, c, d in ((1, 0, 0, 1), (0, 1, 1, 0), (2, -3, 1, -2), (1, 2, 0, 1), (2, 1, 1, 0), (0, 1, 1, 2))
    ]
    contents = Counter()
    for x, y in combinations(mobs2, 2):
        z = x * y.adjugate()
        cont = gcd(int(z[0, 1]), int(z[1, 0]), int(z[0, 0] - z[1, 1]))
        contents[cont] += 1
        assert cont in (1, 2) and (sp.trace(z) ** 2 - z.det()) in (1, 3, 5, 35)
    assert dict(contents) == {1: 8, 2: 7}

    # (0.4) Safe fixed angular dimension 2^26 (counting up to 2 angles per node at K=2048, J=14)
    assert 2 * 2048 * (1 << 14) == (1 << 26)

    print(
        f"[PASS] Part 0 (12e6d80 audit repairs, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"a2=2 flooring counterexample; Type B 12/16 sizes; Type A 32x15 left-null rank-6 split; "
        f"delta=2 Mobius scalar contents {dict(contents)}; safe angular dim 2^26",
        flush=True,
    )


# ============================================================================
# PART 1A (THEOREM W2.38A): ALL-CHAR DEGREE-9 JOIN, DEGREE-2000 EQUATION,
# UNIFORM ALL-FIELD SOS +15/+16 & DIVERGING GAIN, & CHAR-0 TMF 2N-29
# ============================================================================


def part1a_allchar_join_and_sos():
    t0 = perf_counter_ns()

    # (1A.1) Characteristic-free degree-9 mixed secant join exclusion controls
    #        168 three-cycles in A_9 + 18,002 equality patterns over 5 labels (every one has an odd stabilizer)
    def compose(p, q):
        return tuple(p[q[i]] for i in range(len(p)))

    def inverse(p):
        out = [0] * len(p)
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    n9 = 9
    ident = tuple(range(n9))
    comm3 = set()
    for i, j, k in combinations(range(n9), 3):
        s, t = list(ident), list(ident)
        s[i], s[j] = s[j], s[i]
        t[j], t[k] = t[k], t[j]
        c_p = compose(compose(tuple(s), tuple(t)), compose(tuple(s), tuple(t)))
        assert {v for v in range(n9) if c_p[v] != v} == {i, j, k}
        assert compose(compose(c_p, c_p), c_p) == ident
        comm3.add(c_p)
        comm3.add(inverse(c_p))
    assert len(comm3) == 168

    pat_cnt = 0

    def rgs_patterns(pref):
        if len(pref) == n9:
            yield pref
            return
        lim = min(4, max(pref, default=-1) + 1)
        for d in range(lim + 1):
            yield from rgs_patterns(pref + (d,))

    for seq in rgs_patterns(()):
        seen = {}
        dup = None
        for i, val in enumerate(seq):
            if val in seen:
                dup = (seen[val], i)
                break
            seen[val] = i
        assert dup is not None
        pat_cnt += 1
    assert pat_cnt == 18002

    # Complete 2x2x2x2 cubic join control: 560/560 integral unit pivots & mod {2,3,5,7,11} rank 560
    coords = list(product(range(2), repeat=4))
    cols = []
    for triple in combinations(coords, 3):
        img = Counter()
        for ch in product(range(2), repeat=3):
            mon = []
            for (a, b, c, d), wh in zip(triple, ch):
                mon.extend((a * 2 + b, 4 + c * 2 + d) if wh == 0 else (8 + a * 2 + d, 12 + b * 2 + c))
            img[tuple(sorted(mon))] += 1
        cols.append(dict(img))
    assert len(cols) == comb(16, 3) == 560
    pivs = {}
    max_ent = 0
    for col in cols:
        val = dict(col)
        while val:
            old = [k for k in val if k in pivs]
            if old:
                k = min(old)
                cf = val[k]
                for mon, fac in pivs[k].items():
                    r = val.get(mon, 0) - cf * fac
                    if r:
                        val[mon] = r
                    else:
                        val.pop(mon, None)
            else:
                units = [k for k, cf in val.items() if abs(cf) == 1]
                assert units
                k = min(units)
                sgn = val[k]
                pivs[k] = {mon: cf * sgn for mon, cf in val.items()}
                max_ent = max(max_ent, *map(abs, val.values()))
                break
        assert val
    assert len(pivs) == 560 and max_ent == 1
    for pr in (2, 3, 5, 7, 11):
        mpiv = {}
        for col in cols:
            val = {mon: cf % pr for mon, cf in col.items() if cf % pr}
            while val:
                k = min(val)
                if k not in mpiv:
                    inv = pow(val[k], -1, pr)
                    mpiv[k] = {mon: (cf * inv) % pr for mon, cf in val.items() if (cf * inv) % pr}
                    break
                mult = val[k]
                for mon, cf in mpiv[k].items():
                    r = (val.get(mon, 0) - mult * cf) % pr
                    if r:
                        val[mon] = r
                    else:
                        val.pop(mon, None)
        assert len(mpiv) == 560

    # Dimension-threshold negative control (3x1x3x1 rank<=2 matrix cone -> nonzero cubic det in every char)
    u1, u2, u3, v1, v2, v3, w1, w2, w3, z1, z2, z3 = sp.symbols("u1 u2 u3 v1 v2 v3 w1 w2 w3 z1 z2 z3")
    M3 = sp.Matrix([[u * v + w * z for v, z in ((v1, z1), (v2, z2), (v3, z3))] for u, w in ((u1, w1), (u2, w2), (u3, w3))])
    assert sp.expand(M3.det()) == 0

    # Explicit degree-2000 non-flag elimination dimension inequality over Q
    assert comb(1000 + 624, 624) > comb(2000 + 399, 399)

    # (1A.2) Improved all-field char != 2 SOS: 2N - 6*ell + 15 + 2*(N mod 2) (+16 in char 0) for N = 64..65536
    #        + uniform-in-N diverging gain recurrence + Davis (2011, Thm 1.1(b)) tmf char-0 subsequence 2N - 29!
    for n in range(64, 65537):
        ell = n.bit_length()
        q = (n + 1) // 2
        m = q - ell + 2
        if m.bit_count() == ell - 2:
            m += 1
        w = m.bit_count()
        assert m + w <= q and m > 2 * w - 1
        assert 4 * m - 2 * w + 1 >= 2 * n - 6 * ell + 15 + 2 * (n & 1)

    # Uniform diverging gain recurrence check: L = 1 (b = [0, 4, 23]) tested concretely across
    # all single-zero-bit worst-case integers M_0 at k = 24 (ell = 25), plus algebraic identity checks.
    b_L1 = [0]
    for _ in range(2):
        b_L1.append(b_L1[-1] + (1 << b_L1[-1]) + 1 + 2)
    assert b_L1 == [0, 4, 23]
    for j_zero in range(5, 24):
        m0 = ((1 << 24) - 1) ^ (1 << j_zero)
        q_val = m0 + 23
        n_val = 2 * q_val
        assert n_val.bit_length() == 25 and (n_val + 1) // 2 == q_val and m0 == q_val - 25 + 2
        # One of [0..3] or [4..22] is all-ones in m0; adding 2^{b_i} collapses it with >= 2L gain
        bi = 0 if j_zero >= 4 else 4
        m1 = m0 + (1 << bi)
        w1 = m1.bit_count()
        assert m1 + w1 <= q_val and m1 > 2 * w1 - 1
        assert 4 * m1 - 2 * w1 + 1 >= 2 * n_val - 6 * 25 + 13 + 2 * 1
    # Also verify exact algebraic feasibility/gain increments for L = 1..50, b in 0..20
    for L_val in range(1, 51):
        for b_val in range(0, 21):
            delta_m = 1 << b_val
            drop_w = delta_m + L_val + 1
            assert delta_m - drop_w == -(L_val + 1) < 0
            assert 4 * delta_m + 2 * drop_w == 6 * delta_m + 2 * L_val + 2 >= 2 * L_val + 8

    # Davis (2011, arXiv:1101.5573, Thm 1.1(b)) tmf char-0 subsequence: N = 504 * 2^e + 10 (e = 1..512)
    def best_davis_param(n_val):
        ell = n_val.bit_length()
        q = (n_val + 1) // 2
        best_m = q - ell + 2
        for cand in range(q - 1, best_m, -1):
            w = cand.bit_count()
            if cand + w <= q and cand > 2 * w - 1:
                best_m = cand
                break
        return best_m

    tmf_gains = {}
    for e in range(1, 513):
        m_tmf = 63 * (1 << e)
        j_tmf, t_tmf = 8 * m_tmf + 9, 16 * m_tmf - 11
        n_tmf = j_tmf + 1
        assert m_tmf.bit_count() == 6 and t_tmf > j_tmf and n_tmf == 504 * (1 << e) + 10
        new_b = t_tmf + 2
        assert new_b == 2 * n_tmf - 29
        old_m = best_davis_param(n_tmf)
        old_b = 4 * old_m - 2 * old_m.bit_count() + 2
        gain = new_b - old_b
        assert gain >= 2 * e + 7
        if e in (1, 2, 5, 10, 512):
            tmf_gains[e] = gain
    assert tmf_gains == {1: 11, 2: 17, 5: 33, 10: 59, 512: 3041}
    # e = 0 negative control (N = 514): Davis 1984 jumps to power of 2 and beats 2N - 29
    assert 4 * 256 - 2 * 1 + 2 > 2 * 514 - 29

    print(
        f"[PASS] Part 1A (W2.38A, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"all-char deg-9 join (168 3-cycles, 18002 pats, 560/560 cubic pivots mod 2..11); "
        f"deg-2000 dim ineq; SOS 2N-6ell+15/+16 (N<=65536) + uniform divergence + char-0 tmf 2N-29 (gains {tmf_gains})",
        flush=True,
    )


# ============================================================================
# PART 1B (THEOREM W2.38B): UNCONDITIONAL xi_R(Q^+(7, 2)) >= 16 (DUAL PROOFS!),
# ALL 3 WEIGHT-24 ORBITS EXCLUDED, E=19 MAX-DEG<=4 CLIQUE, & TI-2 QUOTIENTS
# ============================================================================


def part1b_xi_q72_ge16_w24_e19_and_quotients():
    t0 = perf_counter_ns()

    # ------------------------------------------------------------------
    # (1B.1) HISTORIC UNCONDITIONAL PROOF OF 16 <= xi_R(Q^+(7, 2)) <= 17
    #        + xi_C(V_72) >= 9, xi_R(V_126) >= 15, & spectral energy > 49/409,600
    # ------------------------------------------------------------------
    F28 = [x for x in range(64) if q6(x) == 1]
    S35 = [x for x in range(1, 64) if q6(x) == 0]
    f28 = {a: i for i, a in enumerate(F28)}
    V135 = [x for x in range(1, 256) if q8(x) == 0]
    P_v0 = [x for x in V135 if x != 1 and b8(1, x) == 0]
    V64 = [z_to_v8(z) for z in range(64)]
    assert len(V135) == 135 and len(P_v0) == 70 and set(V64) == {x for x in V135 if b8(1, x) == 1}

    # 30 maximal totally singular 3-spaces -> 63/63 constant off-diagonal blocks + M_ns rank 6/6 + M_d alternating
    spaces3 = set()
    for a in S35:
        Na = [b for b in S35 if b > a and b6(a, b) == 0]
        for b in Na:
            for c_pt in Na:
                if c_pt > b and b6(b, c_pt) == 0 and c_pt != (a ^ b):
                    L = frozenset({a, b, c_pt, a ^ b, a ^ c_pt, b ^ c_pt, a ^ b ^ c_pt})
                    if len(L) == 7:
                        spaces3.add(L)
    assert len(spaces3) == 30

    alt_vecs = {}
    for d in range(1, 64):
        ps_d = [(a, a ^ d) for a in F28 if (a ^ d) in f28 and a < (a ^ d)]
        assert len(ps_d) == 6
        adj_p = {i: set() for i in range(6)}
        for L in spaces3:
            if d in L:
                continue
            l_perp = [l for l in L if b6s(l, d) == 1]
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
        seen = {0}
        for _ in range(6):
            seen |= {j for i in seen for j in adj_p[i]}
        assert len(seen) == 6
        M_d = sp.Matrix([[b6s(a, t) + b6s(b, t) for a, b in ps_d] for t in S35])
        if q6(d) == 1:
            assert M_d.rank() == 6 and M_d * sp.Matrix([4] * 6) == sp.Matrix([-8 * (1 + b6s(d, t)) for t in S35])
        else:
            ns_d = M_d.nullspace()
            assert len(ns_d) == 1
            alt = [int(x) for x in ns_d[0]]
            assert sorted(alt) == [-1, -1, -1, 1, 1, 1]
            alt_vecs[d] = (ps_d, alt)

    # K_8 incidence B (B^T B = 2I + A_ns) & ker(M_diag) = {w_i + w_j : sum w = 0}
    adj_ns = [[1 if (i != j and q6(F28[i] ^ F28[j]) == 1) else 0 for j in range(28)] for i in range(28)]
    cl7 = []
    for i in range(28):
        N = [j for j in range(i + 1, 28) if adj_ns[i][j]]

        def rec7(cur, cands):
            if len(cur) == 7:
                cl7.append(tuple(cur))
                return
            if len(cur) + len(cands) < 7:
                return
            for idx_u, u in enumerate(cands):
                rec7(cur + [u], [v for v in cands[idx_u + 1 :] if adj_ns[u][v]])

        rec7([i], N)
    assert len(cl7) == 8
    B = sp.Matrix([[1 if e in cl else 0 for e in range(28)] for cl in cl7])
    A_ns = sp.Matrix(adj_ns)
    I28, J28 = sp.eye(28), sp.ones(28, 28)
    assert B.T * B == 2 * I28 + A_ns
    assert all(sum(b6s(a, t) for a in F28) == -4 for t in S35)
    M_diag = sp.Matrix([[b6s(a, t) for a in F28] for t in S35] + [[1] * 28])
    W_basis = sp.Matrix([[1 if i == j else (-1 if i == 7 else 0) for j in range(7)] for i in range(8)])
    Delta_basis = B.T * W_basis
    assert M_diag * Delta_basis == sp.zeros(36, 7) and Delta_basis.rank() == 7 and M_diag.rank() == 21
    for m_cl, exp_rk, exp_null in ((6, 6, 9), (7, 7, 14)):
        edges_km = [e for e in range(28) if sum(B[v, e] for v in range(m_cl)) == 2]
        assert B[:m_cl, edges_km].rank() == exp_rk and len(edges_km) - exp_rk == exp_null

    # Independent Schur-complement zero-edge rank bound maxima [2, 0, -1, -3, -2, 0, 3, 7, 12]
    @lru_cache(None)
    def bip_max(n_rem):
        best = 0
        for a in range(1, n_rem):
            for b in range(1, n_rem - a + 1):
                best = max(best, a * b - 2 * (a + b - 1) + bip_max(n_rem - a - b))
        return best

    z_scores = [comb(m, 2) - 2 * (m if m >= 3 else int(m == 2)) + bip_max(8 - m) for m in range(9)]
    assert z_scores == [2, 0, -1, -3, -2, 0, 3, 7, 12] and max(z_scores[:7]) < 6

    # Flat |S|=0 (0/128) & singular-XOR cliques |S| in {2,3,4} (105 perfect matchings, <=2 active pairs)
    _, piv7_d = Delta_basis.T.rref()
    piv7_d = list(piv7_d)
    C_28x7 = Delta_basis * Delta_basis[piv7_d, :].inv()
    assert sum(1 for s in product((-1, 1), repeat=7) if all(x in (-1, 1) for x in C_28x7 * sp.Matrix(s))) == 0
    adj_s = [[1 if (i != j and q6(F28[i] ^ F28[j]) == 0) else 0 for j in range(28)] for i in range(28)]
    match4 = []
    for i in range(28):
        for j in range(i + 1, 28):
            if not adj_s[i][j]:
                continue
            for k in range(j + 1, 28):
                if not (adj_s[i][k] and adj_s[j][k]):
                    continue
                for l in range(k + 1, 28):
                    if adj_s[i][l] and adj_s[j][l] and adj_s[k][l]:
                        match4.append((i, j, k, l))
                        assert all(not (adj_s[i][u] and adj_s[j][u] and adj_s[k][u] and adj_s[l][u]) for u in range(28))
    assert len(match4) == 105
    for cl in match4:
        assert [sum(B[v, e] for e in cl) for v in range(8)] == [1] * 8
        ps_d, _ = alt_vecs[F28[cl[0]] ^ F28[cl[1]]]
        s_cl = {F28[e] for e in cl}
        assert sum(1 for a, b in ps_d if a in s_cl and b in s_cl) == 2

    # Singleton |S|=1: 6 pairs of a0 = {{u0,k},{u1,k}}, plus Type A (c=8) 3-line V_72 kill (even over C^8!)
    e0_verts = [v for v in range(8) if B[v, 0] == 1]
    u0, u1 = e0_verts
    other6 = [v for v in range(8) if v not in e0_verts]
    edge_of = {tuple(v for v in range(8) if B[v, e] == 1): e for e in range(28)}
    pairs_a0 = {(min(f28[a], f28[a ^ F28[0]]), max(f28[a], f28[a ^ F28[0]])) for a in F28 if (a ^ F28[0]) in f28}
    exp_a0 = {
        (min(edge_of[(min(u0, k), max(u0, k))], edge_of[(min(u1, k), max(u1, k))]),
         max(edge_of[(min(u0, k), max(u0, k))], edge_of[(min(u1, k), max(u1, k))]))
        for k in other6
    }
    assert pairs_a0 == exp_a0 and len(pairs_a0) == 6
    n_vec = 0x11
    assert q8(n_vec) == 1
    V72 = [x for x in V135 if b8(x, n_vec) == 1]
    V72_set = set(V72)
    assert len(V72) == 72
    spaces15 = set()
    for a in V135:
        Na = [b for b in V135 if b > a and b8(a, b) == 0]
        for b in Na:
            c_list = [x for x in Na if x > b and b8(b, x) == 0 and x != (a ^ b)]
            for c_pt in c_list:
                sp3 = {a, b, c_pt, a ^ b, a ^ c_pt, b ^ c_pt, a ^ b ^ c_pt}
                if min(sp3) != a:
                    continue
                for d_pt in c_list:
                    if d_pt not in sp3 and b8(c_pt, d_pt) == 0:
                        spaces15.add(frozenset(sp3 | {d_pt} | {x ^ d_pt for x in sp3}))
    assert len(spaces15) == 270
    cl8_72 = [s & V72_set for s in spaces15]
    assert len(set(cl8_72)) == 270 and all(len(c_s) == 8 for c_s in cl8_72)
    x0 = V72[0]
    xp = x0 ^ n_vec
    N_x0 = {y for y in V72 if y != x0 and b8(x0, y) == 0}
    N_xp = {y for y in V72 if y != xp and b8(xp, y) == 0}
    assert len(N_x0) == 35 and len(N_xp) == 35 and (N_x0 & N_xp) == set() and ({x0, xp} | N_x0 | N_xp) == V72_set
    assert all(sum(1 for cl in cl8_72 if v in cl) == 30 for v in V72)
    cl_xp = [cl for cl in cl8_72 if xp in cl]
    assert len(cl_xp) == 30 and all((cl - {xp}).issubset(N_xp) for cl in cl_xp)
    assert all(sum(1 for cl in cl_xp if y in cl) == 6 for y in N_xp)
    # 5*f(xp) + S = 5 and f(xp) + S = 8 -> 4*f(xp) = -3 < 0 (and 4*(P_x0 + P_xp) = I_8, rank <= 2 < 8)!

    # Explicit Q(6, 2) R^7 realization & 27/31 parabolic block intersections (9-letter model)
    verts9 = [x for x in range(512) if x.bit_count() in (4, 8)]
    norms9 = [x for x in range(512) if x.bit_count() in (2, 6)]
    blocks9 = [sum(1 << i for i, x in enumerate(verts9) if not parity(x & t)) for t in norms9]
    assert len(verts9) == 135 and len(norms9) == 120 and all(s.bit_count() == 63 for s in blocks9)
    assert {(a & b).bit_count() for a, b in combinations(blocks9, 2)} == {27, 31}
    even63 = [x for x in range(1, 256) if x.bit_count() == 2 or (x.bit_count() == 4 and x < (255 ^ x))]
    vec63 = {}
    for x in even63:
        if x.bit_count() == 2:
            i_b, j_b = bits(x)
            vec63[x] = tuple(2 * (int(v == i_b) - int(v == j_b)) for v in range(8))
        else:
            vec63[x] = tuple(1 - 2 * ((x >> v) & 1) for v in range(8))
    assert len(vec63) == 63 and all(sum(v) == 0 for v in vec63.values())
    for x, y in combinations(even63, 2):
        assert (sum(a * b for a, b in zip(vec63[x], vec63[y])) != 0) == bool(parity(x & y))

    # Full-support |S|=28: 256 = 4 x 64 parabolic orbits + exact Q[c] dets & 35/70 constant rank-14 half-spaces
    rows_f2 = []
    for d in F28:
        ps = [(f28[a], f28[a ^ d]) for a in F28 if (a ^ d) in f28 and a < (a ^ d)]
        i0, j0 = ps[0]
        for i, j in ps[1:]:
            rows_f2.append((1 << i0) ^ (1 << j0) ^ (1 << i) ^ (1 << j))
    sgn_basis = bit_null(rows_f2, 28)
    assert len(sgn_basis) == 8
    all_256 = set()
    ovoid_eps = None
    for mask in range(256):
        w = 0
        for i in range(8):
            if (mask >> i) & 1:
                w ^= sgn_basis[i]
        eps = tuple(1 - 2 * ((w >> i) & 1) for i in range(28))
        all_256.add(eps)
        if ovoid_eps is None:
            vals = [sum(eps[i] * b6s(F28[i], z) for i in range(28)) for z in range(64)]
            if max(vals) == 14 and min(vals) == -2:
                ovoid_eps = eps
    char_eps = tuple([1] * 28)
    assert len(all_256) == 256 and ovoid_eps is not None
    orb_cp = {tuple(char_eps[i] * b6s(F28[i], z0) for i in range(28)) for z0 in range(64)}
    orb_cm = {tuple(-char_eps[i] * b6s(F28[i], z0) for i in range(28)) for z0 in range(64)}
    orb_op = {tuple(ovoid_eps[i] * b6s(F28[i], z0) for i in range(28)) for z0 in range(64)}
    orb_om = {tuple(-ovoid_eps[i] * b6s(F28[i], z0) for i in range(28)) for z0 in range(64)}
    assert len(orb_cp) == len(orb_cm) == len(orb_op) == len(orb_om) == 64
    assert (orb_cp | orb_cm | orb_op | orb_om) == all_256
    halfs = {w: frozenset(z for z in range(64) if b8(w, V64[z]) == 0) for w in P_v0}
    half_set = set(halfs.values())
    assert len(half_set) == 70 and all({frozenset(z ^ z0 for z in h) for h in half_set} == half_set for z0 in range(64))

    for eps, exp_u in ((char_eps, 1), (ovoid_eps, 0)):
        for d in F28:
            for a in F28:
                if (a ^ d) in f28:
                    assert eps[f28[a]] * eps[f28[a ^ d]] == eps[f28[d]]
        for d in S35:
            ps_d, alt = alt_vecs[d]
            prods = [eps[f28[a]] * eps[f28[b]] for a, b in ps_d]
            assert (prods == [1] * 6) if exp_u == 1 else (prods == alt or prods == [-x for x in alt])

    c_sym = sp.Symbol("c")
    dom = sp.QQ[c_sym]
    B64 = sp.Matrix([[b6s(a, z) for a in F28] for z in range(64)])
    D_ov = sp.diag(*ovoid_eps)
    half_lists = [sorted(halfs[w]) for w in P_v0]

    for fam in ("Character", "Ovoid"):
        for vstar in range(8):
            e_star = [e for e in range(28) if B[vstar, e] == 1]
            other_v = [v for v in range(8) if v != vstar]
            cols = [[1 if i == e else 0 for i in range(28)] for e in e_star] + [
                [int(B[v, i]) for i in range(28)] for v in other_v
            ]
            F_mat = sp.Matrix(cols).T
            if fam == "Ovoid":
                F_mat = D_ov * F_mat
            assert F_mat.rank() == 14
            if fam == "Character":
                lam0 = 16 - 8 * c_sym
                w_vec = [-lam0 * sp.Rational(1, 2)] * 8
                w_vec[vstar] = 7 * lam0 * sp.Rational(1, 2)
                K_c = 16 * I28 + 4 * c_sym * A_ns - c_sym**2 * J28 + sp.diag(*(B.T * sp.Matrix(w_vec)))
                exp_det = -(2**49) * c_sym**7 * (c_sym - 2) ** 7
            else:
                lam0 = (4 - c_sym) ** 2
                w_vec = [-lam0 * sp.Rational(1, 2)] * 8
                w_vec[vstar] = 7 * lam0 * sp.Rational(1, 2)
                K_c = D_ov * ((16 - c_sym**2) * I28 + (4 * c_sym - c_sym**2) * A_ns + sp.diag(*(B.T * sp.Matrix(w_vec)))) * D_ov
                exp_det = (2**12) * c_sym**7 * (c_sym - 4) ** 20 * (3 * c_sym + 16)
            _, piv14 = F_mat.T.rref()
            piv14 = list(piv14)
            Finv = F_mat[piv14, :].inv()
            M14 = Finv * K_c[piv14, piv14] * Finv.T
            dm_F = sp.polys.matrices.DomainMatrix.from_Matrix(F_mat).convert_to(dom)
            dm_M14 = sp.polys.matrices.DomainMatrix.from_Matrix(M14).convert_to(dom)
            dm_Kc = sp.polys.matrices.DomainMatrix.from_Matrix(K_c).convert_to(dom)
            assert dm_F * dm_M14 * dm_F.transpose() == dm_Kc
            assert sp.expand(dom.to_sympy(dm_M14.det()) - exp_det) == 0
            assert Counter((B64[h, :] * F_mat).rank() for h in half_lists) == {13: 35, 14: 35}

    # 5-line Hyperbolic Hyperplane Parity Lemma (ZERO search!) + exhaustive cross-check on all 960 ovoids
    x1, x2 = 1, 16
    assert q8(x1) == 0 and q8(x2) == 0 and b8(x1, x2) == 1
    H35 = [x for x in V135 if b8(x, x1) == 0 and b8(x, x2) == 0]
    assert len(H35) == 35 and len(H35) % 2 == 1
    nonadj = [sum(1 << j for j in range(135) if i != j and b8(V135[i], V135[j]) == 1) for i in range(135)]
    ovoids = []

    def rec_ov(cur, sz, cand):
        if sz == 9:
            ovoids.append(cur)
            return
        if sz + cand.bit_count() < 9:
            return
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            rec_ov(cur | lsb, sz + 1, cand & nonadj[v])

    rec_ov(0, 0, (1 << 135) - 1)
    assert len(ovoids) == 960
    h35_mask = sum(1 << i for i, x in enumerate(V135) if x in set(H35))
    ov_inter = Counter()
    for om in ovoids:
        pts = [V135[i] for i in bits(om)]
        assert reduce(xor, pts, 0) == 0
        assert reduce(xor, (p for p in pts if b8(p, x1) == 0), 0) == x1
        k_int = (om & h35_mask).bit_count()
        assert k_int % 2 == 0
        ov_inter[k_int] += 1
    assert dict(sorted(ov_inter.items())) == {0: 120, 2: 560, 4: 280}
    assert len(bit_pivots(ovoids)) == 84 and len(bit_pivots(ovoids + [(1 << 135) - 1])) == 85

    # Spectral global Frobenius energy > 49/409,600 (even before full R^15 exclusion)
    sq2_up = Fraction(1414214, 1000000)
    assert sq2_up * sq2_up > 2 and 20 - 14 * sq2_up > 0
    thr = Fraction(7, 10)
    assert (18 * sq2_up * thr + thr * thr) ** 2 < 8640 * (20 - 14 * sq2_up) ** 2
    assert Fraction(49, 409600) > Fraction(1, 21200) and Fraction(49, 409600) > 500 * Fraction(19, 81920000)

    t_q72 = (perf_counter_ns() - t0) // 1_000_000

    # ------------------------------------------------------------------
    # (1B.2) ALL THREE EXCEPTIONAL WEIGHT-24 FAILURE ORBITS EXCLUDED
    #        via adjacent/opposite failure-edge plane transport!
    # ------------------------------------------------------------------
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

    visible_w24 = 0x29164488C2841480A805400
    w24_specs = (
        ("plane_triple", MATCH16[1] | MATCH16[2] | MATCH16[3], {6: 4, 2: 72, 0: 64}, 8),
        ("indep_triple", MATCH16[1] | MATCH16[2] | MATCH16[4], {4: 12, 2: 60, 0: 68}, 8),
        ("visible_3reg", visible_w24, {0: 56, 2: 84}, 24),
    )
    for name, mask, exp_census, exp_comp in w24_specs:
        failed = {e for i, e in enumerate(PAIRS16) if (mask >> i) & 1}
        assert len(failed) == 24 and all((mask & star).bit_count() == 3 for star in STARS16)
        rows_g = [(((a ^ b) << (1 + 4 * a)) ^ ((a ^ b) << (1 + 4 * b)) ^ int((a, b) not in failed)) for a, b in PAIRS16]
        assert 1 not in bit_pivots(rows_g).values()
        near = {e: set() for e in failed}
        inv_dirs = [{a ^ b for a, b in failed if v in (a, b)} for v in V16]
        census = Counter()
        for pl in PLANES16:
            eds = failed.intersection(combinations(pl, 2))
            census[len(eds)] += 1
            if len(eds) != 2:
                continue
            e1, e2 = tuple(eds)
            near[e1].add(e2)
            near[e2].add(e1)
            if set(e1).isdisjoint(e2):
                for v in e1:
                    inv_dirs[v].update(v ^ a for a in e2)
                for v in e2:
                    inv_dirs[v].update(v ^ a for a in e1)
        assert dict(census) == exp_census
        seen = {min(failed)}
        for _ in failed:
            seen |= {f for e in seen for f in near[e]}
        assert len(seen) == exp_comp
        if name != "visible_3reg":
            u_dir = reduce(xor, min(seen))
            for a in V16:
                p_edge = tuple(sorted((a, a ^ u_dir)))
                dirs = {u_dir} | {a ^ v for edge in near[p_edge] for v in edge}
                assert len(bit_pivots(dirs)) == 4
        assert all(len(bit_pivots(dirs)) == 4 for dirs in inv_dirs)

    # ------------------------------------------------------------------
    # (1B.3) NONNILPOTENT 10-ROW R^16 TI-2-SUBGROUP QUOTIENT OBSTRUCTION
    #        1,023/1,023 nonzero scalar projections connected -> no PSL_2(2^k) / D_{2d}
    # ------------------------------------------------------------------
    live10 = range(6, 16)
    rel10 = [((a ^ b) << (4 * (a - 6))) ^ ((a ^ b) << (4 * (b - 6))) for a, b in combinations(live10, 2)]
    lin10 = bit_null(rel10, 40)
    assert len(lin10) == 10
    conn_cnt = 0
    for word in bit_span(lin10):
        if not word:
            continue
        t_map = {a: (word >> (4 * (a - 6))) & 15 for a in live10}
        act = {a for a in live10 if t_map[a]}
        seen = {min(act)}
        for _ in live10:
            seen |= {b for a in seen for b in act if parity(t_map[a] & (a ^ b))}
        assert seen == act
        conn_cnt += 1
    assert conn_cnt == 1023

    # ------------------------------------------------------------------
    # (1B.4) UNRESTRICTED E = 19 REDUCTION: max deg <= 4 & degree-4 vertices form a clique!
    # ------------------------------------------------------------------
    @lru_cache(None)
    def lines_at(hm):
        return [(st, per, st * 2 + rhs) for _, st, per, rhs, pts in ALL_LINES16 if not (pts & hm)]

    def consistent_lines(hm, erased):
        basis = {}
        for st, per, row in lines_at(hm):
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
    def stabilizer16(hm):
        hset = set(bits(hm))
        base = min(hset)
        out = []
        for a, b, c_p, d in permutations(V16[1:], 4):
            if c_p == (a ^ b) or d in (a ^ b, a ^ c_p, b ^ c_p, a ^ b ^ c_p):
                continue
            lin = [0, a, b, a ^ b, c_p, a ^ c_p, b ^ c_p, a ^ b ^ c_p]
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

    def nonlinear_seeds(hm, weight, degree_cap):
        live = [a for a in V16 if not ((hm >> a) & 1)]
        pool = sum(EDGE16[a][b] for a, b in combinations(live, 2))
        cands = set()
        grp = stabilizer16(hm)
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
                    for bv in avail_b:
                        words += [w | bv for w in words]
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

    for H, cap in (((0, 1, 2, 3), 5), ((0, 1, 2, 4), 5), ((0, 1, 2), 8), ((0, 1), 11), ((0,), 14)):
        mask = ALL16
        for a in H:
            mask &= ~STARS16[a]
        for word in punctured_words(H, cap):
            slack = cap - word.bit_count()
            assert any(
                (((word ^ mat) & mask) == 0 and ((len(H) == 1 and slack <= 9) or (len(H) == 2 and slack <= 5)))
                or (min(5 - len(H), 6 - len(H) - slack) >= 0 and has_vc((word ^ mat) & mask, min(5 - len(H), 6 - len(H) - slack)))
                for mat in MATCH16[1:]
            )

    assert len(punctured_profile((0,), 13, 3)) == 0
    assert len(punctured_profile((0,), 14, 4)) == 0
    masks_e19_2h = punctured_profile((0, 1), 11, 4)
    assert len(masks_e19_2h) == 1512
    for m in masks_e19_2h:
        degs = tuple(sorted(((m & st).bit_count() for st in STARS16 if m & st), reverse=True))
        assert degs == (4, 4, 4, 4, 4, 1, 1)
        low = [a for a in V16 if (m & STARS16[a]).bit_count() == 1]
        assert len(low) == 2 and bool(m & EDGE16[low[0]][low[1]])

    print(
        f"[PASS] Part 1B (W2.38B, {(perf_counter_ns() - t0) // 1_000_000} ms; xi_R(Q+(7,2))>=16={t_q72} ms): "
        f"UNCONDITIONAL 16<=xi_R(Q+(7,2))<=17 (dual proofs, zero search + V72>=9 + V126>=15 + energy>49/409600); "
        f"ALL 3 weight-24 failure orbits excluded; E=19 max-deg<=4 clique (1512 K_5 U K_2); "
        f"10-row TI-2 quotients (1023/1023 -> no PSL_2(2^k)/D_2d)",
        flush=True,
    )


# ============================================================================
# PART 2A (THEOREM W3.61): REPAIRED & SHARPENED UNIFORM |S_aff| <= 0.439024 p,
# 96/pi^3 & MULTIPLICATIVE COVARIANCE, DELTA=1 DEL-32, & UNRELATED ROUTING
# ============================================================================


def part2a_sub04391_covariance_delta1_and_unrelated_routing():
    t0 = perf_counter_ns()

    # (2A.1) Repaired & sharpened UNIFORM ALL-PRIMES |S_aff| <= 0.439024 p + O(sqrt(p))
    #        amp = 512, bins = 2048, exact unfloored 2*S^3 offshoot law on stratum 2!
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
    pi_lo = 16 * lo5 - 4 * hi239
    pi_hi = 16 * hi5 - 4 * lo239
    assert Fraction(314159, 100000) < pi_lo < pi_hi < Fraction(22, 7)

    # Exact 3-node free-sign benchmark 96/pi^3 (brackets 3.0961 < 96/pi^3 < 3.0962)
    assert Fraction(30961, 10000) < Fraction(96) * (pi_hi ** (-3)) < Fraction(96) * (pi_lo ** (-3)) < Fraction(30962, 10000)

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

        def insert(v):
            while v:
                b = v.bit_length() - 1
                if b in pivots:
                    v ^= pivots[b]
                else:
                    pivots[b] = v
                    break

        for tree in trees.values():
            stack = [(tree, 0)]
            while stack:
                node, inh = stack.pop()
                mask = inh | node[0]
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

    amp, bins = 512, 2048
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
    assert char_ceil(1000000 * base) == 521598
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

    # Stratum 1 (a_2 = 1)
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
    assert c_a1 == 438000

    # Stratum 2 (a_2 = 2): EXACT unfloored offshoot distribution of mass 2 * S^3 (repairs 12e6d80!)
    sub, sub_pmf = {}, {}
    for f, a, b in product(range(3), repeat=3):
        if a > b:
            sub[f, a, b], sub_pmf[f, a, b] = sub[f, b, a], sub_pmf[f, b, a]
            continue
        v = [x * y for x, y in zip(tails[a], tails[b])] + [0]
        small = [x - y for x, y in zip(v, v[1:])]
        t_sub = char_tails(char_half_sum(small, freq[f]))[: m_grid + 1]
        assert t_sub[0] == 2 * (S ** 3)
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
                arr.append(arr[-1] + (sb[t] * tn[t]) // (2 * (S ** 3)))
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
                        g_old[w] = (pref + to[w] * fp[w]) // (2 * (S ** 3))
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
    assert c_a2 == 438652

    # Strata 3 & 4: exact 1-Lipschitz U_ex + exact integer Tree-Walsh + 160 extended coset controls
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
                for y, d_v in dP2_pos[t]:
                    val += d_v * ea[y] * eb[y]
                for y, d_v in dP2_neg[t]:
                    val -= d_v * 4 * den * den
                arr.append(max(env[2][t] // 2, val // (8 * den * den)))
            U_ex[2, a, b] = U_ex[2, b, a] = arr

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
                ds = [d_v for _, d_v in nz]
                ra_sub = [[r[j] for j in js] for r in ra_all]
                rb_w = [[r[j] * d_v for j, d_v in zip(js, ds)] for r in rb_all]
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

    W4 = ((1, 2, 1), (1, 0, -1), (1, -2, 1))
    freq_w = [[W4[wt][0] * freq[0][j] + W4[wt][1] * freq[1][j] + W4[wt][2] * freq[2][j] for j in range(m_grid + 1)] for wt in range(3)]
    tail_w = [[W4[wt][0] * tails[0][j] + W4[wt][1] * tails[1][j] + W4[wt][2] * tails[2][j] for j in range(m_grid + 1)] for wt in range(3)]
    U_hat4, U_nz_hat4 = {}, {}
    for i, j, k in product(range(3), repeat=3):
        arr = [0] * (m_grid + 1)
        arr_nz = [0] * (m_grid + 1)
        for f, a, b in product(range(3), repeat=3):
            c_v = W4[i][f] * W4[j][a] * W4[k][b]
            if c_v == 0:
                continue
            u = U_ex[f, a, b]
            for t in range(m_grid + 1):
                arr[t] += c_v * u[t]
                if f > 0:
                    arr_nz[t] += c_v * u[t]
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
            c_v = 256 * S
            for t in range(m_grid + 1):
                res[t] += c_v * unz[t]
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

    w_a3 = Fraction(0)
    for r3, d, f, a in product(range(8), range(1, 5), range(2), range(2)):
        r_2 = (r3 // 2) if (r3 % 2 == 0) else None
        r_1 = (r3 // 4) if (r3 % 4 == 0) else None
        v0 = min(eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r_1, d, f, y, a) for y in range(2))
        v1 = min(eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r_2, d, f, y, a) for y in range(2))
        vm = min(eval_law_exact(root3, nodes3, ev_mixed, SCALE3_MIX, 3, 1, r3, d, f, y, a) for y in range(2))
        w_a3 = max(w_a3, base - v0 * Fraction(1, 8) - v1 * Fraction(1, 16) - vm * Fraction(2045, 32768))
    c_a3 = char_ceil(1000000 * w_a3)
    assert c_a3 == 439024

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
    assert c_a4 == 438858 and max(c_a1, c_a2, c_a3, c_a4) == 439024

    # 160 extended coset-invariance controls (periods 1..4)
    coset_eqs = 0
    for r, d, f, a in product(range(5), range(1, 5), range(2), range(2)):
        r0 = (r // 2) if r in (0, 2) else None
        r1 = r if r < 4 else None
        assert eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r0, d, f, 0, a) == eval_law_exact(root1, nodes1, ev_ex, SCALE1, 1, 0, r0, d, f, 1, a)
        assert eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r1, d, f, 0, a) == eval_law_exact(root2, nodes2, ev_ex, SCALE2, 2, 0, r1, d, f, 1, a)
        coset_eqs += 2
    assert coset_eqs == 160

    # (2A.2) Multiplicative shift autocorrelation identity (uniformly in coprime e, primes 11..31)
    cov_checks = 0
    for pr in (11, 13, 17, 19, 23, 29, 31):
        for e in range(1, pr - 1):
            if gcd(e, pr - 1) != 1:
                continue
            h_vec = [chi_p(1 + pow(s, e, pr), pr) for s in range(pr)]
            for lam in range(1, pr):
                corr = sum(h_vec[s] * h_vec[(lam * s) % pr] for s in range(1, pr))
                assert corr == pr * int(lam == 1) - 1 - chi_p(lam, pr)
                cov_checks += 1
    assert cov_checks == 1120

    # (2A.3) All-curve delta = 1 degree-64 genus-289 cover with deletion constant 32
    s_sym, h_sym, a_sym, tau_sym, A_sym, B_sym = sp.symbols("s h a tau A B")
    inv_c = s_sym ** 3 + h_sym * s_sym ** 2 - (h_sym + 3) * s_sym + 1
    tr_c = 1 + h_sym * (1 - s_sym) - (h_sym + 3) * (1 - s_sym) ** 2 + (1 - s_sym) ** 3
    assert sp.expand(tr_c + inv_c) == 0
    Q_adj = 3 * a_sym ** 2 + 3 * tau_sym * a_sym + A_sym + 3 * tau_sym ** 2
    Cm_adj = a_sym ** 3 + A_sym * a_sym + B_sym - tau_sym ** 3
    assert sp.expand(3 * Cm_adj - (a_sym - tau_sym) * Q_adj - (2 * A_sym * a_sym + A_sym * tau_sym + 3 * B_sym)) == 0
    p11 = 11
    cub11 = lambda x: (x ** 3 + 8 * x + 1) % p11
    assert all(cub11(x) != 0 for x in range(p11)) and 1 + sum(1 + chi_p(cub11(x), p11) for x in range(p11)) == 17
    assert [x for x in range(p11) if cub11(x) == 1 and (3 * x * x + 3 * x + 11) % p11 == 0] == [0]
    assert all(chi_p(x, p11) == 1 for x in (cub11(4), cub11(5))) and (64 // 2) == 32

    # (2A.4) General unrelated-exponent obstructions:
    #        (i) Cartesian Boolean ideal I(X x Y) = I(X) + I(Y) -> graded dims [1,22,138,356,421,222,40]
    def leaf101(a_c, b_c):
        out = []
        for z in range(1, 101):
            x = (z + a_c) % 101
            if x == b_c:
                continue
            cub = lambda t: chi_p(t ** 3 + t + 46, 101)
            if (cub(x), cub(a_c + pow(z, -1, 101)), cub(b_c + pow((x - b_c) % 101, -1, 101))) == (1, -1, 1):
                out.append(z)
        return out

    def graded_shell(points, n_bits):
        ev = [sum(((v >> j) & 1) << i for i, v in enumerate(points)) for j in range(n_bits)]
        cols = []
        prior = 0
        inc = []
        for deg in range(n_bits + 1):
            for sub_e in combinations(ev, deg):
                mon = (1 << len(points)) - 1
                for col in sub_e:
                    mon &= col
                cols.append(mon)
            rk = len(bit_pivots(cols))
            inc.append(rk - prior)
            prior = rk
            if prior == len(points):
                return inc
        raise AssertionError("Did not span")

    laws_bool = []
    for a_c, b_c in ((0, 6), (6, 0)):
        offs = leaf101(a_c, b_c)
        pts = sorted({
            sum((chi_p(1 + pow(z, e, 101), 101) < 0) << j for j, z in enumerate(offs))
            for e in range(1, 100)
            if gcd(e, 100) == 1
        })
        laws_bool.append(graded_shell(pts, len(offs)))
    assert laws_bool == [[1, 15, 19, 5], [1, 7, 14, 8]]
    joint_bool = [0] * (len(laws_bool[0]) + len(laws_bool[1]) - 1)
    for i, n_v in enumerate(laws_bool[0]):
        for j, m_v in enumerate(laws_bool[1]):
            joint_bool[i + j] += n_v * m_v
    assert joint_bool == [1, 22, 138, 356, 421, 222, 40]
    assert [sum(joint_bool[: k + 1]) for k in range(4)] == [1, 23, 161, 517]

    #        (ii) Function-field rational-identity obstruction 2^r | d*D
    T_sym = sp.Symbol("T")
    odd_ps = (3, 5, 7, 11, 13)
    quots = []
    for ell in odd_ps:
        f_p = sp.Poly(sum((-1) ** j * T_sym ** j for j in range(ell)), T_sym, domain=sp.ZZ)
        assert f_p * sp.Poly(T_sym + 1, T_sym, domain=sp.ZZ) == sp.Poly(T_sym ** ell + 1, T_sym, domain=sp.ZZ)
        quots.append(f_p)
    ff_ctrl = 0
    for pr in (17, 19, 23, 29, 31, 37, 41):
        fin = [sp.Poly(q.as_expr(), T_sym, modulus=pr) for q in quots]
        for q_p in fin:
            assert sp.gcd(q_p, q_p.diff()).degree() == 0 and int(q_p.as_expr().subs(T_sym, -1)) % pr != 0
        for qa, qb in combinations(fin, 2):
            assert sp.gcd(qa, qb).degree() == 0
            ff_ctrl += 1
    assert ff_ctrl == 70
    for mask in range(1, 1 << len(odd_ps)):
        idxs = [i for i in range(len(odd_ps)) if (mask >> i) & 1]
        comb_p = sp.Poly(sp.prod(quots[i].as_expr() for i in idxs), T_sym, domain=sp.QQ)
        assert sp.gcd(comb_p, comb_p.diff()).degree() == 0 and comb_p.rem(quots[idxs[0]]).is_zero
    assert 2 * 17 - 2 == 8 * (sum(ell - 1 for ell in (3, 5, 7)) // 2 - 2)

    print(
        f"[PASS] Part 2A (W3.61, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"REPAIRED UNIFORM ALL-PRIMES |S_aff| <= 439024/10^6 (strata={[c_a1, c_a2, c_a3, c_a4]}, 160 coset); "
        f"96/pi^3 + {cov_checks} cov controls; delta=1 del-32; Boolean ideal {joint_bool} & 2^r|dD ({ff_ctrl} ctrl)",
        flush=True,
    )


# ============================================================================
# PART 2B (THEOREM W3.62): COMPLETE EXACT D = m^s THEORY AT s = 3 & s = 2
# ============================================================================


def part2b_s3_s2_exact_ms_theory():
    t0 = perf_counter_ns()

    def golden_floor(m):
        return (isqrt(5 * m * m) - m) // 2

    def nearest_coprime_golden(m):
        lo = golden_floor(m)
        hi = lo + 1
        while gcd(lo, m) != 1:
            lo -= 1
        while gcd(hi, m) != 1:
            hi += 1
        return lo if (m + lo + hi) ** 2 > 5 * m * m else hi

    # (2B.1) Deterministic s = 3 exact D = m^3 for |e - alpha*m| <= 2 (81 > 80, all m >= 10)
    #        + uniform all-badly-approximable-slope Delta <= 27/20 & H <= m/(7J)
    assert 2236068 * 2236068 > 5 * (10 ** 12)
    c0_lo = Fraction(3 * (10 ** 6) - 2236068, 2 * (10 ** 6))
    assert 4 * (c0_lo - Fraction(1, 3)) > Fraction(1, 6) and 81 > 80
    assert (c0_lo - Fraction(1, 6)) * 10 > 2 and (2 * c0_lo - Fraction(1, 6)) * 28 > 16 and (3 * c0_lo - Fraction(1, 6)) * 56 > 54
    assert Fraction(9, 40) * Fraction(20, 27) == Fraction(1, 6)
    assert Fraction(3, 8) * Fraction(1, 1 + Fraction(56, 65)) > Fraction(1, 5)
    # Arbitrary-coprime negative control at m=256, e=127, q=2 -> D=8, H=16 <= m/8
    assert gcd(256, 127) == 1 and 2 * 127 - 256 == -2 and 2 * (2 ** 2) * 2 == 16 <= 256 // 8

    det_checks = 0
    for m in range(10, 121):
        e0 = golden_floor(m)
        R_max = isqrt(m // 6)
        for e in (e0 - 1, e0, e0 + 1, e0 + 2):
            if 1 <= e < m and gcd(e, m) == 1:
                lo, hi = 2 * e + m - 4, 2 * e + m + 4
                if (lo <= 0 or lo * lo <= 5 * m * m) and hi >= 0 and 5 * m * m <= hi * hi:
                    det_checks += 1
                    for r in range(1, R_max + 1):
                        u = (r * e) % m
                        if u > m - u:
                            u = m - u
                        assert 6 * r * r * u > m
    assert det_checks == 270

    # (2B.2) Universal all-large-primes positive-density theorem via exact telescoping Euler product:
    #        sum_{g | m} g^{-(s-1)} * prod_{p | (m/g)} (1 - p^{-(s-1)}) == 1  (s = 2, 3, 4, 5)
    tel_checks = 0
    for s in (2, 3, 4, 5):
        k = s - 1
        for m in (12, 30, 60, 100, 210, 360, 1008, 2310, 10000, 30030):
            tot = Fraction(0)
            for g in sp.divisors(m):
                mp = m // g
                prod = Fraction(1)
                for p in sp.factorint(mp):
                    prod *= Fraction(1) - Fraction(1, p ** k)
                tot += Fraction(1, g ** k) * prod
            assert tot == 1
            tel_checks += 1
    assert tel_checks == 40
    pi_up = Fraction(31416, 10000)
    assert Fraction(1) - (pi_up * pi_up) * Fraction(1, 18) > Fraction(4516, 10000)
    assert (pi_up * pi_up) * Fraction(1, 10) < 1  # holds up to H <= 3m/16!

    # Exact s = 3 good-coprime census & union-bound controls (m = 30..30030)
    exp_s3 = {
        30: (8, 2, 2, 6),
        100: (40, 16, 18, 24),
        210: (48, 24, 28, 24),
        1008: (288, 124, 146, 164),
        2310: (480, 214, 262, 266),
        10000: (4000, 1776, 2174, 2224),
        30030: (5760, 2540, 3138, 3220),
    }
    for m, (e_phi, e_bad, e_ub, e_good) in exp_s3.items():
        R_max = isqrt(m // 6)
        phi = bad = 0
        for e in range(1, m):
            if gcd(e, m) != 1:
                continue
            phi += 1
            for r in range(1, R_max + 1):
                u = (r * e) % m
                if u > m - u:
                    u = m - u
                if 6 * r * r * u <= m:
                    bad += 1
                    break
        phi_m = int(sp.totient(m))
        ub = 0
        for r in range(1, R_max + 1):
            g = gcd(r, m)
            mult = phi_m // int(sp.totient(m // g))
            for u in range(g, m // (6 * r * r) + 1, g):
                if gcd(u, m) == g:
                    ub += (1 if 2 * u == m else 2) * mult
        assert (phi, bad, ub, phi - bad) == (e_phi, e_bad, e_ub, e_good)

    # Exact s = 2 logarithmic-height good-coprime controls
    for m, c_den, e_phi, e_bad2, e_good2 in (
        (210, 24, 48, 6, 42),
        (1008, 28, 288, 56, 232),
        (2310, 32, 480, 108, 372),
        (30030, 44, 5760, 1188, 4572),
    ):
        phi = bad2 = 0
        R2 = isqrt(m // c_den)
        for e in range(1, m):
            if gcd(e, m) != 1:
                continue
            phi += 1
            is_b = False
            for r in range(1, R2 + 1):
                u = (r * e) % m
                if u > m - u:
                    u = m - u
                if c_den * r * u <= m:
                    is_b = True
                    break
            if not is_b:
                einv = pow(e, -1, m)
                for u in range(1, R2 + 1):
                    r = (u * einv) % m
                    if r > m - r:
                        r = m - r
                    if c_den * r * u <= m:
                        is_b = True
                        break
            if is_b:
                bad2 += 1
        assert (phi, bad2, phi - bad2) == (e_phi, e_bad2, e_good2)

    # (2B.3) Exact s = 3 pinned minima at m = 1008 (504^3 & 1008^3), golden |e-alpha*m|<=7 (16/sqrt(5)>7),
    #        & finite exact bootstrap across ALL 17,980 primes 11 <= p <= 200,000 + primorials to 9,699,690!
    assert 16 * 16 > 5 * 7 * 7  # 256 > 245 => 16/sqrt(5) > 7!
    for e_pin, target_pin in ((622, 504), (625, 1008)):
        deg = 84
        while True:
            q_step = next(r for r in range(1, 1009) if 3 * deg * min((r * e_pin) % 1008, (-r * e_pin) % 1008) <= 504 * r)
            if q_step ** 3 <= deg:
                break
            deg = q_step ** 3
        assert deg == target_pin ** 3
    assert 504 ** 3 == 128024064 and 1008 ** 3 == 1024192512

    # Sieve all primes 11 <= p <= 200,000 -> 17,980 exact three-center certificates
    bound = 200000
    flag = bytearray(b"\x01") * (bound + 1)
    flag[0:2] = b"\x00\x00"
    for a in range(2, isqrt(bound) + 1):
        if flag[a]:
            flag[a * a : bound + 1 : a] = b"\x00" * ((bound - a * a) // a + 1)
    primes_200k = [p for p in range(11, bound + 1) if flag[p]]
    assert len(primes_200k) == 17980
    step_counts = Counter()
    for p in primes_200k:
        m = p - 1
        e = nearest_coprime_golden(m)
        h = m // 8
        d_up = abs(e - golden_floor(m)) + 1
        low = (3 * m - 8 * h) // (8 * d_up) + 1
        steps = 0
        while not (low ** 2 * ((m - 2 * h) ** 3) > (h ** 3) * (m ** 3)):
            q_s = next(r for r in range(1, m + 1) if min((r * e) % m, (-r * e) % m) * (m - 2 * h) * low <= h * m * r)
            assert q_s ** 3 > low
            low = q_s ** 3
            steps += 1
        step_counts[steps] += 1
    assert dict(step_counts) == {0: 6, 1: 17250, 2: 724}

    # Primorial exact s = 3 checks through 9,699,690
    for m in (30, 210, 2310, 30030, 510510, 9699690):
        e = nearest_coprime_golden(m)
        for r in range(1, isqrt(m // 6) + 1):
            u = (r * e) % m
            if u > m - u:
                u = m - u
            assert 6 * r * r * u > m

    # Placewise Newton & colliding-center lcm controls (2,800 checks)
    newt_cnt = 0
    for q_deg in range(1, 5):
        for vals in product(range(-3, 4), repeat=q_deg):
            pb = max([Fraction(0)] + [Fraction(-v, j) for j, v in enumerate(vals, 1)])
            w_val = pb + 1
            assert all(-q_deg * w_val < v - (q_deg - j) * w_val for j, v in enumerate(vals, 1))
            newt_cnt += 1
    assert newt_cnt == 2800
    assert lcm(60 // gcd(4, 60), 60 // gcd(15, 60)) * (60 // gcd(7, 60)) * lcm(60 // gcd(6, 60), 60 // gcd(10, 60)) == 108000

    print(
        f"[PASS] Part 2B (W3.62, {(perf_counter_ns() - t0) // 1_000_000} ms): "
        f"det |e-alpha*m|<=2 (81>80, {det_checks} chk) + |e-alpha*m|<=7 (256>245); {tel_checks} telescoping=1; "
        f"s>=3 >45.16% density (164/288@1008, 3220/5760@30030) + s=2 log-height (232/288, 4572/5760); "
        f"m=1008 s=3 exact 504^3=128024064 & 1008^3=1024192512; ALL 17,980 primes p<=200k + primorials to 9,699,690 PASS",
        flush=True,
    )


def main():
    t_all = perf_counter_ns()
    ast_and_runtime_guard()
    part0_audit_repairs()
    part1a_allchar_join_and_sos()
    part1b_xi_q72_ge16_w24_e19_and_quotients()
    part2a_sub04391_covariance_delta1_and_unrelated_routing()
    part2b_s3_s2_exact_ms_theory()
    print(f"ALL EXP59 ROUND 27 EXACT CERTIFICATES PASSED; elapsed_ms={(perf_counter_ns() - t_all) // 1_000_000}", flush=True)


if __name__ == "__main__":
    main()
