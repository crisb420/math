r"""verify_polar_v14_u2_prize2.py -- standalone exact verifier for u = 2, h1 != h2 off-plane exclusion.
Author: Cristian Bulgaru.

Claim. In a rank-3 (r = dim W = 3) Branch-2 realization of Q^+(7,2) in C^16 (or of V_126 in C^15) with exactly
u = 2 unit-projected vertices x1, x2 whose auxiliary lines differ (h1 != h2), the off-plane support
S = {s in F : v_s not in P} (P = h1 + h2, F = the 28 common foreign sites) is EMPTY.  Hence every such
configuration has at most 3 distinct generator normals ({nu_1, nu_2, n}), so all 63 minimal size-12 supports
(and every larger admissible support) are impossible.

Proof skeleton (each combinatorial input is recomputed below with integer/bit arithmetic only):
  (1) star sums: the 30 generators through x1 are {x1} u pi u (x1 + pi) for the 30 planes pi of the Klein quadric
      Q^+(5,2) on N12 = <x1,x2>^perp, and sum_{b in pi} p(x1 + b) = 1 (trace of eta1 eta1^*); same for x2.
  (2) every avoiding generator G meets N12 in a Klein line L_G and G n N1 = x1 + (pi \ L_G) for a Klein plane pi,
      hence alpha_G = 1 - p1(L_G), beta_G = 1 - p2(L_G), where p_i(L) = sum_{b in L} p(x_i + b).
  (3) G meets S  =>  nu_G is not parallel to n  =>  alpha_G * beta_G = 0  =>  p1(L_G) = 1 or p2(L_G) = 1 ("full").
  (4) two distinct full lines of one plane meet in a point c with p(x_i + c) = 1 (a third unit vertex): impossible
      at u = 2.  Each Klein line lies in exactly 2 of the 30 planes, so at most 15 lines are full for each i.
  (5) G -> L_G induces a bijection blocks <-> Klein lines; every nonempty admissible S has |S| >= 12 (exhaustive),
      every site lies in 15 blocks, |B n S| <= 4, so S meets >= 15*12/4 = 45 > 30 = 15 + 15 blocks.  Contradiction.
Exactness: integers and bit masks only; no floats, no complex numbers, no division (AST-gated); single process.
"""
import ast
import hashlib
import sys
import time
from collections import Counter
from itertools import combinations, permutations

T0 = time.time()


def ms():
    return int((time.time() - T0) * 1000)


# ---------------------------------------------------------------- gate
with open(__file__, encoding="utf-8") as _fh:
    SRC = _fh.read()
TREE = ast.parse(SRC)
N_DIV = sum(1 for nd in ast.walk(TREE) if isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Div))
N_DIV += sum(1 for nd in ast.walk(TREE) if isinstance(nd, ast.AugAssign) and isinstance(nd.op, ast.Div))
N_FLOATC = sum(1 for nd in ast.walk(TREE) if isinstance(nd, ast.Constant) and isinstance(nd.value, (float, complex)))
N_FCALL = sum(1 for nd in ast.walk(TREE) if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name)
              and nd.func.id in ("float", "complex"))
BAD_IMPORTS = sorted({a.name.split(".")[0] for nd in ast.walk(TREE) if isinstance(nd, (ast.Import, ast.ImportFrom))
                      for a in (nd.names if isinstance(nd, ast.Import) else [ast.alias(name=nd.module or "")])}
                     & {"numpy", "scipy", "multiprocessing", "concurrent", "math", "cmath", "decimal"})
assert N_DIV == 0 and N_FLOATC == 0 and N_FCALL == 0 and not BAD_IMPORTS, (N_DIV, N_FLOATC, N_FCALL, BAD_IMPORTS)
print(f"[Gate] SHA256={hashlib.sha256(SRC.encode()).hexdigest()} | ast.Div=0 float/complex literals=0 "
      f"float()/complex() calls=0 | no numpy/scipy/math/multiprocessing | single process (nproc=1 <= 4)")


# ---------------------------------------------------------------- geometry: even-weight model of Q^+(7,2)
def Bf(u, v):
    return (u & v).bit_count() & 1


POINTS = tuple(v for v in range(512) if v.bit_count() in (4, 8))
assert len(POINTS) == 135
spaces = {frozenset({0})}
for expected in (135, 1575, 2025, 270):
    nxt = set()
    for sp in spaces:
        for v in POINTS:
            if v not in sp and all(Bf(v, x) == 0 for x in sp):
                nxt.add(sp | frozenset(x ^ v for x in sp))
    spaces = nxt
    assert len(spaces) == expected
GENS = tuple(sorted(tuple(sorted(sp - {0})) for sp in spaces))
assert len(GENS) == 270 and all(len(g) == 15 for g in GENS)
assert all(Counter(p for g in GENS for p in g)[p] == 30 for p in POINTS)
print(f"[Geometry] Q^+(7,2): 135 points, 1575 lines, 2025 planes, 270 generators; every point on 30 generators ({ms()} ms)")

# ---------------------------------------------------------------- centres and the point partition
X1, X2 = 15, 23
assert X1 in POINTS and X2 in POINTS and Bf(X1, X2) == 1
N12 = [p for p in POINTS if p not in (X1, X2) and Bf(p, X1) == 0 and Bf(p, X2) == 0]
N1 = [p for p in POINTS if p not in (X1, X2) and Bf(p, X1) == 0 and Bf(p, X2) == 1]
N2 = [p for p in POINTS if p not in (X1, X2) and Bf(p, X1) == 1 and Bf(p, X2) == 0]
F = [p for p in POINTS if Bf(p, X1) == 1 and Bf(p, X2) == 1]
assert (len(N12), len(N1), len(N2), len(F)) == (35, 35, 35, 28)
S12, S1, S2, SF = set(N12), set(N1), set(N2), set(F)
assert {X1 ^ b for b in N12} == S1 and {X2 ^ b for b in N12} == S2
print("[Centres] x1=15, x2=23 foreign; N12 (common neighbours, v=0) 35 | N1 = x1+N12 35 | N2 = x2+N12 35 | F 28")

# ---------------------------------------------------------------- (1) Klein planes and star generators
star1 = [g for g in GENS if X1 in g]
star2 = [g for g in GENS if X2 in g]
avoid = [g for g in GENS if X1 not in g and X2 not in g]
assert (len(star1), len(star2), len(avoid)) == (30, 30, 210)
PLANES = sorted({frozenset(p for p in g if p in S12) for g in star1}, key=sorted)
assert {frozenset(p for p in g if p in S12) for g in star2} == set(PLANES)
assert len(PLANES) == 30 and all(len(pl) == 7 for pl in PLANES)
for g in star1:
    pl = {p for p in g if p in S12}
    assert set(g) == {X1} | pl | {X1 ^ b for b in pl}
for g in star2:
    pl = {p for p in g if p in S12}
    assert set(g) == {X2} | pl | {X2 ^ b for b in pl}
LINES = sorted({frozenset((a, b, a ^ b)) for a in N12 for b in N12
                if a < b and Bf(a, b) == 0 and (a ^ b) in S12}, key=sorted)
assert len(LINES) == 105
lines_in_plane = {pl: [L for L in LINES if L <= pl] for pl in PLANES}
assert all(len(v) == 7 for v in lines_in_plane.values())
planes_on_line = {L: [pl for pl in PLANES if L <= pl] for L in LINES}
assert all(len(v) == 2 for v in planes_on_line.values())
for pl, ls in lines_in_plane.items():
    for L, M in combinations(ls, 2):
        assert len(L & M) == 1
print("[Klein] star(x1) = star(x2) = 30 generators {x_i} u pi u (x_i+pi) over the 30 planes pi of Q^+(5,2) on N12;"
      " 105 Klein lines; 7 lines per plane, 2 planes per line, coplanar lines meet in exactly 1 point")

# ---------------------------------------------------------------- (2) avoiding generators
fidx = {p: i for i, p in enumerate(F)}
blk_of, line_of = [], []
for g in avoid:
    gs = set(g)
    L = frozenset(gs & S12)
    A1, A2, BF = gs & S1, gs & S2, gs & SF
    assert (len(L), len(A1), len(A2), len(BF)) == (3, 4, 4, 4)
    assert L in planes_on_line
    pi1 = frozenset(L | {X1 ^ y for y in A1})
    pi2 = frozenset(L | {X2 ^ y for y in A2})
    assert pi1 in lines_in_plane and pi2 in lines_in_plane  # G n N_i = x_i + (pi_i \ L_G)
    blk_of.append(sum(1 << fidx[p] for p in BF))
    line_of.append(L)
BLOCKS = sorted(set(blk_of))
assert len(BLOCKS) == 105 and Counter(blk_of) == {b: 2 for b in BLOCKS}
assert len(set(line_of)) == 105 and Counter(line_of) == {L: 2 for L in LINES}
assert all((blk_of[i] == blk_of[j]) == (line_of[i] == line_of[j]) for i in range(210) for j in range(210))
assert all(sum(1 for b in BLOCKS if b >> i & 1) == 15 for i in range(28)) and all(b.bit_count() == 4 for b in BLOCKS)
print("[Avoid] 210 avoiding generators = 3 (N12, a Klein line L_G) + 4 (N1 = x1 + pi\\L_G) + 4 (N2 = x2 + pi'\\L_G) + 4 (F);"
      " G -> (block, L_G) is a 2:1 map onto a bijection 105 blocks <-> 105 Klein lines; each site in 15 blocks")
print("        => for every scalar solution: alpha_G = 1 - p1(L_G), beta_G = 1 - p2(L_G)  [identity (2)]")

# ---------------------------------------------------------------- (5a) admissible supports: exhaustive |S| >= 12
seen, valid = set(), set()


def ext(mask):
    if mask in seen:
        return
    seen.add(mask)
    single = next((b for b in BLOCKS if (mask & b).bit_count() == 1), 0)
    if not single:
        valid.add(mask)
        return
    if mask.bit_count() == 12:
        return
    rem = single & ~mask
    while rem:
        bit = rem & -rem
        ext(mask | bit)
        rem ^= bit


for j in range(28):
    ext(1 << j)
assert Counter(m.bit_count() for m in valid) == {12: 63}
print(f"[Supports] exhaustive forced-extension search ({len(seen)} masks): every nonempty S in F meeting no block in"
      f" exactly 1 site has |S| >= 12; exactly 63 of size 12 ({ms()} ms)")


# orbits: coordinate group S3 x S4 (census convention) and the full stabiliser of (x1, x2) via transvections
def orbit_split(perms):
    out, done = [], set()
    for m in sorted(valid):
        if m in done:
            continue
        orb, todo = {m}, [m]
        while todo:
            x = todo.pop()
            for pm in perms:
                y = sum(1 << pm[i] for i in range(28) if x >> i & 1)
                if y not in orb:
                    orb.add(y)
                    todo.append(y)
        assert orb <= valid
        done |= orb
        out.append(len(orb))
    return out


coord = []
for a in permutations((0, 1, 2)):
    for b in permutations((5, 6, 7, 8)):
        mp = {0: a[0], 1: a[1], 2: a[2], 3: 3, 4: 4, 5: b[0], 6: b[1], 7: b[2], 8: b[3]}
        coord.append([fidx[sum(1 << mp[i] for i in range(9) if p >> i & 1)] for p in F])
trans = []
for s in range(512):
    if s.bit_count() in (2, 6) and Bf(s, X1) == 0 and Bf(s, X2) == 0:
        trans.append([fidx[p ^ s] if Bf(p, s) else fidx[p] for p in F])
assert len(trans) == 28
o_coord, o_full = orbit_split(coord), orbit_split(trans)
assert o_coord == [4, 6, 18, 12, 3, 12, 3, 1, 4] and sorted(o_full) == [28, 35]
print(f"[Orbits] 63 minimal supports: S3xS4 coordinate orbits {o_coord} (= census / paper's 9 orbits);"
      f" under Stab(x1,x2) = O^+(6,2) = S_8 (28 transvections): {sorted(o_full)}")

# ---------------------------------------------------------------- (5b) S-meeting lines per support
meet_counts = Counter()
for m in valid:
    k = sum(1 for b in BLOCKS if b & m)
    assert 4 * k >= 15 * m.bit_count()  # double count: sum_B |B n S| = 15|S|, |B n S| <= 4
    meet_counts[k] += 1
assert meet_counts == {90: 28, 81: 35}
print(f"[Count] every admissible S meets >= ceil(15*12/4) = 45 blocks = 45 Klein lines L_G;"
      f" the 63 minimal supports meet {dict(sorted(meet_counts.items()))} (count: #supports)")

# ---------------------------------------------------------------- (4) packing bound for full lines
# each plane carries <= 1 full line (two coplanar full lines meet in c with p(x_i + c) = 1: a third unit vertex),
# each line lies on exactly 2 planes  =>  2 * #full_i <= 30.
assert 2 * 15 == len(PLANES)
FULL_MAX = 15
assert FULL_MAX + FULL_MAX < 45
print(f"[Packing] <= 1 full line per plane, 2 planes per line => <= {FULL_MAX} full lines per side;"
      f" {FULL_MAX} + {FULL_MAX} = 30 < 45 <= #S-meeting lines  => CONTRADICTION for every admissible S != {{}}")

# ---------------------------------------------------------------- sharpness: the bound 15 is attained
for e in F:
    gq = {b for b in N12 if Bf(b, e) == 0}
    ls = [line_of[i] for i in range(210) if blk_of[i] >> fidx[e] & 1]
    ls = sorted(set(ls), key=sorted)
    assert len(gq) == 15 and len(ls) == 15 and all(L <= gq for L in ls)
    assert set(ls) == {L for L in LINES if L <= gq}
    assert all(not (L | M) <= pl for L, M in combinations(ls, 2) for pl in PLANES)  # pairwise non-coplanar
    assert all(len(pl & gq) == 3 for pl in PLANES)  # 3*p1 = 1_gq satisfies all 30 plane sums, all 15 lines full
print("[Sharpness] for each site e: the 15 lines L_M (M containing e) lie in the GQ(2,2) = e^perp n N12, are pairwise"
      " non-coplanar, and p1 = (1/3) 1_GQ meets all 30 star sums with all 15 lines full: the bound 15 is attained")

# ---------------------------------------------------------------- non-vacuity: alpha*beta = 0 is the essential input
# uniform scalar point scaled by 14: p = 2 on N1 and N2, p = 3 on F; star sums 14, avoiding sums 28
for g in star1 + star2:
    assert 2 * sum(1 for p in g if p in S1 or p in S2) == 14
for g in avoid:
    assert sum(2 if (p in S1 or p in S2) else 3 if p in SF else 0 for p in g) == 28
print("[Witness] the uniform point p = (1/7 on N1,N2; 3/14 on F) satisfies every scalar generator identity"
      " (alpha_G = beta_G = 4/7 > 0): the scalar sums alone do not obstruct; the rule alpha*beta = 0 does")

print(f"u = 2 (h1 != h2) CERTIFICATES PASSED: S = {{}} (<= 3 normals); all 63 minimal "
      f"size-12 supports (9 coordinate orbits / 2 S_8-orbits) and every admissible support eliminated | {ms()} ms")
sys.exit(0)
