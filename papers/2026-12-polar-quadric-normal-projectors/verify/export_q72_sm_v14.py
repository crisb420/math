"""Standalone exact zero-float generator of Q^+(7,2) Strong Mono-Line (SM) structure data.
Independently constructs Q^+(7,2) (135 points, 1575 lines, 270 generators, 420 triangles +
2520 skew quadrilaterals per generator), certifies transitivity of O^+(8,2) transvections
on generators and of Stab(G_0) on its 420 triangles and 2520 skew quadrilaterals, and exports
an exact binary table for the exact 270-bit OpenMP C verifier `sm_dfs_v14.c`.
Author: Cristian Bulgaru.
"""
import ast
import hashlib
import os
import struct
import time
from collections import Counter, deque
from itertools import combinations

T0 = time.time()


def ms():
    return int((time.time() - T0) * 1000)


SRC = open(__file__, encoding="utf-8").read()
TREE = ast.parse(SRC)
assert sum(1 for nd in ast.walk(TREE) if isinstance(nd, (ast.BinOp, ast.AugAssign)) and isinstance(nd.op, ast.Div)) == 0
assert sum(1 for nd in ast.walk(TREE) if isinstance(nd, ast.Constant) and isinstance(nd.value, (float, complex))) == 0
print(f"[Gate] export_q72_sm_v14.py SHA256={hashlib.sha256(SRC.encode()).hexdigest()} | ast.Div=0, float=0")


def Bf(u, v):
    return (u & v).bit_count() & 1


POINTS = tuple(v for v in range(512) if v.bit_count() in (4, 8))
PSET = set(POINTS)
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
GG = [frozenset(g) for g in GENS]
GL = [list(g) for g in GENS]
NG = len(GENS)
assert NG == 270
GIDX = {g: i for i, g in enumerate(GG)}
LINES = sorted(
    {frozenset((a, b, a ^ b)) for a, b in combinations(POINTS, 2) if Bf(a, b) == 0 and (a ^ b) in PSET},
    key=sorted,
)
assert len(LINES) == 1575
LIDX = {L: n for n, L in enumerate(LINES)}
LGEN = [[i for i in range(NG) if L <= GG[i]] for L in LINES]
fam = {0: 0}
todo = [0]
while todo:
    i = todo.pop()
    for j in range(NG):
        if j not in fam:
            k = len(GG[i] & GG[j])
            fam[j] = fam[i] if k in (0, 3) else 1 - fam[i]
            todo.append(j)
assert all(len(v) == 6 and sum(fam[i] for i in v) == 3 for v in LGEN)
LGM = [sum(1 << i for i in v) for v in LGEN]
F0 = sum(1 << i for i in range(NG) if fam[i] == 0)
F1 = ((1 << NG) - 1) ^ F0
assert F0.bit_count() == 135 and F1.bit_count() == 135

# Certify generator transitivity and Schreier stabilizer transitivity on 420 triangles & 2520 skew quads
NONSING = [s for s in range(512) if s.bit_count() in (2, 6)]
assert len(NONSING) == 120


def tv(s, p):
    return p ^ s if Bf(p, s) else p


PIDX = {x: n for n, x in enumerate(POINTS)}
TRV = {0: tuple(POINTS)}
order = [0]
for i in order:
    for s in NONSING:
        j = GIDX[frozenset(tv(s, p) for p in GL[i])]
        if j not in TRV:
            TRV[j] = tuple(tv(s, p) for p in TRV[i])
            order.append(j)
assert len(TRV) == NG

UMS = []
S0 = None
for i in range(NG):
    Ls = sorted({LIDX[frozenset((a, b, a ^ b))] for a, b in combinations(GL[i], 2)})
    assert len(Ls) == 35
    tri = []
    for l1, l2, l3 in combinations(Ls, 3):
        A, B2, C2 = LINES[l1], LINES[l2], LINES[l3]
        if len(A & B2) == 1 and len(A & C2) == 1 and len(B2 & C2) == 1 and not (A & B2 & C2):
            tri.append(frozenset((l1, l2, l3)))
    quads = set()
    for l1, l2 in combinations(Ls, 2):
        if LINES[l1] & LINES[l2]:
            continue
        trans = [m for m in Ls if len(LINES[m] & LINES[l1]) == 1 and len(LINES[m] & LINES[l2]) == 1]
        assert len(trans) == 9
        for m1, m2 in combinations(trans, 2):
            if not (LINES[m1] & LINES[m2]):
                q = frozenset((l1, l2, m1, m2))
                assert len(set().union(*(LINES[l] for l in q))) == 8
                quads.add(q)
    assert len(tri) == 420 and len(quads) == 2520
    if i == 0:
        S0 = sorted(set(tri) | quads, key=sorted)
    us = set()
    for q in tri:
        u = 0
        for l in q:
            u |= LGM[l]
        us.add(u)
    for q in quads:
        u = 0
        for l in q:
            u |= LGM[l]
        us.add(u)
    assert len(us) == 2940
    UMS.append(sorted(us, key=lambda u: (u.bit_count(), u)))

S0SET = set(S0)
parent = {q: q for q in S0}


def find(q):
    while parent[q] != q:
        parent[q] = parent[parent[q]]
        q = parent[q]
    return q


n_orb = len(S0)
for i in order:
    if n_orb <= 2:
        break
    gi = TRV[i]
    for s in NONSING:
        j = GIDX[frozenset(tv(s, p) for p in GL[i])]
        gj = TRV[j]
        inv = {gj[n]: POINTS[n] for n in range(135)}
        h = {POINTS[n]: inv[tv(s, gi[n])] for n in range(135)}
        assert frozenset(h[p] for p in GL[0]) == GG[0]
        for q in S0:
            img = frozenset(LIDX[frozenset(h[p] for p in LINES[l])] for l in q)
            assert img in S0SET
            a, b = find(q), find(img)
            if a != b:
                parent[a] = b
                n_orb -= 1
        if n_orb <= 2:
            break

reps = sorted({find(q) for q in S0}, key=lambda q: (len(q), sorted(q)))
osz = Counter(find(q) for q in S0)
assert n_orb == 2 and sorted(osz.values()) == [420, 2520]


def umask(q):
    u = 0
    for l in q:
        u |= LGM[l]
    return u


STARTS = [umask(q) for q in reps]
assert [u.bit_count() for u in STARTS] == [14, 17]


def pack270(x):
    return struct.pack("<5Q", *[(x >> (64 * w)) & ((1 << 64) - 1) for w in range(5)])


out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "q72_sm_data.bin")
with open(out_path, "wb") as f:
    f.write(pack270(F0))
    f.write(pack270(F1))
    f.write(pack270(STARTS[0]))
    f.write(pack270(STARTS[1]))
    for i in range(NG):
        for u in UMS[i]:
            f.write(pack270(u))

digest = hashlib.sha256(open(out_path, "rb").read()).hexdigest()
print(f"[Export] Wrote {out_path} ({270*2940*40 + 4*40} bytes, SHA256={digest}) in {ms()} ms")
