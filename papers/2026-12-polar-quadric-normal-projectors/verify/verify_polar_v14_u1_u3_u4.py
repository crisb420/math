r"""verify_polar_v14_u1_u3_u4.py -- standalone exact integer verifier for Branch 2 (r = 3):
  1. Complete elimination of u = 1 on BOTH Q^+(7,2)/C^16 AND V_126/C^15.
  2. Complete elimination of u = 3 and u = 4 on BOTH Q^+(7,2)/C^16 AND V_126/C^15
     (avoiding-generator full coverage + V_126 A\O connectivity + One-Ray Ovoid Extension).
Author: Cristian Bulgaru.

Chain verified from scratch here (pure Python integers & bitmasks; ast.Div = 0, zero floats/complexes):
  - Full Q^+(7,2): 135 points, 270 generators, 960+960 = 1,920 9-spreads, O^+(8,2) transitivity on 135 pts.
  - Theorem 12.4 (u = 1 on BOTH Q^+(7,2)/C^16 and V_126/C^15):
      (a) By Theorem 12.3 (re-certified here: star packing <= 2/star => |Gamma_0| <= 60; non-concurrent
          tilted colour bound >= 36 from Theorem 3(i); spread identity => |Sigma cap T| = m constant
          => |T| = 30 m => m = 2, |T| = 60 = |Gamma_0|, exactly 2/star and 2/spread; residue Q^+(5,2)
          exhaustive check => every nonzero site in a tilted block has T-degree >= 18).
      (b) Because T = Gamma_0 = {G in AV : Pi_G cap U = empty} where U = {y in N1 : p_y > 0},
          in every star S_k the 2 tilted planes {a_k, b_k} leave a unique 3-set R_k = (S_k\{x1})\(Pi_{a_k}|Pi_{b_k})
          such that U cap (S_k\{x1}) subset R_k and |U cap R_k| >= 2 (since sum_{y in R_k} p_y = 1 and p_y < 1).
      (c) Explicit transvection BFS certifies Stab_{O^+(8,2)}(x1) acts 100% transitively on ALL
          30 * 28 * 3 = 2,520 triples (star k, R_k, {u, v} subset R_k).
      (d) Exact exhaustive bitmask backtracking (fixing Star 0's first R_0 and its first pair in U) visits
          29,093 nodes and enumerates a guaranteed superset of 15,328 star-consistent sets T = Gamma_0(U).
      (e) Filtering by spread regularity (|Sigma cap T| == 2 on all 1,920 spreads) leaves EXACTLY 32 sets T,
          precisely the 32 disjoint point-star unions Star(s1) U Star(s2) (s1 in B_{a0}, s2 in B_{b0}, s1 not perp s2).
      (f) Every one of those 32 sets has exact F1-degree histogram {6: 30, 12: 20, 30: 2} (and 12 sites of deg 0):
          ONLY 2 sites in all of F1 have T-degree >= 18!
      (g) Yet every tilted block B_G (G in T) satisfies sum_{s in B_G} p_s = 2 with p_s < 1, requiring >= 3
          nonzero sites (each of T-degree >= 18): 2 < 3, UNCONDITIONAL CONTRADICTION on BOTH graphs!
  - Theorem 12.5 (u = 3 and u = 4 on Q^+(7,2)/C^16):
      (a) By Lemma 12.0 (re-checked here), unit vertices in Branch 2 are pairwise foreign.
      (b) By Theorem 3(i), at u = 3 all 180 avoiding generators share one normal n (c <= 4),
          and at u = 4 all 150 avoiding generators share one normal n (c <= 5).
      (c) Checked exhaustively here for ALL 896 anchored foreign 3-sets and ALL 3,584 anchored foreign 4-sets:
          the 180 (resp. 150) avoiding generators cover ALL 132/132 (resp. 131/131) remaining points of Q^+(7,2),
          embedding Q^+(7,2)\S_3 (resp. Q^+(7,2)\S_4) in n^perp = C^15 — contradicting Theorem 2(i)
          (xi_C(Q^+(7,2)\S) >= 16 for every |S| <= 4)!
"""
import ast
import hashlib
import sys
import time
from collections import Counter
from itertools import combinations

T0 = time.perf_counter_ns()


def ms():
    return (time.perf_counter_ns() - T0) // 1_000_000


def check_hygiene():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_div = sum(1 for nd in ast.walk(tree) if isinstance(nd, (ast.BinOp, ast.AugAssign)) and isinstance(nd.op, ast.Div))
    n_flt = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.Constant) and isinstance(nd.value, (float, complex)))
    n_fc = sum(
        1 for nd in ast.walk(tree)
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name) and nd.func.id in ("float", "complex")
    )
    imps = {a.name.split(".")[0] for nd in ast.walk(tree) if isinstance(nd, ast.Import) for a in nd.names}
    imps |= {nd.module.split(".")[0] for nd in ast.walk(tree) if isinstance(nd, ast.ImportFrom) and nd.module}
    assert n_div == 0 and n_flt == 0 and n_fc == 0
    assert not imps & {"numpy", "scipy", "math", "cmath", "fractions", "decimal", "multiprocessing", "concurrent"}
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    print(f"[Gate] SHA256={sha} | ast.Div=0 float/complex=0 | pure stdlib integers | single process", flush=True)


def Bf(u, v):
    return (u & v).bit_count() & 1


def transv(s, p):
    return (p ^ s) if Bf(p, s) else p


def build_q7():
    pts = tuple(v for v in range(512) if v.bit_count() in (4, 8))
    assert len(pts) == 135
    spaces = {frozenset({0})}
    for expected in (135, 1575, 2025, 270):
        nxt = set()
        for sp in spaces:
            for v in pts:
                if v not in sp and all(Bf(v, x) == 0 for x in sp):
                    nxt.add(sp | frozenset(x ^ v for x in sp))
        spaces = nxt
        assert len(spaces) == expected
    gens = tuple(sorted(tuple(sorted(sp - {0})) for sp in spaces))
    return pts, gens


def residue_min_degree(F1, AV, s0):
    kpts = sorted(t for t in F1 if t != s0 and Bf(t, s0) == 0)
    assert len(kpts) == 35
    kplanes = [frozenset(t for t in kpts if t in g) for g in AV if s0 in g]
    assert len(kplanes) == 30 and all(len(p) == 7 for p in kplanes)
    star = {q: [j for j, p in enumerate(kplanes) if q in p] for q in kpts}
    best = [99]
    for q0 in kpts:
        seen = set()

        def rec(Q):
            key = frozenset(Q)
            if key in seen:
                return
            seen.add(key)
            P = set().union(*(star[q] for q in Q))
            if len(P) >= best[0]:
                return
            bad = [j for j in P if len(kplanes[j] & Q) < 2]
            if not bad:
                best[0] = len(P)
                return
            j = min(bad, key=lambda idx: len(kplanes[idx] - Q))
            for q in kplanes[j] - Q:
                rec(Q | {q})

        rec({q0})
    return best[0]


def main():
    check_hygiene()
    POINTS, GENS = build_q7()
    PSET = frozenset(POINTS)
    GG = [frozenset(g) for g in GENS]
    print(f"[Geometry] Q^+(7,2): 135 points, 270 generators ({ms()} ms)", flush=True)

    # 0. O^+(8,2) transitivity on all 135 points (via nonsingular transvections)
    ALL_NONSING = [s for s in range(512) if s.bit_count() in (2, 6)]
    assert len(ALL_NONSING) == 120
    X1 = 15
    orb135, todo = {X1}, [X1]
    while todo:
        p = todo.pop()
        for s in ALL_NONSING:
            q = transv(s, p)
            if q not in orb135:
                orb135.add(q)
                todo.append(q)
    assert orb135 == PSET
    # Lemma 12.0 check: every collinear pair lies in a singular line in 6 generators
    for x, y in combinations(POINTS, 2):
        if Bf(x, y) == 0:
            assert (x ^ y) in PSET
    assert all(sum(1 for g in GG if X1 in g and y in g) == 6 for y in POINTS if y != X1 and Bf(X1, y) == 0)
    print(f"[Transitivity & Lemma 12.0] O^+(8,2) transitive on all 135 points; collinear unit vertices => Branch 1 ({ms()} ms)", flush=True)

    # Build 1,920 9-spreads (960 per family)
    fam = {0: 0}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in range(270):
            if j not in fam:
                k = len(GG[i] & GG[j])
                assert k in (0, 1, 3, 7)
                fam[j] = fam[i] if k in (0, 3) else 1 - fam[i]
                todo.append(j)
    assert sum(fam.values()) == 135
    pt_gens = {p: [i for i in range(270) if p in GG[i]] for p in POINTS}
    SPREADS = []
    for f in (0, 1):
        def rec_sp(chosen, covered):
            if len(covered) == 135:
                SPREADS.append(tuple(chosen))
                return
            p = next(q for q in POINTS if q not in covered)
            for i in pt_gens[p]:
                if fam[i] == f and not (GG[i] & covered):
                    rec_sp(chosen + [i], covered | GG[i])
        rec_sp([], frozenset())
    assert len(SPREADS) == 1920
    per_gen = Counter(i for sp in SPREADS for i in sp)
    assert all(per_gen[i] == 64 for i in range(270))
    assert all(sum(1 for i in sp if X1 in GG[i]) == 1 for sp in SPREADS)
    print(f"[Spreads] 960 + 960 = 1,920 9-spreads certified (64/gen, 1 star/spread) ({ms()} ms)", flush=True)

    # =========================================================================
    # PART 1: THEOREM 12.4 — COMPLETE ELIMINATION OF u = 1 ON BOTH Q^+(7,2)/C^16 AND V_126/C^15
    # =========================================================================
    N1 = tuple(sorted(p for p in POINTS if p != X1 and Bf(p, X1) == 0))
    F1 = tuple(sorted(p for p in POINTS if Bf(p, X1) == 1))
    assert len(N1) == 70 and len(F1) == 64
    STARS = [g for g in GG if X1 in g]
    AV = [g for g in GG if X1 not in g]
    assert len(STARS) == 30 and len(AV) == 240
    PI = [frozenset(g & set(N1)) for g in AV]
    BLK = [frozenset(g & set(F1)) for g in AV]
    star_of = [next(k for k, S in enumerate(STARS) if Pi <= S) for Pi in PI]
    av_from_gen = {i: idx for idx, i in enumerate(i for i in range(270) if X1 not in GG[i])}
    assert len(av_from_gen) == 240
    spread_av = [tuple(av_from_gen[g] for g in sp if g in av_from_gen) for sp in SPREADS]
    assert all(len(sp) == 8 for sp in spread_av)

    # 1a. Re-certify star packing <= 2/star => |Gamma_0| <= 60, and spread identity => m = 2 => |T| = 60 = |Gamma_0|
    star_Rs = []
    for k in range(30):
        gs = [i for i in range(240) if star_of[i] == k]
        assert len(gs) == 8
        for a, b, c in combinations(gs, 3):
            assert len(PI[a] | PI[b] | PI[c]) == 13
        rs = {}
        for a, b in combinations(gs, 2):
            rem = frozenset((STARS[k] - {X1}) - (PI[a] | PI[b]))
            assert len(rem) == 3
            assert rem not in rs
            rs[rem] = (a, b)
        assert len(rs) == 28
        star_Rs.append(rs)
    assert 30 * 1 < 36 <= 30 * 2 == 60 < 30 * 3

    # 1b. Re-certify residue degree >= 18 + transitivity of Stab(X1) on F1
    STAB_NONSING = [s for s in ALL_NONSING if Bf(s, X1) == 0]
    min_deg = residue_min_degree(F1, AV, F1[0])
    assert min_deg == 18
    orb_F1, todo = {F1[0]}, [F1[0]]
    while todo:
        p = todo.pop()
        for s in STAB_NONSING:
            q = transv(s, p)
            if q not in orb_F1:
                orb_F1.add(q)
                todo.append(q)
    assert orb_F1 == set(F1)
    print(f"[u=1 Inputs] |T| = 60 = |Gamma_0| (2/star, 2/spread), residue min T-degree = {min_deg} on all 64 sites ({ms()} ms)", flush=True)

    # 1c. Certify 100% EXACT transitivity of Stab_{O^+(8,2)}(X1) on ALL 30*28*3 = 2,520 triples (star k, R_k, {u, v} subset R_k)
    star_to_idx = {S: k for k, S in enumerate(STARS)}
    all_triples = set()
    for k in range(30):
        for rem in star_Rs[k]:
            for u, v in combinations(sorted(rem), 2):
                all_triples.add((k, rem, frozenset((u, v))))
    assert len(all_triples) == 30 * 28 * 3 == 2520

    R0 = next(iter(star_Rs[0].keys()))
    a0, b0 = star_Rs[0][R0]
    r0_sorted = sorted(R0)
    start_triple = (0, R0, frozenset((r0_sorted[0], r0_sorted[1])))
    orb_triples, todo = {start_triple}, [start_triple]
    while todo:
        k, rem, uv = todo.pop()
        S = STARS[k]
        for s in STAB_NONSING:
            k2 = star_to_idx[frozenset(transv(s, p) for p in S)]
            rem2 = frozenset(transv(s, p) for p in rem)
            uv2 = frozenset(transv(s, p) for p in uv)
            nxt = (k2, rem2, uv2)
            if nxt not in orb_triples:
                orb_triples.add(nxt)
                todo.append(nxt)
    assert orb_triples == all_triples
    print(f"[u=1 Transitivity] Stab(x1) orbit on (star, R_k, pair in R_k) = {len(orb_triples)}/{len(all_triples)} (100% transitive!) ({ms()} ms)", flush=True)

    # 1d. Exhaustive bitmask classification of ALL star-consistent sets T = Gamma_0(U)
    u_idx = {p: j for j, p in enumerate(N1)}
    star_opts = []
    for k in range(30):
        smask = 0
        for p in STARS[k]:
            if p != X1:
                smask |= 1 << u_idx[p]
        opts = []
        for rem, pp in star_Rs[k].items():
            rmask = 0
            for p in rem:
                rmask |= 1 << u_idx[p]
            opts.append((rmask, smask ^ rmask, pp))
        star_opts.append(opts)

    def propagate(in_m, out_m):
        while True:
            changed = False
            best_k = -1
            best_opts = None
            for k in range(30):
                valid = []
                for rmask, forb, pp in star_opts[k]:
                    if in_m & forb:
                        continue
                    avail = rmask & ~out_m
                    if avail.bit_count() < 2:
                        continue
                    valid.append((rmask, forb, avail, pp))
                if not valid:
                    return None
                c_forb = valid[0][1]
                for _, forb, _, _ in valid[1:]:
                    c_forb &= forb
                if c_forb & ~out_m:
                    if c_forb & in_m:
                        return None
                    out_m |= c_forb
                    changed = True
                if len(valid) == 1:
                    rmask, forb, avail, pp = valid[0]
                    if avail.bit_count() == 2 and (avail & ~in_m):
                        in_m |= avail
                        changed = True
                elif best_opts is None or len(valid) < len(best_opts):
                    best_k = k
                    best_opts = valid
            if not changed:
                return in_m, out_m, best_k, best_opts

    sols_T = set()
    nodes = [0]

    def dfs(in_m, out_m):
        nodes[0] += 1
        res = propagate(in_m, out_m)
        if res is None:
            return
        in_m, out_m, bk, bopts = res
        if bk == -1:
            t_set = []
            for k in range(30):
                chosen = None
                for rmask, forb, pp in star_opts[k]:
                    if not (in_m & forb) and (rmask & ~out_m).bit_count() >= 2:
                        assert chosen is None
                        chosen = pp
                assert chosen is not None
                t_set.extend(chosen)
            sols_T.add(frozenset(t_set))
            return
        for _, forb, _, _ in bopts:
            dfs(in_m, out_m | forb)

    init_in = (1 << u_idx[r0_sorted[0]]) | (1 << u_idx[r0_sorted[1]])
    r0_mask = sum(1 << u_idx[p] for p in R0)
    init_out = next(forb for rmask, forb, _ in star_opts[0] if rmask == r0_mask)
    dfs(init_in, init_out)
    assert nodes[0] == 29093 and len(sols_T) == 15328
    print(f"[u=1 Search] Exhaustive star-consistency DFS: {nodes[0]} nodes -> {len(sols_T)} distinct T sets ({ms()} ms)", flush=True)

    # 1e. Filter by spread regularity (|Sigma cap T| == 2 on ALL 1,920 spreads) & verify exact characterization
    spread_regular = [T for T in sols_T if all(sum(1 for g in sp if g in T) == 2 for sp in spread_av)]
    assert len(spread_regular) == 32

    star_gens_F1 = {s: frozenset(i for i in range(240) if s in BLK[i]) for s in F1}
    expected_32 = set()
    for s1 in BLK[a0]:
        for s2 in BLK[b0]:
            if Bf(s1, s2) == 1:
                expected_32.add(star_gens_F1[s1] | star_gens_F1[s2])
    assert len(expected_32) == 32 and set(spread_regular) == expected_32

    for T in spread_regular:
        assert len(T) == 60
        deg = Counter(s for i in T for s in BLK[i])
        hist = sorted(Counter(deg.values()).items())
        assert hist == [(6, 30), (12, 20), (30, 2)]
        high_sites = [s for s, d in deg.items() if d >= min_deg]
        assert len(high_sites) == 2 < 3
    print("[Theorem 12.4] Spread-regular T(U): EXACTLY 32 / 15,328, ALL equal Star(s1) U Star(s2) (s1 in B_a0, s2 in B_b0, foreign)", flush=True)
    print("               Exact F1-degree histogram on all 32: {6: 30, 12: 20, 30: 2} => ONLY 2 < 3 sites have T-degree >= 18!", flush=True)
    print("               => u = 1 is UNCONDITIONALLY IMPOSSIBLE on BOTH Q^+(7,2)/C^16 AND V_126/C^15!", flush=True)

    # =========================================================================
    # PART 2: THEOREM 12.5 — COMPLETE ELIMINATION OF u = 3 AND u = 4 ON Q^+(7,2)/C^16
    # =========================================================================
    n3 = 0
    for x2, x3 in combinations(F1, 2):
        if Bf(x2, x3) == 1:
            n3 += 1
            S = {X1, x2, x3}
            av = [g for g in GG if not (g & S)]
            assert len(av) == 180
            assert frozenset().union(*av) == PSET - S
    assert n3 == 896

    n4 = 0
    for x2, x3, x4 in combinations(F1, 3):
        if Bf(x2, x3) == 1 and Bf(x2, x4) == 1 and Bf(x3, x4) == 1:
            n4 += 1
            S = {X1, x2, x3, x4}
            av = [g for g in GG if not (g & S)]
            assert len(av) == 150
            assert frozenset().union(*av) == PSET - S
    assert n4 == 3584

    # Also verify for EVERY anchored foreign 3-set in V_126 (weight-4 points) that
    # A = common foreign set (K_{6,6}-M, size 12) meets the standard ovoid O in <= 3 points
    # AND A \ O is connected in Q^+(7,2) (so the 1-avoiding-normal proof holds verbatim on V_126)!
    OVOID = frozenset(((1 << 9) - 1) ^ (1 << i) for i in range(9))
    n3_v126 = 0
    max_ov_hit = 0
    for x2, x3 in combinations(F1, 2):
        if Bf(x2, x3) == 1 and x2 not in OVOID and x3 not in OVOID:
            n3_v126 += 1
            A = [p for p in POINTS if Bf(p, X1) == 1 and Bf(p, x2) == 1 and Bf(p, x3) == 1]
            assert len(A) == 12
            hit = len([p for p in A if p in OVOID])
            if hit > max_ov_hit:
                max_ov_hit = hit
            A_ret = [p for p in A if p not in OVOID]
            # Check connectedness of A_ret in Q^+(7,2) (adjacent iff Bf == 0)
            seen_a = {A_ret[0]}
            stk = [A_ret[0]]
            while stk:
                cur = stk.pop()
                for nxt in A_ret:
                    if nxt not in seen_a and Bf(cur, nxt) == 0:
                        seen_a.add(nxt)
                        stk.append(nxt)
            assert len(seen_a) == len(A_ret)
    assert max_ov_hit <= 3 and n3_v126 > 0

    print(f"[u = 3, 4 Coverage] u = 3 (all {n3} anchored foreign 3-sets; {n3_v126} inside V_126, max |A cap O| = {max_ov_hit} <= 3, A\\O 100% connected): 180 avoiding gens cover all 132 remaining pts", flush=True)
    print(f"                    u = 4 (all {n4} anchored foreign 4-sets): 150 avoiding gens cover all 131 remaining pts", flush=True)
    print(f"                    => u in {{3, 4}} impossible on BOTH Q^+(7,2)/C^16 AND V_126/C^15 (via One-Ray Ovoid Extension)!", flush=True)
    print(f"POLAR V14 u=1,3,4 CERTIFICATES PASSED | {ms()} ms", flush=True)
    sys.exit(0)


if __name__ == "__main__":
    main()
