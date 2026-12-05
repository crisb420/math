# Exact Complex Orthogonal Ranks, Walsh Rigidity, Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics

**Author:** Cristian Bulgaru (December 2026 — v12)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 20-page PDF, and standalone zero-float pure-Python exact verifier for *"Exact Complex Orthogonal Ranks, Walsh Rigidity, Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics"*.

## Headline Results

- **Exact Complex and Real Orthogonal Ranks (Theorem 1.1):**
  - $\xi_{\mathbb{C}}(\mathrm{Clebsch} \setminus \{x, y\}) = \xi_{\mathbb{C}}(\mathrm{Clebsch}) = \chi(\mathrm{Clebsch}) = 4$
  - $\xi_{\mathbb{C}}(Q^-(5, 2)) = \xi_{\mathbb{R}}(Q^-(5, 2)) = \chi(Q^-(5, 2)) = 6$
  - $\xi_{\mathbb{C}}(Q(6, 2)) = \xi_{\mathbb{R}}(Q(6, 2)) = 7 < 11 = \chi(Q(6, 2))$ (an explicit $4$-dimension real-rank vs.\ chromatic-number separation)
  - $\xi_{\mathbb{C}}(V_{72}) = \xi_{\mathbb{R}}(V_{72}) = \chi(V_{72}) = 12$ and $\xi_{\mathbb{C}}(R_{108}^{\mathrm{lin}}) = \xi_{\mathbb{R}}(R_{108}^{\mathrm{lin}}) = \chi(R_{108}^{\mathrm{lin}}) = 12$
  - $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_k) = \xi_{\mathbb{R}}(Q^+(7, 2) \setminus S_k) = \chi(Q^+(7, 2) \setminus S_k) = 16$ for every $k \in \{5, 6\}$ ovoid-hole subset $S_k \subset O$
  - Tight pinches $16 \le \xi_{\mathbb{C}}(Q^+(7, 2)) \le \xi_{\mathbb{R}}(Q^+(7, 2)) \le 17$, $15 \le \xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_k) \le 16$ ($k \in \{7, 8\}$), and $15 \le \xi_{\mathbb{C}}(V_{126}) \le 16$
- **$V_{51}$ Rank-$1$ Restoration, Walsh–Fourier Rigidity, & Seven-Hole Obstructions (Theorem 1.2):**
  - $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S) \ge 16$ for all $13{,}232{,}835$ four-vertex deletions, any full $15$-clique generator $C_0$, and all $3{,}360$ seventeen-vertex deletions $C_0 \cup \{v_1, v_2\}$ ($v_1 \not\sim v_2$).
  - Walsh–Fourier rigidity proves $\xi_{\mathbb{C}}(R_{117}) \ge 14$, $\xi_{\mathbb{C}}(R_{108}^{\mathrm{trip}}) \ge 13$, $\xi_{\mathbb{C}}(R_{108}^{\mathrm{CS}}) \ge 13$ across all $1{,}120$ CS residuals, and $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_{18}) \ge 14$ across all $510{,}720$ two-per-generator $18$-sets ($2$ unmarked / $4$ marked orbits).
  - **Complete $\le 7$-Projector Exclusion on $Q^+(7, 2) \setminus S_7$:** Every putative $\mathbb{C}^{15}$ realization requires **at least $8$ distinct broken-generator deficiency projectors** (not mutually commuting, normal-span dimension $\ge 3$), closing all $\le 4$, $5$, $6$, and $7$-projector models (Models A/B/C via $6$-point Bloch relations, culminating in $2$ $S_7$-orbits of sizes $210$ and $105$ killed by $7$ explicit integer row certificates; local obstruction vs.\ an explicit $8$-projector $2$-rectangle countermodel in $\mathbb{C}^3$).
  - **Complete $4$-, $5$-, AND ALL $27{,}449 / 27{,}449$ $6$-Label Support Exclusion ($\ge 7$ Active Labels!):** Excludes every $4$-label, every $5$-label, and **ALL $27{,}449$ of $27{,}449$ labelled $6$-label supports ($122/122$ unmarked orbits, $431/431$ marked orbits)** on BOTH cores: all $27{,}448$ proper subgraphs via toggle-plane propagation and exact rational Fourier--Motzkin projection, and **complete $K_6$ ($32{,}767$)**---despite isolated $\mathbb{Q}(i)$ non-coplanar realizations ($3, 5, 7, 9, 11$ projectors) and an isolated $\mathbb{Q}(\sqrt{3}, i)$ $8$-projector Bloch-cube realization---by exhausting ALL $42{,}020$ complementary-triangle-satisfying, $5$-star-free $S_6$-orbits across $k = 2..15$ ($41{,}993$ collapse to a $2$-plane, $10$ have $\le 7$ projectors, $2$ are constant-$K_5$-core killed by $132$ ambient rational systems, $12$ die by exact plane-linear branching, $2$ die by the Hermitian midpoint identity $P(0,0) + P(2,2) = 2 P(0,2)$, and the sole unique $k = 7$ Bloch-cube orbit of $20$ labelled colorings is **doubly killed** across $40/40$ embeddings by ambient rational systems forcing $p_y < 0$ AND by coordinate-free unit-projector orthogonality $P_5 \perp P_0 \perp P_6$ inside a $2$-plane!), forcing **at least $7$ active labels** on any hypothetical $\mathbb{C}^{15}$ realization of $Q^+(7, 2) \setminus S_7$ (alongside normal-tangent nullity $4/8$ on the linear model, anticommutator $T^2 - T$, and an $8$-projector $2$-rectangle countermodel in $\mathbb{C}^3$).
- **Unrestricted Structure of $Q^+(7, 2)/\mathbb{C}^{16}$ and $V_{126}/\mathbb{C}^{15}$ (Theorem 1.3):**
  - $3 \le r \le 9$, vertex-star cap $k_x \le 5$ (regular-spread collapse), $\#\{x : k_x \le 4\} \ge 9$, retained-star floor $\ge 8$ on $V_{126}$, fractional-support gap $|S| \ge 9\mu + 4$ ($r = 3$ floor $\ge 22$), and **$100\%$ elimination of extremal rank-$6$ $9K_{30}$** via $R_{90}^{\mathrm{prism}}$ and $R_{90}^{K_{3,3}}$.
  - **Global $r = 3$ Alternative — COMPLETE Elimination of the Non-$36$-Zero $8$-Color Branch ($\le 7$ Distinct Generator Normals!):** Either a $36$-point line neighborhood $\ell^\perp \setminus \ell \cong Q^+(3, 2)[K_4]$ has zero projection (exact $\xi_{\mathbb{R}} = \xi_{\mathbb{C}} = 12$; commuting cell sectors $(a,a,a,4-a,4-a,4-a)$ forcing $\ge 48$ extra exterior zeros at $a \in \{0, 4\}$ vs.\ full-rank generic Householder frames), or there are **at most $7$ distinct generator normals** (with **$u \le 2$ unit-projected $30$-stars at $6$ or $7$ colors**)! Specifically: every non-concurrent color covers $\ge 36$ generators ($6{,}767{,}217$-set cap-$34$ certificate $+$ ruling parity, forcing $u \ge 3$ disjoint $30$-stars at $8$ colors); our three-foreign-star theorem ($3{,}584$ anchored / $120{,}960$ global $4$-sets, $5{,}376$ anchored / $145{,}152$ global $5$-sets) kills $u \ge 5$ and $u = 4$ ($[4]$); and exhausting all $53{,}760$ $u = 4$ ($[2, 2]$) cases, all $896$ anchored $u = 3$ $K_{6,6} - M$ configurations ($4{,}096$ induced subgraphs), and all $9$ three-star Venn orbits proves the **sharp color ceilings $\le 5$ colors for $4$ centers and $\le 4$ colors for $3$ centers**, **eliminating the ENTIRE non-$36$-zero $8$-color rank-$3$ branch** on both $Q^+(7, 2)/\mathbb{C}^{16}$ and $V_{126}/\mathbb{C}^{15}$ (contrasted with an $11$-orbit paired-center trace split: $2$ trace-infeasible vs.\ $9$ trace-feasible, proving geometric incidence is essential!).
- **Fano Forced Zeros & Equal-Overlap Exclusion (Theorem 1.4):** At least $6{,}480$ (resp.\ $4{,}320$) non-incident orthogonality zeros, coherence floor $\ge 1/8$, and complete complex equal-overlap exclusion.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 20-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_polar_paper.py` — standalone exact pure-Python verifier (stdlib + pure-Python `sympy` with `SYMPY_GROUND_TYPES=python`, `MPMATH_NOGMPY=1`, zero `ast.Div`, zero floating-point/complex literals or names)

## Reproducing the Verification

```bash
# 1. Run all exact certificates (requires Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python python3 -B -W error verify/verify_polar_paper.py

# 2. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
