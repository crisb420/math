# Exact Complex Orthogonal Ranks (Through Seven Ovoid Holes), Complete Elimination of Normal Rank $3$ ($4 \le r \le 9$), Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics

**Author:** Cristian Bulgaru (December 2026 — v15)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 26-page PDF, and standalone zero-float exact verification suite for *"Exact Complex Orthogonal Ranks (Through Seven Ovoid Holes), Complete Elimination of Normal Rank $3$ ($4 \le r \le 9$), Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics"*.

## Headline Results

- **Exact Complex and Real Orthogonal Ranks Through Seven Ovoid Holes (Theorem 1.1):**
  - $\xi_{\mathbb{C}}(\mathrm{Clebsch} \setminus \{x, y\}) = \xi_{\mathbb{C}}(\mathrm{Clebsch}) = \chi(\mathrm{Clebsch}) = 4$
  - $\xi_{\mathbb{C}}(Q^-(5, 2)) = \xi_{\mathbb{R}}(Q^-(5, 2)) = \chi(Q^-(5, 2)) = 6$
  - $\xi_{\mathbb{C}}(Q(6, 2)) = \xi_{\mathbb{R}}(Q(6, 2)) = 7 < 11 = \chi(Q(6, 2))$ (an explicit $4$-dimension real-rank vs.\ chromatic-number separation)
  - $\xi_{\mathbb{C}}(V_{72}) = \xi_{\mathbb{R}}(V_{72}) = \chi(V_{72}) = 12$ and $\xi_{\mathbb{C}}(R_{108}^{\mathrm{lin}}) = \xi_{\mathbb{R}}(R_{108}^{\mathrm{lin}}) = \chi(R_{108}^{\mathrm{lin}}) = 12$
  - **NEW (v14): Complete $S_7$ Closure!**
    $$\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_k) = \xi_{\mathbb{R}}(Q^+(7, 2) \setminus S_k) = \chi(Q^+(7, 2) \setminus S_k) = 16 \quad \text{for every } k \in \{5, 6, 7\}$$
    ovoid-hole subset $S_k \subset O$! Across all $1{,}887{,}284$ active $7$-label matching supports ($888$ $S_7$-orbits), ALL $888/888$ orbits are eliminated ($874$ earlier + the final $14$ residual orbits via quotient-space root closure, plane-merge, intact/capacity checks, and $K_7$ reanchoring reduction to proper supports)!
  - Tight pinches $16 \le \xi_{\mathbb{C}}(Q^+(7, 2)) \le \xi_{\mathbb{R}}(Q^+(7, 2)) \le 17$, $15 \le \xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_8) \le 16$, and $15 \le \xi_{\mathbb{C}}(V_{126}) \le 16$.
  - **NEW (v15): Eight-Hole Characterization, Strict Klein-Spread Bounds, & Rank-Independent Physical Multiplicity Gap:** $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_8) = 15$ iff $V_{126}/\mathbb{C}^{15}$ admits a unit-weight deletion ($k_z = 1$, $t_1 = 1$, broken-normal span $3 \le \rho \le 8$ eliminating $\rho = 2$; at restricted rank $r = 4$ forcing **at least $6$ retained neighbors** with $k_x = 4$ by eliminating both orbits of all $1{,}792$ lifted Klein spreads via exact $270 \times 120$ integer ranks $120$ and $117$, rising to **at least $15$ retained neighbors when $\rho = 3$** across all $5{,}796$ surjective $3$-colorings of $\mathrm{AG}(3, 2)$). Independent of normal rank $r$, **no** physical equal-ray class on $Q^+(7, 2)/\mathbb{C}^{16}$ or $V_{126}/\mathbb{C}^{15}$ can have size $6$ or $7$.
- **$V_{51}$ Rank-$1$ Restoration & Walsh–Fourier Rigidity (Theorem 1.2):**
  - $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S) \ge 16$ for all $13{,}232{,}835$ four-vertex deletions, any full $15$-clique generator $C_0$, and all $3{,}360$ seventeen-vertex deletions $C_0 \cup \{v_1, v_2\}$ ($v_1 \not\sim v_2$).
  - Walsh–Fourier rigidity proves $\xi_{\mathbb{C}}(R_{117}) \ge 14$, $\xi_{\mathbb{C}}(R_{108}^{\mathrm{trip}}) \ge 13$, $\xi_{\mathbb{C}}(R_{108}^{\mathrm{CS}}) \ge 13$ across all $1{,}120$ CS residuals, and $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_{18}) \ge 14$ across all $510{,}720$ two-per-generator $18$-sets ($2$ unmarked / $4$ marked orbits).
- **NEW (v15): Complete Elimination of Normal Rank $r = 3$ ($4 \le r \le 9$) & Rank-$4$ Obstructions (Theorem 1.3):**
  - **$4 \le r \le 9$** unconditionally on BOTH $Q^+(7, 2)/\mathbb{C}^{16}$ and $V_{126}/\mathbb{C}^{15}$, vertex-star cap $k_x \le 5$, $\#\{x : k_x \le 4\} \ge 9$, retained-star floor $\ge 8$ on $V_{126}$, fractional-support gap $|S| \ge 9\mu + 4$, and $100\%$ elimination of extremal rank-$6$ $9K_{30}$.
  - **Complete Elimination of Rank-$3$ Branch $2$ (Non-$36$-Zero):** Every case $u \in \{0, 1, 2, 3, 4\}$ is unconditionally eliminated on BOTH $Q^+(7, 2)/\mathbb{C}^{16}$ and $V_{126}/\mathbb{C}^{15}$:
    - $u = 0$: exhaustive $270$-bit bitmask OpenMP C verification (`sm_dfs_v14.c`) plus zero-color normal analysis.
    - $u = 1, 3, 4$: spread-identity and tilted-color obstructions (`verify_polar_v14_u1_u3_u4.py`).
    - $u = 2$: exact classification of all $63$ minimal size-$12$ supports and Type-B / residual closure (`verify_polar_v14_type_b.py`, `verify_polar_v14_u2_prize2.py`).
  - **Complete Elimination of Rank-$3$ Branch $1$ ($36$-Zero Saturated Line):**
    - Physical twin-plane analysis eliminates all $(0, 0, 0)$ realizations (all $315{,}904$ three-per-generator line sets and the $4$-dimensional mixing regime), all $m_t = 2$ and double-$(1, 1, *)$ profiles, reducing Branch $1$ to the unique quarter-block profile $(1, 0, 0)$ ($a \in \{1, 2, 3\}$).
    - **Unconditional $(1, 0, 0)$ Elimination (`verify_polar_v15_rank3_complete.py`):** Across all $576$ spare-sign tables, the sector-projected cell operators $E_a S^1_{ab} F'_b = -e_a f_b^*$ generate all $36$ matrix units of $\operatorname{End}(X)$ on the $6$-dimensional exchange space $X$. The two zero families force their common mixed span $J$ ($\dim J \le 4 < 6 = \dim X$) to be invariant under $\operatorname{End}(X)$, forcing $J \perp X$ and $\Pi_X P_y|_K = 0$ on both zero families. On the $192$ disjoint exterior generators ($A_1^\top A_1 = 48 I_{16}$), twin exchange $\tau$ forces $\Pi_X \Delta_p|_K = 0$ on every type-$1$ slot, contradicting $\|\Pi_X \Delta_p|_K\|_{\mathrm{HS}}^2 = \frac{3}{16} + \frac{9}{16}|z|^2 \ge \frac{3}{16}$ on every integer-strip slot for arbitrary complex twin bases!
  - **Rank-$4$ Consequences:** Strict line mass $\sum_{x \in L} p_x < 3$ on every geometric line $L$, and at least $10$ geometric points with full incident normal span $k_x = 4$ (eliminating the $9$-point ovoid equality case via $270$-generator cross-star connectivity).
- **Fano Forced Zeros & Equal-Overlap Exclusion (Theorem 1.4):** At least $6{,}480$ (resp.\ $4{,}320$) non-incident orthogonality zeros, coherence floor $\ge 1/8$, and complete complex equal-overlap exclusion.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 26-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_polar_paper.py` — core pure-Python exact verifier (v1–v13 certificates; stdlib + pure-Python `sympy`)
- `verify/verify_polar_v14_s7_complete.py` — exact $888/888$ $S_7$ closure proving $\xi_{\mathbb{C}}(Q^+(7, 2) \setminus S_7) = 16$ (requires `python-flint`)
- `verify/verify_polar_v14_u1_u3_u4.py` — pure-Python exact elimination of Branch $2$ at $u \in \{1, 3, 4\}$
- `verify/verify_polar_v14_type_b.py` — pure-Python exact Type-B closure
- `verify/verify_polar_v14_u2_prize2.py` — pure-Python exact $u = 2$ Branch-$2$ closure
- `verify/verify_polar_v14_branch1.py` — pure-Python exact Branch-$1$ saturated-line & $512$-strip verifier
- `verify/verify_polar_v14_branch1_physical.py` — pure-Python exact physical Hermitian twin-plane verifier proving unique $(1, 0, 0)$ profile, $315{,}904$ line-set census, $71$-site physical lifts, and $S_8$ / multiplicity gap
- `verify/verify_polar_v15_rank3_complete.py` — standalone exact zero-float verifier for complete rank-$3$ elimination ($4 \le r \le 9$), $192$-generator exterior incidence Gram $48 I_{16}$, $576$ spare-sign tables / $36$ exchange matrix units, $270$-generator cross-star connectivity, $1{,}792$ lifted Klein-spread ranks $120/117$, and $5{,}796$ $\mathrm{AG}(3, 2)$ rainbow-plane census (requires `python-flint`)
- `verify/export_q72_sm_v14.py` & `verify/sm_dfs_v14.c` — pure-Python table generator and OpenMP C verifier for Branch-$2$ $u = 0$ strong mono-line elimination

## Reproducing the Verification

```bash
# 1. Run pure-Python core and v14 certificates (Python 3.10+, sympy for core script; stdlib-only for v14 scripts below)
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_polar_paper.py
python3 -B -W error verify/verify_polar_v14_u1_u3_u4.py
python3 -B -W error verify/verify_polar_v14_type_b.py
python3 -B -W error verify/verify_polar_v14_u2_prize2.py
python3 -B -W error verify/verify_polar_v14_branch1.py
python3 -B -W error verify/verify_polar_v14_branch1_physical.py

# 2. Run exact 888/888 S_7 closure and complete v15 rank-3 elimination (requires python-flint)
python3 -B -W error verify/verify_polar_v14_s7_complete.py
python3 -B -W error verify/verify_polar_v15_rank3_complete.py

# 3. Compile and run u=0 Branch-2 C verifier (optional; exports local binary data table)
python3 -B verify/export_q72_sm_v14.py
gcc -O3 -fopenmp -o /tmp/sm_dfs_v14 verify/sm_dfs_v14.c && /tmp/sm_dfs_v14

# 4. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
