# Exact Complex Orthogonal Ranks, Walsh Rigidity, Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics

**Author:** Cristian Bulgaru (December 2026 — v11)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 21-page PDF, and standalone zero-float pure-Python exact verifier for *"Exact Complex Orthogonal Ranks, Walsh Rigidity, Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics"*.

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
  - **Complete $4$-, $5$-, and Proper-$6$-Label Exclusion ($27{,}448 / 27{,}449$) & Complete-$K_6$ Ambient Exclusion:** Excludes every $4$-label, every $5$-label, and $27{,}448$ of $27{,}449$ labelled $6$-label supports ($121/122$ unmarked, $430/431$ marked orbits) leaving solely complete $K_6$ ($32{,}767$). For complete $K_6$, **every constant-$K_5$-core ambient realization is unconditionally excluded over $\mathbb{Q}$** ($132$ linear systems across both unmarked/marked cores, $120$ contradicting generators on the latitude family), **five equal spokes are impossible** (forcing $\le 9$ distinct edge increments), and the isolated latitude models realize every odd projector count $3, 5, 7, 9, 11$ with exact normal-tangent nullity $4$ in $\mathbb{C}^3$ ($8$ in $\mathbb{C}^4$) and anticommutator $T^2 - T$.
- **Unrestricted Structure of $Q^+(7, 2)/\mathbb{C}^{16}$ and $V_{126}/\mathbb{C}^{15}$ (Theorem 1.3):**
  - $3 \le r \le 9$, vertex-star cap $k_x \le 5$ (regular-spread collapse), $\#\{x : k_x \le 4\} \ge 9$, retained-star floor $\ge 8$ on $V_{126}$, fractional-support gap $|S| \ge 9\mu + 4$ ($r = 3$ floor $\ge 22$), and **$100\%$ elimination of extremal rank-$6$ $9K_{30}$** via $R_{90}^{\mathrm{prism}}$ and $R_{90}^{K_{3,3}}$.
  - **Global $r = 3$ Alternative & Complete $u \ge 5$ / $u = 4$ ($[4]$) Shared-Auxiliary-Line Knockouts:** Either a $36$-point line neighborhood $\ell^\perp \setminus \ell \cong Q^+(3, 2)[K_4]$ has zero projection (exact $\xi_{\mathbb{R}} = \xi_{\mathbb{C}} = 12$; commuting cell sectors $(a,a,a,4-a,4-a,4-a)$ forcing $\ge 48$ extra exterior zeros at $a \in \{0, 4\}$ vs.\ full-rank generic Householder frames), or there are $\le 8$ distinct generator normals with every non-concurrent color covering $\ge 36$ generators ($6{,}767{,}217$-set cap-$34$ certificate $+$ ruling parity, forcing $\ge 3$ disjoint $30$-stars and five $18/18$ $36$-classes at $8$ colors), **zero non-$36$-zero $8$-color survivors with $u \ge 5$ stars** ($5{,}376$ $5$-star sets, $\le 1$ common non-adjacent point per exterior generator), and **zero non-$36$-zero $8$-color survivors with $u = 4$ stars sharing a single auxiliary line (partition $[4]$)** ($3{,}584$ $4$-star sets, unique apex $a$ + $5$-leaf antipode star, $\{1: 120, 2: 30\}$, $\{30: 3584\}$), leaving only the $u = 3$ and $u = 4$ ($[2, 2]$) non-$36$-zero $8$-color branches.
- **Fano Forced Zeros & Equal-Overlap Exclusion (Theorem 1.4):** At least $6{,}480$ (resp.\ $4{,}320$) non-incident orthogonality zeros, coherence floor $\ge 1/8$, and complete complex equal-overlap exclusion.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 21-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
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
