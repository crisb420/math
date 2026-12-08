# Exact Swap-Cut Cost in Every Characteristic, $D_K(5) > 20$ ($\operatorname{char} K \neq 7$), Exact $\underline{f}_5^{(K)}(4) = 5 < 7 = f_5^{(K)}(4)$, Universal $D_K(N) \ge 5N - 10$, and Exact Codimensions $11$ and $14$ of the Secant Bad Loci

**Author:** Cristian Bulgaru (December 2026 — v11)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 28-page PDF, and standalone zero-float exact verification suite for *"Exact Swap-Cut Cost in Every Characteristic, $D_K(5) > 20$ ($\operatorname{char} K \neq 7$), Exact $\underline{f}_5^{(K)}(4) = 5 < 7 = f_5^{(K)}(4)$, Universal $D_K(N) \ge 5N - 10$, and Exact Codimensions $11$ and $14$ of the Secant Bad Loci"*.

## Headline Results

- **Complete Exact $D_K(4)$ Across Every Characteristic (Theorem 1.1):** Strict three-way characteristic separation
  $$D_{\operatorname{char} 3}(4) = 4 + 3\sqrt{10} \;<\; D_{\operatorname{char} 2}(4) = 6 + 2\sqrt{15} \;<\; D_{\operatorname{char} \notin \{2, 3\}}(4) = 4 + 4\sqrt{6},$$
  closed via $e_2(X) = e_2(\tau X)$, Klein-quadric compression, a sharp characteristic-$2$ rank-$4$ idempotent floor $\ge 10$ ($K_{2,2}$), and an extremal three-slice lemma.
- **NEW (v11): $D_K(5) > 20$ in EVERY Characteristic Except Possibly $7$, Zero Cost-$20$ Realizations, Exact Border Rank $\underline{f}_5^{(K)}(4) = 5 < 7 = f_5^{(K)}(4)$, & Universal $D_K(N) \ge 5N - 10$ (Theorem 1.2):**
  - **Exact $f_4^{(K)}(4) = 4$, $f_5^{(K)}(4) = 7$, & $f_5^{(K)}(5) \ge 6$ in EVERY Characteristic:** Narrowing $(f_5^{(K)}(5), f_5^{(K)}(6)) \in \{(6, 5), (7, 6)\}$ via the integral $(6, 6)$ witness, odd-parity $\mathbb{P}^2$ Chern obstruction $c_2 = 2d - 3k^2 + 5k - 3 \equiv 1 \pmod 2$, and simple-eigenline propagation; any exact $(5, 6)$ obeys strict subspace growth, has rank-$2$ codimension $\ge 2$ on every evaluation (Pfaffian contraction $2 \neq 1$), forces simultaneous ranks $(3, 3)$ on a divisor of degree $\le 2$ or $(2, 3)$ on a surface via the smooth split quadric complex ($\operatorname{length} Z + \operatorname{length} T = 5$), and has dense cyclic residual floor $\ge 8$.
  - **Exact All-Characteristic Border Ranks $\underline{f}_5^{(K)}(6) = 3$ and $\underline{f}_5^{(K)}(4) = 5$:** An explicit integral cyclic-shift $(4, 5)$ Laurent witness ($27$ nonzero errors all in $t\mathbb{Z}[t]$) combined with border $(4, 4)$ exclusion proves **EXACT $\underline{f}_5^{(K)}(4) = 5 < 7 = f_5^{(K)}(4)$** (a strict $2$-unit exact/border separation!) and narrows $(\underline{f}_5^{(K)}(3), \underline{f}_5^{(K)}(5)) \in \{(5, 3), (6, 4)\}$ in EVERY characteristic!
  - **Shattering $D_K(5) > 20$ Across ALL Characteristics Except Possibly $7$:** Combining our alternating-face contraction, Kronecker, mixed-trace, and idempotent-cap obstructions with the *flag rank bound*, the *common isotropic $3$-space alternating estimate* ($r(I - \Omega_5 \Omega_5^\top - X) \ge 12$ in char $2$, $\ge 13$ otherwise), and the *residual-rank-$11$ two-slice theorem* ($s(X) = 2, r(I - X) \le 11 \implies r(X) \notin \{16, 17\}$ over every field $K$), the exact integer profile census through $81/4$ proves unconditionally (with all-field $f_5^{(K)}(3) = 10$):
    - $\operatorname{char} K = 2$: $D_K(5) \ge 5 + \sqrt{42} + \sqrt{14} + 2\sqrt{6} \approx \mathbf{20.121378 > 20}$
    - $\operatorname{char} K = 3$: $D_K(5) \ge 5 + \sqrt{70} + 3\sqrt{5} \approx \mathbf{20.074804 > 20}$
    - $\operatorname{char} K \notin \{2, 3, 7\}$ (incl. $\mathbb{Q}, \mathbb{R}, \mathbb{C}$, char $5, 11, 13, 17, \dots$): $D_K(5) \ge 5 + 3\sqrt{7} + \sqrt{51} \approx \mathbf{20.078682 > 20}$
    - $\operatorname{char} K = 7$: $D_K(5) \ge 3 + 12\sqrt{2} \approx \mathbf{19.970563}$, reducing the entire sub-$20$ question over ALL fields to the single characteristic-$7$ simultaneous orthogonal projection profile $((3, 3), (4, 18), (18, 4))$!
    - **Zero realizations of cost exactly $20$** in any characteristic; and **100% self-contained** (from $f_5^{(K)}(3) \ge 9$ alone): $D_K(5) \ge 5 + 2\sqrt{14} + 3\sqrt{6} \approx \mathbf{19.831784 > 19.83}$ across every characteristic!
  - **General-Order Growth & Universal $D_K(N) \ge 5N - 10$:** Exact $g_{4,b}^{(K)}(4) = 4$ ($b = 4, 5, 6$), $9 \le f_6^{(K)}(4) \le 12$, $f_N^{(K)}(4) \ge 2N - 7 + f_{N - 4}^{(K)}(4) = N^2/4 - O(N)$, $\underline{f}_N^{(K)}(4) \ge 5\lfloor N/5 \rfloor^2$, and universal excess-independent **$D_K(N) \ge 5N - 10$** for every $N \ge 2$!
- **All-$N$ Subquadratic-Excess Superlinear Bound & Price-Weighted Localized Excess Theorem (Theorem 1.3):**
  - Via Block Isolation, $C(\mathcal{X}) \ge \frac{1}{2}\min\{N^{7/6}, N^{6/5}(1 + e)^{-1/10}\}$, Price-Weighted Localized Excess $\sum_{i \in J} r_i \le 2 N^{1 - \min(1/6, \varepsilon/10)} \sum_{i \in J} \sqrt{r_i s_i}$, exact joint rank identity $\operatorname{rank}([\delta_{ij} X_i - X_i X_j]) = e$, diagonal Gram / Sylvester inertia bounds, operator-norm bounds, and repaired Jordan even-power obstructions.
- **NEW (v10): BOTH Exact Secant Bad-Locus Codimensions in EVERY Characteristic (Theorem 1.4):**
  $$\operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_R) = 11 \quad (\dim B_R = 55,\; \dim_{\mathrm{GIT}} \le 7/18), \qquad \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_\cap) = 14 \quad (\dim B_\cap = 52,\; \dim_{\mathrm{GIT}} \le 4/18),$$
  closed across every characteristic via multigraded Hilbert-numerator cocharacter restrictions across four explicit binary witness tensors ($\det_{\mathbb{Z}} = -1, +1, +1, +1$; $325 \times 325$ minor $448$ and $566 \times 566$ minor $175 \bmod 1009$), closing all $12$ size-$9$ and $14$ size-$10$ right Schubert partitions plus all $21$ size-$13$ bilateral Schubert partitions simultaneously, alongside the sharp multiplier hierarchy, Secant Single-Polar-Partner Theorem, and uniform Jordan $b$-jet theorem.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 28-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`/`\vbox`)
- `verify/verify_swap_paper.py` — core pure-Python exact verifier (v1–v9 certificates; stdlib + pure-Python `sympy`)
- `verify/verify_swap_paper_v10_addendum.py` — exact v10 certificates for $\operatorname{codim}(B_R) = 11$, $\operatorname{codim}(B_\cap) = 14$, exact $f_5^{(K)}(4) = 7$, and $\mathbb{Z}[t, t^{-1}]$ border-rank curves (requires `python-flint`)
- `verify/verify_swap_paper_v10_dk5.py` — exact v10 certificates for $f_5^{(K)}(5) \ge 6$, integral $(6, 6)$ witness, $\underline{f}_5^{(K)}(6) = 3$, integral border $(5, 5)$, alternating-pencil/trace/idempotent obstructions, $D_K(5) \ge 11 + 4\sqrt{5} > 19.944$ all-prime census, and general-$N$ $4$-slice recurrence (requires `python-flint`, `sympy`)
- `verify/verify_swap_paper_v11_dk5_20.py` — standalone zero-float v11 verifier for the isotropic-flag alternating floors ($12 / 13$), residual-rank-$11$ two-slice Jordan classification, exact $81/4$ all-prime census ($D_K(5) > 20$ for $\operatorname{char} K \neq 7$, $0$ cost-$20$ realizations), integral $(4, 5)$ border witness ($\underline{f}_5^{(K)}(4) = 5$), exact $(5, 6)$ Pfaffian/quadric/cyclic certificates, and $D_K(N) \ge 5N - 10$ polynomials (requires `python-flint`)

## Reproducing the Verification

```bash
# 1. Run core pure-Python certificates (Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper.py

# 2. Run v10–v11 exact codimension, f_5(4)=7, f_5(5)>=6, border-rank, and D_K(5) > 20 (char != 7) certificates (requires python-flint, sympy)
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper_v10_addendum.py
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper_v10_dk5.py
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper_v11_dk5_20.py

# 3. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
