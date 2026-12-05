# Exact Swap-Cut Cost in Every Characteristic, Self-Contained All-Characteristic $f_5^{(K)}(3) \ge 9$ and $D_K(5) > 19.5$, Subquadratic-Excess Coupling, and Codimension-Eleven Symmetric Secant Border Rank

**Author:** Cristian Bulgaru (December 2026 — v9)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 23-page PDF, and standalone zero-float pure-Python exact verifier for *"Exact Swap-Cut Cost in Every Characteristic, Self-Contained All-Characteristic $f_5^{(K)}(3) \ge 9$ and $D_K(5) > 19.5$, Subquadratic-Excess Coupling, and Codimension-Eleven Symmetric Secant Border Rank"*.

## Headline Results

- **Complete Exact $D_K(4)$ Across Every Characteristic (Theorem 1.1):** Strict three-way characteristic separation
  $$D_{\operatorname{char} 3}(4) = 4 + 3\sqrt{10} \;<\; D_{\operatorname{char} 2}(4) = 6 + 2\sqrt{15} \;<\; D_{\operatorname{char} \notin \{2, 3\}}(4) = 4 + 4\sqrt{6},$$
  closed via $e_2(X) = e_2(\tau X)$, Klein-quadric compression, a sharp characteristic-$2$ rank-$4$ idempotent floor $\ge 10$ ($K_{2,2}$), and an extremal three-slice lemma.
- **Self-Contained All-Characteristic $f_5^{(K)}(4) \ge 6$ & $f_5^{(K)}(3) \ge 9$, Characteristic-$2$ $4 \mid r_i$, & Self-Contained $D_K(5) > 19.5$ (Theorem 1.2):**
  - **Complete Self-Contained All-Characteristic $f_5^{(K)}(4) \ge 6$ & $f_5^{(K)}(3) \ge 9$:** Every $4$-slice subspace of $\operatorname{Mat}_5(K)$ with zero rank-$1$ matrices obeys $\dim(U \cdot M_5) \ge 6$, and we provide a **complete all-characteristic proof of $f_5^{(K)}(3) \ge 9$** (explicitly repairing the rank-$8$ image-equality gap via self-contained $f_4^{(K)}(3) \ge 5$ with universal $\pm 1$ integral $14 \times 14$ cyclic/nilpotent minors, self-contained $f_{4,5}^{(K)}(2) \ge 9$ via Kronecker classification & $20 \times 20$ unit-SNF shift-pencil system, and quotient compression from the $\deg q = 1$ Plücker hyperplane!).
  - **Characteristic-$2$ $4 \mid r_i$ Refinement:** Over $\mathbb{F}_2$, $(I_{25} + F_5)^2 = 0$ ($\operatorname{rk}_{\mathbb{F}_2}(I_{25} + F_5) = 10$) combined with $e_1(X_i) = r_i \equiv 0 \pmod 2$ strengthens $r_i \equiv 0, 1 \pmod 4$ to **$4 \mid r_i$ directly** whenever $e_r = 0$ and $(1, 25)$ enters with sum-$10$ complement (eliminating all $r_i \in \{1, 5, 9, 13, 17, 21\}$ directly!), alongside excess-$e$ trace orthogonality ($\# \le e^2$), excess-$2$ corner-arm recovery, $6{,}558$ separate-trace noncommutative words, and doubly-factor-orthogonal $E_{00} \otimes E_{00}, E_{11} \otimes E_{11}$ exclusion.
  - **Self-Contained All-Characteristic $D_K(5)$ Floors Exceeding $19.5$:**
    - **Completely self-contained** (using our proved $f_5^{(K)}(3) \ge 9$ alone, ZERO external citation!): $D_K(5) \ge 2 + 4\sqrt{19} \approx 19.435595$ ($\operatorname{char} 3, 5$), $D_K(5) \ge 5 + 4\sqrt{3} + 2\sqrt{14} \approx 19.411516$ ($\operatorname{char} 2$), and
      $$D_K(5) \;\ge\; 2 + \sqrt{10} + \sqrt{32} + \sqrt{76} \;\approx\; 19.536931 \;>\; 19.5$$
      in $\operatorname{char} 0$ and every prime $p \ge 7$!
    - Combining with all-field $f_5^{(K)}(3) = 10$ (Atkinson–Lloyd 1980 / Beasley 1988) extends $D_K(5) \ge 19.536931 > 19.5$ to $\operatorname{char} 2$ as well ($2 + 4\sqrt{19} \approx 19.435595$ in $\operatorname{char} 3, 5$).
  - All-characteristic rank-$14$ crossed-rank-$2$ impossibility ($\dim\ker(I_{25} - X) \le 11 < 13$), corner obstruction, $C_*$ endpoint census, $20.5$ census, exact $1{,}023$-subset $K_5$ optimality, and exact repaired bounded even-power diagonalizability criterion (odd char: no opposite nonzero eigenvalues & $0$-blocks size $1$; char $2$: all blocks size $1$).
- **All-$N$ Subquadratic-Excess Superlinear Bound & Multi-Piece Coupling (Theorem 1.3):**
  - Via a Block Isolation Lemma, every field $K$ obeys $C(\mathcal{X}) \ge \frac{1}{2}\min\{N^{7/6}, N^{6/5}(1 + e)^{-1/10}\}$, forcing $C = \Omega(N^{11/10})$ at $e = O(N)$ and excess exponent $e = N^{2 + o(1)}$ along near-linear decompositions.
  - **Price-Weighted Localized Excess Theorem (v9 Repair):** For any $0 < \varepsilon \le 2$, $J = \{i : \delta_i \le N^{2 - \varepsilon}\}$, and $\gamma = \min(1/6, \varepsilon/10)$, $\sum_{i \in J} r_i \le 2 N^{1 - \gamma} \sum_{i \in J} \sqrt{r_i s_i}$ unconditionally in every characteristic (forcing $o(N^2)$ rank along near-linear-cost decompositions while explicitly refuting any price-free $O(L N^{2 - \gamma})$ bound via $X_1 = I_{N^2}$ and $I + I - I$). Cross-piece coupling kills the sharp single-piece $e = N^2$ barrier jointly for all $N \ge 4$ via $\operatorname{rank}(I - A - B) \ge \binom{N}{2} - b$, accompanied by $\operatorname{rank}([\delta_{ij} X_i - X_i X_j]) = e$, diagonal Gram / Sylvester inertia bounds, operator-norm bounds, and repaired bounded even-power obstructions ($X \in \operatorname{span}_K\{I, X^2, \dots, X^{2h}\}$).
- **All-Characteristic Schubert Codimension-$9$/$11$ Pole-Safe Secant Closure, $11/12$ Size-$9$ Right Flags, & Uniform All-$N$ Laurent $b$-Jets (Theorem 1.4):**
  - Over $\overline{K}$ in **every** characteristic:
    $$9 \;\le\; \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_R) \;\le\; 11 \quad (\dim_{\mathrm{GIT}} \le 9/18), \qquad 11 \;\le\; \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_\cap) \;\le\; 14 \quad (\dim_{\mathrm{GIT}} \le 7/18),$$
    closing ALL $14/14$ size-$10$ bilateral + **$12/16$ size-$11$ bilateral** (leaving only `4`: `(6,3,2), (5,5,1), (5,4,2), (4,4,3)`) AND **$11/12$ size-$9$ right** ($4$ repeated-weight size-$9$ right flags `(3,3,3), (4,3,2), (4,4,1), (5,2,2)` via $71$ isolated triples + $30/30$ unique moving $\mathbb{P}^1$ lines over $\mathbb{Z}$ and $\mathbb{F}_q$ for every residual prime, leaving SOLELY **`(5, 4, 0)`** to push $\operatorname{codim}(B_R)$ to $\ge 10$, for which we also prove an all-characteristic moving-$\mathbb{P}^1$ rank-$\le 85$ structural obstruction!).
  - Exact sharp multiplier hierarchy ($k \le N + 1$ rank-$1$ obstruction, universal square-multiplier ceiling $\lceil \operatorname{rank}(T)/k \rceil \le N - 1$, sharp $k = 7$ on $\langle E_{00}, I_5, J + J^\top \rangle$, universal kernel dimension $N \dim W_{\mathcal{U}}$, $k_{\min}(U_{N, r}) = rN + \lceil N/(N - r) \rceil = 18$ for $U_{5, 3}$), **uniform all-$N \ge 5$ sharp Laurent partner $b$-jet theorem** (via the explicit Jordan-block companion $J_N(0)$, plus polar-partner verification across $N = 5..9$), exact DVR/$\mathbb{Q}[[z]]$ pole-cancellation obstructions, the $44$-dim affine echelon family, semistable triangularizable closure, $\mathcal{U}_z$ (stable quotient $\dim = 18$), $28/16/14$-dim Hessenberg/cyclic families, and commutator-jet separators.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 23-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_swap_paper.py` — standalone exact pure-Python verifier (stdlib + pure-Python `sympy` with `SYMPY_GROUND_TYPES=python`, `MPMATH_NOGMPY=1`, zero `ast.Div`, zero floating-point/complex literals or names)

## Reproducing the Verification

```bash
# 1. Run all exact certificates (requires Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python python3 -B -W error verify/verify_swap_paper.py

# 2. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
