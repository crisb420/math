# Exact Swap-Cut Cost in Every Characteristic, All-Characteristic $f_5^{(K)}(4) \ge 6$ and $D_K(5) > 19.5$, Subquadratic-Excess Coupling, and Codimension-Eleven Symmetric Secant Border Rank

**Author:** Cristian Bulgaru (December 2026 — v7)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 21-page PDF, and standalone zero-float pure-Python exact verifier for *"Exact Swap-Cut Cost in Every Characteristic, All-Characteristic $f_5^{(K)}(4) \ge 6$ and $D_K(5) > 19.5$, Subquadratic-Excess Coupling, and Codimension-Eleven Symmetric Secant Border Rank"*.

## Headline Results

- **Complete Exact $D_K(4)$ Across Every Characteristic (Theorem 1.1):** Strict three-way characteristic separation
  $$D_{\operatorname{char} 3}(4) = 4 + 3\sqrt{10} \;<\; D_{\operatorname{char} 2}(4) = 6 + 2\sqrt{15} \;<\; D_{\operatorname{char} \notin \{2, 3\}}(4) = 4 + 4\sqrt{6},$$
  closed via $e_2(X) = e_2(\tau X)$, Klein-quadric compression, a sharp characteristic-$2$ rank-$4$ idempotent floor $\ge 10$ ($K_{2,2}$), and an extremal three-slice lemma.
- **All-Characteristic $f_5^{(K)}(4) \ge 6$, Characteristic-$2$ Swap-Nilpotency, & Unconditional $D_K(5) > 19.5$ (Theorem 1.2):**
  - **All-Characteristic $f_5^{(K)}(4) \ge 6$:** Every $4$-slice subspace of $\operatorname{Mat}_5(K)$ with zero rank-$1$ matrices contains a matrix of rank $\ge 2$ and satisfies $\dim(U \cdot M_5) \ge 6$ (proved in **every** characteristic via Chow-ring Chern classes on $\mathbb{P}^4$ and $\mathbb{P}^3$ with $K_w = \operatorname{im} D(w)$, DVR Smith normal form + Cramer adjugate at $d = 2$, and formal Schur complements with exact $\mathbb{Z}$-minor $-t^4 e_i b_j a_{12} a_{23}$).
  - **Characteristic-$2$ Swap-Nilpotency Theorem:** Over $\mathbb{F}_2$, $(I_{25} + F_5)^2 = 0$ ($\operatorname{rk}_{\mathbb{F}_2}(I_{25} + F_5) = 10$), forcing $r_i \equiv 0, 1 \pmod 4$ whenever $e_r = 0$ and $(1, 25)$ enters with sum-$10$ complement, alongside the repaired $e_1$ trace identity at $e_r = e_s = 0$, excess-$e$ trace orthogonality ($\# \le e^2$), excess-$2$ corner-arm recovery, and prime exhaustiveness ($p \le 47$).
  - **Jumped All-Characteristic $D_K(5)$ Floors (Exceeding $19.5$!):**
    - Self-contained with $f_5^{(K)}(3) \ge 8$: $D_K(5) \ge 5 + 2\sqrt{51} \approx 19.282856$ in **every** characteristic, and $D_K(5) \ge 12 + \sqrt{54} \approx 19.348469$ outside $\{7, 19\}$.
    - Combining with the classical all-field $f_5^{(K)}(3) = 10$ (Atkinson–Lloyd 1980 / Beasley 1988): $D_K(5) \ge 2 + 4\sqrt{19} \approx 19.435595$ in **every** characteristic, and
      $$D_K(5) \;\ge\; 2 + \sqrt{10} + \sqrt{32} + \sqrt{76} \;\approx\; 19.536931 \;>\; 19.5$$
      in $\operatorname{char} 0$, $\operatorname{char} 2$, and every prime $p \ge 7$!
  - All-characteristic rank-$14$ crossed-rank-$2$ impossibility ($\dim\ker(I_{25} - X) \le 11 < 13$), corner obstruction, $C_*$ endpoint census, $20.5$ census, and exact $1{,}023$-subset $K_5$ optimality.
- **All-$N$ Subquadratic-Excess Superlinear Bound & Multi-Piece Coupling (Theorem 1.3):**
  - Via a Block Isolation Lemma, every field $K$ obeys $C(\mathcal{X}) \ge \frac{1}{2}\min\{N^{7/6}, N^{6/5}(1 + e)^{-1/10}\}$, forcing $C = \Omega(N^{11/10})$ at $e = O(N)$ and excess exponent $e = N^{2 + o(1)}$ along near-linear decompositions.
  - Cross-piece coupling kills the sharp single-piece $e = N^2$ barrier jointly for all $N \ge 4$ via $\operatorname{rank}(I - A - B) \ge \binom{N}{2} - b$, accompanied by the exact joint rank identity $\operatorname{rank}([\delta_{ij} X_i - X_i X_j]) = e$, diagonal Gram / Sylvester inertia bounds, operator-norm bounds, and bounded even-power obstructions.
- **All-Characteristic Schubert Codimension-$9$/$11$ Pole-Safe Secant Closure, $17$ New Flags, & Sharp Laurent $b$-Jets (Theorem 1.4):**
  - Over $\overline{K}$ in **every** characteristic:
    $$9 \;\le\; \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_R) \;\le\; 11 \quad (\dim_{\mathrm{GIT}} \le 9/18), \qquad 11 \;\le\; \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_\cap) \;\le\; 14 \quad (\dim_{\mathrm{GIT}} \le 7/18),$$
    closing ALL $14/14$ size-$10$ bilateral + **$12/16$ size-$11$ bilateral** ($10$ brand-new size-$11$ bilateral flags, leaving only `4`: `(6,3,2), (5,5,1), (5,4,2), (4,4,3)`) AND **$7/12$ size-$9$ right** ($7$ brand-new size-$9$ right flags), certified across $324$ isolated triples and $84/84$ unique moving $\mathbb{P}^1$ lines over $\mathbb{Z}$ and $\mathbb{F}_q$ ($q \ge 26$) for every residual prime!
  - Exact sharp multiplier hierarchy ($k \le N + 1$ rank-$1$ obstruction, universal square-multiplier ceiling $\lceil \operatorname{rank}(T)/k \rceil \le N - 1$, sharp $k = 7$ on $\langle E_{00}, I_5, J + J^\top \rangle$, universal kernel dimension $N \dim W_{\mathcal{U}}$, $k_{\min}(U_{N, r}) = rN + \lceil N/(N - r) \rceil = 18$ for $U_{5, 3}$), **sharp Laurent partner $b$-jet theorem** (orders $b = 1..8$), exact DVR/$\mathbb{Q}[[z]]$ pole-cancellation obstructions, the $44$-dim affine echelon family, semistable triangularizable closure, $\mathcal{U}_z$ (stable quotient $\dim = 18$), $28/16/14$-dim Hessenberg/cyclic families, and commutator-jet separators.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 21-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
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
