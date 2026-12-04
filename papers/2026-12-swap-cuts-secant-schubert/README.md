# Exact Swap-Cut Cost in Every Characteristic, All-Characteristic $D_K(5) > 19$ via Corner Obstruction, Subquadratic-Excess Coupling, and Codimension-Eleven Symmetric Secant Border Rank

**Author:** Cristian Bulgaru (December 2026 — v6)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 19-page PDF, and standalone zero-float pure-Python exact verifier for *"Exact Swap-Cut Cost in Every Characteristic, All-Characteristic $D_K(5) > 19$ via Corner Obstruction, Subquadratic-Excess Coupling, and Codimension-Eleven Symmetric Secant Border Rank"*.

## Headline Results

- **Complete Exact $D_K(4)$ Across Every Characteristic (Theorem 1.1):** Strict three-way characteristic separation
  $$D_{\operatorname{char} 3}(4) = 4 + 3\sqrt{10} \;<\; D_{\operatorname{char} 2}(4) = 6 + 2\sqrt{15} \;<\; D_{\operatorname{char} \notin \{2, 3\}}(4) = 4 + 4\sqrt{6},$$
  closed via $e_2(X) = e_2(\tau X)$, Klein-quadric compression, a sharp characteristic-$2$ rank-$4$ idempotent floor $\ge 10$ ($K_{2,2}$), and an extremal three-slice lemma.
- **Unconditional All-Characteristic $D_K(5) \ge C_* > 19$ & Rank-$14$ Crossed-Rank-$2$ Impossibility (Theorem 1.2):**
  - Every $X \in \operatorname{End}(K^5 \otimes K^5)$ with $s(X) \le 2$ and $\operatorname{rank}(X^2 - X) \le 1$ obeys $\dim\ker(I_{25} - X) \le 11$, ruling out both $(15, 2)$ and all-characteristic $(14, 2)$ defect-$\le 1$ pieces via $f_{4,5}^{(K)}(2) = 9$.
  - An all-characteristic zero/unit-excess corner obstruction theorem eliminates both remaining characteristic-$2$ profiles alongside characteristic $13$, establishing unconditionally in **every** characteristic (including $\operatorname{char} K = 2$)
    $$D_K(5) \;\ge\; C_* \;:=\; 1 + 2\sqrt{3} + \sqrt{32} + \sqrt{80} \;\approx\; 19.065228 \;>\; 19,$$
    with exact endpoint census ($60$ profiles through $C_*$: $58$ strictly below all eliminated, $2$ exact at $C_*$), complete all-characteristic profile census through $20.5$ ($109{,}727$ survivors in $\operatorname{char} 0$ and $p \ge 19$), sharp all-$N$ excess-$2$ countercontrols, and exact $1{,}023$-subset $K_5$ graph-bivector optimality.
- **All-$N$ Subquadratic-Excess Superlinear Bound & Multi-Piece Coupling (Theorem 1.3):**
  - Via a Block Isolation Lemma, every field $K$ obeys $C(\mathcal{X}) \ge \frac{1}{2}\min\{N^{7/6}, N^{6/5}(1 + e)^{-1/10}\}$, forcing $C = \Omega(N^{11/10})$ at $e = O(N)$ and excess exponent $e = N^{2 + o(1)}$ along near-linear decompositions.
  - Cross-piece coupling kills the sharp single-piece $e = N^2$ barrier jointly for all $N \ge 4$ via $\operatorname{rank}(I - A - B) \ge \binom{N}{2} - b$, accompanied by the exact joint rank identity $\operatorname{rank}([\delta_{ij} X_i - X_i X_j]) = e$, diagonal Gram / Sylvester inertia bounds, operator-norm bounds, and bounded even-power obstructions.
- **All-Characteristic Schubert Codimension-$9$/$11$ Pole-Safe Secant Closure & Multiplier Hierarchy (Theorem 1.4):**
  - Over $\overline{K}$ in **every** characteristic:
    $$9 \;\le\; \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_R) \;\le\; 11 \quad (\dim_{\mathrm{GIT}} \le 9/18), \qquad 11 \;\le\; \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_\cap) \;\le\; 14 \quad (\dim_{\mathrm{GIT}} \le 7/18),$$
    closing $(4, 4, 0)$ right ($15$ isolated fixed points, $0$ moving lines) and ALL $14/14$ size-$10$ bilateral plus $2$ size-$11$ bilateral Schubert partitions ($369$ isolated triples and $57/57$ unique moving $\mathbb{P}^1$ charts via exact $\mathbb{Q}$ Schur reduction and $\mathbb{F}_{25} \cup \{\infty\}$ interpolation).
  - Exact sharp multiplier hierarchy ($k \le N + 1$ rank-$1$ obstruction, **universal square-multiplier ceiling $\lceil \operatorname{rank}(T)/k \rceil \le N - 1$**, sharp $k = 7$ on $\langle E_{00}, I_5, J + J^\top \rangle$, universal kernel dimension $N \dim W_{\mathcal{U}}$, $k_{\min}(U_{N, r}) = rN + \lceil N/(N - r) \rceil = 18$ for $U_{5, 3}$), exact DVR/$\mathbb{Q}[[z]]$ pole-cancellation obstructions, the $44$-dim affine echelon family, semistable triangularizable closure, $\mathcal{U}_z$ (stable quotient $\dim = 18$), $28/16/14$-dim Hessenberg/cyclic families, and commutator-jet separators.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 19-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_swap_paper.py` — standalone exact pure-Python verifier (stdlib + pure-Python `sympy` with `SYMPY_GROUND_TYPES=python`, zero `ast.Div`, zero floating-point/complex literals or names)

## Reproducing the Verification

```bash
# 1. Run all exact certificates (requires Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python python3 -B -W error verify/verify_swap_paper.py

# 2. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
