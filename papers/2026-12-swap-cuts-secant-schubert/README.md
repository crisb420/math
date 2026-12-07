# Exact Swap-Cut Cost in Every Characteristic, Exact $f_5^{(K)}(4) = 7$, $f_5^{(K)}(5) \ge 6$, Border-Rank Separation, $D_K(5) > 19.944$, and Exact Codimensions $11$ and $14$ of the Secant Bad Loci

**Author:** Cristian Bulgaru (December 2026 — v10)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 26-page PDF, and standalone zero-float exact verification suite for *"Exact Swap-Cut Cost in Every Characteristic, Exact $f_5^{(K)}(4) = 7$, $f_5^{(K)}(5) \ge 6$, Border-Rank Separation, $D_K(5) > 19.944$, and Exact Codimensions $11$ and $14$ of the Secant Bad Loci"*.

## Headline Results

- **Complete Exact $D_K(4)$ Across Every Characteristic (Theorem 1.1):** Strict three-way characteristic separation
  $$D_{\operatorname{char} 3}(4) = 4 + 3\sqrt{10} \;<\; D_{\operatorname{char} 2}(4) = 6 + 2\sqrt{15} \;<\; D_{\operatorname{char} \notin \{2, 3\}}(4) = 4 + 4\sqrt{6},$$
  closed via $e_2(X) = e_2(\tau X)$, Klein-quadric compression, a sharp characteristic-$2$ rank-$4$ idempotent floor $\ge 10$ ($K_{2,2}$), and an extremal three-slice lemma.
- **NEW (v10): Exact All-Characteristic $f_5^{(K)}(4) = 7$, $f_5^{(K)}(5) \ge 6$, Strict Border Separation, Exact $\underline{f}_5^{(K)}(6) = 3$, & Unconditional $D_K(5) \ge 11 + 4\sqrt{5} > 19.944$ Across EVERY Field (Theorem 1.2):**
  - **Exact $f_4^{(K)}(4) = 4$ and $f_5^{(K)}(4) = 7$ in EVERY Characteristic:** Proved via rectangular $g_{4,5}(2) \ge 7$, UFD compound factorization, DVR Smith divisor bounds, characteristic-free disjoint-plane Pfaffians, and two incidence projections ($I_U, I_C$), matched by an explicit $\operatorname{GL}_6(\mathbb{Z})$ unimodular witness ($\det_{\mathbb{Z}} = -1$).
  - **Exact $(5, 5)$ Impossibility ($f_5^{(K)}(5) \ge 6$) & Integral $(6, 6)$ Witness in EVERY Characteristic:** Proved via $4 \times 4$ alternating Pfaffian adjugate ($\sum u_i v_i = 2 \neq 1$, valid in char $2$), formal Schur complement, noncyclicity of $[T_i, B_j] = \delta_{ij} Z$ (including char $5$ Jordan block trace), an **odd-parity $\mathbb{P}^2$ Chern obstruction $c_2 = 2d - 3k^2 + 5k - 3 \equiv 1 \pmod 2$** eliminating linear divisors, and simple-eigenline propagation across dual planes — combined with an integral $(6, 6)$ witness (Smith diagonals $1^6, 0^{19}$ over $\mathbb{Z}$), narrowing $(f_5^{(K)}(5), f_5^{(K)}(6)) \in \{(6, 5), (7, 6)\}$!
  - **Exact All-Characteristic Border Rank $\underline{f}_5^{(K)}(6) = 3$ & Strict Exact/Border Separation at $k = 3, 4, 5$:** Fulton specialization in the integer Chow ring $A^*(\operatorname{Gr}(a, V^*) \times \operatorname{Gr}(b, W))$ gives $c_d(L)^p s_j(E) = 0$ ($j > q - d$) and $(x + y)^2(x - y)^6|_{x^4 y^4} = -10 \neq 0$ in $\mathbb{Z}$ (valid in EVERY characteristic, including char $2$ and $5$), matched by a unit-leading-coefficient tridiagonal Laurent witness ($\underline{f}_5^{(K)}(6) = 3$). Explicit $\mathbb{Z}[t, t^{-1}]$ Laurent degenerations prove **strict exact/border separation in EVERY characteristic**:
    $$\underline{f}_5^{(K)}(3) \le 8 < 10 = f_5^{(K)}(3), \qquad \underline{f}_5^{(K)}(4) \le 6 < 7 = f_5^{(K)}(4), \qquad \underline{f}_5^{(K)}(5) \le 5 < 6 \le f_5^{(K)}(5).$$
  - **Unconditional All-Characteristic $D_K(5)$ Floors Exceeding $19.944$:** Combining $f_5^{(K)}(4) = 7$ and $f_5^{(K)}(5) \ge 6$ with the alternating-face contraction bound $d_A(x) \le \binom{\lfloor r/2 \rfloor}{2} + \delta$ and $\Lambda^2 H$ hyperplane classification, alternating rank-$2$ Kronecker spectrum $\{14, 18, 20\}$, excess-$1$ mixed trace identities (killing the entire excess-$1$ face in char $2$ and $((1,25),(9,7),(16,3))$ in char $17$), and the universal all-field idempotent cap ($s(X) \le 2 \implies r(X) \le 4$), the exact all-prime integer profile census proves across **EVERY field $K$**:
    $$D_K(5) \;\ge\; 11 + 4\sqrt{5} \;\approx\; 19.944272 \;>\; 19.944 \qquad (\text{with all-field } f_5^{(K)}(3) = 10),$$
    and **100% self-contained** (from our proved $f_5^{(K)}(3) \ge 9$ alone):
    $$D_K(5) \;\ge\; 7 + 2\sqrt{7} + 2\sqrt{14} \;\approx\; 19.774817 \;>\; 19.77 \qquad (\forall\text{ fields } K),$$
    leaving only two surviving endpoints $((1,4),(1,16),(8,10),(25,1))$ and $((1,25),(10,8),(18,2))$ at cost $11 + 4\sqrt{5}$ (and zero survivors through $99/5 = 19.80$).
  - **General-Order $4$-Slice Growth:** Polarized $4 \times 4$ Pfaffian gives exact $g_{4,b}^{(K)}(4) = 4$ ($b = 4, 5, 6$); incidence + Picard rigidity gives $9 \le f_6^{(K)}(4) \le 12$ and $f_N^{(K)}(4) \ge 2N - 3$; determinantal rectangle recurrence gives $f_N^{(K)}(4) \ge 2N - 7 + f_{N - 4}^{(K)}(4) = N^2/4 - O(N)$ (floors $7, 9, 11, 13, 18, 22, 26, 30, 37, 43, 49, 55$ for $N = 5..16$); integer Chow specialization transfers $\underline{f}_N^{(K)}(4) \ge 5\lfloor N/5 \rfloor^2$ and $p + q \ge 2N - 2$ to every characteristic.
- **All-$N$ Subquadratic-Excess Superlinear Bound & Price-Weighted Localized Excess Theorem (Theorem 1.3):**
  - Via Block Isolation, $C(\mathcal{X}) \ge \frac{1}{2}\min\{N^{7/6}, N^{6/5}(1 + e)^{-1/10}\}$, Price-Weighted Localized Excess $\sum_{i \in J} r_i \le 2 N^{1 - \min(1/6, \varepsilon/10)} \sum_{i \in J} \sqrt{r_i s_i}$, exact joint rank identity $\operatorname{rank}([\delta_{ij} X_i - X_i X_j]) = e$, diagonal Gram / Sylvester inertia bounds, operator-norm bounds, and repaired Jordan even-power obstructions.
- **NEW (v10): BOTH Exact Secant Bad-Locus Codimensions in EVERY Characteristic (Theorem 1.4):**
  $$\operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_R) = 11 \quad (\dim B_R = 55,\; \dim_{\mathrm{GIT}} \le 7/18), \qquad \operatorname{codim}_{\operatorname{Gr}(3, 25)}(B_\cap) = 14 \quad (\dim B_\cap = 52,\; \dim_{\mathrm{GIT}} \le 4/18),$$
  closed across every characteristic via multigraded Hilbert-numerator cocharacter restrictions across four explicit binary witness tensors ($\det_{\mathbb{Z}} = -1, +1, +1, +1$; $325 \times 325$ minor $448$ and $566 \times 566$ minor $175 \bmod 1009$), closing all $12$ size-$9$ and $14$ size-$10$ right Schubert partitions plus all $21$ size-$13$ bilateral Schubert partitions simultaneously, alongside the sharp multiplier hierarchy, Secant Single-Polar-Partner Theorem, and uniform Jordan $b$-jet theorem.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 26-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_swap_paper.py` — core pure-Python exact verifier (v1–v9 certificates; stdlib + pure-Python `sympy`)
- `verify/verify_swap_paper_v10_addendum.py` — exact v10 certificates for $\operatorname{codim}(B_R) = 11$, $\operatorname{codim}(B_\cap) = 14$, exact $f_5^{(K)}(4) = 7$, and $\mathbb{Z}[t, t^{-1}]$ border-rank curves (requires `python-flint`)
- `verify/verify_swap_paper_v10_dk5.py` — exact v10 certificates for $f_5^{(K)}(5) \ge 6$, integral $(6, 6)$ witness, $\underline{f}_5^{(K)}(6) = 3$, integral border $(5, 5)$, alternating-pencil/trace/idempotent obstructions, $D_K(5) \ge 11 + 4\sqrt{5} > 19.944$ all-prime census, and general-$N$ $4$-slice recurrence (requires `python-flint`, `sympy`)

## Reproducing the Verification

```bash
# 1. Run core pure-Python certificates (Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper.py

# 2. Run v10 exact codimension, f_5(4)=7, f_5(5)>=6, border-rank, and D_K(5) > 19.944 certificates (requires python-flint, sympy)
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper_v10_addendum.py
SYMPY_GROUND_TYPES=python MPMATH_NOGMPY=1 python3 -B -W error verify/verify_swap_paper_v10_dk5.py

# 3. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
