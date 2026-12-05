# All-Integer Closed-Cube Radical Covers of Elliptic Curves, Sharp Adaptive Character-Tree Constants, Parabolic Néron–Severi & Subgroup-Filter Obstructions, and Quadratic & Degree-Two CM Lattice Bounds

**Author:** Cristian Bulgaru (December 2026 — v6)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 21-page PDF, and standalone zero-float pure-Python exact verifier for *"All-Integer Closed-Cube Radical Covers of Elliptic Curves, Sharp Adaptive Character-Tree Constants, Parabolic Néron–Severi & Subgroup-Filter Obstructions, and Quadratic & Degree-Two CM Lattice Bounds"*.

## Headline Results

- **Complete Unconditional All-Integer $D \ge 1$ Even Closed-Cube Radical Cover Theorem & Sharp Beyond-Cube Boundaries (Theorem 1.1 & Proposition 2.3):**
  - Under the standing hypotheses ($p$ odd, $2 \le m < p$ even, distinct non-branch centers $a_i$, non-half-order exponents $e_i \not\equiv m/2 \pmod m$, closed-cube budgets $0 \le H_i \le m$, wild ramification allowed on positive-area witnesses and separable zero-area radicals $p \nmid d_i$), **every** connected separable cover $L/k(E)$ of **every integer degree $D = [L : k(E)] \ge 1$ (zero exceptions — arbitrary composites, arbitrary $\Omega(D)$, arbitrary genus, arbitrary arity, arbitrary lattice width)** obeys $D \ge B_{\le}(\mathbf{e}; \mathbf{H})$.
  - Proved by **two completely independent proofs** (with all lexicographic-induction, short-edge lower-hull, coupled-benchmark, and negative-$c$ precision upgrades): (I) global safe-deletion induction preserving the full coupled benchmark via the all-parity norm threshold $\tau(f)$ across $h = 0, 1, \ge 2$ index-$2$ subfields + complete self-contained finite full-hard terminal interface ($2..100$, $101..249$ [$647$ cells, $149{,}241$ sites], $250..410$, analytic $411$, and $R = 2$ full/proper cutoff $96$ with $2..100$); and (II) constructive closure via the Universal Strip Lower-Hull Theorem $g \le \lfloor d/(2R) \rfloor + 1$ ($8{,}174$ polygons), Proper-Compositum Impossibility $K_1 K_2 = L$, exact product-gain $u_L \ge D c + 2(q_1 + q_2) \ge Q$, three-line $(2, 2)$ closure, and block-sum / half-tie closure ($4{,}581$ prices).
  - **Sharp Beyond-Cube Boundaries:** Even a single half-order coordinate gives $\inf D/B_{\le} = 0$ already at arity $2$ (and $D = 2$ vs.\ $B_{\le} \ge 2^{k + 2}$ at $m = 8$, pure half-order ratio $2^{1 - h}$); without half-order rows, $H = m + 1$ admits zero failures by parity while **$H = m + 2$ fails $D < B_{\le}$ for EVERY even $m \ge 4$**!
- **Power-Shift Sums, Mellin Gram Rigidity, & Exact Sharp Adaptive Character-Tree Constants (Theorem 1.2):**
  - Repaired all-$(d, u, g)$ coset-bijection Deligne bound $|S_e(a, c; \psi) + \chi(A)^e| \le (3d + 2u - 3 - \mathbf{1}_{2 \mid g})\sqrt{p}$, exact Mellin Gram $K_c K_c^* = p I - \mathbf{1}\mathbf{1}^* - \chi\chi^*$ and $(G_{ef} G_{fg}) P = p G_{eg} P$ (with nontrivial Mellin mode $\eta \neq 1$ handling $\psi = 1$ cleanly), adaptive binomial decision trees vs.\ sharp Fermat-divisor $\Omega(\log p / \log\log p)$, and normalized even-radical valuation $-1$.
  - **Exact sharp adaptive character-tree constants:** $c_{\mathbb{R}}(t) = (t + 1)2^{t - 2}$ (real leaves, exhaustive all $65{,}536$ depth-$4$ trees $[1, 3, 8, 20]$), $c_{\mathbb{C}}(t) = (\sum_{k=0}^{t-1} 4^k(1 + k/2)^2)^{1/2}$ (complex leaves, $c_{\mathbb{C}}(2) = \sqrt{10} > 3$), and $q$-ary $C_q(t)$ together with the **exact ternary depth-$1$ constant $C_3^{\mathbb{R}}(1) = C_3^{\mathbb{C}}(1) = 4/3 < \sqrt{2}$ and exact all-depth real ternary recurrence $R_3(t)$** ($R_3(1) = 4/3, R_3(2) = 64/9$); odd-order $E/\mathbb{F}_5 : y^2 = x^3 + 3x + 2$ Lang-cover countercontrol; and elliptic shattering bound $2n(p^d - 1)^2 / (p - 1)^2$.
- **Sub-$\sqrt{p}$ Elliptic Interval Parity, Parabolic Néron–Severi Quadratic-Shear ($486/125$), Octahedron Box Moment, & Picard-Class Power Distance (Theorem 1.3):**
  - Exact shift-equivariance rigidity ($d \ge n, g \ge n + 1$), corrected shift bound $|S_h(f)| \le 4d\sqrt{p}$, factor-$2$ sharpened log-free smoothed parity $\lceil L/2 \rceil \le B$, matching $O(1 + L/\log p)$ rational-in-$x$ realization regular at $\mathcal{O}$, blocked progression reporting in $\widetilde{O}(M\sqrt{T} + T + M + K_{\mathrm{out}})$ time, and repaired bilinear displacement determinant $\det(C_c) = 4f(c)$.
  - **Picard-class actual-power support distance $d_q^{\mathrm{power}}(\ell) = \ell$** ($594$ instances + $E/\mathbb{F}_7$ divisor-only control; strictly upgrading divisor distance $d_q(\ell)$, paired with the order-$3$ four-cycle $12$-branch nonsplit conductor control) yielding **zero-$q$-loss and zero-$\log p$-loss centered $2k$-cycle, weighted Forster sign-rank, submatrix approximate-rank, and centered full-table Frobenius approximate-rank obstructions** across arbitrary index-$q$ subgroup filters $Z_{H, c}$, alongside $Z_r$ and $Z_W$.
  - **Sharp Parabolic Epanechnikov Néron–Severi Quadratic-Shear Theorem on $E \times E$ (all chars, ordinary & supersingular):** $m^4 \le (\mathbf{486/125} + o(1))\alpha^2 n^3 + O(\alpha\beta n^3/R)$ ($486/125 = 3.888$, $500/27 \approx 18.52\times$ sharper than $72$, strictly tighter than tent $9/2$ and interval $36$, extending to reducible power-tag correspondences), paired with the **$3$-list octahedron box moment obstruction**, radix-tensor rank/srank $1$, $S_4$ multidegree $(4, 4, 4, 4)$ total degree $12$, and arbitrary-advice rational-function oracle bound $(2d + 1)/n$.
- **Eisenstein Box Geometry, Sharp General Two-Orbit CM Bounds, & Unconditional Injective Degree-$2$ CM Bound $n \le 2401 W^6 - 1$ (Theorem 1.4):**
  - Exact $E/\mu_3$ vs.\ $E/\mu_6$ quotient summation polynomials ($22, 4{,}344$ vs.\ $175, 1{,}614{,}397$ monomials, content $1$), exact box injectivity/surjectivity thresholds, $O(B\log B)$ interval counting, sharper quadratic spacing $h_B$, diamond Minkowski line bound $1 + \lfloor\sqrt{2AB/n}\rfloor$, exact six-target length $61$ for all $n > 1{,}093$, and sharp four-point envelope $n \le 7(m - 1)^4 - (m - 1)^2 + 1$.
  - **Sharp general two-orbit CM bound & $53$-digit near-$7$ Lucas split prime:** $n \le \max(A, B)(m - 1)^2 - \min(A, B, |A - B|)$, with the leading constant $7$ at $r = 2$ **asymptotically sharp** via an explicit $53$-digit recursively Lucas-certified split prime attaining $n/(W - 1)^2 > 7 - 5\times 10^{-12}$ (exact quartic continuum limit $-7$; only $3/15$ rational four-tuples in $H \cup 2H$, all $1/7$).
  - **Unconditional Injective Degree-$2$ CM Diameter Bound:** Every injective degree-$2$ rational map sending $H \cup 2H$ into an interval of width $W$ obeys **$n \le 2401 W^6 - 1$** (proved via $6 \times 6$ Laplace expansion of content $6$, plane cubic $E_0 : y^2 = x(x^2 - 16491 x + 67765824)$, explicit rank-$0$ $2$-isogeny descent, and $|E_0(\mathbb{Q})| = 6$ all colliding), contrasted with an explicit injective degree-$2$ countercontrol mod $1{,}000{,}003$ ($W = 51$, $n/W^2 > 384$, beating the degree-$1$ quadratic barrier $7 W^2$ by $> 54\times$!).

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 21-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_covers_powergates.py` — standalone exact pure-Python verifier (stdlib + pure-Python `sympy` with `SYMPY_GROUND_TYPES=python`, `MPMATH_NOGMPY=1`, zero `ast.Div`, zero floating-point/complex literals or names)

## Reproducing the Verification

```bash
# 1. Run all exact certificates (requires Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python python3 -B -W error verify/verify_covers_powergates.py

# 2. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
