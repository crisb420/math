# All-Integer Closed-Cube Radical Covers of Elliptic Curves, Sharp Adaptive Character-Tree Constants, Subgroup-Filter Elliptic Obstructions, and General Two-Orbit CM Lattice Bounds

**Author:** Cristian Bulgaru (December 2026 — v5)

This directory contains the self-contained arXiv LaTeX manuscript, compiled 19-page PDF, and standalone zero-float pure-Python exact verifier for *"All-Integer Closed-Cube Radical Covers of Elliptic Curves, Sharp Adaptive Character-Tree Constants, Subgroup-Filter Elliptic Obstructions, and General Two-Orbit CM Lattice Bounds"*.

## Headline Results

- **Complete Unconditional All-Integer $D \ge 1$ Even Closed-Cube Radical Cover Theorem (Theorem 1.1):**
  - Under the standing hypotheses ($p$ odd, $2 \le m < p$ even, distinct non-branch centers $a_i$, non-half-order exponents $e_i \not\equiv m/2 \pmod m$, closed-cube budgets $0 \le H_i \le m$, wild ramification allowed on positive-area witnesses and separable zero-area radicals $p \nmid d_i$), **every** connected separable cover $L/k(E)$ of **every integer degree $D = [L : k(E)] \ge 1$ (zero exceptions — arbitrary composites, arbitrary $\Omega(D)$, arbitrary genus, arbitrary arity, arbitrary lattice width)** obeys $D \ge B_{\le}(\mathbf{e}; \mathbf{H})$.
  - Proved by **two completely independent proofs**: (I) global safe-deletion induction preserving the full coupled benchmark via the all-parity norm threshold $\tau(f)$ across $h = 0, 1, \ge 2$ index-$2$ subfields + complete self-contained finite full-hard terminal interface ($2..100$ full/full, $101..249$, $250..410$, analytic $411$, and $R = 2$ full/proper cutoff $96$ with $2..100$); and (II) constructive closure via the Universal Strip Lower-Hull Theorem $g \le \lfloor d/(2R) \rfloor + 1$ ($8{,}174$ hard polygons), Proper-Compositum Impossibility $K_1 K_2 = L$, exact product-gain $u_L \ge D c + 2(q_1 + q_2) \ge Q$, three-line $(2, 2)$ closure, and block-sum / half-tie closure ($4{,}581$ prices).
- **Power-Shift Sums, Mellin Gram Rigidity, & Exact Sharp Adaptive Character-Tree Constants (Theorem 1.2):**
  - Repaired all-$(d, u, g)$ coset-bijection Deligne bound $|S_e(a, c; \psi) + \chi(A)^e| \le (3d + 2u - 3 - \mathbf{1}_{2 \mid g})\sqrt{p}$, exact Mellin Gram $K_c K_c^* = p I - \mathbf{1}\mathbf{1}^* - \chi\chi^*$ and $(G_{ef} G_{fg}) P = p G_{eg} P$, adaptive binomial decision trees vs.\ sharp Fermat-divisor $\Omega(\log p / \log\log p)$, and normalized even-radical valuation $-1$.
  - **Exact sharp adaptive character-tree constants:** $c_{\mathbb{R}}(t) = (t + 1)2^{t - 2}$ (real leaves, exhaustive all $65{,}536$ depth-$4$ trees $[1, 3, 8, 20]$), $c_{\mathbb{C}}(t) = (\sum_{k=0}^{t-1} 4^k(1 + k/2)^2)^{1/2}$ (complex leaves, $c_{\mathbb{C}}(2) = \sqrt{10} > 3$), and $q$-ary $C_q(t)$; odd-order $E/\mathbb{F}_5 : y^2 = x^3 + 3x + 2$ Lang-cover countercontrol demonstrating post-twist geometric nontriviality is essential for mixed phases (Swan $m_z$ vs.\ Artin $m_z + 1$); and elliptic shattering bound $2n(p^d - 1)^2 / (p - 1)^2$.
- **Sub-$\sqrt{p}$ Elliptic Interval Parity & Zero-$q$-Loss Subgroup-Filter Obstructions (Theorem 1.3):**
  - Exact shift-equivariance rigidity ($d \ge n, g \ge n + 1$), corrected shift bound $|S_h(f)| \le 4d\sqrt{p}$ ($S_{685} = 149$ counterexample), factor-$2$ sharpened log-free smoothed parity $\lceil L/2 \rceil \le B$ ($d \ge L/(8(\sqrt{p} + 1))$), exact short-parity degree $1$, matching $O(1 + L/\log p)$ rational-in-$x$ realization regular at $\mathcal{O}$, blocked progression reporting in $\widetilde{O}(M\sqrt{T} + T + M + K_{\mathrm{out}})$ time, and repaired bilinear displacement determinant $\det(C_c) = 4f(c)$.
  - **Exact subgroup-filter Laplacian kernel distance $d_q(\ell)$** ($= \ell$ if $\gcd(q, \ell) = 1$, else $\ell(1 - 1/\pi)$) yielding **zero-$q$-loss and zero-$\log p$-loss centered $2k$-cycle, weighted Forster sign-rank, submatrix approximate-rank, and full-table centered Frobenius approximate-rank $\ge (1 - \eta^2)n^2\rho(1 - \rho)/(3\sqrt{p} + 6)^2$ obstructions** across arbitrary index-$q$ subgroup filters $Z_{H, c}$, alongside $Z_r$ and $Z_W$.
- **Eisenstein Box Geometry & Sharp General Two-Orbit CM Bounds (Theorem 1.4):**
  - Exact $E/\mu_3$ vs.\ $E/\mu_6$ quotient summation polynomials ($22, 4{,}344$ vs.\ $175, 1{,}614{,}397$ monomials, content $1$), exact box injectivity/surjectivity thresholds, $O(B\log B)$ interval counting, sharper quadratic spacing $h_B$, diamond Minkowski line bound $1 + \lfloor\sqrt{2AB/n}\rfloor$, exact six-target length $61$ for all $n > 1{,}093$, and sharp four-point envelope $n \le 7(m - 1)^4 - (m - 1)^2 + 1$ ($n = 109$).
  - **Sharp general two-orbit CM bound:** $n \le \max(A, B)(m - 1)^2 - \min(A, B, |A - B|)$ ($A = (r^2 + r + 1)/g$, $B = (r - 1)^2/g$, $g \in \{1, 3\}$: $7(m - 1)^2 - 1$ at $r = 2$, $7(m - 1)^2 - 3$ at $r = 4$, $3(m - 1)^2 - 1$ at $r = -2$; exhaustive $11 \le p \le 201$ ratios $127/121$ and $67/324$), paired with two explicit degree-$2$ non-injective collision countercontrols.

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 19-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `verify/verify_covers_powergates.py` — standalone exact pure-Python verifier (stdlib + pure-Python `sympy` with `SYMPY_GROUND_TYPES=python`, zero `ast.Div`, zero floating-point/complex literals or names)

## Reproducing the Verification

```bash
# 1. Run all exact certificates (requires Python 3.10+, sympy)
SYMPY_GROUND_TYPES=python python3 -B -W error verify/verify_covers_powergates.py

# 2. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code is released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
