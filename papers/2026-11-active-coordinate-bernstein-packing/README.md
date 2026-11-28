# Active-Coordinate Rational Bernstein Packing, Equitable Edge-Coloring, and Multiplicity-Free Contraction Bounds for Boolean Tensor Networks

**Author:** Cristian Bulgaru (November 2026)

This directory contains the LaTeX manuscript, compiled PDF, standalone Lean 4 formalization, and 50-digit interval-arithmetic + executable graph verifier for *"Active-Coordinate Rational Bernstein Packing, Equitable Edge-Coloring, and Multiplicity-Free Contraction Bounds for Boolean Tensor Networks"*.

## Headline Results

Assuming the binary Cauchy–Hermite contraction engine of OpenAI (Oct. 2026) and Vandebroek's finite Newton-difference mode basis (Nov. 2026), we replace full-alphabet $L_2$ packing with active-coordinate copy-bit labeling on $[r_d]^{u_d}$, exact two-stage deterministic rational Bernstein packing via integer-snapped Raghavan pessimistic estimators, and bipartite unique-ordered-class de Werra equitable edge-coloring with $K_G$-dilution:

| Result / Regime | Model / Hypotheses | Vandebroek (Nov. 2026) | Paper 1 (Nov. 2026) | **This paper** | vs. Vandebroek |
|---|---|---:|---:|---:|---:|
| Bounded ($\delta=0, \mu=1$) | $\Delta = O(1)$ multigraph ($\nu_0 = 0$) | $66.52$ | $33.97$ | **28.552** | $-57.1\%$ |
| Flat plateau ($\delta \le 0.50$) | Simple input ($\nu_0 = 0, \mu = 1$) | $\le 92.85$ | $\le 47.72$ | **28.552** | $-69.2\%$ ($\delta = .51$) |
| $\Delta \le s^{0.51}$ ($\mu=1$) | Simple / Multi ($\nu_0 \le 0.51$) | $92.85$ | $47.72$ | **28.576** / **37.445** | $-69.2\%$ / $-59.7\%$ |
| $\Delta \le s^{0.75}$ ($\mu=1$) | $\nu_0 \le 0.50$ / Multi ($\nu_0 \le 0.75$) | $126.93^*$ | $66.80$ | **39.143** / **50.618** | $-69.2\%$ / $-60.1\%$ |
| $\Delta \le s^{0.76}$ ($\mu=1$) | $\nu_0 \le 0.52$ / Multi ($\nu_0 \le 0.76$) | $135.24$ | $68.19$ | **39.952** / **51.663** | $-70.5\%$ / $-61.8\%$ |
| $\Delta \le s^{0.90}$ ($\mu=1$) | $\nu_0 \le 0.80$ / Multi ($\nu_0 \le 0.90$) | $223.62$ | $105.66$ | **61.888** / **80.046** | $-72.3\%$ / $-64.2\%$ |
| Universal $K$ ($\delta \in [0.70\mu, \mu)$) | $\nu_0 \le 2\delta-\mu$ / Multi ($\nu_0 \le \delta$) | $62.97^\dagger$ | $33.41$ | **19.574** / **25.314** | $-68.9\%$ / $-59.8\%$ |
| Universal $K$ ($\delta \in [0.60\mu, \mu)$) | $\nu_0 \le 2\delta-\mu$ / Multi ($\nu_0 \le \delta$) | $62.97^\dagger$ | $33.41$ | **19.636** / **25.475** | $-68.8\%$ / $-59.5\%$ |
| `#3-SAT` ($D = 4.27$) | Tree exp. $\le 2^{0.99 n}$, $\log_2 n \ge$ | $245{,}000$ | $82{,}000$ | **56,000** | **4.375×** lower |

- **Sharp Multiplicity-Free Threshold (Proposition 4.2 & Theorem 4.3):** $\nu_0 \le 2\delta - \mu$ is necessary and sufficient for root degree admissibility to imply root variance admissibility across all degree-admissible real shares; paired with root $K_G$-dilution, every bipartite multigraph satisfying $\nu_0 \le 2\delta - \mu$ inherits the simple-graph bound with zero multiplicity penalty.
- **Explicit Finite-Size `#3-SAT` (Theorem 5.1):** 188 contiguous whole-cell enclosures on $[56{,}000, 150{,}000]$ plus an all-sizes analytic tail for $\log_2 n \ge 150{,}000$ (using the unconditionally proved root multiplicity cap $\mu_0 \le \Delta_0 \le 6g^3 + g$ and $a_d < 0.45\log_2 s_0$) certify $\log_2 n \ge 56{,}000$.
- **Global Bipartite Semaev $S_3$-Tree ECDLP BTN (Theorem 6.1 & Proposition 6.3):** Proves exact twist-locking and diagonal non-degeneracy of $S_3(x,y,z) = e_2^2 - 4(e_3 + b_c)e_1$ for odd-order $j=0$ curves $E/\mathbb{F}_p: Y^2 = X^3 + b_c$ and constructs an explicit, executably verified, globally 2-colored carry-polynomial Schönhage–Strassen FFT relation-search BTN family $G_b$ with $M = \Theta(b)$, $\Delta = \Theta(b^{3/4})$, and $\mu_0 = \Theta(b^{1/2})$, hitting $\nu_0 = 1/2 = 2\delta - 1$ identically ($11.42\times$ squared upper-bound reduction at $\delta = 0.75$ vs. Vandebroek Theorem 1.1).

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 14-page manuscript
- `lean/ActiveBernsteinPacking.lean` — standalone Lean 4.36.0 formalization of 15 discrete and algebraic theorems (zero `sorry`, zero external dependencies)
- `verify/verify_all.py` — standalone Python 3.10+ verifier using 50-digit `mpmath.iv` interval arithmetic and executable `CarryPolyS3BTN` graph evaluation

## Reproducing the Verification

```bash
# 1. Machine-check all 15 Lean 4 theorems (tested with Lean 4.36.0)
lean lean/ActiveBernsteinPacking.lean

# 2. Run all 50-digit mpmath.iv interval certificates and executable S_3-tree BTN checks
python3 verify/verify_all.py

# 3. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex
```

## License

Code and Lean formalization are released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
