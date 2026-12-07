# Prime-Grid Cauchy–Hermite Minimax Tapers, Odd-Prime Locality, and Depth-Adaptive Nonuniform Packing for Boolean Tensor Contraction

**Author:** Cristian Bulgaru (November 2026; v1.1 Postscript December 2026)

This repository contains the LaTeX manuscript (v1.1, with a December 2026 Postscript summarizing subsequent resolution of Open Question (ii), updated prior-art citations, and exact $b=256$ wire-count separation), compiled 14-page PDF, standalone Lean 4 formalization, and 50-digit interval-arithmetic verifier for *"Prime-Grid Cauchy–Hermite Minimax Tapers, Odd-Prime Locality, and Depth-Adaptive Nonuniform Packing for Boolean Tensor Contraction"*.

> **Companion / Sequel Paper:** For the subsequent resolution of Pillars (2) and (3)—SNF-optimal $w = 4$ two-sided Cauchy–Schur LDU contraction ($C_0 \le 20.189$, $K \le 13.841$, `#3-SAT` $\log_2 n \ge 28{,}000$), active-coordinate rational Bernstein packing, unconditional Galois $\mu_6$ cube-locking, and flat-plateau small-prime NTT $S_3$-tree arithmetic BTNs—see [Paper 2 (`2026-11-cauchy-schur-bernstein-contraction`)](../2026-11-cauchy-schur-bernstein-contraction/).

## Headline Results

Assuming the subexponential Boolean tensor network (BTN) contraction framework of OpenAI (Oct. 2026) and Vandebroek's finite Newton-difference mode basis (Nov. 2026):

| Degree regime | Vandebroek (Nov. 2026) | This work ($\mu = 0.98$) | This work ($\mu = 1$) | Reduction |
|---|---:|---:|---:|---:|
| Bounded ($\Delta = O(1)$) | $66.52$ ($65.52 + 1$) | **34.31** | **33.97** | $-48.9\%$ |
| $\Delta \le s^{0.51}$ | $92.85$ ($91.85 + 1$) | **48.73** | **47.72** | $-48.6\%$ |
| $\Delta \le s^{0.76}$ | $135.24$ ($134.24 + 1$) | **71.22** | **68.19** | $-49.6\%$ |
| $\Delta \le s^{0.90}$ | $223.62$ ($222.62 + 1$) | **118.19** | **105.66** | $-52.8\%$ |
| Universal $K$ ($\delta \in [0.25, \mu)$) | $62.97$ (excl. $+1$) | **33.41** | **33.41** | $-47.0\%$ |
| Certified finite-size `#3-SAT` ($D = 4.27$) | $\log_2 n \ge 2.45 \times 10^5$ | $\log_2 n \ge \mathbf{8.2 \times 10^4}$ | — | $2.99\times$ in $\log_2 n$ |

In addition, the paper establishes:
- **Theorem 2.1:** Exact $q$-adic minimax taper optimality via upper-triangular $M$-matrix inversion for every prime $q \ge 2$, generating function $Z_q(x) = \frac{(q-1)^2(q-x)^2}{q(1-x)^2(q^2-x)}$, exact intercept $d(2) \approx 9.292213898246$, and interval-certified binary Dedekind-eta threshold $u = 83$.
- **Theorem 3.1:** Full odd-prime locality classification ($K_{k,k}\setminus I_k$ obstruction for $k \ge 3$, sparse doubled-grid $T_* \ge \frac{q-2}{2q}$ floor, constructive cyclic-word leading-unit groupings restoring full $q^a$ capacity, and strict binary dominance $J_q(r) > J_2(r)$ for all odd primes $q \ge 3$ and $r \ge 3$).
- **Theorem 5.1:** Exact color-preserving bipartite trivalent equality-tree wire count $b_d = d - 3 + \mathbf{1}_{3\nmid d}$ ($d \ge 3$) and the resulting $3.84\times$ leading-term prime-field ECDLP crossover reduction.

## Repository Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 14-page manuscript
- `lean/PrimeGridCauchyHermite.lean` — standalone Lean 4.36.0 formalization of 13 discrete and algebraic subclaims (zero `sorry`, zero external dependencies)
- `verify/verify_all.py` — standalone Python 3.10+ verifier using 50-digit `mpmath.iv` interval arithmetic

## Reproducing the Verification

```bash
# 1. Machine-check all 13 Lean 4 theorems (tested with Lean 4.36.0)
lean lean/PrimeGridCauchyHermite.lean

# 2. Run all 50-digit mpmath.iv interval certificates (requires Python 3.10+, mpmath >= 1.3)
python3 verify/verify_all.py

# 3. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex
```

## License

Code and Lean formalization are released under the MIT License (`LICENSE`). The manuscript text is licensed under CC BY 4.0.
