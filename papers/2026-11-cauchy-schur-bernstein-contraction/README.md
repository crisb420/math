# SNF-Optimal Two-Sided Cauchy–Schur Contraction, Active-Coordinate Bernstein Packing, and Flat-Plateau Arithmetic Tensor Networks

**Author:** Cristian Bulgaru (November 2026 — v2 Consolidated Edition)

This directory contains the LaTeX manuscript, compiled 18-page PDF, standalone Lean 4 formalization (35 theorems), and 50-digit interval-arithmetic + physical-edge NTT BTN verifier for *"SNF-Optimal Two-Sided Cauchy–Schur Contraction, Active-Coordinate Bernstein Packing, and Flat-Plateau Arithmetic Tensor Networks"*.

*(Consolidated v2 edition superseding the earlier intermediate `2026-11-active-coordinate-bernstein-packing` draft from commit `d4527cd` by integrating exact SNF-optimal $w=4$ two-sided Cauchy–Schur LDU contraction, Galois $\mu_6$ cube-locking, and the flat-plateau physical-edge small-prime NTT $S_3$-tree BTN.)*

## Headline Results

Resolving Pillars (2) and (3) of binary Cauchy–Hermite Boolean tensor network (BTN) contraction—exact $2$-adic Smith normal form (SNF) crossing-kernel contraction ($w = 4$) and active-coordinate rational Bernstein packing with bipartite unique-ordered-class de Werra coloring and $K_G$-dilution:

| Result / Regime | Model / Hypotheses | Vandebroek (Nov. 2026) | Paper 1 (Nov. 2026) | **This paper ($w=4$)** | vs. Vandebroek |
|---|---|---:|---:|---:|---:|
| Bounded ($\delta=0, \mu=1$) | $\Delta = O(1)$ multigraph ($\nu_0 = 0$) | $66.52$ | $33.97$ | **20.189** | $-69.6\%$ |
| Bounded ($\delta=0, \mu=.98$) | Explicit $0.98$ margin ($\nu_0 = 0$) | $66.52$ | $34.31$ | **20.394** | $-69.3\%$ |
| Flat plateau ($\delta \le 0.50$) | Simple / $\Delta \le s^{1/2+o(1)}, \nu_0 = 0$ | $\le 92.85$ | $\le 47.72$ | **20.189** | $-78.3\%$ ($\delta=.51$) |
| $\Delta \le s^{0.51}$ ($\mu=1$) | Simple / Multi ($\nu_0 \le 0.51$) | $92.85$ | $47.72$ | **20.206** / **26.478** | $-78.2\%$ / $-71.5\%$ |
| $\Delta \le s^{0.75}$ ($\mu=1$) | $\nu_0 \le 0.50$ / Multi ($\nu_0 \le 0.75$) | $126.93^*$ | $66.80$ | **27.678** / **35.793** | $-78.2\%$ / $-71.8\%$ |
| $\Delta \le s^{0.76}$ ($\mu=1$) | $\nu_0 \le 0.52$ / Multi ($\nu_0 \le 0.76$) | $135.24$ | $68.19$ | **28.251** / **36.532** | $-79.1\%$ / $-73.0\%$ |
| $\Delta \le s^{0.90}$ ($\mu=1$) | $\nu_0 \le 0.80$ / Multi ($\nu_0 \le 0.90$) | $223.62$ | $105.66$ | **43.762** / **56.602** | $-80.4\%$ / $-74.7\%$ |
| Universal $K$ ($\delta \in [0.70\mu, \mu)$) | $\nu_0 \le 2\delta-\mu$ / Multi ($\nu_0 \le \delta$) | $62.97^\dagger$ | $33.41$ | **13.841** / **17.900** | $-78.0\%$ / $-71.6\%$ |
| Universal $K$ ($\delta \in [0.60\mu, \mu)$) | $\nu_0 \le 2\delta-\mu$ / Multi ($\nu_0 \le \delta$) | $62.97^\dagger$ | $33.41$ | **13.885** / **18.014** | $-78.0\%$ / $-71.4\%$ |
| `#3-SAT` ($D = 4.27$) | Tree exp. $\le 2^{0.99 n}$, $\log_2 n \ge$ | $245{,}000$ | $82{,}000$ | **28,000** | **8.75×** lower |

- **SNF-Optimal Two-Sided Cauchy–Schur LDU (Theorem 2.1 & Lemma 2.2):** Exact factorization $W^{(\mathrm{bit})}(T) = U D V$ over any unramified extension $\mathcal{O}/\mathbb{Z}_2$ with $U,V \in \mathrm{GL}_{L/2}(\mathcal{O})$ (via Kummer's $2$-adic binomial inequality) and pivot valuations $v_2(d_{b\cdot 2^i + r}) = (a+1-i) + 2b + 2v_2(b!) = (a+1-i) + 4b - 2s_2(b)$ (slope $w=4$). Matches the exact $2$-adic Smith normal form (provably optimal among all integral bilinear rank-1 expansions via PID submodule rank), cuts the leading mode prefactor by $1/\sqrt{2}$ at fixed schedule, and replaces $\eta_N$ with an elementary $O(c_0 2^{-c_0/2})$ mode bound. Remark 2.3 proves an $L/8$-rank obstruction for the cyclic half-grid $S_1 = [0, L-1]$ at all active shells $a - i \ge 3$.
- **Active-Coordinate Rational Bernstein Packing & Sharp Multiplicity-Free Threshold (Lemmas 3.1–3.4, Proposition 4.2, Theorems 4.3–4.4):** Copy-bit labeling on $[r_d]^{u_d}$, exact two-stage deterministic rational Raghavan–Bernstein packing, and bipartite unique-ordered-class de Werra coloring with $K_G$-dilution prove $\nu_0 \le 2\delta - \mu$ is sharp for multiplicity-free root contraction.
- **Explicit Finite-Size `#3-SAT` (Theorem 5.1):** 356 contiguous whole-cell enclosures on $[28{,}000, 150{,}000]$ ($C_{\mathrm{fin}} \le 20.996$, exp/var $\le 0.987138 < 0.99$, $a_d/\log_2 s_0 \le 0.442953 < 0.45$) plus an all-sizes analytic uniform tail for $\log_2 n \ge 150{,}000$ ($C_{\mathrm{fin}} \le 21.212$, exp/var $\le 0.4405$, $\eta_p, \eta_{\mathrm{port}} < 10^{-500}$) certify density-$4.27$ `#3-SAT` for every $\log_2 n \ge 28{,}000$.
- **Galois $\mu_6$ Cube-Locking & Flat-Plateau Small-Prime NTT $S_3$-Tree BTN (Theorems 6.1–6.2 & Proposition 6.3):** Unconditional 3-line Frobenius proof ruling out all cube and twist leaks on $j=0$ curves with $\gcd(6, \#E(\mathbb{F}_p)) = 1$ (two non-rational lifts would force $144 R = \mathcal{O}$), plus a globally 2-colored, physical-edge verified small-prime NTT $S_3$-tree BTN family ($m \in \{4, 5\}$, arbitrary $b_c \in [0, p)$) hitting the flat plateau ($\delta = 1/2, \nu_0 = 0$) at $231.22b$ wires ($m=4, b=8192$; leading-term heuristic crossover model $\log_2 b \le 3.487\times 10^8$).

## Directory Layout

- `paper/main.tex` — self-contained arXiv LaTeX source
- `paper/paper.pdf` — compiled 18-page manuscript (zero LaTeX errors/warnings, zero `Overfull \hbox`)
- `lean/CauchySchurBernstein.lean` — standalone Lean 4.36.0 formalization of 35 theorems (zero `sorry`, zero external dependencies, `#print axioms` checked: `[propext, Quot.sound]` only)
- `verify/verify_all.py` — standalone Python 3.10+ verifier using 50-digit `mpmath.iv`, unconditional Proth–Pocklington primality, exhaustive $S_3$/$\mu_6$ checks, and physical-edge `GlobalFusedNTTS3BTN` evaluation for $m \in \{4, 5\}$ (49/49 adversarial rejections)

## Reproducing the Verification

```bash
# 1. Machine-check all 35 Lean 4 theorems (tested with Lean 4.36.0)
lean lean/CauchySchurBernstein.lean

# 2. Run all 6 verification suites (requires Python 3.10+, mpmath >= 1.3)
python3 verify/verify_all.py

# 3. Compile the manuscript PDF
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

Code and Lean formalization are released under the MIT License (`../../LICENSE`). The manuscript text is licensed under CC BY 4.0.
