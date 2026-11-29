# Research Notes & Verification Snapshot (2026-11-29): Reduction Proofs, Operator Obstructions, and Parity Audit

**Author:** Cristian Bulgaru (November 29, 2026)

> **Scope & Status:** This directory is an immutable research-notes and verification snapshot (not a third paper). It packages two standalone mathematical proof notes, a bounded zero-axiom Lean 4.36.0 schedule-arithmetic certificate, and six reproducible Python scripts (`exp10`–`exp15`) for independent inspection. All crossover improvements in Workstream 1 remain in the **galactic asymptotic regime** ($\log_2 \log_2 p \ge 1.42 \times 10^6$ vs. `8` for 256-bit `secp256k1`); nothing in this snapshot yields a practical scalar-recovery attack.

## Contents & Epistemic Tags

| File | Scope | Epistemic Tag |
|---|---|---|
| [WORKSTREAM1_COMPLETE_REDUCTION_PROOF.md](WORKSTREAM1_COMPLETE_REDUCTION_PROOF.md) | Complete conventional reduction for 2-layer SubGrid & Folded $S_3$-tree networks: Sharp Twist-Locking, exact $4(m-1)f^{m-1}$ tuple bound (unchanged $-56/X$), deterministic prefix search, piggybacked 2-bit comparison automata ($D_{\text{eff}} = 2$), Erdős–Odlyzko (1979) Lemma 1 prime density + zero-factorization root sampling, abstract-level comparison with Liu–Zhang–Ren (`ePrint 2026/3020`), and non-anomalous witness discovery | Conventional proof + certified schedule arithmetic + finite-instance checks |
| [WORKSTREAM2_OPERATOR_OBSTRUCTIONS_PROOF.md](WORKSTREAM2_OPERATOR_OBSTRUCTIONS_PROOF.md) | Theorem W2.1 (exchange-symmetric diagonal-slice obstruction closing Brito Remark 3.2's $h < E$ escape for vacuum-valid families, no VOA assumption), Theorem W2.2 (constrained all-weight minimax without exchange symmetry, $\rho \ge 0.677269$), Proposition W2.3 (all-weight invariant-subspace & triangular dual $F_{n,a}(k)$ proof on 2D plane-partition Fock space $V_{\text{pp}}$), and non-exhaustive map of 4 surviving routes (including actual rank compression) | Conventional proof + exact $\mathbb{Q}$ machine checks |
| [ScheduleCert.lean](ScheduleCert.lean) | Standalone zero-dependency Lean 4.36.0 kernel check of exact rational schedule arithmetic matching Kaarelson's `L149_Core.lean` (`stepB`, `chainB`, `top_ok`, `top_min`) for Kaarelson's published `schedKPaper` (`62,914,220`), `schedKFree` (`43,717,832`), and our four certified schedules (`15,728,530`, `7,121,528`, `1,966,000`, `1,418,058`) | **Lean-certified schedule arithmetic ONLY** (zero axioms; does NOT formalize Theorem A, R1, Lemma 10.1, prime density, or the full ECDLP reduction) |
| [scripts/exp10_witness_discovery_and_complete_reduction.py](scripts/exp10_witness_discovery_and_complete_reduction.py) | Matched Gröbner comparison on unknown targets ($\mathbb{F}_{1009}$, $\mathbb{F}_{127}$), Coppersmith small-root check, exhaustive $p = 79, 67$ reduction checks | Experimental observation (shows no Gröbner speedup for `2ID_S3` on tested instances) |
| [scripts/exp11_brito_remark32_candidate_test.py](scripts/exp11_brito_remark32_candidate_test.py) | Vacuum-pairing minimax grid check & MacMahon 2D plane-partition counts through $E = 100$ | Numerical verification |
| [scripts/exp12_exact_schedule_validation_and_reduction_checks.py](scripts/exp12_exact_schedule_validation_and_reduction_checks.py) | Bit-for-bit Python `Fraction` validation of Kaarelson's published `L173_E0Quarter.lean` schedules, certified new schedules, piggybacked $D_{\text{eff}} = 2$ clustering, exhaustive Sharp Twist-Locking on 4 curve classes, and non-anomalous separated-stage witness discovery ($\mathbb{F}_{127}, \mathbb{F}_{131}, \mathbb{F}_{1009}$) | Certified schedule arithmetic + exhaustive finite checks + experimental observation |
| [scripts/exp13_workstream2_allweight_and_plane_partitions.py](scripts/exp13_workstream2_allweight_and_plane_partitions.py) | 40-digit `mpmath` optimization of Theorems W2.1 & W2.2, exact $\mathbb{Q}$ machine check of Lemma 9(a),(b),(c) (`332/332` triples) & full pairing rank on $V_{\text{pp}}$, and weight-0 $\mathfrak{gl}_k$ capacity audit | Certified numerical bound + exact $\mathbb{Q}$ verification |
| [scripts/exp14_rank_compression_and_tensor_power.py](scripts/exp14_rank_compression_and_tensor_power.py) | Exact $\mathbb{Q}$ verification of the triangular dual basis $F_{n,a}(k)$ (`55/55` pairs, exact diagonal pairing $h = 1..5$), actual rational matrix rank compression test on $V_{\text{pp}}$ pieces $A_s$ ($h = 1..3$), and polynomial-piece grouped tensor-power analysis (reproducing Appendix H + 3-term Brauer $I = F + K + (I - F - K)$) | Exact $\mathbb{Q}$ verification + algebraic analysis |
| [scripts/exp15_fixed_gen_odd_parity_predictors.py](scripts/exp15_fixed_gen_odd_parity_predictors.py) | Corrected parity-of-$k$ protocol: exact odd-projection lemma verification, fixed-generator canonical $p$-adic lift discrepancy $\delta_{\text{lift}}(Q)$ (verified odd on $100\%$ of points), odd-projected coordinate/endomorphism scores, $\{Q, -Q\}$-grouped CV, and 12-curve independent Stouffer-$Z$ verification ($Z = +0.285$, consistent with zero advantage) | Experimental observation (parity of $k$ remains OPEN) |

## Reproducing All Checks

Requirements: Lean 4.36.0 (for `ScheduleCert.lean`, zero external dependencies) and Python 3.10+ with `mpmath`, `sympy`, `numpy`.

```bash
# 1. Machine-check all 6 exact rational schedules in Lean 4 (zero axioms)
lean ScheduleCert.lean

# 2. Run Workstream 1 checks (schedule validation, clustering, twist-locking, non-anomalous discovery)
python3 scripts/exp12_exact_schedule_validation_and_reduction_checks.py

# 3. Run Workstream 2 checks (W2.1/W2.2 theorems, V_pp Lemma 9, triangular dual, actual ranks, Brauer)
python3 scripts/exp13_workstream2_allweight_and_plane_partitions.py
python3 scripts/exp14_rank_compression_and_tensor_power.py

# 4. Run Workstream 3 parity audit (fixed-generator canonical lift & odd-projected predictors)
python3 scripts/exp15_fixed_gen_odd_parity_predictors.py

# 5. Earlier baseline scripts (preserved verbatim with portable paths)
python3 scripts/exp10_witness_discovery_and_complete_reduction.py
python3 scripts/exp11_brito_remark32_candidate_test.py
```
