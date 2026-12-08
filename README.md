# Math Research & Preprints

**Author:** Cristian Bulgaru

Independent mathematics and theoretical computer science preprints, formalizations (Lean 4), and exact / interval-arithmetic verification artifacts.

## Papers

| Date | Paper | Artifacts |
|---|---|---|
| Dec 2026 (v15) | [**Exact Complex Orthogonal Ranks (Through Seven Ovoid Holes), Complete Elimination of Normal Rank $3$ ($4 \le r \le 9$), Deletion Robustness, and Fano Degeneracy of Binary Polar Quadrics**](papers/2026-12-polar-quadric-normal-projectors/) | [PDF](papers/2026-12-polar-quadric-normal-projectors/paper/paper.pdf) · [LaTeX](papers/2026-12-polar-quadric-normal-projectors/paper/main.tex) · [Exact verifiers](papers/2026-12-polar-quadric-normal-projectors/verify/) |
| Dec 2026 (v11) | [**Exact Swap-Cut Cost in Every Characteristic, $D_K(5) > 20$ ($\operatorname{char} K \neq 7$), Exact $\underline{f}_5^{(K)}(4) = 5 < 7 = f_5^{(K)}(4)$, Universal $D_K(N) \ge 5N - 10$, and Exact Codimensions $11$ and $14$ of the Secant Bad Loci**](papers/2026-12-swap-cuts-secant-schubert/) | [PDF](papers/2026-12-swap-cuts-secant-schubert/paper/paper.pdf) · [LaTeX](papers/2026-12-swap-cuts-secant-schubert/paper/main.tex) · [Exact verifiers](papers/2026-12-swap-cuts-secant-schubert/verify/) |
| Dec 2026 (v8) | [**All-Integer Closed-Cube Radical Covers of Elliptic Curves, Sharp Adaptive Character-Tree Constants, Variational Parabolic Néron–Severi & Subgroup-Filter Obstructions, and Unconditional Degree-Two & Degree-Three CM Lattice Bounds**](papers/2026-12-elliptic-radical-covers-character-trees/) | [PDF](papers/2026-12-elliptic-radical-covers-character-trees/paper/paper.pdf) · [LaTeX](papers/2026-12-elliptic-radical-covers-character-trees/paper/main.tex) · [Exact Python verifier](papers/2026-12-elliptic-radical-covers-character-trees/verify/verify_covers_powergates.py) |
| Nov 2026 (v2) | [**SNF-Optimal Two-Sided Cauchy–Schur Contraction, Active-Coordinate Bernstein Packing, and Flat-Plateau Arithmetic Tensor Networks**](papers/2026-11-cauchy-schur-bernstein-contraction/) | [PDF](papers/2026-11-cauchy-schur-bernstein-contraction/paper/paper.pdf) · [LaTeX](papers/2026-11-cauchy-schur-bernstein-contraction/paper/main.tex) · [Lean 4 (35 thms)](papers/2026-11-cauchy-schur-bernstein-contraction/lean/CauchySchurBernstein.lean) · [50-digit + NTT verifier](papers/2026-11-cauchy-schur-bernstein-contraction/verify/verify_all.py) |
| Dec 2026 (v1.1) | [**Prime-Grid Cauchy–Hermite Minimax Tapers, Odd-Prime Locality, and Depth-Adaptive Nonuniform Packing for Boolean Tensor Contraction**](papers/2026-11-prime-grid-cauchy-hermite/) | [PDF](papers/2026-11-prime-grid-cauchy-hermite/paper/paper.pdf) · [LaTeX](papers/2026-11-prime-grid-cauchy-hermite/paper/main.tex) · [Lean 4 (13 thms)](papers/2026-11-prime-grid-cauchy-hermite/lean/PrimeGridCauchyHermite.lean) · [50-digit verifier](papers/2026-11-prime-grid-cauchy-hermite/verify/verify_all.py) |

*Note: Paper 2 (`2026-11-cauchy-schur-bernstein-contraction`, consolidated edition) supersedes the earlier intermediate active-coordinate Bernstein draft (`d4527cd`) by unifying SNF-optimal $w=4$ two-sided Cauchy–Schur LDU contraction, active-coordinate rational Bernstein packing, unconditional Galois $\mu_6$ cube-locking, and the flat-plateau physical-edge small-prime NTT $S_3$-tree BTN, while Paper 1 (`2026-11-prime-grid-cauchy-hermite`, v1.1) adds a December 2026 Postscript summarizing subsequent developments, updated prior-art citations (`Erdős–Odlyzko 1979`, `FGHR14`, `FHJRV14`, `Brito 2026`), and the exact $b = 256$ wire-count separation.*

## Research Notes & Verification Snapshots

| Date | Snapshot | Contents |
|---|---|---|
| Nov 29–Dec 5, 2026 | [**Reduction Proofs, Operator Obstructions & Elliptic Box-Membership Audit**](notes/2026-11-29-reduction-and-obstructions/) | [Workstream 1 Proof](notes/2026-11-29-reduction-and-obstructions/WORKSTREAM1_COMPLETE_REDUCTION_PROOF.md) · [Workstream 2 Proof](notes/2026-11-29-reduction-and-obstructions/WORKSTREAM2_OPERATOR_OBSTRUCTIONS_PROOF.md) · [Workstream 3 Proof](notes/2026-11-29-reduction-and-obstructions/WORKSTREAM3_EC_MEMBERSHIP_PROOF.md) · [Lean 4 Schedule Cert](notes/2026-11-29-reduction-and-obstructions/ScheduleCert.lean) · [Scripts (`exp10`–`exp82`)](notes/2026-11-29-reduction-and-obstructions/scripts/) |

## License

Code and Lean formalizations are released under the MIT License (`LICENSE`). Manuscripts are licensed under CC BY 4.0 unless otherwise noted in the paper directory.
