# Workstream 1: Complete Conventional Reduction Proof for SubGrid & Folded $S_3$-Tree Decomposition Networks

**Epistemic Tag:** Conventional mathematical proof + machine-checked zero-axiom Lean 4.36.0 schedule arithmetic (`ScheduleCert.lean`) + dependency-preserving physical manifest, oriented signed-$S_3$, complete 1-helper 4-quadratic-residual merge, **frozen** global inverse-NTT merge verifier with proved no-wrap parameter guard, and exact field-transition toy scalar-recovery semantic reference (`exp12`, `exp16`, `exp17`, `exp19`, `exp22`, `exp27`). The physical low-width local FA/MID comparison/broadcast/lookup graph compiler and its contraction remain explicitly **DEFERRED**; the conventional reduction and finite prime-density analytic inputs are **not** yet formalized in Lean 4, so finite crossover thresholds remain **verified arithmetic conditional on the analytic prime-existence input** in §5.2.
**Scope Warning:** All crossover improvements are in the **galactic asymptotic regime** ($\log_2 \log_2 p \ge 1.42 \times 10^6$ vs. $\log_2 256 = 8$ for 256-bit `secp256k1`). This construction yields **no practical scalar-recovery speedup**, and matched small-instance Gröbner benchmarks (`exp10`, `exp12`) showed **no Gröbner speedup** for the 2-identity root form over standard or FGHR symmetric $S_3$ formulations.

---

## 1. Setting, Assumptions, and Exact Definitions

Fix a prime $p > 3$ of bit length $L = \lceil \log_2 p \rceil$, a nonsingular short Weierstrass elliptic curve
$$E/\mathbb{F}_p : y^2 = x^3 + A x + B \qquad (4A^3 + 27 B^2 \not\equiv 0 \pmod p),$$
and an integer $m \ge 4$ (for beating Pollard's $\rho$, $m = 5$). Let $E[2](\mathbb{F}_p) = \{\mathcal{O}\} \cup \{(r, 0) : r \in \mathbb{F}_p,\; r^3 + A r + B = 0\}$, so $|E[2](\mathbb{F}_p)| \in \{1, 2, 4\}$. Let $E[2]_x \subseteq \mathbb{F}_p$ be the set of affine $x$-coordinates of $E[2](\mathbb{F}_p)$ ($|E[2]_x| \le 3$, computed in $\operatorname{poly}(L)$ time via Cantor–Zassenhaus on $x^3 + Ax + B$).

For a factor-base bound $X = \lfloor p^{1/m} \rfloor$ (with $b_x = \lfloor \log_2 X \rfloor + 1$ bits per $x$-coordinate, or $B_x = \lceil p^{1/m} \rceil$ matching Kaarelson Def. 3.1), let $F = \{P \in E(\mathbb{F}_p) \setminus \{\mathcal{O}\} : 0 \le x(P) < B_x\}$ be the factor base on $E$.

Fix a rooted full binary tree $\mathcal{T}$ with $m$ leaves labeled $1, \dots, m$, $m - 2$ internal nodes labeled $v_1, \dots, v_{m-2}$, and one root $v_{\text{root}}$. (For $m = 5$, our canonical tree has two leaf-pair merges $(x_1, x_2) \to z_1$ and $(x_3, x_4) \to z_2$, one mid merge $(z_1, x_5) \to z_3$ with $x_5$ in the short slot, and the constant-anchor root merge $(z_2, z_3) \to x_R$.)

### Definition 1.1 (Admissible $S_3$-Tree Decomposition)
Let $R = (x_R, y_R) \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$.
1. An **$S_3$-witness** for $R$ with prefix $\pi \in \{0, 1\}^{\le m b_x}$ is a tuple
   $$(x_1, \dots, x_m; z_1, \dots, z_{m-2}) \in [0, B_x)^m \times (\mathbb{F}_p \setminus E[2]_x)^{m-2}$$
   such that:
   - the concatenated $m b_x$-bit string $\operatorname{bits}(x_1)\|\cdots\|\operatorname{bits}(x_m)$ begins with $\pi$; and
   - at every merge node $(u, v; w)$ of $\mathcal{T}$ (where $u, v$ are the child labels and $w$ is the parent label, with $w = x_R$ at $v_{\text{root}}$), the third Semaev summation polynomial vanishes:
     $$S_3(u, v, w) := (u - v)^2 w^2 - 2\bigl((u + v)(uv + A) + 2B\bigr) w + (uv - A)^2 - 4B(u + v) \equiv 0 \pmod p.$$
2. An $m$-tuple of affine points $(P_1, \dots, P_m) \in F^m$ is **tree-admissible** for $R$ if its partial sums $S_v \in E(\mathbb{F}_p)$ along $\mathcal{T}$ satisfy $S_{v_{\text{root}}} = R$ and $S_{v_k} \notin E[2](\mathbb{F}_p)$ for every internal node $k \in \{1, \dots, m - 2\}$. Note that leaf points $P_i \in E[2](\mathbb{F}_p)$ and doublings $x(U) = x(V)$ **are allowed**.

Let $\mathcal{W}(R, \pi)$ denote the set of $S_3$-witnesses for $R$ extending prefix $\pi$, and let $C(R, \pi) := |\mathcal{W}(R, \pi)|$.

---

## 2. Soundness: Sharp Quadratic-Twist Locking Lemma

### Lemma 2.1 (Sharp Twist-Locking — Zero Quadratic-Twist Leaks)
Let $R \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$ and let $(x_1, \dots, x_m; z_1, \dots, z_{m-2}) \in \mathcal{W}(R, \pi)$. Then:
1. Every leaf $x_i$ ($1 \le i \le m$) and every internal node $z_k$ ($1 \le k \le m - 2$) is the $x$-coordinate of a point on **$E(\mathbb{F}_p)$** (never on the quadratic twist $E'(\mathbb{F}_p) \setminus E[2]$);
2. There exist points $P_i = (x_i, y_i) \in F$ ($i = 1, \dots, m$) and signs $\varepsilon_1, \dots, \varepsilon_m \in \{+1, -1\}$ such that $\sum_{i=1}^m \varepsilon_i P_i = R$ in $E(\mathbb{F}_p)$, with every internal tree partial sum $Z_k \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$ having $x(Z_k) = z_k$.

**Proof.** We prove by top-down induction on $\mathcal{T}$ that for every node $w$ of $\mathcal{T}$ (starting at $w = v_{\text{root}}$ with point $W = R \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$), if $W \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$ has $x(W) = w$ and its two children have labels $u, v \in \mathbb{F}_p$ with $S_3(u, v, w) \equiv 0 \pmod p$, then there exist lifts $U, V \in E(\mathbb{F}_p)$ with $x(U) = u$, $x(V) = v$, and $U + V = W$.

- **Case $u = v$:** Substituting $u = v$ into $S_3(u, u, w)$ gives
  $$S_3(u, u, w) = -4(u^3 + Au + B) w + (u^2 - A)^2 - 8Bu = -4(u^3 + Au + B) w + (3u^2 + A)^2 - 8u(u^3 + Au + B).$$
  If $u^3 + Au + B \equiv 0 \pmod p$, then $S_3(u, u, w) \equiv (3u^2 + A)^2 \not\equiv 0 \pmod p$ because $E$ is nonsingular (so $x^3 + Ax + B$ has no repeated roots), contradicting $S_3(u, u, w) = 0$. Hence $u^3 + Au + B \not\equiv 0 \pmod p$, and $w = \frac{(3u^2 + A)^2}{4(u^3 + Au + B)} - 2u = x([2]U)$ for either lift $U \in E(\overline{\mathbb{F}_p})$ of $u$. Choosing the sign of $U$ gives $[2]U = W$. Since $u \in \mathbb{F}_p$, Frobenius satisfies $\mathrm{Fr}_p(U) = \sigma U$ for some $\sigma \in \{+1, -1\}$. Applying $\mathrm{Fr}_p$ to $[2]U = W$ yields $\sigma W = \mathrm{Fr}_p(W) = W$. Since $W \notin E[2]$, $2W \ne \mathcal{O}$, forcing $\sigma = +1$, so $U = V \in E(\mathbb{F}_p)$.
- **Case $u \ne v$:** By Semaev's Theorem [Sem04, Theorem 1] over $\overline{\mathbb{F}_p}$ ($\operatorname{char} \mathbb{F}_p = p > 3$), since $u, v, w \in \mathbb{F}_p$ are affine with $S_3(u, v, w) = 0$, there exist affine lifts $U, V \in E(\overline{\mathbb{F}_p}) \setminus \{\mathcal{O}\}$ with $x(U) = u$, $x(V) = v$, and $U + V = W$. Because $u, v \in \mathbb{F}_p$, there exist $\sigma_U, \sigma_V \in \{+1, -1\}$ such that $\mathrm{Fr}_p(U) = \sigma_U U$ and $\mathrm{Fr}_p(V) = \sigma_V V$. (Note: if $U \in E[2]$, then $y(U) = 0 \in \mathbb{F}_p$, so $U \in E(\mathbb{F}_p)$ automatically and we may take $\sigma_U = +1$.) Applying $\mathrm{Fr}_p$ to $U + V = W$ gives
  $$\sigma_U U + \sigma_V V = \mathrm{Fr}_p(W) = W = U + V.$$
  - If $(\sigma_U, \sigma_V) = (-1, -1)$, then $-W = W \implies 2W = \mathcal{O}$, contradicting $W \notin E[2]$.
  - If $(\sigma_U, \sigma_V) = (+1, -1)$, then $U - V = U + V \implies 2V = \mathcal{O} \implies V \in E[2]$; since $x(V) \in \mathbb{F}_p$, $y(V) = 0 \in \mathbb{F}_p$, so $V \in E(\mathbb{F}_p)$ anyway!
  - Symmetrically, if $(\sigma_U, \sigma_V) = (-1, +1)$, then $U \in E[2](\mathbb{F}_p) \subset E(\mathbb{F}_p)$.
  In all cases, **both $U, V \in E(\mathbb{F}_p)$**.

Finally, for any child that is an internal node $v_k$, the witness definition explicitly enforces $z_k \notin E[2]_x$ (and $Z_k$ is affine, so $Z_k \ne \mathcal{O}$), hence $Z_k \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$ and the induction continues to all leaves. Replacing each leaf $P_i \in E(\mathbb{F}_p)$ by $\pm P_i$ propagates signs cleanly to $\sum_{i=1}^m \varepsilon_i P_i = R$. $\square$

*(Exhaustively checked in `exp12` Part 3 across 4 curve classes — odd order, 1-root 2-torsion, full $(\mathbb{Z}/2)^2$ with $A=0$, and full $(\mathbb{Z}/2)^2$ with $A \ne 0$ — with `0` false positives across all `898` accepted witnesses, including `204` valid leaf-$E[2]$ witnesses and `150` valid doubling witnesses.)*

---

## 3. Exact Coverage Bound (Explicit $E[2]$-Exclusion Inequality — No Change to $-56/X$)

### Lemma 3.1 (Admissible Tuple Count & Unchanged Theorem 3 Coverage)
Let $E/\mathbb{F}_p$ be any nonsingular curve ($p \ge 100$), $m \ge 2$, $\kappa \ge 1$, and
$$X = \lfloor p^{1/m} \rfloor \ge \max\bigl(16(m - 1),\; 2\bigr)$$
(tightening to $X \ge \max(4(m - 1), 2)$ whenever $|E(\mathbb{F}_p)|$ is odd). Then Kaarelson's Theorem 3 holds for the set $G_u^{\text{adm}}$ of points $R \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$ possessing a tree-admissible decomposition into $F^{(u)}$ with the **exact same** probability and density constants:
- Probability over uniform $u \in \mathbb{F}_p^*$: at least $1 - 1/\kappa - \eta/X$, with **$\eta = 52$ ($A \ne 0$) or $\eta = 56$ ($A = 0$)** (strictly unchanged from Lemma F!);
- Target coverage on every good $u$:
  $$\frac{|G_u^{\text{adm}}|}{n} \ge \frac{(f^{(u)})^{2m}}{4 E_m(F^{(u)}) n} \ge c_m(\kappa) := \frac{1}{8 \cdot 16^m \kappa c_m'}.$$

**Proof.** In Kaarelson's proof of Theorem 3 [Kaa26, §5.3, p. 28], the term $-\eta/X$ ($\eta \in \{52, 56\}$) comes **solely** from Lemma F's Chebyshev bound $\Pr_u[f^{(u)} \le X/2] \le \eta / X$, which depends only on the factor base $F^{(u)}$ and is unaffected by the tree-admissibility condition.

Condition on a good $u$ with $f := f^{(u)} \ge X/2$ and $E_m(F^{(u)}) \le \kappa c_m' p$. Count the non-tree-admissible $m$-tuples $(P_1, \dots, P_m) \in (F^{(u)})^m$: a tuple fails tree-admissibility iff its partial sum $S_v$ lies in $E[2](\mathbb{F}_p)$ at some node $v \in \{v_1, \dots, v_{m-2}, v_{\text{root}}\}$. There are exactly $m - 1$ such nodes. For each fixed node $v$ and each fixed $T \in E[2](\mathbb{F}_p)$, pick one leaf $i_v$ in the subtree of $v$; fixing the other $m - 1$ leaves $(P_j)_{j \ne i_v} \in (F^{(u)})^{m-1}$ uniquely determines $P_{i_v} = T - \sum_{j \in \text{leaves}(v) \setminus \{i_v\}} P_j$ in $E(\mathbb{F}_p)$, leaving at most $1$ choice for $P_{i_v} \in F^{(u)}$. Thus at most $|E[2](\mathbb{F}_p)| f^{m-1}$ tuples fail at node $v$. Summing over all $m - 1$ nodes gives:
$$\#\{\text{non-tree-admissible } m\text{-tuples in } (F^{(u)})^m\} \le |E[2](\mathbb{F}_p)| \cdot (m - 1) f^{m-1} \le 4(m - 1) f^{m-1}.$$
(For odd-order curves, $|E[2](\mathbb{F}_p)| = 1$, giving only $(m - 1) f^{m-1}$, which is $3\times$ smaller than Kaarelson's $(3m - 2) f^{m-1}$.)

For $X \ge 16(m - 1)$, we have $f \ge X/2 \ge 8(m - 1)$, so $4(m - 1) f^{m-1} \le \frac{1}{2} f^m$. Letting $r_{\text{adm}}(R)$ be the number of tree-admissible $m$-tuples in $(F^{(u)})^m$ with sum $R$ (so $r_{\text{adm}}(R) = 0$ for all $R \in E[2](\mathbb{F}_p)$), we obtain $\sum_R r_{\text{adm}}(R) \ge f^m/2$ and $\sum_R r_{\text{adm}}(R)^2 \le E_m(F^{(u)})$. Cauchy–Schwarz immediately yields $|G_u^{\text{adm}}| \ge f^{2m} / (4 E_m(F^{(u)}))$, completing the proof with identical $c_m(\kappa)$ and identical $\eta \in \{52, 56\}$. $\square$

---

## 4. Exact Counting Semantics, Prefix-Search Reduction, and Determinism

### Proposition 4.1 (Weighted Count, Existence-Based Prefix Search, and Index-Calculus Compatibility)
For any $R \in E(\mathbb{F}_p) \setminus E[2](\mathbb{F}_p)$ and prefix $\pi \in \{0, 1\}^{\le m b_x}$:
1. **Exact network value:** The 2-layer NTT $S_3$-tree network $\mathcal{N}(R, \pi)$ (constructed in §5 below) evaluates to the exact nonnegative integer
   $$C(R, \pi) = |\mathcal{W}(R, \pi)| = \sum_{\substack{(x_1, \dots, x_m) \in [0, B_x)^m \\ \text{extends } \pi}} \#\bigl\{(z_1, \dots, z_{m-2}) \in (\mathbb{F}_p \setminus E[2]_x)^{m-2} : \text{all } m-1 \text{ tree } S_3\text{-eqs hold}\bigr\},$$
   where every inner multiplicity lies in $\{0, 1, \dots, 2^{m-2}\}$ (hence $0 \le C(R, \pi) \le 2^{m-2} B_x^m \le 2^{L + 3m}$, fitting in $O(L)$ bits for residue recovery if desired).
2. **Existence equivalence:**
   $$C(R, \pi) > 0 \iff \exists (x_1, \dots, x_m) \text{ extending } \pi \text{ admitting a valid } S_3\text{-tree decomposition of } R.$$
   In particular, $C(R, \varepsilon) > 0$ for every $R \in G_u^{\text{adm}}$ (since every tree-admissible tuple $(P_1, \dots, P_m)$ induces the valid witness $(x(P_1), \dots, x(P_m); x(S_{v_1}), \dots, x(S_{v_{m-2}})) \in \mathcal{W}(R, \varepsilon)$).
3. **Prefix-restriction invariance:** Fixing any bit-prefix $\pi$ of $(x_1, \dots, x_m)$ restricts only the local setting domain $S_a$ of the FA-slice nodes holding the corresponding limbs of $x_1, \dots, x_m$. It adds **zero** edges, **zero** variables, and **zero** cross-cluster bits $c_{a,b}$, preserving $U$, $P^*$, $B = 1$, and $\tau = \operatorname{poly}(mL)$.
4. **Deterministic witness recovery & Kaarelson Theorems 4–6 compatibility:**
   - Binary prefix descent over the $m b_x = L + O(m)$ bits of $(x_1, \dots, x_m)$ (querying $C(R, \pi \| 0) > 0$ at each step) deterministically outputs the lexicographically least admissible leaf tuple $(x_1, \dots, x_m)$ in $m b_x + 1$ engine calls, or $\bot$ if $C(R, \varepsilon) = 0$.
   - Given $(x_1, \dots, x_m)$, the algorithm looks up $(x_i, y_i) \in F'$ (precomputed in step 2 of Kaarelson Theorems 4–6, or computed via square root mod $p$ in $\operatorname{poly}(L)$ time), checks all $2^m$ sign vectors $(\varepsilon_1, \dots, \varepsilon_m) \in \{\pm 1\}^m$ in lexicographic order in $O(2^m \operatorname{poly}(L))$ time, and returns the lexicographically first sign vector with $\sum_{i=1}^m \varepsilon_i P_i = R$ (guaranteed to exist by Lemma 2.1).
   - **Why non-uniform auxiliary multiplicity does NOT affect index calculus:** Kaarelson's relation-collection and linear-algebra theorems (Lemma 5.1, Theorem 4, Lemma 6.3, Theorems 5–6) require **only** that the decomposition oracle $\mathcal{D}(R)$ be a **deterministic function of $R$ alone** (independent of the secret tags $(\alpha, \beta)$ or $a_i \in (\mathbb{Z}/N)^4$) that succeeds on every $R \in G_u^{\text{adm}}$. Neither uniform sampling over decompositions nor unweighted counts is used anywhere in the rank/uniformity proof — the randomness comes solely from the secret tags conditioned on $R_i$ [Kaa26, Lemma 6.3]. Hence Kaarelson's Theorems 4, 5, and 6 apply verbatim with oracle $\mathcal{D}$. $\square$

---

## 5. Arithmetic Network Construction, Unique Witnessing, and $D_{\text{eff}} = 2$ Block Clustering

### 5.1 Polynomial Identities, Unique Witnessing, and Canonical Signed Carry Encoding
For $m = 5$ leaves ($x_1, \dots, x_5$ of $L/5$ bits, $z_1, z_2, z_3 \in \mathbb{F}_p \setminus E[2]_x$, public anchor $R = (x_R, y_R)$):
1. **Universal 2-Identity Constant-Anchor Identity (exact in $\mathbb{Z}[u, v, z, A, B]$):**
   Setting $d := uv - z(u + v) - A$,
   $$S_3(u, v, z) \equiv d^2 - 4z^2 d - 4(z^3 + Az + B)(u + v) - 4z(Az + B).$$
   At the root $z = x_R$ ($f(x_R) = y_R^2$), $C_1 = 4x_R^2$, $C_2 = 4y_R^2$, $C_0 = 4x_R(A x_R + B)$ are public constants, reducing $S_3(z_2, z_3, x_R) = 0$ to **2 quadratic congruences** (`d4 = z2*z3 - x_R*(z2+z3) - A mod p` and `d4^2 - C1*d4 - C2*(z2+z3) - C0 = 0 mod p`).
2. **Unique witnessing and canonical bit-range encodings (certified in `exp16`):**
   - **Folded $A = 0$ ($29.0$ folded sends, $32$ wires: $18$ variables + $14$ carries):** Every leaf helper is either an exact integer (`p12 = x1*x2`, `t12 = (x1+x2)*p12`, `p34 = x3*x4`, `t34 = (x3+x4)*p34`, `q5 = x5^2`, and the **$B_u$-independent** `f5_raw = x5*q5`, so arbitrary curve dilation $B_u \in [0, p)$ adds zero mod-$p$ wrap!) or reduced canonically in $[0, p)$ (`w12, w34, d3, d4`). Each helper is uniquely determined by $(x_1,\dots,x_5,z_1,z_2,z_3)$.
   - **Canonical carry and quotient representations:** Every signed carry limb $\gamma_r \in [-B_{\text{car}}, B_{\text{car}}]$ (with explicit bound $B_{\text{car}} \le 32 N \cdot 2^d$, or $40(1+c)N \cdot 2^d$ for Crandall constant $c$) is encoded uniquely as a nonnegative offset integer $\widetilde{\gamma}_r := \gamma_r + B_{\text{car}} \in [0, 2 B_{\text{car}}]$ occupying $d_{\text{car}} = d + \log_2 N + 7$ bits per limb, with FA-slices subtracting $B_{\text{car}}$ linearly before NTT evaluation. In General SubGrid networks, each nonnegative quotient $q < 25 p$ uses $d + 5$ bits per limb on its unique canonical integer value.
   - **Folded Cyclic-Carry Integrality & Uniqueness ($p = 2^L - c$ with $N \mid L$, or Cyclotomic-Solinas $p = 2^L - 2^{L/2} + 1$ with $N \mid L/2$):** Reducing $E(\xi)$ modulo $\xi^N - c$ eliminates all explicit quotients $q$. For any folded polynomial $\widetilde{E}(\xi)$ with $\widetilde{E}(2^d) \equiv 0 \pmod p$, the cyclic carry system $M_{\text{car}} \gamma = \widetilde{E}$ has $\det(M_{\text{car}}) = \pm p \ne 0$, and back-substitution from $\gamma_{N-1} = -\widetilde{E}(2^d)/p \in \mathbb{Z}$ proves **exact integrality** of every $\gamma_r \in \mathbb{Z}$ (`exp16` Part 3 explicitly asserts integrality, $|\gamma_r| \le B_{\text{car}}$, and $\gamma_{N-1} = 0$ on all 6 exact-integer identities).

### 5.2 Small-Prime Modulus Density (Repaired Erdős–Odlyzko Interval) & Root Sampling
Choose a power-of-two transform length $N = 2^r$ near $L / (\log_2 L)^2$ and limb width $d = \lceil L / N \rceil = \Theta((\log_2 L)^2)$, enforcing **$N \cdot d \ge L$** (and the explicit **Folded divisibility condition** $N \cdot d = L$, i.e., $N \mid L$ for Crandall primes or $N \mid (L/2)$ for Cyclotomic-Solinas primes — a condition on supported bit lengths, not an automatic property of every prime of those forms). Let $T = 2N$ (General SubGrid) or $T = N$ (Folded), factored as $T = A_1 A_2$ with $A_1, A_2$ powers of 2 within a factor of 2.
- The required transform modulus lower bound is $X_0 := 2 H_{\max} = \operatorname{poly}(N) \cdot 2^{2d} = 2^{2d + O(\log L)}$.
- We sample primes $q \equiv 1 \pmod M$ in the interval **$[X_0, Y]$ with $Y := X_0 (\log X_0)^2$**, where $M = 2N = 2^{r+1}$ (General SubGrid) or $M = 3N = 3 \cdot 2^r$ (Cyclotomic-Solinas $2^L - 2^{L/2} + 1$, where $\xi^N - \xi^{N/2} + 1 = \Phi_6(\xi^{N/2}) \mid (\xi^{3N} - 1)$).
- **Repaired asymptotic prime density (unconditional, zero GRH):** By **Erdős–Odlyzko (1979), *J. Number Theory* 11, Lemma 1** (p. 259), for moduli $M$ supported on the fixed prime set $\{2, 3\}$, there exist positive effectively computable constants $c_6, c_7 > 0$ such that $\pi(Y; M, 1) \ge \frac{c_6 Y}{M \log Y}$ for all $Y \ge M^{c_7}$. *(Note: this cumulative lower bound alone does NOT imply positive density on $[X_0, 2 X_0]$ because subtracting an upper bound on $\pi(X_0; M, 1)$ can dominate.)* Choosing $Y = X_0 (\log X_0)^2$ and subtracting the trivial progression bound $\pi(X_0; M, 1) \le X_0 / M + 1$ yields
  $$\pi(Y; M, 1) - \pi(X_0; M, 1) \ge \frac{c_6 Y}{M \log Y} - \frac{X_0}{M} - 1 \ge \frac{c_6}{2} \frac{Y}{M \log Y}$$
  for all sufficiently large $X_0$ (since $X_0 / Y = (\log X_0)^{-2} \ll (\log Y)^{-1}$). Uniform progression sampling in $[X_0, Y]$ + deterministic AKS primality verification finds $q$ in expected $O(\log Y) = \operatorname{poly}(\log L)$ time (**zero GRH**), while $\log_2 q \le \log_2 X_0 + 2 \log_2 \log X_0 = (2 + O(\frac{\log\log L}{(\log L)^2})) d$ preserves the leading wire constant (the extra $+2 \lceil \log_2 \log_2 X_0 \rceil + 4$ bits are explicitly charged in `exp16`).
- **Whole-algorithm deterministic alternative:** When zero random bits are required (e.g., composing with Liu–Zhang–Ren §7 below), deterministic enumeration over $q \in [X_0, Y]$ and $a \in \mathbb{F}_q^*$ takes time $2^{O((\log L)^2)}$, which forfeits $\operatorname{poly}(\log L)$ preprocessing but remains asymptotically negligible against $2^{O(L/\sqrt{\log\log L})}$.
- **Explicit finite-bound caveat:** Erdős–Odlyzko Lemma 1 is an effective asymptotic theorem; explicitly evaluating numerical values of $(c_6, c_7)$ at our finite crossover threshold $\log_2 L \approx 1.4 \times 10^6$ (verifying a prime exists inside the `1.0001` wire-overhead budget) is **not** performed by the schedule arithmetic checker in §6 and remains an explicit analytic input. *(General Crandall $p = 2^L - c$ with $c > 1$ additionally requires $\xi^N - c$ to split mod $q$.)*
- **Zero-factorization NTT root sampling:** Given $q \equiv 1 \pmod M$, testing $\omega = a^{(q-1)/M} \bmod q$ for $\omega^{M/2} \not\equiv 1$ (and $\omega^{M/3} \not\equiv 1$ when $3 \mid M$) finds an exact order-$M$ root in $O(1)$ expected trials without factoring $q - 1$.

### 5.3 Explicit Predicate Manifest, Merged-Cluster Held Bits, and Dependency-Preserving Shared Evaluation Domains (`exp16`, `exp19`)
Arrange the $N$ limbs of each variable in striped 2D order $j = r_1 + A_1 r_2$ ($0 \le r_1 < A_1$, $0 \le r_2 < A_2$):
- **Predicate-by-predicate comparison budget (`C_cmp`):** Rather than charging a flat 2 bits per variable, `exp16`/`exp19` build an explicit predicate manifest (`< B_x` = 2 bits, `< p` = 2 bits, `!= r_j` = 1 bit per $E[2]_x$ root, up to 3 roots = 3 bits per internal $z_k$):
  - **Folded $A = 0$ ($m = 5$, $32$ wires, exact $29.0$ sends):** $5 \times 2$ (`x_i < B_x`) $+ 3 \times (2 + 3)$ (`z_k < p` and `z_k != r_1, r_2, r_3`) $+ 4 \times 2$ (`w12, w34, d3, d4 < p`) $= \mathbf{C_{\text{cmp}} = 33}$ explicit bits per FA$\to$MID edge and per adjacent MID-block wire.
  - **General All-$A,B$ ($m = 5$, $43$ wires, exact $35.8$ sends):** $\mathbf{C_{\text{cmp}} = 39}$ explicit bits.
- **Merged-cluster realization (Kaarelson Def. 2.2):** For any even power of two $g = 2h \le 2\min(A_1, A_2)$, construct the $h$ contiguous FA-blocks and $h$ contiguous MID-blocks directly as merged cluster vertices. Each merged MID-block vertex computes its internal comparison-chain states locally from its incoming FA$\to$MID piggybacked flags, so its external held-bit count equals its incoming cross-cluster degree (`max_mid_held == max_mid_deg`). Adjacent MID-blocks exchange only one $C_{\text{cmp}}$-bit summary wire.
- **Dependency-preserving shared evaluation domains (repairing independent staggering in `exp16`, verified in `exp19` Part 1):**
  *(Audit catch on `exp16`: independent per-variable cyclic staggering balances total load but can send operands of the same fractional equation—e.g. `q_w12` and `c_w12`—to different MID nodes, leaving only 4 overlapping nodes instead of the 10 required at $A_2 = 16$.)*
  To guarantee that **every operand of every equation meets at all required evaluation nodes** with zero extra routing or interpolation:
  - **General All-$A,B$ ($35.8$ sends: $28$ full-domain + $15$ fractional wires):** For any power of two $A_2 \ge 8$, set $d = \lceil 3 A_2 / 5 \rceil$ and $c = \lceil A_2 / 5 \rceil$. Assign the three fractional dependency groups to shared domains: $D_1 = \{0, \dots, d-1\}$ for `{x1_sub, q_w12, c_w12, q_b12, c_b12}`, $D_2 = \{A_2 - d, \dots, A_2 - 1\}$ for `{x3_sub, q_w34, c_w34, q_b34, c_b34}`, and $D_3 \subset D_1 \triangle D_2$ ($|D_3| = d$, valid since $2(A_2 - d) \ge d$ for all $A_2 \ge 8$) for `{q_f5, c_f5}`; place the $0.2$-carries inside their parent groups (`c_p12` $\subset D_1 \setminus D_2$, `c_p34` $\subset D_2 \setminus D_1$, `c_q5` $\subset D_3$). Every node receives at most $10$ fractional wires ($28 + 10 = \mathbf{38}$ wires/node peak), giving $g P^*/U \le 2 \cdot 38 / 35.8 = \mathbf{2.12291 < 7/3}$ uniformly for every $h \mid A_2$!
  - **Folded $A = 0$ ($29.0$ sends: $26$ full-domain + $6$ fractional exact carries):** Every variable is already sent to all $A_2$ MID nodes, so each of the 6 fractional carries belongs to an equation whose other operands are full-domain; placing the 6 carries as contiguous cyclic runs guarantees 100% operand co-location and peak $\le \mathbf{30}$ wires/node ($g P^*/U \le \mathbf{2.06897 < 7/3}$).
- **Single-source-of-truth physical & co-location verification (`exp19` Part 1 + `exp16` Part 3):**
  - Exact operand co-location strictly asserted for **all 14 equations** across all powers of two $A_2 \in [8, 4096]$.
  - Finite concrete networks (`Folded_A0` at $L \in \{2^{20}, 2^{24}, 2^{30}\}$ and `Gen_AllAB` at $L \in \{2^{24}, 2^{30}\}$): ALL 5 strictly pass `N*d == L`, 100% operand co-location, `held/deg` $\in [0.262, 0.374] < 1$, and **`g*P*/U` $\in [2.06674, 2.12242] \le 7/3$**.
  - Executable value verification (`exp16` Part 3 on real Crandall prime $p = 2^8 - 5 = 251$, $N = 4, d = 2, q = 89261$, arbitrarily dilated $B_u = 173$): verifies all 18 variables, all 14 folded identities (`29.0` exact sends), exact-integer $\gamma_{N-1} = 0$, canonical carry offsets $\gamma_r + B_{\text{car}} \in [0, 2 B_{\text{car}}]$, accepting **`25/25`** valid 5-point witnesses and rejecting **`275/275` (`100%`)** adversarial variable and carry corruptions!

### 5.4 Exact Wire Constants $c_1(5) = U / (5L)$ and Direct Manifest-to-Schedule Certification
- **General Prime SubGrid $S_3$-Tree ($8L$ per full send, with Linear-FA $s_{12} = x_1 + x_2$ saving $0.4$ per leaf pair):**
  - All $(A, B)$: $8.0 + 2(7.2) + 8.4 + 5.0 = 35.8$ full sends ($43$ manifest wires) $\implies U = 286.4 L$, **$c_1(5) = 57.28$**.
  - $A = 0$: $8.0 + 2(6.3) + 7.5 + 5.0 = 33.1$ full sends $\implies U = 264.8 L$, **$c_1(5) = 52.96$**.
- **Folded Cyclic-Carry $S_3$-Tree ($4L$ per folded send, zero quotients):**
  - All $(A, B)$: $8.0 + 2(6.4) + 6.4 + 3.0 = 30.2$ folded sends $\implies U = 120.8 L$, **$c_1(5) = 24.16$**.
  - $A = 0$: $8.0 + 2(6.0) + 6.0 + 3.0 = 29.0$ folded sends ($32$ manifest wires) $\implies U = 116.0 L$, **$c_1(5) = 23.20$**.

---

## 6. Direct Shared-Domain Manifest $\to$ `L149_Core` $\to$ Zero-Axiom Lean 4 Certification (`exp12`, `exp16`, `exp19`, `ScheduleCert.lean`)

Using BOTH our exact Python `Fraction` checker (`exp12`/`exp19`) AND our machine-checked zero-axiom Lean 4.36.0 certificate (`ScheduleCert.lean`, `0` axioms, exact port of Kaarelson's `L149_Core.lean` with `LN2U = 6931471808/10^10`, `RHOU = 707106781187/10^12`, `CC = 2^18 - 5`, `stepB`, `chainB`, `top_ok`, `top_min`, outward 12-digit rounding, $E_n c_1^{\text{eff}} \cdot 5 \le 0.2999$, $\zeta_{\text{top}} = 2^{-20}$), `exp19` Part 1 feeds the dependency-preserving shared-domain `c1_eff` (including Erdős–Odlyzko $Y = X_0(\log X_0)^2$ modulus margin, peak-node block bounds, and `C_cmp`) directly into `L149_Core` AND strictly asserts `c1_eff_cert <= c1_lean_cap` (so `ScheduleCert.lean` certifies every manifest-derived `c1_eff` by monotonicity!):

| Construction / Schedule | Shared-Domain $c_1^{\text{eff}}$ (`exp19`) | Lean Cap (`ScheduleCert.lean`) | $D_{\text{eff}}$ | Levels $\ell$ | $x_\ell$ | $s_{\text{top}}$ | Certified $\log_2 L \ge$ | vs. Kaarelson | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **Kaarelson `V8x` Paper (`schedQPaper`)** | — | `89.0104` | 4 | 18 | `15,728,490` | 64 | **`62,914,220`** | `1.00x` | Zero-axiom Lean 4 + bit-for-bit `L173` match |
| **Kaarelson `V8x` Free (`schedQFree`, R1)** | — | `89.0104` | 4 | 18 | `10,929,394` | 63 | **`43,717,832`** | `1.00x` | Zero-axiom Lean 4 + bit-for-bit `L173` match |
| **GenPrime SubGrid $S_3$ (All $A,B$, Paper)** | **`57.280232`** | `57.285728` | 2 | 17 | `7,864,176` | 63 | **`15,728,530`** | `4.00x` vs Paper | Shared-domain (`gP*/U=2.12291`) + Zero-axiom Lean 4 |
| **GenPrime SubGrid $S_3$ (All $A,B$, Free, R1)** | **`57.280232`** | `57.285728` | 2 | 16 | `3,560,676` | 62 | **`7,121,528`** | `6.14x` vs Free | Shared-domain (`gP*/U=2.12291`) + Zero-axiom Lean 4 |
| **GenPrime SubGrid $S_3$ ($A=0$, Free, R1)** | — | `52.9653` | 2 | 16 | `3,164,118` | 62 | **`6,328,412`** | `6.91x` vs Free | Exact `chainB`+`top_ok` (`exp12`) |
| **Folded $S_3$ (All $A,B$, Paper)** | — | `24.1624` | 2 | 15 | `1,965,948` | 61 | **`3,932,070`** | `16.00x` vs Paper | Exact `chainB`+`top_ok` (`exp12`) |
| **Folded $S_3$ ($A=0$, Paper)** | **`23.200092`** | `23.202320` | 2 | 14 | `982,914` | 60 | **`1,966,000`** | **`32.00x` vs Paper** | Shared-domain (`gP*/U=2.06897`) + Zero-axiom Lean 4 |
| **Folded $S_3$ ($A=0$, Free, R1)** | **`23.200092`** | `23.202320` | 2 | 14 | `708,944` | 59 | **`1,418,058`** | **`30.83x` vs Free** | Shared-domain (`gP*/U=2.06897`) + Zero-axiom Lean 4 |

*(Every shared-domain manifest `c1_eff` strictly satisfies 100% operand co-location, `c1_eff <= c1_lean_cap`, `held/deg < 1`, `g*P*/U <= 2.123 <= 7/3`, and `E_n * c1_eff * 5 <= 0.2999`; finite thresholds remain conditional on the uncomputed Erdős–Odlyzko finite prime-existence constant in §5.2.)*

---

## 7. Full-PDF Composition Analysis, Oriented Signed-$S_3$, and Complete 1-Helper 4-Quadratic-Residual Stage II Interface with Liu–Zhang–Ren (`ePrint 2026/3020`, `exp17`, `exp19`, `exp22`)

**Provenance & Scope:** Analysis of an inspected 25-page PDF copy of Liu–Zhang–Ren, *A Deterministic Subexponential-time Algorithm for the Discrete Logarithm Problem*, `ePrint 2026/3020` (internal date Nov. 23, 2026; SHA256 `a3dce4f9939394d74dc1b273408d09c3e47586bb0a80fb0264a0d5a990fc1023`). The official landing page lists receipt Nov. 24 and revision Nov. 28; byte identity with the Nov. 28 revision has not been established. This analysis evaluates exact **interface composition** with our $S_3$-tree and Paper 2 contraction engine; it does **not** independently validate LZR's full $2^{O(b/\sqrt{\log\log b})}$ theorem or Lean formalization.

1. **Signed Factor-Base Interface & Stage I Preservation (Parsimonious Moment Boundary):**
   In LZR §3.1–3.2, each deterministic affine-hash factor base $F_i = \{(x,y) \ne \mathcal{O} : h_{i, y \bmod 2}(x) < T\}$ uses independent seeds per $y$-parity and is **not closed under negation** (`P -> -P`). Stage I's conditional-expectation potential $\Phi(S) = (N C_S + 64(W_S - \mu)^2)/\mu^2$ requires exact unweighted moments $(W_S, C_S)$, so **Stage I retains LZR's parsimonious Lemma 2.5 addition chains** (or the complete parsimonious oriented hybrid below).
2. **Universal Admissible $2m$-Term Coverage (Single-Target $x$-Only Route, `exp17`):**
   Post-Stage-I symmetrization $F_i^+ := F_i \cup (-F_i)$ (`+1` address bit `idx_i^+`) plus the Cauchy–Schwarz moment-deletion bound $|D_{\text{adm}}| > \frac{7}{8}(1-\eta)^2 N > N/2$ ($\eta = e(m-1)/f_{\min} < 1 - 2/\sqrt{7}$) gives universal $2m$-term admissible coverage $D_{\text{adm}} + D_{\text{adm}} = H \setminus \{\mathcal{O}\}$ on the original curve (verified `126/126` on $E_1/\mathbb{F}_{131}$ and `138/138` on $E_2/\mathbb{F}_{163}$, preserving $A = 0$ with zero curve dilation!).
3. **Resolved Stage II Interface — Oriented Signed-$S_3$ Internal Ordinates & Parsimonious Disjoint-Branch Hybrid (`exp19` Parts 2–3):**
   *(Resolving the Stage II sign-coupling obstruction identified in `exp17`, using classical Brier–Joye / IETF Appendix C.1 ordinate recovery applied to the $S_3$ counting network:)*
   - For any affine non-2-torsion parent $W = (w, t)$ ($t \ne 0$) and child $x$-coordinates $u, v$ satisfying $S_3(u, v, w) = 0$, define $M := uv - w(u + v) - 2w^2 - A$ (note: **$M = d - 2 q_w$ is a free linear combination** of our existing 2-ID constant-anchor variables $d$ and $q_w = w^2$!). Since $S_3(u, v, w) = M^2 - 4f(w)(u + v + w)$ in $\mathbb{Z}[A, B, u, v, w]$ and $t^2 = f(w)$, the unique ordered affine children $U + V = W$ satisfy the division-free polynomial constraints
     $$2 t Y_U = M(u - w) - 2 f(w), \qquad 2 t Y_V = M(v - w) - 2 f(w),$$
     handling equal child coordinates $u = v$ (doublings), leaf $E[2]$, shared $u = w$, and triple-$x$ 3-torsion uniformly with zero division by $u - v$!
   - **Full-witness bijection:** Anchored at a signed root $R \notin E[2]$, full admissible $x$-witnesses $(x_1, \dots, x_q; z_1, \dots, z_{q-2})$ are in **1-to-1 bijection** with ordered oriented admissible leaf tuples summing to $R$ (earlier leaf-$x$ multiplicity counts distinct oriented tuples, not duplicate copies of one tuple), and recovering all leaf signs post-search takes $O(m)$ field multiplications + **one** Montgomery batch inversion (no exponential $2^{2m}$ sign enumeration!).
   - **Complete Stage II hybrid network (`exp19` Part 3):** Adding canonical internal `(is_inf, is_2tor)` flags and using the oriented $S_3$ + ordinate constraints on regular merges and LZR's complete parsimonious group-law gadget on disjoint exceptional merges (or enumerating $\le 5^{2m-2} = b^{o(1)}$ disjoint exception patterns) reproduces **100% of all-relations counts AND sign-sensitive LZR Stage II weighted sums** on **asymmetric (non-sign-closed!) LZR affine-hash bases** — ZERO symmetrization needed! Verified exhaustively in `exp19`: `974/974` local witnesses across 5 curve classes, `50/50` $O(m)$ batch sign recoveries, full-affine $p=7$ (`1,595` tuples, leaf-$x$ mult `3` vs full-witness mult `1`), $E_1/\mathbb{F}_{131}$ (`1,231` tuples, `9` exceptional), and $E_2/\mathbb{F}_{163}$ (`1,272` tuples, `4` exceptional).
4. **Honest LZR Affine-Address Substitution & Signed-$S_3$ Core Wire Count (`exp19` Part 4):**
   *(Correcting `exp17`'s short-$x_i$ error: in LZR, $h_i = \alpha_{i, y_i \bmod 2} x_i + \beta_{i, y_i \bmod 2} \bmod p$ is short, while $x_i$ itself is a **full $b$-bit** residue!)*
   With full $b$-bit $x_i$ and the parity-switched affine-hash identity $h_i = (\alpha_{i,0} + b_i \Delta\alpha_i) x_i + (\beta_{i,0} + b_i \Delta\beta_i) \bmod p$ ($b_i = Y_i \bmod 2$ degree $0$ in $\xi$, so the identity stays degree $< 2N$), plus $M = d - 2 q_w$ linearly free and two degree-$< 2N$ ordinate equations per merge, the regular-merge signed-$S_3$ core wire count for a $2m$-leaf sum is $U_{\text{signed}} \approx 60(2m)b$ (Folded) / $176(2m)b$ (General) (at $m = 5, 2m = 10$: `532 b` Folded / `1,560 b` General). *(Claim scope: LZR Lemma 2.5 states $O(b)$ edges asymptotically without a published concrete constant; accordingly, we make **no** numerical lower-bound claim against LZR and compare only explicit compiled upper bounds under the same complete group-law interface in item 5 below.)*
5. **Complete 1-Helper, 4-Quadratic-Residual EC Merge Compiled for Actual $q = 4m$-Slot LZR Stage II (`exp22`, Parts 1–3):**
   *(Replacing the hybrid exceptional-case fallback in item 3 with a single uniform complete merge interface handling regular additions, doublings, affine 2-torsion parents, cancellations to $\mathcal{O}$, copies of $\mathcal{O}$, and $\mathcal{O} + \mathcal{O}$ with **zero** $E[2]_x$ exclusions and **zero** off-curve leaks — simplifying the complete group law to **1 unique scalar helper $h$** and **4 quadratic degree-$< 2N$ residuals** per merge!)*
   - **Canonical 1-helper affine regular merge:** For affine inputs $U = (u, a)$, $V = (v, b)$ and affine output $W = (w, t) \in E(\mathbb{F}_p)$ with $U + V = W$ on $E/\mathbb{F}_p : y^2 = x^3 + Ax + B$, introduce one scalar helper $h \in \mathbb{F}_p$ (the slope of the line through $U, V, -W$, unique in $\mathbb{F}_p$ for every valid affine sum $U + V = W$):
     $$R_1^{\text{reg}} = h^2 - (u + v + w), \qquad R_2^{\text{reg}} = 2 t h - \bigl(u v - w(u + v) - 2 w^2 - A\bigr),$$
     $$R_3^{\text{reg}} = (a + t) - h(u - w), \qquad R_4^{\text{reg}} = (b + t) - h(v - w).$$
     *(Why $R_1^{\text{reg}}, \dots, R_4^{\text{reg}}$ guarantee off-curve soundness AND affine 2-torsion parents $W = (w, 0) \in E[2]$ without explicit curve equations on internal nodes: whenever $W = (w, t) \in E(\mathbb{F}_p)$, $(R_1^{\text{reg}}, R_2^{\text{reg}}) = (0, 0)$ yields the exact polynomial identity $f(X) - (h(X - w) - t)^2 = (X - u)(X - v)(X - w)$, so $(R_3^{\text{reg}}, R_4^{\text{reg}}) = (0, 0)$ immediately forces $a^2 = f(u)$, $b^2 = f(v)$, and $U + V = W$ — including at doublings $u = v$ and at affine 2-torsion parents $t = 0$, with unique $h$ since any ambiguity would force a repeated root of $f$ and violate nonsingularity!)*
   - **Degree-0 flag multiplexing across all 7 branch types:** Assign each node $v$ a canonical 1-bit infinity flag $f_v \in \{0, 1\}$ ($f_v = 1 \iff P_v = \mathcal{O}$, with canonical zero coordinates $(0, 0)$ enforced locally per node). From $(u_{\inf}, v_{\inf}, w_{\inf})$ derive 5 mutually disjoint degree-0 branch indicators: `e_reg` $= (1-u_{\inf})(1-v_{\inf})(1-w_{\inf})$, `e_can` $= (1-u_{\inf})(1-v_{\inf})w_{\inf}$, `e_cpU` $= u_{\inf}(1-v_{\inf})$, `e_cpV` $= (1-u_{\inf})v_{\inf}$, and `e_both` $= u_{\inf} v_{\inf}$ (summing to $1$). Multiplexing all 5 branches into the **exact same 4 degree-$< 2N$ quadratic slots** ($R_1, \dots, R_4$) gives:
     - on `e_can` ($U + V = \mathcal{O}$): reusing $h = u^2$ yields $(h - u^2,\; a^2 - u h - A u - B,\; u - v,\; a + b) = 0$, enforcing **both $U \in E(\mathbb{F}_p)$ and $V = -U$** directly inside the merge even below an infinity parent $W = \mathcal{O}$;
     - on `e_cpU`, `e_cpV`, `e_both`: enforcing $h = 0$, coordinate copy $(v - w, b - t)$ or $(u - w, a - t)$, and infinity-flag consistency (`v_inf - w_inf`, `u_inf - w_inf`, or `1 - w_inf`) inside $R_4$ kills all 3 illegal flag combinations automatically.
   - **Exhaustive soundness & executable Folded-NTT verification (`exp22` Parts 1–2):**
     - Checked **`265,840` unrestricted triples** (including all off-curve points in $\mathbb{F}_p^2 \cup \{\mathcal{O}\}$ against every valid parent $W \in E(\mathbb{F}_p)$) across 5 curve classes (`odd_A0_p7`, `odd_Aneq0_p5`, `1root_E2_p7`, `fullE2_A0_p7`, `fullE2_Ane_p11`): **`570/570`** valid additions accepted (including **`80`** affine 2-torsion parents and **`52`** infinity parents), **`0`** off-curve leaks, **`100%`** unique helper $h$; below-infinity tree check on $E/\mathbb{F}_7$: `12/12` exact inverse pairs accepted, `0` off-curve leaks.
     - Executable Folded-NTT check on Crandall $p = 2^8 - 5 = 251$ ($N = 4, d = 2, q = 89261, B = 173$): all 7 branch types (regular, doubling, affine 2-torsion $W$, cancellation-to-$\mathcal{O}$, copy-$\mathcal{O}$, $\mathcal{O}+\mathcal{O}$) ACCEPTED, and **`100%`** of carry, off-curve, and flag corruptions REJECTED.
   - **Formula-level core wire manifest for actual Stage II $q = 4m$ (`exp22` Part 3) & dedicated lookup boundary accounting (`exp27` Part 1):**
     Using full `1.0` domains for every field wire (zero co-location hazards): symbolic core sends are **`11q - 9` Folded** (`(44q - 36)b` asymptotic) and **`16q - 13` General** (`(128q - 104)b` asymptotic). At concrete $L = 2^{30}$ ($N \cdot d = L$, $m = 5, q = 20$), core manifest estimates give Folded `211` sends + `C_ctrl = 268` $\implies$ `U/L = 867.19` (`held/deg = 0.456`, `g*P*/U = 2.00000 <= 7/3`) and General `307` sends + `C_ctrl = 268` $\implies$ `U/L = 2490.10` (`held/deg = 0.313`, `g*P*/U = 2.00000 <= 7/3`). *(Scope note after external audit of `5ee6a72`: `exp22`'s manifest reports formula-level core wire counts without instantiating the full physical $4m$-slot graph or dedicated lookup ports; under LZR's subdivision convention, the dedicated lookup boundary $\beta = 4mk$ bits adds $+2\beta$ full-graph edges, and no uncompiled reference-chain speedup ratio is claimed.)*
   - **Frozen global inverse-NTT merge verifier (with proved no-wrap guard) & exact field-transition toy scalar-recovery semantic reference (`exp27`, Parts 1–2):**
     *(Closing the two canonical-guard omissions detected on `exp22`'s nested NTT fixture — `(inf=1, 17, 18)` and `h = 251` — and adding the exact integer no-wrap constructor precondition $q > 2H$ plus distinctness of all $N$ roots after external probing caught a small-$q$ `p=7, q=31` false-acceptance parameter set.)*
     - **Global inverse-NTT verifier & proved no-wrap parameter guard (`exp27` Part 1):** With $B = 2^d$, $C = (1 + c_{\mathrm{cr}}(N-1))(B-1)^2$, $E = \max(C + 3(B-1),\; 7C + |A_{\mathrm{ec}}|,\; 2(B-1) + 2C,\; 2C + |A_{\mathrm{ec}}|(B-1) + |B_{\mathrm{ec}}|,\; 1)$, and $H = E + \max(B + c_{\mathrm{cr}}, B + 1) B_{\mathrm{car}}$, enforcing prime $q > 2H$ and $N$ distinct roots guarantees that vanishing at all $N$ transform points implies exact integer polynomial vanishing modulo $\xi^N - c_{\mathrm{cr}}$, hence unique integer cyclic carries ($\det = \pm p$) and injective carry-offset encoding (`p = 251`: $H = 35{,}568, q = 89{,}261 > 2H$; `p = 31`: $H = 2{,}435, q = 4{,}871 = 2H + 1$; small-$q$ parameter sets `p=7, q=31` and uncertified `p=31, q=2011` are rejected at construction). The verifier reconstructs full words from FA slice messages and enforces canonical range `< p` (rejecting `h = 251`), canonical infinity zeroing (rejecting `(inf=1, 17, 18)`), copy-branch `h = 0`, message `< q`, and global control-bit equality (`32/32` slices / `1,350/1,350` checks on cyclic $N = 8/\mathbb{F}_{97}$, and `7/7` canonical branch types + adversarial aliases on Crandall $p = 251$). *(Scope boundary — DEFERRED: `verify_merge_port_graph` reconstructs whole $N$-limb words centrally rather than instantiating separately evaluable local FA entries with cross-slice comparison-state, broadcast, and lookup boundary ports; e.g., on `p = 251`, word `251` matches canonical `51` on slice 0 and `200` on slice 1, so a local realization requires explicit cross-slice comparison ports. This physical local compiler is explicitly deferred.)*
     - **Frozen toy semantic scalar-recovery reference (`exp27` Part 2):** On the fixed contract curve $E/\mathbb{F}_{31}: y^2 = x^3 + 3$ ($|E| = 43$ prime, $m = 2, q = 8$ slots, asymmetric bases of sizes `4` and `6`, truncated series mod $(2^{P_0}, z^{19})$, Newton filter $Q(d) = \prod_{j=-4}^{4}(d-1-43j)^2$), compiled all `1,849/1,849` unique canonical 4-residual merge transitions (`43` group states, `79,507` field-predicate checks during table compilation, zero `ec_add` inside contracted merges), matched **all `57/57` individual generalized-binomial coefficients** + prefix partition bit-for-bit against a single independent `331,776`-tuple literal pass, verified exact $X|Y$ boundary-flattening rank $= 43 = n$, learned `8/10` independent congruences in `401` calls, verified all `56` merges of all 8 recovered witnesses through the certified Crandall `p = 31, q = 4871` global inverse-NTT verifier, and recovered **all `43/43` scalars** (`[k]G == T`, zero hidden scalar/log table) in `1,100` calls with complete backend accounting (`79,507` compile checks, `752,543` partner-table scans, `961` coord pairs, `72,434` subtree merges, `3,869` root pairs, `60,806` decomp merges). **Workstream 1 is frozen at this audited semantic reference.**
6. **Paper 2 $w = 4$ Cauchy–Schur LDU Compatibility with LZR Section 5 (`exp17` Part 3):**
   Replacing OpenAI's $w = 1$ Cauchy–Hermite engine inside LZR §5's terminal-preserving partial contraction by Paper 2's SNF-optimal $w = 4$ Cauchy–Schur LDU preserves boundary-balance potential $\Psi$, immutable creation precision $\varpi_{\text{create}}$, child-edge conservation $2M$, boundary conservation $\beta_c$, and Lemma 5.3(iii) on-demand boundary-entry evaluation cost $\operatorname{poly}(S + L) \cdot 2^{O(b/m)}$, while cutting the mode-count exponent by $1/2$ vs. OpenAI ($w = 1$) and $1/\sqrt{2}$ vs. Vandebroek ($w = 2$).

---

## 8. Non-Anomalous Witness-Discovery Addendum & Reproduction Commands

On three non-anomalous curves ($\operatorname{trace} \ne 1$) with complete bounded-witness factor-base ideals ($|\mathrm{FB}_x| = 3$, 8 unknown targets per curve: 4 decomposable, 4 non-decomposable) and separated stages (GB computation, root extraction, EC sign lifting):
- `E1/GF(127)` ($y^2 = x^3 + 2$, $|E| = 108$, $\text{trace} = +20$, $A = 0$): `FGHR_Sym_S3` `3,458 ms` $\le$ `Std_S3` `3,538 ms` < `2ID_S3` `4,606 ms` (`8/8` ideal & lift match).
- `E2/GF(131)` ($y^2 = x^3 + 2x + 11$, $|E| = 127$ prime, $\text{trace} = +5$, $A \ne 0$): `FGHR_Sym_S3` `3,352 ms` $\approx$ `Std_S3` `3,352 ms` < `2ID_S3` `4,370 ms` (`8/8` ideal & lift match).
- `E3/GF(1009)` ($y^2 = x^3 + 11$, $|E| = 967$ prime, $\text{trace} = +43$, $A = 0$): `FGHR_Sym_S3` `3,522 ms` < `Std_S3` `3,613 ms` < `2ID_S3` `4,618 ms` (`8/8` ideal & lift match).

**Reproducible Commands (from snapshot directory):**
```bash
python3 scripts/exp12_exact_schedule_validation_and_reduction_checks.py
python3 scripts/exp16_physical_29send_network_cert.py
python3 scripts/exp17_lzr_s3_composition_and_partial_contraction.py
python3 scripts/exp19_signed_s3_and_shared_domain_cert.py
python3 scripts/exp22_complete_4m_quadratic_merge_manifest.py
python3 scripts/exp27_inverse_ntt_port_graph_and_scalar_recovery.py
lean ScheduleCert.lean
```
