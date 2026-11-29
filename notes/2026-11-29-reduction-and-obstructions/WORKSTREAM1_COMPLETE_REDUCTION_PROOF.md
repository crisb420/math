# Workstream 1: Complete Conventional Reduction Proof for SubGrid & Folded $S_3$-Tree Decomposition Networks

**Epistemic Tag:** Conventional mathematical proof + certified exact-rational schedule arithmetic + finite-instance numerical verification (`exp4`, `exp7`, `exp9`, `exp10`, `exp12`). Not yet formalized in Lean 4.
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

### 5.1 Polynomial Identities and Uniqueness of Auxiliary Variables
For $m = 5$ leaves ($x_1, \dots, x_5$ of $L/5$ bits, $z_1, z_2, z_3 \in \mathbb{F}_p \setminus E[2]_x$, public anchor $R = (x_R, y_R)$):
1. **Universal 2-Identity Constant-Anchor Identity (exact in $\mathbb{Z}[u, v, z, A, B]$):**
   Setting $d := uv - z(u + v) - A$,
   $$S_3(u, v, z) \equiv d^2 - 4z^2 d - 4(z^3 + Az + B)(u + v) - 4z(Az + B).$$
   At the root $z = x_R$ ($f(x_R) = y_R^2$), $C_1 = 4x_R^2$, $C_2 = 4y_R^2$, $C_0 = 4x_R(A x_R + B)$ are public constants, reducing $S_3(z_2, z_3, x_R) = 0$ to **2 quadratic congruences** (`d4 = z2*z3 - x_R*(z2+z3) - A mod p` and `d4^2 - C1*d4 - C2*(z2+z3) - C0 = 0 mod p`).
2. **Unique witnessing:** Every helper variable (`p12 = x1*x2`, `w12 = (x1-x2)*z1 mod p`, `b12` or `t12`, `q5 = x5^2`, `f5 = x5*q5 + A*x5 + B mod p`, `d3`, `d4`) is enforced to lie in $[0, p)$ (or exact integer range for `p12, t12, q5`), so each is **uniquely determined** by $(x_1, \dots, x_5, z_1, z_2, z_3)$.
   - **General primes (SubGrid NTT):** Each modular identity $E(\xi) - q(\xi) p(\xi) = (\xi - 2^d) \gamma(\xi)$ has unique $q \in \mathbb{Z}$ (since the output variable is constrained to $[0, p)$) and unique carry $\gamma(\xi)$ (since $\xi - 2^d$ is a non-zero-divisor in $\mathbb{Z}[\xi]$).
   - **Folded Cyclic-Carry NTT ($p = 2^L - c$ with $N \mid L$, or Cyclotomic-Solinas $p = 2^L - 2^{L/2} + 1$ with $N \mid L/2$):** Reducing $E(\xi)$ modulo $\xi^N - c$ (or $\xi^N - \xi^{N/2} + 1$) eliminates all explicit quotients $q$; the cyclic carry system $M_{\text{car}} \gamma = \widetilde{E}$ has exact determinant $\det(M_{\text{car}}) = \pm p \ne 0$, so a unique bounded integer carry vector $\gamma \in [-B_{\text{car}}, B_{\text{car}}]^N$ exists iff $E(2^d) \equiv 0 \pmod p$ (proved & verified in `exp4`, `exp5`, `exp9`).

### 5.2 Small-Prime Modulus Density & Zero-Factorization Root Sampling (Erdős–Odlyzko 1979)
Choose $N = 2^r$ near $L / (\log_2 L)^2$ (with $N \mid L$ for Folded Crandall, $N \mid (L/2)$ for Cyclotomic-Solinas) and limb width $d = \lceil L / N \rceil = \Theta((\log_2 L)^2)$. Let $T = 2N$ (General SubGrid) or $T = N$ (Folded), with $T = A_1 A_2$, $A_1 = A_2 = \sqrt{T}$ (taking $T$ an even power of 2).
- The required transform modulus lower bound is $X_0 := 2 H_{\max} = \operatorname{poly}(N) \cdot 2^{2d} = 2^{2d + O(\log L)}$.
- We seek a prime $q \in [X_0, 2 X_0]$ with $q \equiv 1 \pmod M$, where $M = 2N = 2^{r+1}$ (General SubGrid) or $M = 3N = 3 \cdot 2^r$ (Cyclotomic-Solinas $2^L - 2^{L/2} + 1$, where $\xi^N - \xi^{N/2} + 1 = \Phi_6(\xi^{N/2}) \mid (\xi^{3N} - 1)$).
- **Asymptotic prime density (unconditional, zero GRH):** By **Erdős–Odlyzko (1979), *J. Number Theory* 11, Lemma 1**, for moduli $M$ supported on any fixed finite set of primes (here $\{2, 3\}$, covering both $M = 2^{r+1}$ and $M = 3 \cdot 2^r$), there exist positive effectively computable constants $c_6, c_7 > 0$ such that
  $$\pi(x; M, 1) \ge \frac{c_6 x}{M \log x} \qquad \text{for all } x \ge M^{c_7}.$$
  Since $X_0 = 2^{2d + O(\log L)} = L^{\Theta(\log L)}$ grows super-polynomially in $M = \Theta(L / (\log L)^2)$, $X_0 \ge M^{c_7}$ holds for all sufficiently large $L$, giving density $\Omega(1 / \log X_0) = \Omega(1 / (\log L)^2)$ in $[X_0, 2 X_0]$ (or dyadic intervals $[X_0, C X_0]$ where $\pi(C X_0; M, 1) - \pi(X_0; M, 1) \ge c_6' X_0 / (M \log X_0)$). Las Vegas sampling of $k$ with $q = k M + 1$ plus deterministic AKS primality verification finds $q$ with $q_b = \lceil \log_2 q \rceil = (2 + O(1/\log L)) d$ in unconditional expected $\operatorname{poly}(\log L)$ time (**zero GRH**). *(General Crandall $p = 2^L - c$ with $c > 1$ requires $\xi^N - c$ to split mod $q$, which asymptotically relies on effective Chebotarev / GRH or is checked directly for fixed $p$.)*
- **Explicit finite-bound caveat:** Erdős–Odlyzko Lemma 1 is an effective asymptotic theorem; explicitly evaluating numerical values of $(c_6, c_7)$ at our finite crossover threshold $\log_2 L \approx 1.4 \times 10^6$ (and checking the exact upper endpoint keeping $\log_2 q$ inside the `1.0001` wire-overhead budget) is **not** performed by the schedule arithmetic checker in §6 and remains an explicit analytic input.
- **Zero-factorization NTT root sampling:** Once $q \equiv 1 \pmod M$ is found, sample uniform $a \in \mathbb{F}_q^*$ and put $\omega = a^{(q-1)/M} \bmod q$.
  - For $M = 2^{r+1}$: accept iff $\omega^{M/2} \not\equiv 1 \pmod q$ (exact order $M$; success probability $1/2$).
  - For $M = 3 \cdot 2^r$: accept iff $\omega^{M/2} \not\equiv 1 \pmod q$ and $\omega^{M/3} \not\equiv 1 \pmod q$ (exact order $M$; success probability $(1 - 1/2)(1 - 1/3) = 1/3$).
  This requires **no factorization of $q - 1$** and finishes in $O(1)$ expected trials.

### 5.3 Piggybacked 2-Bit Comparison Automata & $D_{\text{eff}} = 2$ Block Clustering
Arrange the $N$ limbs of each variable in striped 2D order $j = r_1 + A_1 r_2$ ($0 \le r_1 < A_1$, $0 \le r_2 < A_2$):
- **FA-slice node $r_1 \in [0, A_1)$** holds limbs $\{p_{r_1 + A_1 r_2} : 0 \le r_2 < A_2\}$, computes the partial inner NTT sum $S_{r_1}(k_2) \in \mathbb{F}_q$, and sends $S_{r_1}(k_2)$ ($q_b$ bits) to MID node $k_2$.
- **Piggybacked 2-bit range/comparison automata (resolving the $O(A_2)$ adjacent-block bottleneck):** For every variable requiring a comparison check (`< p`, `< B_x`, `!= r_j` for $r_j \in E[2]_x$), FA-slice $r_1$ piggybacks a **2-bit local comparison flag** (`<, =, >`) for limb $j = r_1 + A_1 r_2$ onto its existing edge to **MID node $r_2$** (`+2` bits per variable on a $q_b \approx 2(\log L)^2$-bit edge: $O(1/(\log L)^2)$ relative overhead). MID node $r_2$ locally reduces all $A_1$ contiguous limbs $\{r_1 + A_1 r_2\}$ into a single 2-bit block summary and passes **only $2 V_{\text{cmp}}$ bits** to MID node $r_2 + 1$.
- **Block Clustering (Anthropic Lemma 8(ii)):** For any even power of two $g \le 2\sqrt{T} = \Theta(L^{1/2}/\log L)$, group FA-slices into $g/2$ contiguous FA-blocks and MID nodes into $g/2$ **contiguous** MID-blocks. For any SubGrid identity of degree fraction $\alpha < 1$, pick a **strided** subset of $\lceil \alpha A_2 \rceil$ MID indices distributed uniformly across all $g/2$ MID-blocks (valid over the field $\mathbb{F}_q$ since any $A_1 \lceil \alpha A_2 \rceil \ge \alpha T$ distinct roots determine a polynomial of degree $< \alpha T$ uniquely).
- **Verified Lemma 8(ii) Bounds (`exp12` Part 2):**
  - Between FA-block $a$ and MID-block $b$: uniform cross-load $c_{a,b} \le P^*/g$.
  - Between adjacent MID-blocks $b, b+1$: only $2 V_{\text{cmp}} = O(m)$ bits ($\ll P^*/g = \Theta(m d)$).
  - Between FA-blocks: $0$ bits.
  - Held bits per cluster: $\le 0.46 \sum_{b \ne a} c_{a,b} \le P^*$ on FA-blocks and $= \sum_{b \ne a} c_{a,b} \le P^*$ on MID-blocks.
  - Total ratio: $g P^* / U \le 2.20 < 7/3$, giving **$D_{\text{eff}} = 2$** ($\log_2 L \ge 2(x_\ell + s_{\text{top}}) + \log_2 d$, with $\log_2 d \le 52$ at $\log_2 L \le 2 \times 10^7$).

### 5.4 Exact Wire Constants $c_1(5) = U / (5L)$
- **General Prime SubGrid $S_3$-Tree ($8L$ per full send, with Linear-FA $s_{12} = x_1 + x_2$ saving $0.4$ per leaf pair):**
  - All $(A, B)$: $8.0 + 2(7.2) + 8.4 + 5.0 = 35.8$ full sends $\implies U = 286.4 L$, **$c_1(5) = 57.28$**.
  - $A = 0$: $8.0 + 2(6.3) + 7.5 + 5.0 = 33.1$ full sends $\implies U = 264.8 L$, **$c_1(5) = 52.96$**.
- **Folded Cyclic-Carry $S_3$-Tree ($4L$ per folded send, zero quotients):**
  - All $(A, B)$: $8.0 + 2(6.4) + 6.4 + 3.0 = 30.2$ folded sends $\implies U = 120.8 L$, **$c_1(5) = 24.16$**.
  - $A = 0$: $8.0 + 2(6.0) + 6.0 + 3.0 = 29.0$ folded sends $\implies U = 116.0 L$, **$c_1(5) = 23.20$**.

---

## 6. Reference Schedule Validation & Certified Exact-Rational Schedules (`exp12` Part 1)

Using an exact Python `Fraction` port of Kaarelson's Lean checker `L149_Core.lean` (`LN2U = 6931471808/10^10`, `RHOU = 707106781187/10^12`, `CC = 2^18 - 5`, `stepB`, `chainB`, `top_ok`, `top_min`, outward 12-digit rounding, $E_n c_1^{\text{eff}} \cdot 5 \le 0.2999$, $\zeta_{\text{top}} = 2^{-20}$):

| Construction / Schedule | $c_1^{\text{eff}}$ | $D_{\text{eff}}$ | Levels $\ell$ | $x_\ell$ | $s_{\text{top}}$ | Certified $\log_2 L \ge$ | vs. Kaarelson | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **Kaarelson `V8x` Paper (`schedQPaper`)** | `89.0104` | 4 | 18 | `15,728,490` | 64 | **`62,914,220`** | `1.00x` | Exact bit-for-bit match to `L173_E0Quarter.lean` |
| **Kaarelson `V8x` Free (`schedQFree`, R1)** | `89.0104` | 4 | 18 | `10,929,394` | 63 | **`43,717,832`** | `1.00x` | Exact bit-for-bit match to `L173_E0Quarter.lean` |
| **GenPrime SubGrid $S_3$ (All $A,B$, Paper)** | `57.2857` | 2 | 17 | `7,864,176` | 63 | **`15,728,530`** | `4.00x` vs Paper | Exact `chainB`+`top_ok` certified, ZERO GRH/R1 |
| **GenPrime SubGrid $S_3$ (All $A,B$, Free, R1)** | `57.2857` | 2 | 16 | `3,560,676` | 62 | **`7,121,528`** | `6.14x` vs Free | Exact `chainB`+`top_ok` certified, ZERO GRH |
| **GenPrime SubGrid $S_3$ ($A=0$, Free, R1)** | `52.9653` | 2 | 16 | `3,164,118` | 62 | **`6,328,412`** | `6.91x` vs Free | Exact `chainB`+`top_ok` certified, ZERO GRH |
| **Folded $S_3$ (All $A,B$, Paper)** | `24.1624` | 2 | 15 | `1,965,948` | 61 | **`3,932,070`** | `16.00x` vs Paper | Exact `chainB`+`top_ok` certified, NO R1 |
| **Folded $S_3$ ($A=0$, Paper)** | `23.2023` | 2 | 14 | `982,914` | 60 | **`1,966,000`** | **`32.00x` vs Paper** | Exact `chainB`+`top_ok` certified, Solinas ZERO GRH / NO R1 |
| **Folded $S_3$ ($A=0$, Free, R1)** | `23.2023` | 2 | 14 | `708,944` | 59 | **`1,418,058`** | **`30.83x` vs Free** | Exact `chainB`+`top_ok` certified, Solinas ZERO GRH |

*(Conservative `1.0001` multiplier on $c_1$ covers actual finite-$L$ overhead $\le 4.5 \times 10^{-6}$ by $>20\times$, and additive `+52` bits covers $\log_2 d \le 49$.)*

---

## 7. Comparison with Liu–Zhang–Ren (`ePrint 2026/3020`, Nov. 24 / rev. Nov. 28, 2026)

**Status:** Abstract & public-record comparison ONLY (`https://eprint.iacr.org/2026/3020.pdf` returned a Cloudflare anti-bot challenge; full PDF proof and Lean claims have **not** been inspected or validated).

- **Advertised ingredients of `2026/3020`:** Assuming OpenAI's Oct. 2026 Cauchy–Hermite BTN contraction, Liu–Zhang–Ren claim a deterministic worst-case $2^{O(b/\sqrt{\log\log b})}$ algorithm for DLP in $\mathbb{F}_p^*$ and prime-order $E(\mathbb{F}_p)$ using: (i) deterministic conditional-expectation construction of small affine-interval factor bases whose $h$-fold sumsets cover the group, and (ii) terminal-preserving partial contraction compressing the low-degree arithmetic core onto boundary wires before exact digitwise contraction.
- **Concrete comparison points (pending full PDF inspection):**
  1. *Factor-base coverage:* If valid, a deterministic affine-interval covering factor base would eliminate Kaarelson's randomized dilation over $E_u$ ($u \in \mathbb{F}_p^*$) and the fixed-model $u=1$ open problem; whether it preserves $A = 0$ and our Sharp Twist-Locking $S_3$-tree admissibility requires inspecting the full PDF.
  2. *Partial contraction + sparse encoding:* Our Paper 2 SNF-optimal Cauchy–Schur contraction ($C_0 \le 20.189$, flat plateau $\delta \le 1/2$) directly improves the OpenAI contraction backbone assumed by `2026/3020`. Whether `2026/3020`'s terminal-preserving partial contraction composes with our 2-layer SubGrid/Folded $S_3$-tree (and what it charges for boundary-tensor entries) remains **OPEN** until the full PDF is inspected.

---

## 8. Non-Anomalous Witness-Discovery Addendum & Reproduction Commands

On three non-anomalous curves ($\operatorname{trace} \ne 1$) with complete bounded-witness factor-base ideals ($|\mathrm{FB}_x| = 3$, 8 unknown targets per curve: 4 decomposable, 4 non-decomposable) and separated stages (GB computation, root extraction, EC sign lifting):
- `E1/GF(127)` ($y^2 = x^3 + 2$, $|E| = 108$, $\text{trace} = +20$, $A = 0$): `FGHR_Sym_S3` `3,458 ms` $\le$ `Std_S3` `3,538 ms` < `2ID_S3` `4,606 ms` (`8/8` ideal & lift match).
- `E2/GF(131)` ($y^2 = x^3 + 2x + 11$, $|E| = 127$ prime, $\text{trace} = +5$, $A \ne 0$): `FGHR_Sym_S3` `3,352 ms` $\approx$ `Std_S3` `3,352 ms` < `2ID_S3` `4,370 ms` (`8/8` ideal & lift match).
- `E3/GF(1009)` ($y^2 = x^3 + 11$, $|E| = 967$ prime, $\text{trace} = +43$, $A = 0$): `FGHR_Sym_S3` `3,522 ms` < `Std_S3` `3,613 ms` < `2ID_S3` `4,618 ms` (`8/8` ideal & lift match).

**Reproducible Command:**
```bash
python3 \
  scripts/exp12_exact_schedule_validation_and_reduction_checks.py
```
