# Workstream 3: Fixed-Box Membership Complexity on Elliptic Curves (Theorems W3.15–W3.23)

This note supplies complete, self-contained, fully quantified theorem statements and conventional mathematical proofs for Workstream 3 — analyzing the complexity of fixed-box membership $B_S(P) = \mathbf{1}[P \in S]$ on smooth prime-order elliptic curves $E/\mathbb{F}_p$ across batch query algorithms, divisor-valuation oracles, multiplicative Fourier analysis, low-depth arithmetic circuits, affine-edge algebraic branching programs, adaptive rational-equality trees, higher-power multiplicative character decision trees, arbitrary-exponent power readouts via Kummer covers, unbounded-fan-in constant-depth arithmetic DAGs with reuse, and rational formulas.

All theorems below are paired with exact verification scripts (`exp37`–`exp40`) using only exact integer/rational/finite-field arithmetic and outward-rounded characteristic-zero Machin–Taylor enclosures. Every model boundary and negative control is stated explicitly: none of the lower bounds here is an unconditional lower bound for unrestricted arithmetic circuits with arbitrary nested powers on unrelated bases, and none of the query-only upper bounds implies a sub-$\sqrt{n}$ uniform algorithm when preprocessing is charged to a single instance.

---

## 1. Standing Curve, Box, and Cost Conventions

Let $p > 9$ be prime, let $E/\mathbb{F}_p : y^2 = x^3 + ax + b$ ($4a^3 + 27b^2 \not\equiv 0 \pmod p$) be a smooth elliptic curve whose **full** rational group $E(\mathbb{F}_p) = \langle G \rangle$ has odd prime order $n$. By Hasse's bound, $|n - (p + 1)| \le 2\sqrt{p}$, so $n > (p - 1)/2$ for all $p > 9$; since $n$ is an odd prime and $p - 1$ is even, $\gcd(n, p - 1) = 1$ automatically.

A **two-dimensional scalar box** of radius $A \in \mathbb{Z}_{\ge 0}$ and stride $\lambda \in \mathbb{Z}/n\mathbb{Z}$ is the sign-closed subset
$$S = S_{A, \lambda} \;:=\; \bigl\{[i + \lambda j] G \;:\; -A \le i, j \le A\bigr\} \;\subseteq\; E(\mathbb{F}_p), \qquad L_0 := 2A + 1, \qquad s := |S|,$$
counting each group element once (collisions $i + \lambda j \equiv i' + \lambda j' \pmod n$ are permitted). For asymptotic statements with fixed constants $0 < \delta \le 1/2$ and $K > 0$, a box $S$ is **$(\delta, K)$-balanced** if
$$\delta n \;\le\; s \;\le\; (1 - \delta) n \qquad \text{and} \qquad L_0^2 \;\le\; K n.$$
For any subset $S \subseteq E(\mathbb{F}_p)$, define its **maximal nontrivial group-Fourier coefficient**
$$M(S) \;:=\; \max_{\psi \in \widehat{E(\mathbb{F}_p)} \setminus \{1\}} \left|\sum_{P \in S} \psi(P)\right|.$$
Throughout, query complexities count oracle queries unless preprocessing, table storage, or arithmetic operations are explicitly charged.

---

## 2. Theorem W3.15 — Multi-Target Batch Membership (Positive Algorithmic Capability)

Let $E(\mathbb{F}_p) = \langle G \rangle$ have order $n$ and let $S = S_{A, \lambda}$ be a box with $L_0 = 2A + 1 = O(\sqrt{n})$.

1. *(Arbitrary $B$-Target Batch):* Given $B \ge 1$ target points $T_1, \dots, T_B \in E(\mathbb{F}_p)$, all $B$ membership bits $\mathbf{1}[T_r \in S]$ can be decided jointly in
   $$O\!\left(B + \sqrt{n \min(B, n)}\right)$$
   group operations and hash lookups (equivalently $O(\sqrt{B n})$ whenever $B \le n$; for $B > n$, writing $B$ output bits already requires $\Omega(B)$).
   *Proof:* Deduplicate the $B$ targets into $B' \le \min(B, n)$ distinct points in $O(B)$ hash lookups. Partition the first coordinate interval $[-A, A]$ into blocks of width $w = \lceil \sqrt{n / B'} \rceil \ge 1$ (using $O(L_0 / w) = O(\sqrt{B'})$ giant steps along $G$ and $L_0$ steps along $\lambda G$, or equivalently balancing the baby table of size $L_0 w$ against $B' \cdot (L_0 / w)$ probes): specifically, build a table of size $\Theta(\sqrt{n B'})$ storing $[i_0 + \lambda j]G$ for a subgrid of step $w = \lceil L_0 / \sqrt{B'} \rceil$ in one coordinate (total build cost $O(L_0 \cdot (L_0 / w)) = O(\sqrt{n B'})$), and probe each of the $B'$ distinct targets across the $w$ offsets (total probe cost $O(B' w) = O(\sqrt{n B'})$). Adding the $O(B)$ input/output pass gives $O(B + \sqrt{n \min(B, n)})$. $\square$
2. *(Arithmetic-Progression Batch):* If the $B$ targets form an axis-aligned arithmetic progression $T_r = T_0 + r \Delta$ with $\Delta \in \{\pm G, \pm \lambda G\}$ ($0 \le r < B$), the difference-array shift along the aligned box coordinate (`exp37`) decides all $B$ targets in $O(B + \sqrt{n})$ total group and hash operations. For an **arbitrary** stride $\Delta \in E(\mathbb{F}_p)$, two standard BSGS runs recover $\log_G T_0$ and $\log_G \Delta$ in $O(\sqrt{n})$ group/hash operations and storage, after which Euclidean floor-sum arithmetic decides all $B$ scalar box inequalities in $O(B \log n)$ integer operations (still yielding no single-target sub-$\sqrt{n}$ discrete-log speedup).

*Scope:* Batching accelerates genuinely multi-target workloads; sequential adaptive queries whose next target depends on the previous answer cannot be pre-batched.

---

## 3. Theorem W3.17 — Exact $n - 2$ Optimality of the Green-Valuation Oracle (`exp39` Part 2)

Let $H = \langle G \rangle \subseteq E(\mathbb{F}_p)$ have odd prime order $n$, and fix nonzero residues $u, v \in (\mathbb{Z}/n\mathbb{Z})^\times$. Consider functions $f \in \mathbb{F}_p(E)^\times$ whose principal divisor is supported on $H$, writing $v_f(z) := \operatorname{ord}_{[z]G}(f)$ (so $\sum_{z \in \mathbb{Z}/n\mathbb{Z}} v_f(z) = 0$ and $\sum_{z \in \mathbb{Z}/n\mathbb{Z}} z\, v_f(z) \equiv 0 \pmod n$). Suppose the only permitted oracle query at any site $z \in \mathbb{Z}/n\mathbb{Z}$ returns the mixed second difference
$$(\Delta v_f)(z) \;:=\; v_f(z) - v_f(z - u) - v_f(z - v) + v_f(z - u - v).$$

**Theorem (Exact $n - 2$ Query Complexity).** *Recovering $v_f(0)$ for every principal divisor $f$ supported on $H$ requires **exactly $n - 2$** deterministic adaptive oracle queries in the worst case.*

*Proof.*
1. *(Exact Integer Green Kernel and Reflection Symmetry):* Over $\mathbb{Q}$, the Fourier multiplier of $\Delta$ at frequency $j \not\equiv 0 \pmod n$ is $(1 - \zeta_n^{-ju})(1 - \zeta_n^{-jv}) \neq 0$, so $\ker \Delta$ consists solely of constants. Define the zero-sum step function $h(z) := \frac{n - 1}{2} + (v^{-1} z \bmod n) - n \mathbf{1}_{z \neq 0}$ and accumulate $w(z + u) := w(z) - h(z)$ starting from $w(0) = 0$. Since $\sum_z h(z) = 0$, $w$ is cyclically well-defined on $\mathbb{Z}/n\mathbb{Z}$, and subtracting $h(z + v) - h(z) = 1 - n\mathbf{1}_{z = 0}$ yields the exact Green identity
   $$w(z) - w(z + u) - w(z + v) + w(z + u + v) \;=\; n \mathbf{1}_{z = 0} - 1.$$
   The reflection $z \mapsto u + v - z$ preserves both the operator equation and the normalization modulo constants; applying it twice together with uniqueness up to constants gives $w(z) = w(u + v - z)$. Modulo $n$, the ring $\mathbb{F}_n[T]/((T - 1)^n)$ forces $\ker_{\mathbb{F}_n}(\Delta) = \operatorname{span}\{1, z\}$, whence comparing second differences, $w(0) = 0$, and reflection symmetry yields
   $$2 u v\, w(z) \;\equiv\; z(u + v - z) \pmod n.$$
   Therefore two distinct residues $z_1, z_2$ share the same integer value $w(z_1) = w(z_2)$ if and only if $z_1 + z_2 \equiv u + v \pmod n$, partitioning $\mathbb{Z}/n\mathbb{Z}$ into one singleton $\{(u + v)/2 \bmod n\}$ and $(n - 1)/2$ pairs $\{i, j\}$ with $w(i) = w(j)$.
2. *(Upper Bound: $n - 2$ Nonadaptive Queries):* Pick any equal-$w$ pair $\{i, j\}$ with common value $c = w(i) = w(j)$. Because $\sum_z v_f(z) = 0$ and $\sum_z (\Delta v_f)(z) = 0$, summation by parts gives
   $$n\, v_f(0) \;=\; \sum_{z \in \mathbb{Z}/n\mathbb{Z}} w(z)\, (\Delta v_f)(z) \;=\; \sum_{z \notin \{i, j\}} (w(z) - c)\, (\Delta v_f)(z),$$
   recovering $v_f(0)$ from the $n - 2$ queries outside $\{i, j\}$.
3. *(Adaptive Lower Bound: $n - 2$ Queries):* An adversary answers $0$ to every query. After at most $n - 3$ queries, at least three sites remain unqueried; by the pair structure above, some two unqueried sites $i, j$ satisfy $w(i) \neq w(j)$. Define the integer divisor coefficients
   $$a(z) \;:=\; n\bigl(w(i - z) - w(j - z)\bigr).$$
   Then $\sum_z a(z) = 0$, and since $w(i - z) - w(j - z)$ is a constant shift times a degree-$\le 1$ polynomial in $z$ modulo $n$ whose weighted sum vanishes ($\sum_z z a(z) \equiv 0 \pmod n$ because $n \mid a(z)$!), the divisor $\sum_z a(z)([z]G)$ is principal on $E$. Moreover $a(0) = n(w(i) - w(j)) \neq 0$, while
   $$(\Delta a)(z) \;=\; n^2(\mathbf{1}_{z = i} - \mathbf{1}_{z = j}),$$
   which vanishes identically on every queried site. Hence the zero divisor and $a$ produce identical answers along the entire adaptive transcript yet differ at $v(0)$. $\square$

*Scope:* This theorem is exact in the restricted valuation-difference oracle over arbitrary high-degree divisors supported on $H$; it does not lower-bound evaluating a fixed low-description family $F_L$ or unrestricted arithmetic circuits.

---

## 4. Theorem W3.18 — Uniform $\mathrm{PGL}_2(\mathbb{F}_p)$ Lang–Kummer Fourier Bound, Box Energy Lemma, and Even-Order Counterexample (`exp38` Part 2, `exp39` Part 2)

### 4.1 Lemma W3.18A — Balanced-Box Heavy Group-Fourier Coefficient (Collisions Allowed)

*For every $(\delta, K)$-balanced scalar box $S = S_{A, \lambda} \subseteq E(\mathbb{F}_p)$,*
$$M(S) \;\ge\; c(\delta, K)\, n, \qquad c(\delta, K) \;:=\; \frac{\delta^{3/2}}{2(1 + 4 K / \delta^2)}.$$

*Proof.* Set $v := s(1 - s/n)$ and $t := \lfloor v / (4 L_0) \rfloor$. Since $v \le s \le L_0^2$, we have $t \le A$ for every $A \ge 0$ (at $A = 0$, $v < 1 \implies t = 0$; at $A = 1$, $v < 9$ and $4 L_0 = 12 \implies t = 0$; for $A \ge 2$, $(2A+1)/4 \le A$). For every shift $z \in S_t$, translating a chosen representative $(i, j) \in [-A, A]^2$ for each $P \in S$ loses at most $2 L_0 t$ domain points, and projection onto $E(\mathbb{F}_p)$ cannot increase the count of lost elements; thus the overlap $r(z) := |S \cap (S + z)|$ obeys $r(z) \ge s - 2 L_0 t$, hence $r(z) - s^2/n \ge v - 2 L_0 t \ge v/2$. Covering $[-A, A]^2$ by $\lceil L_0 / (2t + 1) \rceil^2$ translates of $[-t, t]^2$ covers $S$ by the same number of translates of $S_t$, and since $2t + 1 \ge t + 1 > v / (4 L_0)$,
$$|S_t| \;\ge\; \frac{s}{\lceil L_0 / (2t + 1) \rceil^2} \;\ge\; \frac{s}{(1 + 4 L_0^2 / v)^2}.$$
By Fourier inversion and Parseval on $E(\mathbb{F}_p)$,
$$|S_t|\, \frac{v^2}{4} \;\le\; \sum_{z \in E(\mathbb{F}_p)} \left(r(z) - \frac{s^2}{n}\right)^2 \;=\; \frac{1}{n} \sum_{\psi \neq 1} |\widehat{\mathbf{1}_S}(\psi)|^4 \;\le\; M(S)^2\, \frac{1}{n} \sum_{\psi \neq 1} |\widehat{\mathbf{1}_S}(\psi)|^2 \;=\; M(S)^2 v.$$
Using $s \ge \delta n$, $v = s(1 - s/n) \ge \delta(1 - \delta) n \ge \delta^2 n$ (as $\delta \le 1/2$), and $L_0^2 \le K n$ completes the proof. $\square$

### 4.2 Lemma W3.18B — Uniform Mixed Lang–Kummer Character-Sum Bound

*Let $E/\mathbb{F}_p$ have odd prime order $n$ ($p > 9$), let $\psi \in \widehat{E(\mathbb{F}_p)} \setminus \{1\}$, let $f_1, \dots, f_m \in \mathbb{F}_p(E)^\times$ be finitely many nonzero rational functions, let $Z \subset E(\overline{\mathbb{F}}_p)$ be the union of their geometric zero and pole supports with $b := |Z|$, and let $U := E \setminus Z$. Then for **all** multiplicative characters $\chi_1, \dots, \chi_m$ of $\mathbb{F}_p^\times$ (including trivial characters and arbitrary multiplicative dependencies among $f_i$),*
$$\left|\sum_{P \in U(\mathbb{F}_p)} \psi(P) \prod_{i=1}^m \chi_i\bigl(f_i(P)\bigr)\right| \;\le\; b\sqrt{p}.$$

*Proof.* The connected étale Lang cover $F - 1 : E \to E$ has Galois group $E(\mathbb{F}_p)$ geometrically, so the rank-one lisse $\ell$-adic sheaf $\mathcal{L}_\psi$ has geometric order $n$ on $U$. Each pulled-back Kummer sheaf $f_i^* \mathcal{K}_{\chi_i}$ is tame on $U$ of geometric order dividing $p - 1$. Because $\gcd(n, p - 1) = 1$, the tensor product $\mathcal{F} := \mathcal{L}_\psi \otimes \bigotimes_i f_i^* \mathcal{K}_{\chi_i}$ has nontrivial geometric monodromy even when $\prod_i f_i^* \mathcal{K}_{\chi_i}$ extends trivially across some or all punctures. Hence $H_c^0(U_{\overline{\mathbb{F}}_p}, \mathcal{F}) = H_c^2(U_{\overline{\mathbb{F}}_p}, \mathcal{F}) = 0$. Since $\mathcal{F}$ is rank-one and tame on a genus-$1$ curve with $b$ punctures, the Grothendieck–Ogg–Shafarevich / tame Euler characteristic formula gives $\dim H_c^1(U_{\overline{\mathbb{F}}_p}, \mathcal{F}) = -\chi_c(U_{\overline{\mathbb{F}}_p}) = b$. By Deligne's Weil bound (curve Riemann hypothesis), every Frobenius eigenvalue on $H_c^1$ has absolute value at most $\sqrt{p}$, yielding $|\sum_{P \in U(\mathbb{F}_p)} \dots| \le b \sqrt{p}$. $\square$

### 4.3 Theorem W3.18 — Uniform $\mathrm{PGL}_2(\mathbb{F}_p)$ Arbitrary-Extension Bound & Scope Controls

Let $S \subseteq E(\mathbb{F}_p)$ be sign-closed ($-S = S$), let $\phi \in \mathrm{PGL}_2(\mathbb{F}_p)$, set $u(P) := \phi(x(P))$, $U := \{P \in E(\mathbb{F}_p) : u(P) \in \mathbb{F}_p^\times\}$, and $e := n - |U| \le 4$. Let $h : \mathbb{F}_p^\times \to \mathbb{C}$ be **any** function agreeing with $\mathbf{1}_S$ on $u(U)$, with normalized multiplicative Fourier expansion $h(z) = \sum_\chi \hat{h}(\chi) \chi(z)$ and nonconstant $L^1$ norm $L(h) := \sum_{\chi \neq 1} |\hat{h}(\chi)|$.

1. *(Arbitrary Extension Lower Bound):*
   $$L(h) \;\ge\; \max\!\left\{0,\; \frac{M(S) - 2e}{b \sqrt{p} + e}\right\}, \qquad b \le 4 \;\;(\text{and } b \le 3 \text{ if } \phi \text{ has a zero or pole at } \infty).$$
   In particular, for every $(\delta, K)$-balanced box $S$, $L(h) = \Omega_{\delta, K}(\sqrt{p})$ uniformly across all $\phi \in \mathrm{PGL}_2(\mathbb{F}_p)$ and all off-curve extensions $h$.
   *Proof.* Choose $\psi \neq 1$ attaining $M(S)$. Since $u$ has at most $b \le 4$ geometric zeros and poles ($b \le 3$ if $\phi(\infty) \in \{0, \infty\}$), Lemma W3.18B gives $|\sum_{P \in U} \psi(P) \chi(u(P))| \le b \sqrt{p}$ for every $\chi \neq 1$. Moreover $|\sum_{P \in U} \psi(P)| \le e$, and picking any $P_0 \in U$ (so $h(u(P_0)) \in \{0, 1\}$) gives $|\hat{h}(1)| \le 1 + L(h)$. Restoring the at most $e$ omitted points yields $M(S) \le e(1 + L(h)) + b\sqrt{p} L(h) + e$; rearranging gives the bound. $\square$
2. *(Density Necessity & Zero-Extension Distinction):* If $s = o(n)$ (resp. $n - s = o(n)$), taking the zero extension of $S$ (resp. $1$ minus the zero extension of $E \setminus S$) gives $L(h) \le \sqrt{\min(s, n - s)} = o(\sqrt{p})$ by Cauchy–Schwarz. Thus balanced density $\delta n \le s \le (1 - \delta) n$ (both lower and upper!) is required for an arbitrary-extension $\Omega(\sqrt{p})$ lower bound, whereas the zero extension $\mathbf{1}_{u(S)}$ alone can have $\Theta(\sqrt{p})$ norm even for the full group $S = E(\mathbb{F}_p)$ due to the trivial character discrepancy.
3. *(Odd-Full-Group Scope Counterexample, `exp39` Part 2):* Dropping the hypothesis that the **full** rational group $E(\mathbb{F}_p)$ has odd order breaks Lemma W3.18B. On $E/\mathbb{F}_{101} : y^2 = x^3 - x$ ($|E(\mathbb{F}_{101})| = 104$), the $2$-descent map $\psi(\mathcal{O}) = \psi((0, 0)) = 1$, $\psi(P) = \chi_2(x(P))$ otherwise, is an exact nontrivial group homomorphism on all $104^2 = 10{,}816$ pairs whose hybrid sum cancels completely: $\sum_{P : x(P) \neq 0} \psi(P) \chi_2(x(P)) = 102 > 3\sqrt{101}$.

---

## 5. Theorem W3.19 — Exact-Indicator Pole Degree, Multiplicative Circuit Depth $\Omega(\log p)$, Linear Affine-Edge ABP Length $\Omega(p)$, and Rational-Equality Trees (`exp38` Part 2, `exp39` Part 2)

Let $C/K$ be a smooth projective geometrically integral curve, $H \subseteq C(K)$ a set of $m$ distinct $K$-rational points, and $S \subseteq H$ of size $s$.

1. *(Exact-Indicator Pole Degree):* Let $f \in K(C)$ be regular on $H$ and nonconstant, with $f(P) = 1$ on at least $s - e_1$ points of $S$ and $f(P) = 0$ on at least $m - s - e_0$ points of $H \setminus S$. Then
   $$\deg\bigl((f)_\infty\bigr) \;\ge\; \max(s - e_1,\; m - s - e_0).$$
   *Proof.* Adding the regular constant $-1$ does not change the pole divisor of a nonconstant function: $(f)_\infty = (f - 1)_\infty$. Because every principal divisor has degree zero, $\deg((f)_\infty) = \deg((f)_0) \ge m - s - e_0$ and $\deg((f)_\infty) = \deg((f - 1)_0) \ge s - e_1$. $\square$
2. *(Common-Pole Multiplicative Depth & Linear Affine-Edge ABP Length):* Suppose all input functions belong to the Riemann–Roch space $L(\Delta)$ for an effective divisor $\Delta$ of degree $D$.
   - Every division-free fan-in-two arithmetic circuit of multiplicative depth $h$ computing an exact indicator (or with $e < \min(s, m - s)$ errors) has output in $L(2^h \Delta)$, forcing
     $$h \;\ge\; \left\lceil \log_2 \frac{\max(s, m - s) - e}{D} \right\rceil.$$
   - Every layered algebraic branching program (ABP) of path length $\ell$ whose edge labels lie in $L(\Delta)$ (of **arbitrary** width and with **arbitrary** nonuniform scalar constants) has output in $L(\ell \Delta)$, forcing
     $$\ell \;\ge\; \left\lceil \frac{\max(s, m - s) - e}{D} \right\rceil.$$
   - *Concrete Elliptic-Curve Consequence:* On $y^2 = x^3 + ax + b$, $x, y \in L(3\mathcal{O})$ ($D = 3$), and $j = 0$ GLV automorphisms $(x, y) \mapsto (\beta x, y)$ preserve $L(3\mathcal{O})$. Therefore on $H_{\mathrm{aff}} = E(\mathbb{F}_p) \setminus \{\mathcal{O}\}$ ($m = n - 1$, $s_{\mathrm{aff}} := |S \cap H_{\mathrm{aff}}|$), every exact-indicator affine-edge ABP requires path length $\ell \ge \lceil \max(s_{\mathrm{aff}}, m - s_{\mathrm{aff}}) / 3 \rceil = \Omega(p)$ (and every circuit requires multiplicative depth $\Omega(\log p)$). Conversely, by Riemann–Roch on genus $1$, $L((m + 1)\mathcal{O})$ has dimension $m + 1$ and $\dim L((m + 1)\mathcal{O} - \sum_{P \in H_{\mathrm{aff}}} P) = 1$, so the evaluation map $L((m + 1)\mathcal{O}) \to \mathbb{F}_p^{H_{\mathrm{aff}}}$ is surjective (`exp39` Part 2 certifies exact rank $m$ at $p = 19, 31, 43$), realized by a linear-length Horner ABP of length $O(p)$ (with label-dependent coefficients).
3. *(Adaptive Rational-Equality Decision Tree Degree Budget):* Consider any deterministic decision tree whose internal nodes test $f(P) = 0$ for nonzero rational functions $f : C \to \mathbb{P}^1$ (with poles branching to "not zero"; if poles trigger a distinct branch, their degree must be charged separately). If the tree computes $\mathbf{1}_S$ on $H$ with at most $e$ errors, then the sum $B$ of $\deg(f)$ along the unique all-nonzero path satisfies
   $$B \;\ge\; \min(s, m - s) - e.$$
   *Proof.* Every point departing the all-nonzero path is a zero of one queried function along that path, so at most $B$ points depart; all remaining points receive one common leaf label, leaving at least $\min(s, m - s) - e$ minority-class points that must depart. $\square$

---

## 6. Theorem W3.20 — Uniform-in-$d$ Higher-Power Character Decision Trees: Exact and Bounded-Error Depth $\Theta(1 + \log_d p)$ (`exp39` Part 2)

Let $E/\mathbb{F}_p$ ($p > 9$) have odd prime order $n = |E(\mathbb{F}_p)|$, let $2 \le d \mid (p - 1)$, and fix a multiplicative character $\chi$ of exact order $d$ on $\mathbb{F}_p^\times$. A **degree-$\le D$ order-$d$ character query** picks a nonconstant rational function $f \in \mathbb{F}_p(E)$ of map degree at most $D$ (measured *after* any precomputation/simplification) and returns $\chi(f(P)) \in \mu_d$ on $f(P) \in \mathbb{F}_p^\times$ or separate exceptional outcomes for zero/pole. Arbitrary precomputed curve/box advice, arbitrary computation after an exceptional outcome, and an optional arbitrary lookup table on $H_0$ designated input points are permitted. Let $u$ be the number of misclassified inputs across $E(\mathbb{F}_p)$ (or expected errors for a randomized tree with input-independent coins).

**Theorem (Uniform-in-$d$ Adaptive and Nonadaptive Depth Bounds).** *For every subset $S \subseteq E(\mathbb{F}_p)$ and every depth-$h$ tree,*
$$M(S) \;\le\; u + H_0 + D h\, d^h \sqrt{p} + D\,\frac{d^h - 1}{d - 1} \qquad \text{(adaptive)},$$
$$M(S) \;\le\; u + H_0 + D h\bigl(\sqrt{p\, d^h} + 1\bigr) \qquad \text{(nonadaptive)}.$$

*Proof.* Remove the $H_0$-point lookup (increasing errors by at most $H_0$) and center the Boolean output $g(P) := \mathbf{1}_{\mathrm{alg}}(P) - 1/2 \in \{-1/2, +1/2\}$. Since $\sum_{P \in E(\mathbb{F}_p)} \psi(P) = 0$ for $\psi \neq 1$, changing $u + H_0$ values alters $|\sum \mathbf{1}_S \psi|$ by at most $u + H_0$.
- *(Adaptive):* Retain only the ordinary (nonexceptional) subtree: it has at most $d^h$ leaves and $(d^h - 1)/(d - 1)$ internal nodes. Each internal node queries a degree-$\le D$ function having at most $2D$ zeros/poles, contributing at most $D$ to the centered correlation. Along an ordinary root-to-leaf path of length $j \le h$ with answers $\alpha_1, \dots, \alpha_j \in \mu_d$, the path indicator on the punctured curve $U$ ($b \le 2Dj$) is $\prod_{i=1}^j \frac{1}{d}\sum_{a_i=0}^{d-1} (\chi(f_i)/\alpha_i)^{a_i}$, whose expansion has $L^1$ coefficient sum $1$. Applying Lemma W3.18B term by term and multiplying by $|g| = 1/2$ bounds each leaf by $D j \sqrt{p} \le D h \sqrt{p}$, yielding $D h d^h \sqrt{p}$ across all $\le d^h$ leaves.
- *(Nonadaptive):* All $h$ queries share one common punctured curve $U$ with $b \le 2Dh$. Extending the centered leaf decoder arbitrarily to $\mu_d^h \to \{-1/2, +1/2\}$ gives a function on a group of size $V = d^h$ whose normalized Fourier $L^2$ norm is $1/2$, hence $L^1$ norm at most $\sqrt{V}/2$. Pulling back along the query map, applying Lemma W3.18B term by term, and adding at most $b/2$ for the $\le b$ exceptional points gives $\frac{b}{2}(\sqrt{p V} + 1) \le D h(\sqrt{p d^h} + 1)$. Averaging over random coins gives the randomized statement. $\square$

**Matching Query-Only Upper Bounds & Explicit Preprocessing Accounting:**
For $D \ge 2$ and short Weierstrass $f_a(P) = x(P) - a$, as $a$ varies over $\mathbb{F}_p$, for any distinct $x, y \in \mathbb{F}_p$ the ratio $(x - a)/(y - a)$ sweeps $\mathbb{F}_p^\times \setminus \{1\}$ bijectively for $a \neq x, y$, so **precisely $C_d := (p - 1)/d - 1$ shifts collide** (`exp39` Part 2).
- *(Deterministic Nonadaptive):* Greedily picking the shift minimizing remaining colliding pairs contracts the pair count by at most $C_d / p < 1/d$ per step, separating all $p$ abscissas (hence every sign-closed set $S$, with $\mathcal{O}$ recognized by the pole) in at most $\lceil \log_d \binom{p}{2} \rceil$ queries.
- *(Randomized Nonadaptive):* Choosing $h = \lceil \log_d((p - 1)/\epsilon) \rceil$ uniform shifts gives per-input collision probability at most $(p - 1)(C_d / p)^h \le \epsilon$. Combined with Lemma W3.18A and the lower bounds above, for $(\delta, K)$-balanced boxes with $D = O(1)$:
  - Exact algorithms, average-error algorithms with $H_0 + u \le c(\delta, K) n / 2$, and **pointwise** bounded-error algorithms ($\Pr[\text{err on } P] \le \eta < 1/2$ for every $P$, amplified by majority vote to error $\le c(\delta, K)/2$) all have query depth **$\Theta_{\delta, K, \eta}(1 + \log_d p)$**, uniformly in $2 \le d \mid (p - 1)$ (including $j = 0$ GLV curves). Note that arbitrary *average* error $\eta < 1/2$ (without $u \le c n / 2$ or pointwise control) cannot be amplified: on $E/\mathbb{F}_{211} : y^2 = x^3 + 2$, $G = (4, 53)$, $n = 199$, the radius-$2$, stride-$14$ box has size $25$, so the zero-query constant-$0$ classifier has average error $25/199 < 1/3$ (`exp40` Part 2).
  - Fixed-$\epsilon$ (or $\log(1/\epsilon) = O(\log\log p)$) pointwise-error nonadaptive depth is pinned to **$\log_d p + \log_d(1/\epsilon) \pm O(1 + \log_d \log p)$** (whereas deterministic exact nonadaptive separation via pairs currently uses $\le \lceil \log_d \binom{p}{2} \rceil \approx 2\log_d p$ queries).
- *(Charged-Work Accounting for This Implementation):* In the explicit shift-signature implementation above, building and storing the sorted signature-to-label lookup table costs $\Omega(p)$ preprocessing and storage ($O(h p^2)$ deterministic greedy; $O(p h \log p)$ randomized sorting; $O(h \log p)$ online field/word ops); this accounts for the cost of that implementation (not a universal preprocessing lower bound) and yields no single-instance sub-$\sqrt{n}$ algorithm.

---

## 7. Theorem W3.21 — Explicit Separation Between Large Multiplicative Fourier $L^1$ Norm and Arithmetic-Circuit Complexity (`exp39` Part 2)

**Theorem.** *For every prime $p \ge 5$, let $\chi$ be the quadratic character on $\mathbb{F}_p$ ($\chi(0) = 0$), and define $h(x) := \chi(x - 1)$ and the Boolean function $b(x) := (h(x)^2 + h(x)) / 2$ on $\mathbb{F}_p^\times$. Then:*
1. *(Exact $\Theta(\sqrt{p})$ Multiplicative Fourier Norm):*
   $$L(h) \;=\; \sum_{\psi \neq 1} |\hat{h}(\psi)| \;=\; \frac{(p - 3)\sqrt{p} + 1}{p - 1} \;=\; \Theta(\sqrt{p}), \qquad L(b) \;=\; \Theta(\sqrt{p}).$$
2. *(Logarithmic-Size Exact Arithmetic Circuit):* As an $\mathbb{F}_p$-valued function, $h(x) = (x - 1)^{(p - 1)/2}$ and $b(x) = (h(x)^2 + h(x))/2$ are computed exactly by division-free arithmetic circuits of size **$O(\log p)$** multiplications via repeated squaring.

*Proof.* Let $g$ be a primitive root modulo $p$, $m := p - 1$, and $a_j := \chi(g^j - 1)$ ($j \in \mathbb{Z}/m\mathbb{Z}$). For $t = 0$, $C(0) = \sum_j a_j^2 = p - 2$. For $t \not\equiv 0 \pmod m$, setting $c = g^t \neq 1$, completing the square gives $\sum_{x \in \mathbb{F}_p} \chi((x - 1)(c x - 1)) = -\chi(c) = -(-1)^t$, and deleting $x = 0$ (value $\chi(1) = 1$) gives the exact cyclic autocorrelation
$$C(t) \;=\; \sum_{j=0}^{m-1} a_j a_{j + t} \;=\; p \mathbf{1}_{t = 0} - 1 - (-1)^t.$$
Taking the finite Fourier transform over $\mathbb{Z}/m\mathbb{Z}$ yields unnormalized squared magnitudes $|\sum_j a_j \psi(g^j)|^2 = 1$ at $\psi \in \{1, \chi\}$ and $= p$ at all other $p - 3$ characters. Dividing by $p - 1$ and summing over $\psi \neq 1$ gives $L(h) = ((p - 3)\sqrt{p} + 1)/(p - 1)$. For $b$, $h^2 = 1 - \delta_1$ on $\mathbb{F}_p^\times$, so $\hat{b}(\psi) = (\hat{h}(\psi) - \frac{1}{p - 1})/2$ for $\psi \neq 1$, giving $L(b) = \Theta(\sqrt{p})$. Repeated squaring evaluates $(x - 1)^{(p - 1)/2}$ in $\le 2 \log_2 p$ multiplications (`exp39` Part 2 certifies all autocorrelations and circuit counts for $p \in \{5, 7, 11, 19, 43, 101, 211\}$). $\square$

*Strategic Implication:* Neither large additive/multiplicative Fourier $L^1$ norms (W3.18) nor bounded-degree/ABP pole bounds (W3.19) nor bounded-degree character-tree bounds (W3.20) obstruct general arithmetic circuits capable of repeated squaring and intermediate-value reuse. Theorems W3.22 and W3.23 below begin closing this gap by establishing unconditional lower bounds that survive arbitrary repeated-squaring exponents, arbitrary intermediate DAG reuse at constant multiplicative depth, and arbitrary divisions in rational formulas.

---

## 8. Theorem W3.22 — Arbitrary-Exponent Power Readouts via Kummer Covers, Adaptive Character + Power Trees, and Recursive Sparse-Polynomial Subgroup Decomposition (`exp40` Part 2)

Maintain the standing curve and $(\delta, K)$-balanced box hypotheses of §1 and Theorem W3.18 ($E/\mathbb{F}_p$, $p > 9$, odd prime order $n = |E(\mathbb{F}_p)|$, $M(S) \ge c n$ with $c = \delta^{3/2} / (2(1 + 4K/\delta^2))$).

### 8.1 Arbitrary-Exponent Polynomial Readout of a Rational Base

Fix a nonconstant rational function $g \in \mathbb{F}_p(E)$ of map degree at most $D$. Supply the circuit with $r$ **arbitrary-exponent powers** $z_i = g(P)^{e_i}$ ($1 \le i \le r$, $e_i \in \mathbb{Z}$ completely unrestricted — including giant repeated-squaring exponents such as $(p - 1)/2$!). The test accepts $P$ iff $F(P, z_1, \dots, z_r) = 0$, where $F \in \mathbb{F}_p(E)[Z_1, \dots, Z_r]$ has total $Z$-degree at most $L$ and all coefficients lie in $L(\Delta)$ for an effective divisor $\Delta$ of degree at most $D_0$. An arbitrary arithmetic DAG with reuse may implement $F$ (the hypotheses constrain only the resulting algebraic polynomial in $P$ and $z_1, \dots, z_r$); answers on zeros/poles of $g$ or poles of $\Delta$ may be arbitrary. Exact arithmetic indicators of this form are covered by testing $F - 1 = 0$.

**Theorem (Kummer-Cover Lower Bound for Arbitrary-Exponent Power Readouts).** *If the test makes at most $u$ errors on $E(\mathbb{F}_p)$, then for every integer $Q \ge 2$ with $Q^r < p$,*
$$M(S) \;\le\; u + D_0 + 2D + D_0 Q^r + \frac{2 D L (p - 1)}{Q} + D\bigl(\sqrt{p Q^r} + 1\bigr).$$
*Consequently, for fixed $D, D_0, L, \delta, K$ and $u \le c n / 2$, one necessarily has*
$$\boxed{r \;=\; \Omega_{\delta, K, D, D_0, L}(\log p).}$$
*In particular, any single arbitrary power $g(P)^e$ (generalizing `W3.21`'s $(x - 1)^{(p-1)/2}$) with any bounded-degree algebraic readout fails for all sufficiently large $p$.*

*Proof.* Write $g = a g_0^\nu$ over $\overline{\mathbb{F}}_p(E)$ with maximal integer $\nu \le D$ so that $g_0$ is geometrically primitive (not a proper power up to a scalar). Normalizing the leading Laurent coefficient of $g_0$ at $\mathcal{O}$ in an $\mathbb{F}_p$-rational uniformizer to $1$ fixes $g_0$ under Frobenius (since $(g_0^\sigma / g_0)^\nu \in \overline{\mathbb{F}}_p^\times$ has leading coefficient $1$), so $g_0 \in \mathbb{F}_p(E)$ and $a \in \mathbb{F}_p^\times$. Replacing $e_i$ by $\nu e_i$ and absorbing $a^{e_i}$ into $F$ does not increase $D, D_0, L$.

Partition $[0, 1)^r$ into $Q^r$ equal half-open boxes. Among the $Q^r + 1$ fractional-part vectors $\{j (e_1, \dots, e_r)/(p - 1)\}$ ($0 \le j \le Q^r$), two land in one box, yielding an integer $1 \le q \le Q^r < p$ and integers $t_i \equiv q e_i \pmod{p - 1}$ with $|t_i| \le (p - 1)/Q$. Set $d := \gcd(q, p - 1)$ and $t_* := \max_i |t_i|$ ($0$ if $r = 0$). For each of the $d$ cosets of $(\mathbb{F}_p^\times)^q$ in $\mathbb{F}_p^\times$, pick a representative $\alpha$ and consider the smooth projective normalization $\pi : C_\alpha \to E$ of the tame Kummer cover $v^q = g / \alpha$. Because $q < p$ and $g$ is geometrically primitive, the Galois group of $\overline{\mathbb{F}}_p(E)(v)/\overline{\mathbb{F}}_p(E)$ has full order $q$ (any proper order $j \mid q$ would place $v^j \in \overline{\mathbb{F}}_p(E)$, making $g/\alpha = (v^j)^{q/j}$ a proper power), so $C_\alpha$ is geometrically irreducible with $\deg \pi = q$ and $\deg(v) = \deg(g) \le D$. Every ordinary rational point $P \in E(\mathbb{F}_p)$ with $g(P) \in \alpha (\mathbb{F}_p^\times)^q$ is unramified ($q v^{q-1} \neq 0$) and has **exactly $d$** $\mathbb{F}_p$-rational lifts on $C_\alpha$.

On each lift, $v \in \mathbb{F}_p^\times$ obeys $\alpha^{e_i} v^{t_i} = \alpha^{e_i} v^{q e_i} = g(P)^{e_i} = z_i$. Substituting $Z_i = \alpha^{e_i} v^{t_i}$ yields a rational function $F_\alpha \in \mathbb{F}_p(C_\alpha)$ whose pole divisor is bounded by $\pi^* \Delta + L t_* ((v)_0 + (v)_\infty)$, of degree at most $H_q := q D_0 + 2 D L t_*$ (using total $Z$-degree $L$, independent of $r$). Define the order-$d$ coset decoder outputting $1$ if $F_\alpha \equiv 0$ and $0$ otherwise. Whenever $F_\alpha \not\equiv 0$, it has at most $H_q$ zeros on $C_\alpha$, hence at most $H_q / d$ ordinary points in coset $\alpha$ can satisfy $F(P, z) = 0$; summing over all $d$ cosets incurs at most $H_q$ disagreements, plus at most $2D + D_0$ exceptional points (zeros/poles of $g$, poles of $\Delta$). Applying Theorem W3.20's nonadaptive bound for a single order-$d$ character query (trivial if $d = 1$) and substituting $d \le q \le Q^r$ proves the displayed inequality. Choosing a fixed $Q$ with $2 D L (p - 1)/Q \le c n / 8$ forces $Q^r \ge \gamma p$ for a positive constant $\gamma$, hence $r = \Omega(\log p)$. $\square$

### 8.2 Adaptive Character Trees Followed by Arbitrary-Exponent Powers

Allow an adaptive decision tree of ordinary depth $\ell$ whose internal nodes query order-$a$ multiplicative characters ($2 \le a \mid (p - 1)$) of path-dependent rational functions of degree at most $D_c$, with **each ordinary leaf** running a Theorem 8.1 power readout (its own base $g$, arbitrary exponents $e_1, \dots, e_r$, and polynomial $F$ within the same budgets $D, D_0, L$).

**Corollary.** *Setting $J := a^\ell$, $I := (J - 1)/(a - 1)$, and $H_* := D_0 Q^r + 2 D L (p - 1)/Q$, for $Q^r < p$,*
$$M(S) \;\le\; u + 2 D_c I + J\Bigl[H_* + D_0 + 2D + (\ell D_c + D)\sqrt{p Q^r}\Bigr].$$
*For fixed $a, D_c, D, D_0, L, \delta, K$ and $u \le c n / 2$, this forces $(\ell + 1)(r + 1) = \Omega(\log p)$.*

*Proof.* Remove the at most $2 D_c I$ exceptional points across the $\le I$ ordinary internal nodes. On each of the $\le J$ ordinary leaf paths, replace the leaf power readout by its order-$d$ coset decoder from §8.1 (costing at most $H_* + D_0 + 2D$ disagreements). The path indicator has multiplicative character expansion of $L^1$ norm $1$, and the centered order-$d$ coset decoder has Fourier $L^1$ norm at most $\sqrt{d}/2$ by Parseval and Cauchy–Schwarz; applying Lemma W3.18B to every mixed product on the punctured curve ($b \le 2(\ell D_c + D)$) and summing over the $\le J$ leaves yields the bound. Setting $Q = \lceil C J \rceil$ with $2 J D L (p - 1)/Q \le c n / 8$ forces $(\ell + 1)(r + 1) = \Omega(\log p)$. $\square$

### 8.3 Complementary Recursive Subgroup-Approximation Bound for Arbitrary-Sparsity Zero Sets ($L$ Arbitrary, $t$ Monomials)

For an arbitrary $t$-sparse $\mathbb{F}_p$-polynomial $f(x) = \sum_{j=1}^t c_j x^{e_j}$ ($c_j \in \mathbb{F}_p^\times$, $0 \le e_1 < \dots < e_t \le p - 2$) composed with any $\phi \in \mathrm{PGL}_2(\mathbb{F}_p)$ (here $L$ is not fixed separately from $t$; $f(\phi(x(P))) = 0 \iff P \notin S$ up to $u$ errors), recursive Dirichlet pigeonhole on cyclic subgroups $H \le \mathbb{F}_p^\times$ decomposes the zero set $Z_0 = \{z \in \mathbb{F}_p^\times : f(z) = 0\}$ exactly as $Z_0 = U_* \sqcup E_*$, where $U_*$ is a union of cosets of a subgroup $K_* \le \mathbb{F}_p^\times$ of index $I_* \le M_1^{\lfloor t/2 \rfloor}$ (at most $\lfloor t/2 \rfloor$ leaves of reduced cyclic order $\le M_1$) and $|E_*| \le \frac{t (p - 1)}{\lfloor M_1^{1/(t-1)} \rfloor}$ (`exp40` Part 2.3). Balancing $2\sqrt{p}\, M_1^{t/4}$ (via Theorem W3.18) against $2|E_*|$ at $M_1 = \lfloor p^{1/t} \rfloor$ yields the direct zero-set sparsity bound $t = \Omega_{\delta, K}(\sqrt{\log p / \log \log p})$ without bounding the readout degree separately (`exp40` Part 2.1–2.3 verifies all `21,736` nonconstant pairs $(e_1, e_2)$ on $E(\mathbb{F}_{211})$, all `594` Kummer lifts on $v^6 = x/\alpha$, and the recursive decomposition over $\mathbb{F}_{1009}^\times$).

---

## 9. Theorem W3.23 — Constant Multiplicative-Depth Unbounded-Fan-In Arithmetic DAGs with Reuse and Rational Formulas (`exp40` Part 2)

Let $C/K$ be a smooth projective geometrically integral curve, $H \subseteq C(K)$ a set of $m$ rational points, $S \subseteq H$ of size $s$, and let a nonconstant rational output agree with $\mathbf{1}_S$ on $H$ up to $e$ errors while remaining regular at all correctly classified points. Set $B_* := \max(s, m - s) - e > 0$; by Theorem W3.19(1), $\deg((f)_\infty) \ge B_*$.

1. *(Unbounded-Fan-In Constant-Depth Division-Free Arithmetic DAGs with Arbitrary Reuse):* Over inputs in $L(\Delta)$ ($D_\Delta = \deg \Delta > 0$), allow unbounded fan-in addition and multiplication gates with arbitrary DAG reuse (charging $t$ input wires when a product takes $t$ copies of a shared wire). If the output has multiplicative depth $h \ge 1$ and $W$ total product-input wires, then
   $$\boxed{W \;\ge\; h\!\left(\frac{B_*}{D_\Delta}\right)^{1/h}.}$$
   *Proof:* Let $F_j$ be the maximum product fan-in among depth-$j$ product gates ($1 \le j \le h$). Addition preserves common pole bounds, and a depth-$j$ product scales the previous pole bound by at most $F_j$, placing the output in $L((\prod_{j=1}^h F_j)\Delta)$. Hence $D_\Delta \prod_{j=1}^h F_j \ge B_*$, and AM–GM on $W \ge \sum_{j=1}^h F_j$ gives the claim. In particular, on balanced boxes of $E(\mathbb{F}_p)$ with affine $(x, y) \in L(3\mathcal{O})$, $\Sigma\Pi\Sigma$ circuits require $\Omega(p)$ product-input wires and $\Sigma\Pi\Sigma\Pi$ circuits require $\Omega(\sqrt{p})$ product-input wires. $\square$
2. *(Arbitrary Rational Formulas & Bounded-Reuse Rational DAGs):* For any rational formula (allowing arbitrary $+, -, \times, /$ and arbitrary intermediate cancellation) over input functions of individual map degree at most $D$, the sum of input pole degrees over all leaf occurrences is at least $B_*$, forcing at least **$\lceil B_* / D \rceil = \Omega(p)$** nonconstant leaf occurrences. More generally, for any rational arithmetic DAG with $W$ wires (counting parallel/input wires) and reuse excess $\kappa := \sum_v \max(\operatorname{outdeg}(v) - 1, 0)$ over non-input gates, unfolding paths injects into outgoing-edge choice tuples of size $\prod_v \max(1, \operatorname{outdeg}(v)) \le 2^\kappa$, giving at most $W 2^\kappa$ leaf occurrences and hence
   $$\boxed{D\, W\, 2^\kappa \;\ge\; B_* \qquad \bigl(W = \Omega(p / 2^\kappa) = \Omega(p^{1 - \eta}) \text{ for } \kappa \le \eta \log_2 p\bigr).}$$
   *Proof:* The map degree $d(f) := \deg((f)_\infty)$ (with $d(\text{const}) = 0$) satisfies $d(f + g) \le d(f) + d(g)$, $d(fg) \le d(f) + d(g)$, and $d(1/f) = d(f)$ for all nonzero $f, g \in K(C)$. Structural induction over the unfolded formula bounds $d(\text{output}) \le D W 2^\kappa$, using $d \le 2^{d-1}$ for every integer $d \ge 1$. $\square$
3. *(Rational Postprocessing + $q$ Unit-Cost Order-$d$ Character Gates):* Let $E/\mathbb{F}_p$ ($p > 9$) have odd prime order $n$, let $2 \le d \mid (p - 1)$, and allow a program with at most $q$ order-$d$ character gates along any execution path whose specialized query rational functions have degree $\le D_q$ and whose ordinary leaf rational outputs have degree $\le D_o$ (plus an $H_0$-point lookup table and $u$ total errors, counting non-Boolean outputs as errors). Replacing each nonconstant ordinary leaf $r(P)$ by $0$ introduces at most $\deg(r) \le D_o$ new errors (points with $r(P) = 1$), reducing to a pure order-$d$ character decision tree (`W3.20`) with at most $u + D_o d^q$ errors and yielding:
   $$\boxed{M(S) \;\le\; u + H_0 + D_o d^q + D_q q d^q \sqrt{p} + D_q \frac{d^q - 1}{d - 1}.}$$
   For a $(\delta, K)$-balanced box with $u + H_0 \le c n / 2$ and fixed $d, q$:
   - Every rational formula with $L$ variable occurrences and $q$ unit-cost order-$d$ character gates (including Legendre $(x - a)^{(p-1)/2}$ gates!) has $D_q, D_o \le 3 L$, forcing **$L = \Omega_{\delta, K, d, q}(\sqrt{p})$** (and $L = \Omega(p)$ when query arguments have $D_q = O(1)$);
   - Every bounded-reuse rational DAG ($\kappa \le \eta \log_2 p$, $\eta < 1/2$) with $q$ unit-cost character gates obeys $3 W 2^\kappa d^q(q\sqrt{p} + 2) \ge c n / 2$, forcing **$W = \Omega(p^{1/2 - \eta})$**;
   - Every division-free depth-$h$ DAG with $W$ multiplication-input wires and $q$ unit-cost character gates obeys $D_q, D_o \le 3 (W / h)^h$, forcing **$W = \Omega(p^{1/(2h)})$** (`exp40` Part 2).

*Open Frontier:* Extending Theorems W3.22–W3.23 to arbitrarily many arbitrary-exponent power gates on **unrelated** rational bases, or to general unrestricted arithmetic DAGs with high reuse ($\kappa \ge \frac{1}{2}\log_2 p$) and growing multiplication depth ($h = \Omega(\log p)$), remains open.
