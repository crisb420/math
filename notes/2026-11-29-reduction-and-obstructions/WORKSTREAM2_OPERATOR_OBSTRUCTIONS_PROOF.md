# Workstream 2: Exact Operator-Algebra Rank Obstructions & 2D Plane-Partition Audit

**Epistemic Tag:** Conventional mathematical proofs (`Theorems W2.1`, `W2.2`, `Proposition W2.3`, `Theorems W2.4`, `W2.5`, `W2.6`, `W2.7`, `W2.8A`, `W2.8B`, `W2.8C`) + exact rational, exact multivariate $\mathbb{Q}[z]$ Bareiss, certified 80-digit `mpmath.iv` outward-rounded exact-rational weak-duality Kelley LP (`exp13`, `exp14`, `exp20`, `exp23`, `exp25`, `exp29`).
**Prior Art:** Carlos Stein Brito (`hexagon:2610.00692v1`, Oct 30, 2026) proved the graded-piece $\alpha \ge 1/2$ / $\rho \ge 1/\sqrt{2}$ barrier for $E = h$ (Proposition 3.1), proved sparse Heisenberg failure for infinite-complement mode sets (Proposition 4.1), and identified the $h < E$ "algebra much larger than the module" escape door in Remark 3.2.

---

## 1. Setting (Weight-Count Model of Brito §2–3)

Let $V = \bigoplus_{W \ge 0} V_W$ be a graded $\mathbb{Q}$-vector space with finite-dimensional homogeneous pieces, $\dim V_W$ nondecreasing in $W$, and regularly varying cumulative log-dimension
$$f(W) := \log_2 \dim V_{\le W} = (c + o(1)) W^\alpha \qquad (c > 0,\; \alpha \in (0, 1]).$$
Fix $\lambda \ge 1$, an acting weight $E$ with $\dim V_E \ge 2^\lambda$ (so $f(E) \ge \lambda - o(\lambda)$), and an operator weight $h = \gamma E$ ($\gamma > 0$). Consider any family of graded operators of Theorem B's shape indexed by $\mathscr{X}$ ($|\mathscr{X}| = 2^\lambda$):
$$P_{x,s,i}(V_W) \subseteq V_{W + s - h + i}, \qquad R_{v,s,i}(V_W) \subseteq V_{W + h - s - i} \qquad (0 \le i \le 2h),$$
$$Q_s(x, v) := \sum_{i=0}^{2h} P_{x,s,i} R_{v,s,i}.$$
On $V_E$, the pieces are $A_s(x, y, u, v) = \langle e_u, Q_s(x, v) e_y \rangle$ ($y, u \in \text{basis}(V_E)$). At the balanced piece $s = 0$, both orders pass through intermediate weight up to $E + h$, so the weight-count exponent is
$$\rho = \frac{f(E + h)}{2\lambda} + o(1).$$
*(Scope caveat, matching Brito §3: this bounds the weight-count cost $\rho$; a construction whose matrix ranks were exponentially smaller than $\dim V_{\le W}$ would lie outside the weight-count model.)*

---

## 2. Theorem W2.1 — Exchange-Symmetric Diagonal-Slice Obstruction

> **Main Result:** This closes Brito Remark 3.2's "algebra much larger than the module" ($h < E$) escape for **every** exchange-symmetric graded operator family whose identity holds on the vacuum $V_0$ — with **no** vertex-algebra assumption, **no** $\dim V_0 = 1$ assumption, and **no** bound on $\dim \mathcal{A}$.

### Theorem W2.1
Suppose the operator family $\{P_{x,s,i}, R_{v,s,i}\}$ satisfies on **even one single nonzero vector** $e_0 \in V_{W_0}$ (at some weight $W_0 \ge 0$, normalized with dual functional $\langle e_0 | e_0 \rangle = 1$):
- **(a) Exchange symmetry on $e_0$:** $\langle e_0 | Q_s(x, v) | e_0 \rangle = \langle e_0 | \sum_{j=0}^{2h} \widetilde{R}_{v,s,j} \widetilde{P}_{x,s,j} | e_0 \rangle$ for some graded operators $\widetilde{P}_{x,s,j}(V_W) \subseteq V_{W + s - h + j}$, $\widetilde{R}_{v,s,j}(V_W) \subseteq V_{W + h - s - j}$ (in particular, $\widetilde{R} = R, \widetilde{P} = P$);
- **(b) Support on $e_0$:** $\langle e_0 | Q_s(x, v) | e_0 \rangle = 0$ for $|s| > W_0 + h$;
- **(c) Nondegenerate pairing on $e_0$:** $\sum_{s = -(W_0 + h)}^{W_0 + h} \langle e_0 | Q_s(x, v) | e_0 \rangle = d [x = v]$ for a scalar $d$ that is **nonzero in the working field** (e.g., $d \in \mathbb{Q} \setminus \{0\}$).

Then for every $|s| \le W_0 + h$, the $|\mathscr{X}| \times |\mathscr{X}|$ matrix $M_s(x, v) := \langle e_0 | Q_s(x, v) | e_0 \rangle$ satisfies
$$\operatorname{rank}(M_s) \le (2h + 1) \min\!\bigl(\dim V_{\le W_0 + h - s},\; \dim V_{\le W_0 + h + s}\bigr) = (2h + 1) \dim V_{\le W_0 + h - |s|},$$
and consequently
$$2^\lambda = |\mathscr{X}| \le (2h + 1) \sum_{s = -(W_0 + h)}^{W_0 + h} \dim V_{\le W_0 + h - |s|} \le (2W_0 + 2h + 1)(2h + 1) \dim V_{\le W_0 + h},$$
i.e.,
$$\lambda \le f(W_0 + h) + O(\log(W_0 + h)).$$

**Proof.** Fix $|s| \le W_0 + h$.
1. Expanding the first order by inserting a basis $\{e_\sigma\}$ of $V_{W_0 + h - s - i}$ gives
   $$M_s(x, v) = \sum_{i=0}^{2h} \sum_{\sigma} \langle e_0 | P_{x,s,i} | e_\sigma \rangle \cdot \langle e_\sigma | R_{v,s,i} | e_0 \rangle.$$
   Because $e_0$ is fixed, the left factor depends only on $(x, (i, \sigma))$ and the right factor depends only on $(v, (i, \sigma))$. For $0 \le i \le 2h$, the intermediate weight satisfies $W_0 + h - s - i \le W_0 + h - s$, so $\operatorname{rank}(M_s) \le \sum_{i=0}^{2h} \dim V_{W_0 + h - s - i} \le (2h + 1) \dim V_{\le W_0 + h - s}$.
2. Expanding the exchanged order (a) by inserting a basis $\{e_\tau\}$ of $V_{W_0 + s - h + j}$ gives
   $$M_s(x, v) = \sum_{j=0}^{2h} \sum_{\tau} \langle e_0 | \widetilde{R}_{v,s,j} | e_\tau \rangle \cdot \langle e_\tau | \widetilde{P}_{x,s,j} | e_0 \rangle.$$
   Again the two factors separate $x$ from $v$, and $W_0 + s - h + j \le W_0 + s + h$, so $\operatorname{rank}(M_s) \le (2h + 1) \dim V_{\le W_0 + h + s}$.
3. Since both bounds apply to the **same** matrix $M_s(x, v)$, $\operatorname{rank}(M_s) \le (2h + 1) \dim V_{\le W_0 + h - |s|}$.
4. By (b) and (c), $\sum_{|s| \le W_0 + h} M_s = d \cdot I_{|\mathscr{X}|}$, which has rank $|\mathscr{X}| = 2^\lambda$. Subadditivity of matrix rank gives the claimed inequality. $\square$

### Corollaries of Theorem W2.1
- **Corollary W2.1a (Vacuum-Valid Families: $W_0 = 0$ or $W_0 = o(E)$):**
  $\lambda \le f(h) + O(\log h)$. Letting $E_{\min}$ be the least weight with $f(E_{\min}) \ge \lambda$, we have both $E \ge E_{\min}$ and $h \ge (1 - o(1)) E_{\min}$, so
  $$\rho = \frac{f(E + h)}{2\lambda} \ge \frac{f(2 E_{\min})}{2 f(E_{\min})} - o(1) = 2^{\alpha - 1} - o(1).$$
  Combining with Brito's Remark 3.3 bound $\rho \ge 2^{-\alpha} - o(1)$ yields
  $$\rho \ge \max\!\bigl(2^{\alpha - 1},\; 2^{-\alpha}\bigr) - o(1) \ge \frac{1}{\sqrt{2}} - o(1) \qquad \forall \alpha \in (0, 1],\; \forall \gamma > 0.$$
- **Corollary W2.1b (Weight-Localized Threshold $W_0 = \delta E$ and Capacity Utilization $r = \lambda / f(E)$):**
  Define the capacity utilization ratio $r := \lambda / f(E) \in (0, 1]$. For any $\delta \in [0, 1]$, Theorem W2.1 on $V_{W_0}$ gives $\lambda \le \min(f(E), f((\delta + \gamma) E)) + o(\lambda)$, i.e., $r \le \min(1, (\delta + \gamma)^\alpha) + o(1)$. Combined with $\rho = \frac{f(E+h)}{2\lambda} + o(1) = \frac{(1+\gamma)^\alpha}{2 r} + o(1)$ and Brito's bound $\rho \ge 2^{-\alpha} - o(1)$, this yields
  $$\rho \ge \max\!\left(\frac{(1 + \gamma)^\alpha}{2},\; \frac{(1 + \gamma)^\alpha}{2(\delta + \gamma)^\alpha},\; 2^{-\alpha}\right) - o(1).$$
  - **Saturated regime ($r \to 1$, i.e., $\lambda \sim f(E)$):** $\lambda \le f((\delta + \gamma)E) + o(\lambda)$ forces $\delta + \gamma \ge 1$ directly (so $W_0 + h \ge (1 - o(1)) E$).
  - **General (nonsaturated) regime ($r \in (0, 1]$):** $\delta + \gamma \ge 1$ is **not** necessary without saturation! *(Audit counterexample: at $\alpha = 0.65, \delta = 0.40, \gamma = 0.55$, we have $\delta + \gamma = 0.95 < 1$, yet setting $r = (\delta+\gamma)^\alpha \approx 0.96721$ gives $\max(0.66479, 0.68733, 0.63728) = 0.68733 < 1/\sqrt{2} \approx 0.70711$; this refutes the unqualified inference from the inequalities, without constructing an operator family.)* From the exact displayed lower bound, beating $\rho < 1/\sqrt{2}$ in the general weight-count model requires the exact necessary conditions:
    $$\alpha > \frac{1}{2}, \qquad \gamma < 2^{1/(2\alpha)} - 1, \qquad \delta + \gamma > (1 + \gamma)\, 2^{-1/(2\alpha)}$$
    (equivalently, $W_0 + h \ge (1 - o(1)) E_{\min}$ where $f(E_{\min}) = \lambda$, meaning at every weight space $V_W$ with $W < E_{\min} - h$ — or $W < (1-\gamma)E$ under saturation $r \to 1$ — at least one of exchange symmetry (a), support (b), or nondegenerate pairing (c) must fail).

---

## 3. Theorem W2.2 — Exact All-Weight Rank Floor Without Exchange Symmetry (Constrained Domain)

Even if exchange symmetry (a) is **dropped completely** on $V_W$ ($W < E$), assuming the **full operator crossing identity** (not merely Theorem W2.1's 1-vector slice!) on every weight space $V_W$ for $W \in [0, E]$ gives an exact closed-form asymptotic envelope strictly sharper than the vacuum $V_{\le 2h}$ bound $2^{-\log_3 2} \approx 0.64576$. *(Finite-weight inequalities carry an explicit $+O(\log(E+h))$ additive term from the $(2W+2h+1)(2h+1)$ polynomial factor.)*

### Theorem W2.2
Suppose that for every weight $W \in [0, E]$, the operator family satisfies the **full operator support and pairing identities on $V_W$** (no exchange symmetry assumed for $W < E$):
- **(b$_{\text{full}}$)** $Q_s(x, v)\big|_{V_W} = 0$ for all $|s| > W + h$, and
- **(c$_{\text{full}}$)** $\sum_{s = -(W+h)}^{W+h} Q_s(x, v)\big|_{V_W} = d_W [x = v]\, I_{V_W}$ for a scalar $d_W \ne 0$ in the working field,

with $h = \gamma E$ ($\gamma > 0$) and regularly varying $f(W) = (c + o(1)) W^\alpha$. Then:
1. For each $W \in [0, E]$, viewing $\sum_{|s|\le W+h} A_s^{(W)} = d_W I_{|\mathscr{X}| \cdot \dim V_W}$ as an $(|\mathscr{X}| \dim V_W) \times (|\mathscr{X}| \dim V_W)$ matrix (whose $s$-th term factors through intermediate weights $\le 2W + 2h$ with at most $2h+1$ sub-terms), rank subadditivity gives
   $$2^\lambda \cdot \dim V_W \le (2W + 2h + 1)(2h + 1) \dim V_{\le 2W + 2h}.$$
   Since $\dim V_W$ is nondecreasing in $W$, $\dim V_W \ge \dim V_{\le W} / (W + 1)$, so $\log_2 \dim V_W \ge f(W) - \log_2(W + 1)$, yielding the **constrained** optimization
   $$\lambda \le \min_{0 \le W \le E} \bigl(f(2W + 2h) - f(W)\bigr) + O(\log(E + h)).$$
   *(Remark: Theorem W2.1's weaker 1-vector slice $\langle e_0 | \sum_s Q_s | e_0 \rangle = d[x=v]$ forces crossing rank only $|\mathscr{X}|$, not $|\mathscr{X}| \dim V_W$; the full operator identity (c$_{\text{full}}$) on all of $V_W$ is essential for subtracting $f(W)$.)*
2. Setting $g(W) := c(2W + 2h)^\alpha - c W^\alpha$, the unconstrained stationary point is
   $$W^*(\alpha) = \frac{h}{2^{\alpha/(1-\alpha)} - 1} \qquad (\alpha \in (0, 1)),$$
   which satisfies $W^*(\alpha) < h$ if and only if $\alpha > 1/2$ ($W^*(1/2) = h$, and $W^*(\alpha) > h$ for $\alpha < 1/2$). On the constrained interval $W \in [0, E]$, the minimizer is $W_{\text{opt}} = \min(W^*(\alpha), E)$:
   - **Interior branch ($W^*(\alpha) \le E$, i.e., $\gamma \le 2^{\alpha/(1-\alpha)} - 1$):**
     $$\min_{0 \le W \le E} g(W) = g(W^*(\alpha)) = c h^\alpha \Phi(\alpha), \qquad \Phi(\alpha) := \bigl(2^{\alpha/(1-\alpha)} - 1\bigr)^{1 - \alpha}.$$
   - **Boundary branch ($W^*(\alpha) > E$, i.e., $\gamma > 2^{\alpha/(1-\alpha)} - 1$):**
     $$\min_{0 \le W \le E} g(W) = g(E) = c\bigl((2 + 2\gamma)^\alpha - 1\bigr) E^\alpha.$$
3. **Active branch $\alpha \in (1/2, 1)$:** Writing $r = \lambda / f(E) \le \min(1, \gamma^\alpha \Phi(\alpha)) + o(1)$ in the interior branch, the cost is $\rho \ge \frac{(1+\gamma)^\alpha}{2 \min(1, \gamma^\alpha \Phi(\alpha))} - o(1)$, minimized at $\gamma^*(\alpha) := \Phi(\alpha)^{-1/\alpha} = \bigl(2^{\alpha/(1-\alpha)} - 1\bigr)^{-(1-\alpha)/\alpha}$ where
   $$\frac{W^*(\alpha)}{E} = \frac{\gamma^*(\alpha)}{2^{\alpha/(1-\alpha)} - 1} = \bigl(2^{\alpha/(1-\alpha)} - 1\bigr)^{-1/\alpha} < 1 \qquad \forall \alpha \in (1/2, 1),$$
   so $W^*(\alpha) < E$ holds strictly inside $[0, E]$! Consequently, for all $\alpha \in (1/2, 1)$ and all $\gamma > 0$:
   $$\rho(\alpha, \gamma) \ge \rho_{\text{all-wt}}^*(\alpha) - o(1), \qquad \rho_{\text{all-wt}}^*(\alpha) := \frac{1}{2}\Bigl(1 + \Phi(\alpha)^{-1/\alpha}\Bigr)^\alpha.$$
   *(For $\alpha \le 1/2$, Brito's Prop. 3.1(ii) already gives $\rho \ge 2^{-\alpha} \ge 1/\sqrt{2}$, and the boundary branch $W = E$ yields the even stronger bound $\rho \ge \max(2^{-\alpha}, \frac{(1+\gamma)^\alpha}{2((2+2\gamma)^\alpha - 1)}) \ge 1/\sqrt{2}$.)*
4. **Key exact values on the active branch $\alpha \in (1/2, 1)$ (`exp13` Part 1, 40-digit `mpmath`):**
   - At $\alpha = 1/2$: $\Phi(1/2) = 1$, $\gamma^* = 1$, $W^*/E = 1$, $\rho_{\text{all-wt}}^*(1/2) = 1/\sqrt{2} = 0.707107$.
   - At $\alpha = 2/3$ (2D plane partitions): $W^* = h/3$, $\Phi(2/3) = 3^{1/3} < 2^{2/3}$. At $\gamma = 1/2$ ($h = E/2$), the capacity inequality forces underutilization $r = \lambda / f(E) \le (3/4)^{1/3}$, giving $\rho \ge 3^{1/3}/2 \approx 0.72112 > 1/\sqrt{2}$ (**so $h = E/2$ cannot beat $1/\sqrt{2}$ in the weight-count model**, though it is not excluded as an arbitrary operator family without a target-cost requirement). The sharpest surviving ratio is $\gamma^* = 1/\sqrt{3} \approx 0.577350$ ($W^*/E = 1/(3\sqrt{3}) \approx 0.19245 < 1$), with $\rho_{\text{all-wt}}^*(2/3) = \frac{1}{2}(1 + 1/\sqrt{3})^{2/3} \approx 0.677520$.
   - Global minimum over $\alpha \in (1/2, 1)$: **$\rho_{\text{all-wt}}^{\min} = 0.677268646139\ldots$** at $\alpha^* = 0.6500591\ldots$, $\gamma^* = 0.5949126\ldots$, $W^*/E = 0.22671\ldots < 1$.
   - As $\alpha \to 1^-$: $\Phi(\alpha) \to 2$, $\gamma^* \to 1/2$, $W^*/E \to 0$, $\rho_{\text{all-wt}}^*(\alpha) \to 3/4 = 0.75$.

**Proof.** Differentiating $g(W) = c(2W + 2h)^\alpha - c W^\alpha$ shows $g'(W) = 0 \iff 2(2W+2h)^{\alpha - 1} = W^{\alpha - 1} \iff W = W^*(\alpha) = h/(2^{\alpha/(1-\alpha)} - 1)$, with $g'(W) < 0$ for $W < W^*$ and $g'(W) > 0$ for $W > W^*$. Hence on $[0, E]$, $g$ is uniquely minimized at $W_{\text{opt}} = \min(W^*(\alpha), E)$, yielding the two piecewise branches. For $\alpha \in (1/2, 1)$, $2^{\alpha/(1-\alpha)} - 1 > 1$, so at $\gamma = \gamma^*(\alpha)$ we have $W^*/E = (2^{\alpha/(1-\alpha)} - 1)^{-1/\alpha} < 1$, confirming the interior branch applies. $\square$

---

## 4. Concrete Operator Candidate Audit: 2D Plane-Partition MacMahon Fock Space $V_{\text{pp}}$

### Proposition W2.3 (All-Weight Invariant-Subspace & Triangular Dual Construction on $V_{\text{pp}}$)
Let $V_{\text{pp}} = \mathbb{Q}[t_k^{(a)} : k \ge 1,\; 1 \le a \le k]$ with $\deg(t_k^{(a)}) = k$, so $\dim (V_{\text{pp}})_W = \mathrm{pp}(W)$ (MacMahon plane partitions, $\log_2 \mathrm{pp}(W) \sim c W^{2/3}$, $\alpha = 2/3$). Define mode operators $u[r]$ by Anthropic eq. (47) restricted per color $a$ to modes $S_a = \{a, a+1, \dots\}$, and $Q_s(u, v)$ by eq. (48). Then:
1. **All-weight invariant-subspace proof of Lemma 9(a), (b), (c):** Embed $V_{\text{pp}} \hookrightarrow \widetilde{V} := \mathbb{Q}[t_k^{(a)} : k \ge 1,\; a \ge 1]$ (the full multi-color Heisenberg Fock space, where Lemma 9 holds identically as a tensor product of independent copies of Anthropic Appendix B). For any allowed generator $t_n^{(a)}$ ($n \ge a$), every creation coefficient $\binom{l-1}{n-1}$ vanishes for $1 \le l < n$ (hence for all $1 \le l < a$), so no forbidden variable $t_l^{(a)}$ ($l < a$) is ever created. Meanwhile, every missing annihilation operator $\nabla_k^{(a)}$ ($1 \le k < a$) differentiates a variable absent from $V_{\text{pp}}$, so it acts identically as $0$ on $V_{\text{pp}}$. Therefore the ambient operators $u[r]$ preserve the subspace $V_{\text{pp}} \subset \widetilde{V}$, and $V_{\text{pp}}$ **inherits Lemma 9(a), (b), (c) at every weight $E, h \ge 0$ unconditionally** (contrasting Brito Prop. 4.1's infinite-complement obstruction).
2. **All-weight triangular dual construction (Lemma 10 analogue without missing low modes):** For each color $a \ge 1$ and mode $n \ge a$, define the degree-$n$ annihilation polynomial (suggested via external review):
   $$F_{n, a}(k) := k(k+1)\cdots(k+a-1)\prod_{s=a}^{n-1}(k - s).$$
   Notice that $F_{n, a}(k)$ vanishes at every $k \in \{0, -1, \dots, -(a-1)\}$ and at every allowed mode $k \in \{a, a+1, \dots, n-1\}$, while
   $$F_{n, a}(n) = \frac{(n + a - 1)!}{(n - 1)!} \cdot (n - a)! \ne 0$$
   *(regression check: at $n = 3, a = 2$, $F_{3,2}(3) = 3 \cdot 4 \cdot (3 - 2) = 12 = \frac{4!}{2!} \cdot 1!$; note that `exp14` evaluated $F_{n,a}/k$ directly by product loops rather than the earlier typographical denominator $(a-1)!$)*. Because $\left\{\binom{-k-1}{j-1} = (-1)^{j-1} \frac{(k+1)\cdots(k+j-1)}{(j-1)!}\right\}_{j=a}^{n}$ spans all polynomials of degree $\le n - 1$ divisible by $(k+1)\cdots(k+a-1)$, the quotient $F_{n,a}(k)/k$ expands uniquely as a $\mathbb{Q}$-linear combination $\sum_{j=a}^{n} c_{n,a,j} \binom{-k-1}{j-1}$ using **only allowed modes $j \ge a$**! Setting $y_n^{(a)} := \sum_{j=a}^{n} c_{n,a,j} t_j^{(a)} \in (V_{\text{pp}})_{\le n}$ and $a^\mu := \prod y_{n_i}^{(a_i)}$ yields an exact triangular/diagonal pairing $a^\mu[-h] t^\nu = D_\mu [\mu = \nu]$ ($D_\mu \ne 0$) for **every weight $h \ge 1$**! *(Verified explicitly in exact $\mathbb{Q}$ arithmetic for $1 \le a \le n \le 10$ and full diagonal pairing through $h = 5$ in `exp14`, alongside `exp13`'s `332/332` Lemma 9 checks; these finite checks accompany the structural argument and are not a machine-checked formalization of all weights.)*
3. **Why $V_{\text{pp}}$ does not beat $1/\sqrt{2}$:**
   - The colored Heisenberg VOA itself gives weight count $\rho = 2^{2/3 - 1} = 2^{-1/3} \approx 0.7937 > 1/\sqrt{2}$ (and `exp14` checks actual matrix ranks of $A_s$ directly).
   - By **Theorem W2.1**, **no** larger exchange-symmetric operator algebra on $V_{\text{pp}}$ valid on $V_0$ can beat $1/\sqrt{2}$ in the weight-count model.
   - **Weight-localized color-changing candidate audit (`exp13` Part 3):** Single-mode weight-0 generators $E_{a,b}(k) = t_k^{(a)} \nabla_k^{(b)}$ number only $O(E^3) = 2^{O(\log E)}$ against the $2^{\Theta(E^{2/3})}$ label deficit between $\mathrm{pp}(E)$ and $\mathrm{pp}(h)$.

---

## 5. Theorem W2.4 — Universal Minor-Support Dual Obstruction for Grouped Noncommuting Tensor Powers ($N_0 \le 4$, `exp20`)

In the grouped tensor-power architecture ($N_0 \ge 2$, $d = N_0^2$, $k$ fixed rational matrices $M_1, \dots, M_k \in M_d(\mathbb{Q})$ with $\sum_{i=1}^k M_i = I_d$, not assumed commuting; $A_\alpha(t) = [z^\alpha](\sum_i z_i M_i)^{\otimes t}$, piece count $\binom{t+k-1}{k-1} = \operatorname{poly}(\log N)$), Schur–Weyl duality gives $\operatorname{rank} A_\alpha(t) = \sum_{\lambda \vdash t,\, \ell(\lambda) \le d} f^\lambda \operatorname{rank}([z^\alpha] S_\lambda(M(z)))$, and the minor-support Gibbs-entropy dual certifies $\rho \le \frac{\log_2(\sum 2^{-a_i}) + \log_2(\sum 2^{-b_i})}{4 \log_2 N_0}$ subject to
$$\sum_{i=1}^r a_i \le \tau \cdot q \quad (\forall q \in P_r(M)), \qquad \sum_{i=1}^r b_i \le -\tau \cdot q' \quad (\forall q' \in P_r(\Gamma M)) \qquad (r = 1, \dots, d),$$
where $P_r(M)$ is the set of exponent vectors appearing in any $r \times r$ minor of $M(z) = \sum_i z_i M_i$.

### Theorem W2.4 (Unconditional Minor-Support Dual Floor for All $N_0 \ge 2$ and All $k \ge 1$)
Let $N_0 \ge 2$, $d = N_0^2$, $k \ge 1$, and let $M_1, \dots, M_k \in M_d(\mathbb{Q})$ be **any** matrices (commuting or noncommuting, signed or unsigned, arbitrary ranks) satisfying $\sum_{i=1}^k M_i = I_d$. Then every feasible minor-support dual certificate $(a, b, \tau)$ satisfies
$$\rho_{\mathrm{dual}}(a, b, \tau) \ge \rho_{\min}^{\mathrm{minor}}(N_0) := \frac{\log_2\!\left(\frac{(1 + (d-2) y^* + (y^*)^2)^2}{y^*}\right)}{4 \log_2 N_0}, \qquad y^* := \frac{-(d-2) + \sqrt{(d-2)^2 + 12}}{6}.$$
In particular, **NO minor-support dual certificate can beat $\rho = 1/\sqrt{2} = 0.70710678\ldots$ for any $N_0 \in \{2, 3, 4\}$ (regardless of $k$, noncommutativity, or signed cancellation!)**:
- **$N_0 = 2$ ($d = 4$, $y^* = 1/3$):** $\rho_{\min}^{\mathrm{minor}}(2) = \frac{8 - 3\log_2 3}{4} = \mathbf{0.811278124459\ldots > 1/\sqrt{2}}$ (IMPOSSIBLE);
- **$N_0 = 3$ ($d = 9$):** $\rho_{\min}^{\mathrm{minor}}(3) = \mathbf{0.762702540290\ldots > 1/\sqrt{2}}$ (IMPOSSIBLE);
- **$N_0 = 4$ ($d = 16$):** $\rho_{\min}^{\mathrm{minor}}(4) = \mathbf{0.726827979089\ldots > 1/\sqrt{2}}$ (IMPOSSIBLE);
- **$N_0 = 5$ ($d = 25$):** $\rho_{\min}^{\mathrm{minor}}(5) = \mathbf{0.702678563015\ldots < 1/\sqrt{2}}$ (**first local dimension where Theorem W2.4's lower bound no longer excludes a crossing**; attainability remains unproved; $N_0 = 8 \implies 0.6629$, $N_0 \to \infty \implies 1/2$).

**Proof.** Let $I_+ = \{i : M_i \ne 0\} \ne \emptyset$. Because the partial transpose $\Gamma$ is a bijection on the $d^2$ matrix coordinates, $M_i \ne 0 \iff \Gamma(M_i) \ne 0$, so $P_1(M) = P_1(\Gamma M) = \{e_i : i \in I_+\}$. Shifting $\tau \mapsto \tau - c\mathbf{1}$ (which maps $(a, b) \mapsto (a - c\mathbf{1}, b + c\mathbf{1})$ and leaves all inequalities and the objective invariant), normalize $\min_{i \in I_+} \tau_i = 0$ (attained at $i_0 \in I_+$) and $\max_{i \in I_+} \tau_i = \Delta \ge 0$ (attained at $i_1 \in I_+$).

1. **Constraints at $r = 1$ and $r = d$:** Feasibility at $r = 1$ gives $a_1 \le 0$ and $b_1 \le -\Delta$. Since $\det M(\mathbf{1}) = \det \Gamma(M(\mathbf{1})) = \det I_d = 1 \ne 0$, both $P_d(M)$ and $P_d(\Gamma M)$ are nonempty; every $q \in P_d(M)$ has $|q| = d$ and support in $I_+$, so $\tau \cdot q \le d\Delta$ and $-\tau \cdot q' \le 0$, giving $\sum_{i=1}^d a_i \le d\Delta$ and $\sum_{i=1}^d b_i \le 0$.
2. **Perturbation Lemma at $r = d - 1$:** Put $A := M_{i_0} \ne 0$ and evaluate $M(\mathbf{1} + t e_{i_0}) = I_d + t A$.
   - If $A$ has any off-diagonal entry $A_{r_1, c_1} \ne 0$ ($r_1 \ne c_1$), let $S := \{1, \dots, d\} \setminus \{r_1, c_1\}$ ($|S| = d - 2$). Expanding the $(d-1)\times(d-1)$ minor on $(\{r_1\}\cup S) \times (\{c_1\}\cup S)$ gives $\det((I_d + tA)_{\{r_1\}\cup S,\, \{c_1\}\cup S}) = t A_{r_1, c_1} + O(t^2) \ne 0$.
   - If $A$ is purely diagonal with $A_{r_1, r_1} \ne 0$, pick any $S \subseteq \{1, \dots, d\} \setminus \{r_1\}$ of size $d - 2$; the principal minor $(1 + t A_{r_1, r_1}) \prod_{s \in S} (1 + t A_{s,s})$ vanishes at $t = -1/A_{r_1, r_1}$ while equaling $1$ at $t = 0$, so it is nonconstant in $t$.
   In both cases, some $(d-1)\times(d-1)$ minor of $M(z)$ contains a nonzero monomial $z^q$ with $q_{i_0} \ge 1$, so $\tau \cdot q \le (d - 2)\Delta$, giving $\sum_{i=1}^{d-1} a_i \le (d - 2)\Delta$. Applying the identical argument to $\Gamma(M(\mathbf{1} + t e_{i_1})) = I_d + t\Gamma(M_{i_1})$ ($\Gamma(M_{i_1}) \ne 0$) yields a monomial $q' \in P_{d-1}(\Gamma M)$ with $q'_{i_1} \ge 1$, hence $-\tau \cdot q' \le -\Delta$ and $\sum_{i=1}^{d-1} b_i \le -\Delta$.
3. **Exact convex minimization:** Writing $a_1 = -s$ ($s \ge 0$) and $a_d = 2\Delta + w$, any $w < 0$ leaves $\sum_{i=2}^{d-1} a_i \le (d-2)\Delta + s$ unchanged while strictly increasing $2^{-a_d}$, so $w \ge 0$ at optimum and $\sum_{i=2}^{d-1} a_i \le (d-2)\Delta + s - w$. By Jensen's inequality,
   $$\sum_{i=1}^d 2^{-a_i} \ge F(s, w) := 2^s + (d-2) 2^{-\Delta - \frac{s-w}{d-2}} + 2^{-2\Delta - w}.$$
   Since $F$ is strictly convex on $\mathbb{R}_{\ge 0}^2$ with $\partial_s F(0,0) = \ln 2 \cdot (1 - 2^{-\Delta}) \ge 0$ and $\partial_w F(0,0) = \ln 2 \cdot (2^{-\Delta} - 2^{-2\Delta}) \ge 0$, its unique global minimum on $\mathbb{R}_{\ge 0}^2$ is $(0, 0)$, giving $\sum 2^{-a_i} \ge 1 + (d-2)2^{-\Delta} + 2^{-2\Delta}$. Symmetrically, writing $b_1 = -\Delta - s$ and $b_d = \Delta + w$ ($s, w \ge 0$) gives $\sum 2^{-b_i} \ge 2^\Delta (1 + (d-2)2^{-\Delta} + 2^{-2\Delta})$. Setting $y := 2^{-\Delta} \in (0, 1]$, the product is at least $h(y) := (1 + (d-2)y + y^2)^2 / y$, uniquely minimized on $(0, 1]$ at $3 y^2 + (d-2)y - 1 = 0$, i.e., $y = y^*$. $\square$

*(Scope note: Theorem W2.4 obstructs the **minor-support outer relaxation** at $N_0 \le 4$; it does NOT rule out true beyond-minor Schur-block cancellations $[z^\alpha] S_\lambda(M(z)) = 0$ inside the polytope interior, nor minor-support certificates at $N_0 \ge 5$!)*

### Selected Branch Analysis, Sampled Rational Representatives ($N_0 = 2, k = 3$), and All-Depth Coefficient-Face Obstruction (`exp20`, `exp23` Part 2)
- **Exact-GCM 50-digit certificate verified on 3-piece Brauer:** `rho_hi = 0.96837589771991243601...` (matches and tightens the `1e-9`-slack reference `0.9683758982...` by `5e-10`).
- **Selected branch analysis and sampled rational representatives of $M_1 = \Gamma(s t^\top) = (S \otimes T^\top) F$, $M_2 = u v^\top$, $M_3 = I_4 - M_1 - M_2$ ($\operatorname{rank} M_3 \le 2$, $\operatorname{rank} \Gamma M_3 \le 2$, $[M_1, M_2] \ne 0$):**
  Under local equivalence $X = S T^\top$, $\operatorname{rank}(I_4 - M_1) \le 3$ forces $M_1$ to have eigenvalue $+1$ (six canonical algebraic branches: $X = I_2$, $X = -I_2$ [proved commuting-only], Jordan $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $\mathrm{diag}(1, \lambda)$, $\det X = 1$, and $\operatorname{rank} X = 1$). Note that `exp20` samples finite rational coordinate grids stopping at 3 hits per branch; this is a **sampled-representative analysis**, not an exhaustive classification of all rational parameters. Across the sampled noncommuting families + signed/skew/nilpotent $k = 3, 4$ pencils:
  - `BranchA` ($X = I_2$, sampled noncommuting shears `[[1,1],[0,1]]`, `[[1,2],[-1,1]]`, etc.) is spectrally identical to Brauer (`rho_hi = 0.9683758977`, exact $t=2$ max `49`, exact $t=3$ max `625 = 25*25`).
  - `BranchC_Jordan` (sampled non-diagonalizable Jordan block $X = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$) achieves genuine beyond-minor rank drops relative to Brauer (`t=2` max `44` vs `49`; `t=3` max `621 = 27*23` vs `625`), yet is **now completely closed across ALL tensor powers $t \ge 1$** by the analytic coefficient-face obstruction below.
- **Analytic Coefficient-Face Obstruction (all-depth actual-rank lower bound, `exp23` Part 2):**
  *(Following external audit of `72ca329`:)* Let $(A, C) = (M_i, M_j)$ (or $(\Gamma M_i, \Gamma M_j)$) be any ordered pair in a pencil with $A$ invertible, let $z$ be the algebraic multiplicity of eigenvalue $0$ in $D := A^{-1} C$ ($\ell := d - z$), and suppose the opposite-flattening pair $(\Gamma A, \Gamma C)$ is rank-additive: $\operatorname{rank}(\Gamma(A + C)) = r + s$ where $r = \operatorname{rank}(\Gamma A)$, $s = \operatorname{rank}(\Gamma C)$. Restricting $(z_1 M_1 + \dots + z_k M_k)^{\otimes t}$ to the two-variable face $(u A + v C)^{\otimes t}$ gives on the $(t - a, a)$ coefficient piece $\operatorname{rank}_M(a) \ge \binom{t}{a} z^{t-a} \ell^a$ and $\operatorname{rank}_\Gamma(a) = \binom{t}{a} r^{t-a} s^a$. Summing $\sqrt{\operatorname{rank}_M(a)\operatorname{rank}_\Gamma(a)} \ge \binom{t}{a}(\sqrt{zr})^{t-a}(\sqrt{\ell s})^a$ over $0 \le a \le t$ gives $\max_a \operatorname{rank}_M(a)\operatorname{rank}_\Gamma(a) \ge (\sqrt{zr} + \sqrt{\ell s})^{2t} / (t + 1)^2$, proving the **all-depth actual-rank lower bound** (bypassing the minor-support relaxation completely!):
  $$\rho_{\mathrm{actual}} \ge \frac{\log_2\!\bigl(\sqrt{z r} + \sqrt{\ell s}\bigr)}{2 \log_2 N_0}.$$
  **Independent verification on all 3 published `BranchC_Jordan` representatives (`exp23` Part 2):** Every one of the three satisfies $\chi_{A^{-1} C}(x) = x^3(x + 1)$ ($z = 3, \ell = 1$) with $r = \operatorname{rank}(\Gamma A) = 1$, $s = \operatorname{rank}(\Gamma C) = 2$, and $\operatorname{rank}(\Gamma(A + C)) = 3 = r + s$, proving unconditionally across **every tensor power $t \ge 1$** (closing those three explicit representatives, though not every conceivable Jordan family):
  $$\rho_{\mathrm{actual}}(\text{BranchC\_Jordan}\#1,2,3) \ge \frac{\log_2(\sqrt{3} + \sqrt{2})}{2} = \frac{\log_2(5 + 2\sqrt{6})}{4} = \mathbf{0.8268199503\ldots > \frac{1}{\sqrt{2}}}.$$

---

## 5B. Exact Valuation-Pivoted Bareiss Oracle, Theorem W2.5 (Rank-1-Split $k = 3$ Obstruction for ALL $N_0 \ge 2$), and Structured $N_0 = 5, 6$ Hunt (`exp23`)

### 5B.1 Exact Valuation-Pivoted Fraction-Free Bareiss Smith-Valuation Oracle (`exp23` Part 1)
To evaluate minor-support dual certificates at $N_0 \ge 5$ ($d = 25$, where $\binom{50}{25} - 1 = 1.264 \times 10^{14}$ minors make exhaustive minor enumeration impossible) and $N_0 = 6$ ($d = 36$, $\binom{72}{36} - 1 = 4.42 \times 10^{20}$ minors), observe that for any rational weight vector $\tau \in \mathbb{Q}^k$, the monomial weight valuation $v_\tau(f) := \min_{q \in \operatorname{supp}(f)} (\tau \cdot q)$ extends to a discrete valuation on the fraction field $\mathbb{Q}(z_1, \dots, z_k)$ with valuation ring $R_\tau = \{f/g : v_\tau(f) \ge v_\tau(g)\}$ (a discrete valuation ring / PID!). Choosing at step $r$ a nonzero pivot in the remaining $(d-r) \times (d-r)$ submatrix minimizing $v_\tau$, fraction-free multivariate Bareiss elimination over $\mathbb{Q}[z_1, \dots, z_k]$ produces exact nested minors $p_1, \dots, p_d$ whose valuations satisfy $v_\tau(p_r) = \mu_r(\tau) = \min_{r\text{-minors } D} v_\tau(D) = \nu_1 + \dots + \nu_r$ (already convex: $\nu_1 \le \dots \le \nu_d$!) with explicit singularity rejection whenever the remaining block vanishes identically.
- **Verification (`exp23` Part 1):** `20/20` exact comparisons against exhaustive minor enumeration ($d = 4$) and exact mod-$p$ univariate Bareiss ($d = 9$) with `0` discrepancies; singular pencil explicitly rejected.
- **Benchmarks:** Structured $d = 25$ ($N_0 = 5$) Brauer control certified by **100% exact multivariate $\mathbb{Q}[z]$ Bareiss + 50-digit `mpmath.iv`** in **`964` exact polynomial divisions (`0.13s`)** $\implies$ `rho_hi = 0.8888965654`; structured $d = 36$ ($N_0 = 6$) Brauer control certified in **`2,020` exact polynomial divisions (`14.99s`)** $\implies$ `rho_hi = 0.88620464`!

### 5B.2 Theorem W2.5 — Unconditional All-Quadrant Rank-1-Split $k = 3$ Minor-Support Obstruction for ALL $N_0 \ge 2$
Theorem W2.4 leaves $N_0 \ge 5$ open to minor-support certification, raising the natural question of whether the $k = 3$ rank-1-split template ($\operatorname{rank} M_1 = 1$, $\operatorname{rank} \Gamma M_2 = 1$, $M_3 = I_d - M_1 - M_2$ — which contains Brauer, Signed Brauer, and the entire $N_0 = 2$ noncommuting ansatz) can cross $1/\sqrt{2}$ once $N_0 \ge 5$. **Theorem W2.5 proves the answer is NO for EVERY $N_0 \ge 2$, with a floor that strictly worsens toward $1.0$ as $N_0 \to \infty$!**

**Theorem W2.5.** Let $N_0 \ge 2$, $d = N_0^2$, $m := \binom{N_0}{2}$, and let $M_1, M_2, M_3 \in M_d(\mathbb{Q})$ satisfy $M_1 + M_2 + M_3 = I_d$, $\operatorname{rank}(M_1) = 1$, and $\operatorname{rank}(\Gamma(M_2)) = 1$ (no commutativity, non-nilpotency, or invertibility assumptions on $M_2, M_3$). Then:
1. **(Unconditional Kronecker-Swap Rank Floor):** For every $S, T \in M_{N_0}(\mathbb{C})$, the characteristic polynomial of $(S \otimes T^\top) F_{N_0}$ is
   $$\det\!\bigl(z I_d - (S \otimes T^\top) F_{N_0}\bigr) = \prod_{i=1}^{N_0} (z - \lambda_i) \prod_{1 \le i < j \le N_0} (z^2 - \lambda_i \lambda_j),$$
   where $\lambda_1, \dots, \lambda_{N_0} \in \mathbb{C}$ are the eigenvalues of $T^\top S$ (counted with algebraic multiplicity). Consequently,
   $$\operatorname{rank}\!\bigl(I_d - \Gamma(s t^\top)\bigr) \ge \binom{N_0}{2} = m \qquad \text{for all } s, t \in \mathbb{C}^d.$$
2. **(All-Quadrant Dual Floor Exceeding $1/\sqrt{2}$ for Every $N_0 \ge 2$):** Every feasible minor-support dual certificate $(a, b, \tau)$ of $(M_1, M_2, M_3)$ satisfies
   $$\rho_{\mathrm{dual}}(a, b, \tau) \ge \rho_{\mathrm{W2.5}}(N_0) := \max\!\Bigl(\rho_{\min}^{\mathrm{minor}}(N_0),\; \min\!\bigl(\rho_{\mathrm{Q2}}(N_0),\; \rho_{\mathrm{Q13}}(N_0),\; \rho_{\mathrm{Q4}}(N_0)\bigr)\Bigr) > \frac{1}{\sqrt{2}},$$
   where:
   - $\rho_{\mathrm{Q2}}(N_0) := \frac{\log_2 \Phi_{N_0}(\Delta^*)}{2 \log_2 N_0}$, with $\Phi_{N_0}(\Delta) := 2^\Delta + (m - 1) 2^{-\frac{\Delta}{m - 1}} + (d - m) 2^{-\frac{d}{d - m} \Delta}$ (defined for $N_0 \ge 3$, where $m \ge 3$; for $N_0 = 2$, $m = 1$, Theorem W2.5 takes the Theorem W2.4 branch $\rho_{\min}^{\mathrm{minor}}(2) = 0.8112781245$ directly) uniquely minimized on $[0, \infty)$ at $2^{\Delta^*} = 2^{-\frac{\Delta^*}{m-1}} + d \cdot 2^{-\frac{d}{d-m}\Delta^*}$ (and by weighted AM-GM, $\Phi_{N_0}(\Delta) > m$ identically, already giving $\rho_{\mathrm{Q2}}(N_0) > \frac{\log_2 \binom{N_0}{2}}{2\log_2 N_0} \ge 0.7153 > 1/\sqrt{2}$ for every $N_0 \ge 5$!);
   - $\rho_{\mathrm{Q13}}(N_0) := \frac{\log_2(d \cdot \max(m - 1, 1))}{4 \log_2 N_0}$;
   - $\rho_{\mathrm{Q4}}(N_0) := \frac{\log_2(d + 1) - 2/(d + 1)}{2 \log_2 N_0}$.

   *(Scope note: Theorem W2.5 obstructs the **minor-support certificate** $\rho_{\mathrm{dual}}$; it does not by itself establish an actual-rank impossibility beyond the minor-support relaxation.)*

   Explicit 50-digit values (`exp23` Part 3, strictly tightening Theorem W2.4 for every $N_0 \ge 4$):
   - $N_0 = 2$ ($d=4, m=1$): `0.8112781245` (via W2.4)
   - $N_0 = 3$ ($d=9, m=3$): `0.7627025403` (via W2.4)
   - $N_0 = 4$ ($d=16, m=6$): **`0.7809536109`** (Q2 active; strictly $> \rho_{\min}^{\mathrm{minor}}(4) = 0.7268$)
   - **$N_0 = 5$ ($d=25, m=10$):** **`0.8010474988`** (Q2 active; closes rank-1-split $k=3$ even at $N_0=5$!)
   - **$N_0 = 6$ ($d=36, m=15$):** **`0.8161332486`**
   - $N_0 = 8$ ($d=64, m=28$): **`0.8369870118`** · $N_0 = 16$ ($d=256, m=120$): **`0.8743670091`** ($\to 1.0$ as $N_0 \to \infty$!).

**Proof.**
1. Write $s = \operatorname{vec}(S)$, $t = \operatorname{vec}(T)$, so $\Gamma(s t^\top) = (S \otimes T^\top) F_{N_0}$. When $S$ is invertible, using $F_{N_0}(S \otimes I) = (I \otimes S) F_{N_0}$ gives $(S \otimes I)^{-1} (S \otimes T^\top) F_{N_0} (S \otimes I) = (I_{N_0} \otimes Y) F_{N_0}$ with $Y := T^\top S$. Choose unitary $U$ such that $R := U^{-1} Y U$ is upper triangular with diagonal $(\lambda_1, \dots, \lambda_{N_0})$. Conjugating by $U \otimes U$ gives $(I \otimes R) F_{N_0}$; ordering basis pairs $(i, j)$ by $(\max(i, j), \min(i, j))$ makes $(I \otimes R) F_{N_0}$ block upper-triangular with $1 \times 1$ diagonal blocks $[\lambda_i]$ ($1 \le i \le N_0$) and $2 \times 2$ blocks $\begin{pmatrix} 0 & \lambda_j \\ \lambda_i & 0 \end{pmatrix}$ ($1 \le i < j \le N_0$) of characteristic polynomial $z^2 - \lambda_i \lambda_j$. This establishes the characteristic-polynomial identity for all invertible $S$, hence for **all** $S, T \in M_{N_0}(\mathbb{C})$ by polynomial continuity. Because $z = 1$ has derivative $2z|_{z=1} = 2 \ne 0$ in each factor $z^2 - \lambda_i \lambda_j$, its algebraic multiplicity as an eigenvalue of $(S \otimes T^\top) F_{N_0}$ is at most $N_0 + \binom{N_0}{2} = \binom{N_0 + 1}{2}$, bounding $\dim \ker(I_d - \Gamma(st^\top)) \le \binom{N_0 + 1}{2}$ and hence $\operatorname{rank}(I_d - \Gamma(st^\top)) \ge d - \binom{N_0 + 1}{2} = \binom{N_0}{2} = m$.
2. Shift $\tau \mapsto \tau - \tau_3 \mathbf{1}$ (leaving all constraints and the objective invariant) so $\tau = (x, y, 0)$. Since $\operatorname{rank}(M_1) = 1$ and $\operatorname{rank}(\Gamma M_2) = 1$, Part 1 applied to both $M_2$ and $\Gamma M_1$ gives $\operatorname{rank}(M_1 + M_3) = \operatorname{rank}(I_d - M_2) \ge m$, $\operatorname{rank}(M_3) \ge m - 1$, $\operatorname{rank}(\Gamma(M_2 + M_3)) = \operatorname{rank}(I_d - \Gamma M_1) \ge m$, and $\operatorname{rank}(\Gamma M_3) \ge m - 1$. Furthermore, every $q \in P_r(M)$ has $q_1 \le \operatorname{rank}(M_1) = 1$, and every $q' \in P_r(\Gamma M)$ has $q'_2 \le \operatorname{rank}(\Gamma M_2) = 1$. Inspecting all four quadrants of $(x, y) \in \mathbb{R}^2$:
   - **Quadrants I & III ($x, y \ge 0$ or $x, y \le 0$):** If $x, y \ge 0$, then on $M$ we have $(0,0,m-1) \in P_{m-1}(M) \implies \sum_{i=1}^{m-1} a_i \le 0 \implies \sum_{i=1}^d 2^{-a_i} \ge m - 1$ (by AM-GM), while on $\Gamma M$ every $q' \in P_d(\Gamma M)$ satisfies $-\tau \cdot q' \le 0 \implies \sum_{i=1}^d b_i \le 0 \implies \sum_{i=1}^d 2^{-b_i} \ge d$, yielding product $\ge d(m - 1)$ and $\rho \ge \rho_{\mathrm{Q13}}(N_0)$. Quadrant III ($x, y \le 0$) is identical upon swapping $M \leftrightarrow \Gamma M$.
   - **Quadrant IV ($x = \alpha > 0,\; y = -\beta < 0$):** Since $q_1 \le 1$, every $q \in P_d(M)$ has $\tau \cdot q \le \alpha$, so $\sum_{i=1}^d a_i \le \alpha$ alongside $a_1 \le -\beta$ (from $M_2 \ne 0$). Symmetrically, $\sum_{i=1}^d b_i \le \beta$ and $b_1 \le -\alpha$. By Jensen on $\{2,\dots,d\}$, $\sum 2^{-a_i} \ge \Psi(\beta, \alpha) := 2^\beta + (d - 1) 2^{-\frac{\alpha + \beta}{d - 1}}$ and $\sum 2^{-b_i} \ge \Psi(\alpha, \beta)$. Since $\ln \Psi$ is jointly convex in $(\alpha, \beta)$, symmetrization forces $\alpha = \beta = \Delta \ge 0$, where $\Psi(\Delta, \Delta) = 2^\Delta + (d - 1) 2^{-\frac{2\Delta}{d - 1}}$ achieves its unique global minimum $(d + 1) 2^{-\frac{2}{d+1}}$ at $\Delta = \frac{d-1}{d+1}$, giving $\rho \ge \rho_{\mathrm{Q4}}(N_0)$.
   - **Quadrant II ($x = -\alpha \le 0,\; y = \beta \ge 0$):** On $M$, we have $a_1 \le -\alpha$ (from $M_1 \ne 0$), $\sum_{i=1}^m a_i \le 0$ (since $\operatorname{rank}(M_1 + M_3) \ge m$ gives a minor with $q_2 = 0$ and $\tau \cdot q = -\alpha q_1 \le 0$), and $\sum_{i=1}^d a_i \le d \beta$. Symmetrically on $\Gamma M$, $b_1 \le -\beta$, $\sum_{i=1}^m b_i \le 0$, and $\sum_{i=1}^d b_i \le d \alpha$. Letting $L(\alpha, \beta) := \min\{\sum_{i=1}^d 2^{-a_i} : a_1 \le -\alpha,\; \sum_{i=1}^m a_i \le 0,\; \sum_{i=1}^d a_i \le d\beta\}$, $\ln L(\alpha, \beta)$ is jointly convex in $(\alpha, \beta)$, so $\frac{1}{2}(\ln L(\alpha, \beta) + \ln L(\beta, \alpha)) \ge \ln L(\Delta, \Delta)$ at $\Delta = (\alpha + \beta)/2 \ge 0$. For $m \ge 3$ ($N_0 \ge 3$), the polygonal chain $(0,0) \to (1, -\Delta) \to (m, 0) \to (d, d\Delta)$ has strictly nondecreasing slopes $-\Delta \le \frac{\Delta}{m-1} \le \frac{d\Delta}{d-m}$ (since $d(m-1) \ge d - m$), so by Karamata / Jensen on the 3 blocks $\{1\}, \{2,\dots,m\}, \{m+1,\dots,d\}$, $L(\Delta, \Delta) = \Phi_{N_0}(\Delta)$, which is strictly convex on $[0, \infty)$ with unique minimizer $\Delta^*$. Combining with Theorem W2.4 (for $N_0 \in \{2, 3\}$) completes the proof across all four quadrants. $\square$

### 5B.3 Structured $N_0 = 5$ ($d = 25$) & $N_0 = 6$ ($d = 36$) Signed-Pencil Hunt (`exp23` Part 4)
**Decisive implication of Theorem W2.5:** Any minor-support crossing at $N_0 \ge 5$ MUST escape rank-1-split $k = 3$ (requiring higher-rank structured pieces or $k \ge 4$ multi-stage valuation profiles). Screening 12 structured $N_0 = 5$ families (Brauer, signed/scaled Brauer, sym/anti projector splits, strictly nilpotent rank-1, cyclic Heisenberg–Weyl multi-rank sums $r_0 \in \{2, 3, 4\}$, $k = 4, 5$ nilpotent/Brauer towers, and skew-twisted pencils) plus 2 structured $N_0 = 6$ ($d = 36$) controls with the coefficient-face screen, fast mod-$p$ Bareiss oracle, and 100% exact multivariate $\mathbb{Q}[z]$ Bareiss + 50-digit `mpmath.iv` certification (`exp23` Part 4) yields:
- **Best structured $N_0 = 5$ family found:** `N5_k3_Brauer(F, K, I - F - K)` at **`rho_hi = 0.88889657`** (`964` exact poly divs; `N5_k3_SignedBrauer` `0.91039649`; `N5_k3_SkewTwisted` `0.98040906`; `N5_k3_Nilpotent` `0.99787623`; higher-rank cyclic sums & tested $k = 4, 5$ towers all `1.000000`, with `N5_k4_AntiSym+NilpSplit` analytically blocked at `>= 0.8577` by the coefficient-face screen).
- **Exact $N_0 = 6$ ($d = 36$) controls (avoiding $4.42 \times 10^{20}$ minors):** `N6_k3_Brauer(F, K, I - F - K)` $\implies$ **`rho_hi = 0.88620464`** (`2,020` exact poly divs); `N6_k3_SignedBrauer(-F, K, I + F - K)` $\implies$ **`rho_hi = 0.90557773`** (`2,028` exact poly divs).
- **Status:** Breaking $\rho < 1/\sqrt{2}$ remains **OPEN**. Moreover, as pointed out in external audit of `5ee6a72` and verified in `exp25` Part 1, every pure corner $(0,\dots,t,\dots,0)$ of a pencil $(M_1,\dots,M_k)$ already imposes the **actual-rank gate**
  $$\rho_{\mathrm{actual}} \ge \max_{1 \le i \le k} \frac{\log_2(\operatorname{rank} M_i \cdot \operatorname{rank} \Gamma M_i)}{4 \log_2 N_0},$$
  which at $N_0 = 5$ requires $\operatorname{rank}(M_i)\cdot\operatorname{rank}(\Gamma M_i) \le 94$ for EVERY piece $i$ (since $94 < 5^{2\sqrt{2}} \approx 94.756 < 95$). All `12/12` `exp23` $N_0 = 5$ fixtures fail this single-piece rank gate (`8/12` have an invertible piece on both sides, forcing $\rho_{\mathrm{dual}} = 1$, and `CyclicR2/R3/Alt` share a common Kronecker factor $I_5$ so $\operatorname{rank}(\Gamma(B)) = 1$). This motivates the global convex dual, the exact $P_2(N_0)$ rank-budget construction, and Theorem W2.6 below.

---

## 5C. Certified Global Convex Dual, First Rank-Feasible $P_2(5)$ Pencil, and Theorem W2.6 (Closing the Entire 15-Dim Partition Algebra $P_2(N_0)$ for All $N_0 \ge 2$, All $k \ge 1$, `exp25`)

### 5C.1 Global Convexity, Newton-Polytope Disjointness, and Kelley Cutting-Plane LP Dual (`exp25` Part 1)
For any fixed rational pencil $M_1 + \dots + M_k = I_d$, let $\nu_1(\tau) \le \dots \le \nu_d(\tau)$ and $\widetilde{\nu}_1(\tau) \le \dots \le \widetilde{\nu}_d(\tau)$ be the exact Smith invariant-factor valuations of $M(z)$ under $v_\tau$ and of $\Gamma(M(z))$ under $v_{-\tau}$, respectively. Because each minor valuation $\tau \mapsto \min_{q \in P_r(M)} \tau \cdot q$ is concave, the exact dual objective
$$F(\tau) := \frac{\log_2\!\bigl(\sum_{i=1}^d 2^{-\nu_i(\tau)}\bigr) + \log_2\!\bigl(\sum_{i=1}^d 2^{-\widetilde{\nu}_i(\tau)}\bigr)}{4 \log_2 N_0}$$
is **convex** on $\mathbb{R}^k$ (invariant under $\tau \mapsto \tau + c\mathbf{1}$, so we normalize $\tau_k = 0$), and satisfies the exact non-triviality criterion (via `exp25` / Newton polytopes):
$$\inf_{\tau \in \mathbb{R}^k} F(\tau) < 1 \iff \operatorname{Newt}(\det M(z)) \cap \operatorname{Newt}(\det \Gamma(M(z))) = \emptyset$$
(in particular, $\sum_{i=1}^k \min(\operatorname{rank} M_i, \operatorname{rank} \Gamma M_i) < d$ is a **sufficient** — NOT necessary — rank condition guaranteeing disjointness; counterexample verified in `exp29` Part 3: $N_0 = 2$ Brauer `[F, K, I - F - K]` has $\sum \min = 4 = d$ yet strict Newton separation with gap `2` at $\tau = (1, -1, 0)$, and embedding it in $N_0 = 5$ preserves separation with $\sum \min = 25 = d$). Removing any identically zero pieces, $\nu_1(\tau) = \min_i \tau_i$ and $\widetilde{\nu}_1(\tau) = -\max_i \tau_i$, so the Gibbs product is at least $2^{\max \tau - \min \tau}$; hence every improving point ($\rho < 1$) has spread $< 4 \log_2 N_0$, proving the compact box $|\tau_i| \le R = \lceil 4 \log_2 N_0 \rceil$ ($\tau_k = 0$) contains every global minimizer.

Using **80-digit `mp.iv.dps = 80`** interval evaluations with outward-corrected rational affine cuts $F(x) \ge b_s + \bar{g}_s \cdot x$ and **exact rational weak duality** $\min_{[-R, R]^{k-1}} F \ge \sum_s \lambda_s b_s - R \|\sum_s \lambda_s \bar{g}_s\|_1$ (where HiGHS only proposes dual multipliers $\lambda_s$, which are clipped $\ge 0$ and converted to exact `Fraction`s summing to `1`, making the lower bound completely independent of the LP solver's tolerances — `exp25` Part 1–2):
- **$N_0 = 2$ Brauer (`22` cuts, $R = 4$):** $\mathbf{0.968375535} \le \rho^* \le \mathbf{0.968376180}$ (`gap = 6.45e-07`);
- **$N_0 = 5$ Brauer (`21` cuts, $R = 10$):** $\mathbf{0.888892737} \le \rho^* \le \mathbf{0.888898118}$ (`gap = 5.38e-06`).

### 5C.2 Exact Rational Wedderburn Decomposition of $P_2(N_0)$ & First Rank-Feasible $N_0 = 5$ Pencil (`exp25` Part 2)
For every $N_0 \ge 4$, the 15-dimensional partition algebra $P_2(N_0) = \operatorname{End}_{S_{N_0}}((\mathbb{Q}^{N_0})^{\otimes 2})$ (spanned by the $B_4 = 15$ set-partition diagrams $D_\pi$, $\pi \in \Pi_4$, and **closed under partial transpose $\Gamma$**) decomposes over $\mathbb{Q}$ via a **constant** rational representation-theoretic change-of-basis matrix $T \in GL_{N_0^2}(\mathbb{Q})$ (Halverson–Ram) into four disjoint Wedderburn blocks:
$$P_2(N_0) \cong M_2(\mathbb{Q}) \oplus M_3(\mathbb{Q}) \oplus \mathbb{Q} \oplus \mathbb{Q},$$
corresponding to the $S_{N_0}$-isotypic components $V_{(N_0)}^{\oplus 2}$ (multiplicity $m_0 = 1$), $V_{(N_0-1, 1)}^{\oplus 3}$ (multiplicity $m_1 = N_0 - 1$), $V_{(N_0-2, 2)}$ (multiplicity $d_+ = \frac{N_0(N_0-3)}{2}$), and $V_{(N_0-2, 1, 1)}$ (multiplicity $d_- = \frac{(N_0-1)(N_0-2)}{2} = d_+ + 1$), reducing exact Bareiss valuation checks from $d \times d$ to $2 \times 2$, $3 \times 3$, and two $1 \times 1$ blocks! Verified in exact rational arithmetic (`exp25` Part 2): the $15 \times 15$ orbit-to-Wedderburn coordinate isomorphism $T_{\mathrm{sp}}$ has $\det(T_{\mathrm{sp}}) = 2{,}359{,}296$ ($N_0 = 4$), $67{,}500{,}000$ ($N_0 = 5$), $895{,}795{,}200$ ($N_0 = 6$), with $G_{\mathrm{wedd}}^2 = I_{15}$, and all three $\Gamma$-invariant functionals $L_0, L_1 = B_1[2,2] + B_1[0,2]/N_0, L_3 = b_2 + b_3$ match their quadratic-form definitions across all `15/15` orbits for $N_0 \in \{4, 5, 6\}$.

- **First explicit exact rational $k = 4$ rank-budget-passing pencil in $P_2(5)$:** Splitting $I_{25} - F - K = M_{3a} + M_{3b}$ inside $P_2(5)$ (`exp25` Part 2) gives $[F, K, M_{3a}, M_{3b}]$ with exact $25 \times 25$ rank pairs `[(25, 1), (1, 25), (8, 8), (6, 6)]`:
  - passes the pure-corner rank gate: $\max_i r_i s_i = \mathbf{64 \le 94}$ (pure-corner floor `0.6460 < 1/sqrt(2)`);
  - passes the sufficient Newton-disjointness screen: $\sum_i \min(r_i, s_i) = \mathbf{16 < 25}$;
  - yet certified 80-digit exact rational weak-duality Kelley (`29` cuts, $R = 10$) encloses $\mathbf{0.888895423} \le \rho^* \le \mathbf{0.888902329}$ (`gap = 6.91e-06`), confirmed bit-for-bit by a full $25 \times 25$ multivariate $\mathbb{Q}[z]$ Bareiss cross-check (`0.8889023293`, `6,581` exact polynomial divisions)! Theorem W2.6 explains why **every** pencil in $P_2(N_0)$ is trapped above $1/\sqrt{2}$.

### 5C.3 Theorem W2.6 — Unconditional All-$k$, All-$N_0$ Minor-Support Obstruction Closing the Entire Partition Algebra $P_2(N_0)$

> **Main Result:** No pencil inside the 15-dimensional partition algebra $P_2(N_0)$ — for **any** number of pieces $k \ge 1$, **any** piece ranks, and **any** local dimension $N_0 \ge 2$ — can EVER admit a minor-support dual certificate below $1/\sqrt{2}$!

**Theorem W2.6.** Let $N_0 \ge 4$, $d = N_0^2$, $k \ge 1$, and let $M_1, \dots, M_k \in P_2(N_0)$ be **any** $k$ matrices in the partition algebra $P_2(N_0) = \operatorname{End}_{S_{N_0}}((\mathbb{C}^{N_0})^{\otimes 2})$ satisfying $\sum_{j=1}^k M_j = I_d$. Then every feasible minor-support dual certificate $(a, b, \tau)$ of $(M_1, \dots, M_k)$ satisfies
$$\rho_{\mathrm{dual}}(a, b, \tau) \ge \frac{\log_2 \binom{N_0}{2}}{2 \log_2 N_0}.$$
For all $N_0 \ge 5$, this lower bound is strictly increasing in $N_0$ and satisfies
$$\frac{\log_2 \binom{N_0}{2}}{2 \log_2 N_0} \ge \frac{\log_2 10}{2 \log_2 5} = 0.71533828\ldots > \frac{5}{7} > \frac{1}{\sqrt{2}} = 0.70710678\ldots$$
(exact integer proof: $10^7 = 10{,}000{,}000 > 9{,}765{,}625 = 5^{10}$ and $50 > 49$). Combined with Theorem W2.4 ($N_0 \in \{2, 3, 4\}$), **NO minor-support certificate inside $P_2(N_0)$ can beat $1/\sqrt{2}$ for ANY $N_0 \ge 2$ and ANY $k \ge 1$**. *(Scope note: Theorem W2.6 closes the minor-support dual certificate $\rho_{\mathrm{dual}}$ across all of $P_2(N_0)$; it does not by itself rule out beyond-minor Schur-block cancellations inside $P_2(N_0)$, and for minor-support certification at $N_0 \ge 5$ it proves that any winning pencil MUST break $S_{N_0}$-equivariance.)*

**Proof.** First assume $\tau \in \mathbb{Q}^k \setminus \{0\}$ (so $v_\tau$ has discrete value group $\mathbb{Z} \cdot \delta$ and $R_\tau$ is a discrete valuation ring / PID; the case $\tau = 0$ gives $\rho_{\mathrm{dual}} \ge 1$ immediately, and general $\tau \in \mathbb{R}^k$ follows by continuity of the finitely many minimum-minor valuations $\mu_r(\tau) = \min_{q \in P_r} \tau \cdot q$). Fix any feasible dual $(a, b, \tau)$. Let $\nu_1 \le \dots \le \nu_d$ be the exact Smith invariant-factor valuations of $M(z) = \sum_{j=1}^k z_j M_j$ over $R_\tau$, and $\widetilde{\nu}_1 \le \dots \le \widetilde{\nu}_d$ those of $\Gamma(M(z))$ over $R_{-\tau}$. Because $f(x) = 2^{-x}$ is strictly decreasing and convex, sorting $a$ nondecreasingly and applying convexity + Abel summation to the feasibility prefix inequalities $\sum_{i=1}^r a_i \le \sum_{i=1}^r \nu_i$ ($r = 1, \dots, d$) gives $\sum_{i=1}^d 2^{-a_i} \ge \sum_{i=1}^d 2^{-\nu_i}$ (and symmetrically $\sum_{i=1}^d 2^{-b_i} \ge \sum_{i=1}^d 2^{-\widetilde{\nu}_i}$).

1. **Constant-basis block diagonalization over $R_\tau$:** Because $T \in GL_d(\mathbb{Q}) \subset GL_d(R_\tau)$ is independent of $z$ and $\Gamma$ preserves $P_2(N_0)$, conjugating both $M(z)$ and $\Gamma(M(z))$ by $T$ yields block-diagonal forms $B_0(z) \oplus B_1(z)^{\oplus (N_0-1)} \oplus b_2(z) I_{d_+} \oplus b_3(z) I_{d_-}$ and $\widetilde{B}_0(z) \oplus \widetilde{B}_1(z)^{\oplus (N_0-1)} \oplus \widetilde{b}_2(z) I_{d_+} \oplus \widetilde{b}_3(z) I_{d_-}$ (every block invertible over $\mathbb{Q}(z)$ since $M(\mathbf{1}) = \Gamma M(\mathbf{1}) = I_d$). Therefore the Smith valuations $\nu$ (resp. $\widetilde{\nu}$) are the disjoint multiset union of the block valuations: in particular, $B_0$ contributes its least valuation $a_1^{(0)}$ with multiplicity $1$, $B_1$ contributes its least valuation $a_1^{(1)}$ with multiplicity $N_0 - 1$, and $\{b_2, b_3\}$ contribute $v_2 := v_\tau(b_2)$ (mult $d_+$) and $v_3 := v_\tau(b_3)$ (mult $d_- = d_+ + 1 > d_+$); and identically $(b_1^{(0)}, b_1^{(1)}, w_2, w_3)$ for $\Gamma(M(z))$.
2. **Three disjoint $\Gamma$-invariant linear functionals nonvanishing on $I_d$:**
   - **$L_0(M) := \mathbf{1}_d^\top M \mathbf{1}_d$** ($L_0(I_d) = N_0^2 \ne 0$): since $\mathbf{1}_d = \mathbf{1}_{N_0} \otimes \mathbf{1}_{N_0} \in V_{(N_0)}^{\oplus 2}$, $L_0(M(z))$ is a $\mathbb{Q}$-linear combination of entries of $B_0(z)$, and summing over all four indices gives $L_0(\Gamma(M)) = L_0(M)$ identically.
   - **$L_1(M) := (\mathbf{1}_{N_0} \otimes v)^\top M (\mathbf{1}_{N_0} \otimes v)$ with $v := e_0 - e_1 \in V_{(N_0-1, 1)}$** ($L_1(I_d) = 2 N_0 \ne 0$): since $\mathbf{1}_{N_0} \otimes v \in V_{(N_0)} \otimes V_{(N_0-1, 1)} \subset V_{(N_0-1, 1)}^{\oplus 3}$, $L_1(M(z))$ is a $\mathbb{Q}$-linear combination of entries of $B_1(z)$, and $L_1(\Gamma(M)) = \sum_{a,b,c,d} v_b v_d M_{(a,d),(c,b)} = L_1(M)$ identically.
   - **$L_3(M) := b_2(M) + b_3(M)$** ($L_3(I_d) = 2 \ne 0$): write $M = \sum_{\pi \in \Pi_4} \alpha_\pi D_\pi$ uniquely in the 15-element **diagram basis** of $P_2(N_0)$ ($N_0 \ge 4$). On $W := V_{(N_0-2, 2)} \oplus V_{(N_0-2, 1, 1)}$ (matrices with zero diagonal and zero row/column sums), any diagram $D_\pi$ in which $\{1', 2'\}$ are merged or either $1'$ or $2'$ is a singleton annihilates $W$ identically, leaving ONLY $D_{\mathrm{id}} = I_d$ (acting as $+1, +1$) and $D_{\mathrm{sw}} = F_{N_0}$ (acting as $+1, -1$). Hence $b_2(M) = \alpha_{\mathrm{id}} + \alpha_{\mathrm{sw}}$ and $b_3(M) = \alpha_{\mathrm{id}} - \alpha_{\mathrm{sw}}$, so $L_3(M) = 2 \alpha_{\mathrm{id}}(M)$. Because $\Gamma$ swaps labels $2 \leftrightarrow 2'$ in $\Pi_4$, it fixes $\pi_{\mathrm{id}} = \{\{1, 1'\}, \{2, 2'\}\}$ and permutes the other 14 diagrams among themselves; hence $\alpha_{\mathrm{id}}(\Gamma(M)) = \alpha_{\mathrm{id}}(M)$ and $L_3(\Gamma(M)) = L_3(M)$ identically!
3. **Cauchy–Schwarz closure:** Since $\sum_{j=1}^k L_r(M_j) = L_r(I_d) \ne 0$ for each $r \in \{0, 1, 3\}$, there exist indices $j_0, j_1, j_3 \in \{1, \dots, k\}$ with $L_r(M_{j_r}) \ne 0$. Because $z_{j_r}$ appears with nonzero coefficient in $L_r(M(z)) = L_r(\Gamma M(z))$,
   $$a_1^{(0)} \le \tau_{j_0},\;\; b_1^{(0)} \le -\tau_{j_0}; \qquad a_1^{(1)} \le \tau_{j_1},\;\; b_1^{(1)} \le -\tau_{j_1}; \qquad \min(v_2, v_3) \le \tau_{j_3},\;\; \min(w_2, w_3) \le -\tau_{j_3}.$$
   Dropping the extra positive terms in each block and using $d_- > d_+$ gives
   $$\left(\sum_{i=1}^d 2^{-\nu_i}\right)\!\left(\sum_{i=1}^d 2^{-\widetilde{\nu}_i}\right) \ge \bigl(1 \cdot 2^{-\tau_{j_0}} + (N_0 - 1) 2^{-\tau_{j_1}} + d_+ 2^{-\tau_{j_3}}\bigr)\bigl(1 \cdot 2^{\tau_{j_0}} + (N_0 - 1) 2^{\tau_{j_1}} + d_+ 2^{\tau_{j_3}}\bigr)$$
   $$\ge \bigl(1 + (N_0 - 1) + d_+\bigr)^2 = \binom{N_0}{2}^2.$$
   Taking $\frac{\log_2(\cdot)}{4 \log_2 N_0}$ yields $\rho_{\mathrm{dual}} \ge \frac{\log_2 \binom{N_0}{2}}{2\log_2 N_0} = 1 - \frac{1 + \log_2(N_0/(N_0-1))}{2\log_2 N_0}$, which is strictly increasing for all $N_0 \ge 2$ and $\ge \frac{\log_2 10}{2\log_2 5} > \frac{5}{7} > \frac{1}{\sqrt{2}}$ for all $N_0 \ge 5$. $\square$

### 5C.4 Escaping W2.5 & W2.6: Breaking $S_{N_0}$-Equivariance (`exp25` Part 3)
`exp25` Part 3 verifies genuinely independent-factor rank-2 partial transposes (`Block32` with exact ranks `(13, 2)` and `Twisted` with exact ranks `(23, 2)`, escaping the shared-Kronecker-factor rank-1 collapse of `exp23`'s cyclic fixtures) and applies the pure-corner rank gate ($r_i s_i \le 94$) + sufficient-only Newton-polytope screen ($\sum \min(r_i, s_i) < 25$) BEFORE dual optimization to five non-$S_5$ $\mathbb{Z}_5$ families: none satisfies BOTH $r_i s_i \le 94$ AND $\sum \min(r_i, s_i) < 25$ simultaneously (e.g., `Z5_Diag5` passes the corner gate `25 <= 94` but has `sum min = 25`, while `Z5_Indep2_Block32`, `Z5_SplitAnti`, `Z5_SplitAnti_Sym` pass disjointness but have `max_prod` `324`, `120`, `150 > 94`).

---

## 5D. Paired-Support Capacity Audit (Theorem W2.7), Symmetry-Free Obstructions (Theorems W2.8A–C), Local $GL_5 \times GL_5$ Trap & Certified Non-$P_2(5)$ Baselines (`exp29`)

### 5D.1 Paired-Support Capacity Theorem (Theorem W2.7) & 9-Commutant LP Audit
The Cauchy–Schwarz engine of Theorem W2.6 generalizes immediately to ANY $\Gamma$-stable semisimple matrix subalgebra $\mathcal{A} \subseteq M_{N_0^2}(\mathbb{C})$ with Wedderburn blocks $\{B_a\}_{a \in \mathcal{I}}$ of block multiplicities $m_a$ ($d = \sum_a m_a n_a$).

**Theorem W2.7 (Paired-Support Capacity Lower Bound — Generalizing W2.6).**
*Let $\mathcal{A} \subseteq M_{N_0^2}(\mathbb{C})$ be any $\Gamma$-stable semisimple subalgebra with Wedderburn block projections $\pi_a : \mathcal{A} \to M_{n_a}(\mathbb{C})$ of multiplicities $m_a$. Suppose a linear functional $L : \mathcal{A} \to \mathbb{C}$ satisfies $L(I_d) \ne 0$, $L(\Gamma(M)) = \pm L(M)$ for all $M \in \mathcal{A}$, and $L$ depends ONLY on a subset of blocks $S(L) \subseteq \mathcal{I}$. Then for every $k$-piece pencil $M_1 + \dots + M_k = I_d$ inside $\mathcal{A}$ and every $\tau \in \mathbb{R}^k$, there is an index $j_L$ with $L(M_{j_L}) \ne 0$, so BOTH $M(z)$ and $\Gamma(M(z))$ must have a nonzero block in $S(L)$ with lowest Smith valuation $\le \tau_{j_L}$ and $\le -\tau_{j_L}$ respectively. Optimizing a fractional packing of nonnegative weights $w_L \ge 0$ over $\Gamma$-eigenfunctionals $L$ subject to $\sum_{L : a \in S(L)} w_L \le m_a$ ($\forall a \in \mathcal{I}$) yields, by Cauchy–Schwarz,*
$$\rho_{\mathrm{dual}}(M) \ge \frac{\log_2 C_{\mathrm{LP}}(\mathcal{A})}{2 \log_2 N_0}, \qquad C_{\mathrm{LP}}(\mathcal{A}) := \max \Bigl\{ \sum_L w_L : w_L \ge 0,\; \sum_{L : a \in S(L)} w_L \le m_a \Bigr\} \le \sum_{a \in \mathcal{I}} m_a.$$
*Moreover, every local $(GL_{N_0} \times GL_{N_0})$-equivalence $M \mapsto (A \otimes B) M (A^{-1} \otimes B^{-1})$ (more generally $M \mapsto (A \otimes B) M (C \otimes D)$ with $AC = BD = I$) commutes with $\Gamma$ up to transpose-conjugation and preserves ALL Smith-valuation profiles on both sides identically.*

`exp29` Part 1 implements the automated exact Wedderburn/$\Gamma$-eigenspace capacity LP across **9** natural commutant algebras and verifies local $GL_5 \times GL_5$ Smith-spectrum invariance on `20/20` random pairs:

| Commutant $\mathcal{A} = \operatorname{End}_G((\mathbb{C}^{N_0})^{\otimes 2})$ | $N_0$ | $\dim \mathcal{A}$ | $C_{\mathrm{LP}} / \sum m_a$ | Proved $\rho_{\mathrm{LB}}$ | Ceiling ($\sum m_a$) | Capacity Verdict |
|---|---:|---:|---:|---:|---:|---|
| $S_5$ ($P_2(5)$) | 5 | 15 | `10.0 / 16` | **`0.715338`** | `0.861353` | **CLOSED ($> 1/\sqrt{2}$)** |
| $S_4 \times S_1$ | 5 | 52 | `6.0 / 9` | `0.556641` | `0.682606` | Survives capacity |
| $S_3 \times S_2$ | 5 | 82 | `6.0 / 7` | `0.556641` | `0.604531` | Survives capacity |
| $\mathrm{AGL}(1,5)$ | 5 | 32 | `6.0 / 8` | `0.556641` | `0.646015` | Survives capacity |
| $D_5$ | 5 | 63 | `5.0 / 6` | `0.500000` | `0.556641` | Survives capacity |
| $C_5$ | 5 | 125 | `5.0 / 5` | `0.500000` | `0.500000` | Survives capacity |
| $S_5 \times S_1$ | 6 | 52 | `10.0 / 16` | `0.642549` | `0.773706` | Survives capacity |
| $S_4 \times S_2$ | 6 | 83 | `10.0 / 13` | `0.642549` | `0.715763` | Survives capacity |
| $S_3 \times S_3$ | 6 | 92 | `9.0 / 11` | `0.613147` | `0.669145` | Survives capacity |

**Analytic Corollary ($S_{N-1} \times S_1$ Closure for ALL $N \ge 8$).** Restricting $P_2(N-1)$ to the $(N-1)^2$ corner inside $\operatorname{End}_{S_{N-1} \times S_1}((\mathbb{C}^N)^{\otimes 2})$ gives $C_{\mathrm{LP}} \ge \binom{N-1}{2}$ for all $N \ge 5$, so
$$\rho_{\mathrm{dual}} \ge \frac{\log_2 \binom{N-1}{2}}{2\log_2 N} \ge \frac{\log_2 21}{2\log_2 8} = \mathbf{0.732053 > \frac{17}{24} > \frac{1}{\sqrt{2}}} \qquad \text{for ALL } N \ge 8.$$

### 5D.2 NEW Symmetry-Free Obstructions for Arbitrary Matrix Pencils (Theorems W2.8A, W2.8B, W2.8C)
The following three results assume **NO group symmetry whatsoever** — they hold for completely arbitrary complex pencils $M_1 + \dots + M_k = I_d$ ($d = N_0^2$, any $k \ge 1$) inside the minor-support dual!

**Theorem W2.8A (Exact Non-Overshoot Floor — $N_0 = 5$ Requires Strict Smith-Valuation Overshoot).**
*Let $M_1 + \dots + M_k = I_d$ ($d = N_0^2$) be any pencil and $\tau \in \mathbb{R}^k$ any weight vector with $\tau_{\min} := \min_j \tau_j < \tau_{\max} := \max_j \tau_j$. Write $\nu_1 \le \dots \le \nu_d$ for the Smith valuations of $M(z)$ under $\tau$ and $\widetilde{\nu}_1 \le \dots \le \widetilde{\nu}_d$ for those of $\Gamma(M(z))$ under $-\tau$. If neither side exhibits strict valuation overshoot — i.e., $\nu_d \le \tau_{\max}$ AND $\widetilde{\nu}_d \le -\tau_{\min}$ — then*
$$\rho_{\mathrm{dual}}(M; \tau) \ge \frac{\log_2\bigl(4(d - 1)\bigr)}{4\log_2 N_0}.$$
*In particular, at **$N_0 = 5$ ($d = 25$)**, $4(d - 1) = 96 > 25^{\sqrt{2}} \approx 94.84$, forcing $\rho_{\mathrm{dual}}(M; \tau) \ge \mathbf{0.708997 > 1/\sqrt{2}}$! Therefore ANY minor-support crossing at $N_0 = 5$ MUST exhibit a strict Smith-valuation overshoot ($\nu_d > \tau_{\max}$ or $\widetilde{\nu}_d > -\tau_{\min}$), which requires genuine non-normal / nilpotent cancellation across polynomial degrees.*

**Proof.** Shift $\tau$ by a constant so $\tau_{\min} = 0$ and $\tau_{\max} = \Delta > 0$, and put $y := 2^{-\Delta} \in (0, 1)$. Since at least one piece with $\tau_j = 0$ is nonzero, $M(z)$ has a nonzero $1 \times 1$ entry of valuation $0$, while every entry has valuation $\ge 0$, so $\nu_1 = 0$. By the non-overshoot hypothesis, $0 \le \nu_i \le \Delta$ for every $i = 2, \dots, d$, hence $\sum_{i=1}^d 2^{-\nu_i} \ge 1 + (d - 1) y$. Symmetrically on the $\Gamma$-side (weights $-\tau \in [-\Delta, 0]$), at least one piece with $\tau_j = \Delta$ has nonzero $\Gamma$-image, giving $\widetilde{\nu}_1 = -\Delta$, while non-overshoot gives $\widetilde{\nu}_i \le 0$ for all $i = 2, \dots, d$, hence $\sum_{i=1}^d 2^{-\widetilde{\nu}_i} \ge y^{-1} + (d - 1)$. Multiplying yields
$$\left(\sum_{i=1}^d 2^{-\nu_i}\right)\!\left(\sum_{i=1}^d 2^{-\widetilde{\nu}_i}\right) \ge \bigl(1 + (d-1)y\bigr)\!\left(\frac{1}{y} + (d-1)\right) = \frac{1}{y} + (d-1)^2 y + 2(d-1) \ge 4(d - 1)$$
by AM-GM (equality at $y = 1/(d-1)$). Taking $\frac{\log_2(\cdot)}{4\log_2 N_0}$ completes the proof. $\square$

**Theorem W2.8B (Trace-Obstruction Against Simultaneous Full Determinant Valuation & 2-Level Corollary).**
*Let $M_1 + \dots + M_k = I_d$ be ANY pencil over $\mathbb{C}$ and let $\tau \in \mathbb{R}^k$ have $\tau_{\min} < \tau_{\max}$. Then the two determinant valuation ceilings $v_\tau(\det M(z)) = d\tau_{\max}$ and $v_{-\tau}(\det \Gamma(M(z))) = -d\tau_{\min}$ CANNOT hold simultaneously!*

**Proof (4 lines).** Split $M(z) = A(z) + B(z)$ where $A(z) = \sum_{\tau_j = \tau_{\max}} z_j M_j$ and $B(z) = \sum_{\tau_j < \tau_{\max}} z_j M_j$. Because every nonzero monomial of $\det M(z)$ has $\tau$-valuation $\le d\tau_{\max}$, the equality $v_\tau(\det M(z)) = d\tau_{\max}$ forces every monomial containing any $z_j$ with $\tau_j < \tau_{\max}$ to vanish identically, so $\det(A(z) + t B(z)) = \det(A(z))$ as a polynomial in $(z, t)$. Setting $t = 1$ and $z = \mathbf{1}$ gives $\det(A(\mathbf{1})) = \det(A(\mathbf{1}) + B(\mathbf{1})) = \det(I_d) = 1$, so $A(\mathbf{1})$ is automatically invertible! Putting $N := A(\mathbf{1})^{-1} B(\mathbf{1})$ and $U_j := A(\mathbf{1})^{-1} M_j$ for each $j$ with $\tau_j < \tau_{\max}$, specializing the variables in $A$ to $1$ and $z_j \mapsto 1 + s$ in $B$ yields $\det(I_d + t(N + s U_j)) \equiv 1$ in $(t, s)$, so $N + s U_j$ is nilpotent for every $s \in \mathbb{C}$. Expanding $\operatorname{tr}((N + s U_j)^m) \equiv 0$ to first order in $s$ yields $\operatorname{tr}(N^{m-1} U_j) = 0$ for EVERY $m \ge 1$. Since $I_d + N = A(\mathbf{1})^{-1}(A(\mathbf{1}) + B(\mathbf{1})) = A(\mathbf{1})^{-1}$, we have $M_j = (I_d + N)^{-1} U_j = \sum_{r=0}^{d-1} (-1)^r N^r U_j$, whence
$$\operatorname{tr}(M_j) = \sum_{r=0}^{d-1} (-1)^r \operatorname{tr}(N^r U_j) = 0 \qquad \text{for EVERY } j \text{ with } \tau_j < \tau_{\max}!$$
Symmetrically, noting $\operatorname{tr}(\Gamma(M_j)) = \operatorname{tr}(M_j)$ (since $\Gamma$ leaves all diagonal indices $(a, a), (a, a)$ fixed!), if $v_{-\tau}(\det \Gamma(M(z))) = -d\tau_{\min}$ then $\operatorname{tr}(M_j) = \operatorname{tr}(\Gamma(M_j)) = 0$ for every $j$ with $\tau_j > \tau_{\min}$, so $\sum_{\tau_j = \tau_{\min}} \operatorname{tr}(M_j) = \operatorname{tr}(I_d) = d$. Since $\tau_{\min} < \tau_{\max}$, the first implication gives $\sum_{\tau_j = \tau_{\min}} \operatorname{tr}(M_j) = 0$, contradicting $0 = d$! $\square$

*Corollary (Exact 2-Level 1-Sided Overshoot Floor):* For ANY 2-level weight $\tau \in \{0, \Delta\}^k$ ($\Delta > 0$), every nonzero monomial in $\det M(z)$ or $\det \Gamma(M(z))$ has valuation an integer multiple of $\Delta$, so Theorem W2.8B forces at least one side to satisfy $\sum \nu_i \le (d - 1)\Delta$ (or $\sum \widetilde{\nu}_i \le -\Delta$). By convexity of $2^{-u}$ and Jensen's inequality (verified in `exp29` Part 2 on `20/20` exact $\mathbb{Q}$ non-orthogonal nilpotent 3-piece pencils):
- $N_0 = 2$: $\ge 0.853759$; $N_0 = 3$: $\ge 0.775770$; $N_0 = 4$: $\ge 0.732628$; **$N_0 = 5$: $\ge 0.705851$** (barely below $1/\sqrt{2} = 0.707107$); $N_0 = 6$: $\ge 0.687540$.

**Theorem W2.8C (Unconditional All-Matrix $k = 2$ Minor-Support Closure for ALL $N_0 \in \{2, \dots, 11\}$).**
*For ANY $k = 2$ pencil $M_1 + M_2 = I_d$ ($d = N_0^2$, completely arbitrary $M_1 \in M_d(\mathbb{C})$ with ZERO symmetry assumed!) and ANY $N_0 \in \{2, \dots, 11\}$, the minor-support dual satisfies $\rho_{\mathrm{dual}}(M_1, I_d - M_1) > 1/\sqrt{2}$!*

**Proof.** WLOG set $\tau = (0, \Delta)$ with $\Delta > 0$ and $y = 2^{-\Delta} \in (0, 1)$ (the case $\Delta = 0$ gives $\rho = 1$, and $\Delta < 0$ is symmetric by swapping $M_1 \leftrightarrow M_2$). Let $r_1 := \operatorname{rank}(M_1) \ge 1$ and $s_2 := \operatorname{rank}(\Gamma(M_2)) \ge 1$ (if either is $0$, $\rho = 1$). Over $\mathbb{C}$, conjugate $M_1$ to Jordan normal form so $z_1 M_1 + z_2 (I_d - M_1)$ is a direct sum of Jordan blocks $J_m(\lambda) z_1 + (I_m - J_m(\lambda)) z_2$:
- Each block with $\lambda \ne 0$ has determinant $(\lambda z_1 + (1 - \lambda) z_2)^m$ with leading coefficient $\lambda^m z_1^m \ne 0$, so all $m$ of its Smith valuations equal $0$;
- Each block with $\lambda = 0$ (nilpotent block of size $m$, contributing $m - 1$ to $r_1$ and $1$ to $d - r_1$) has $\det(N_m z_1 + (I_m - N_m) z_2) = z_2^m$ and $(m - 1) \times (m - 1)$ minor $z_1^{m-1}$, so its exact Smith valuations are **$(m - 1)$ copies of $0$ and ONE copy of $m\Delta$**! (Verified `15/15` against exact $\mathbb{Q}[z]$ Bareiss in `exp29` Part 2!)
Summing over all Jordan blocks of $M_1$: there are exactly $r_1$ valuations equal to $0$, and the remaining $d - r_1$ valuations are $m_j \Delta$ summing to $\sum m_j \le d$. By convexity of $u \mapsto y^u$ (Jensen's inequality):
$$\sum_{i=1}^d 2^{-\nu_i} \ge r_1 + (d - r_1) y^{d / (d - r_1)}.$$
Symmetrically, conjugating $\Gamma(M_2)$ to Jordan form under weights $(0, -\Delta)$ gives $s_2$ valuations equal to $-\Delta$ and $d - s_2$ valuations summing to $\le s_2 \Delta$ (since $\Gamma(M_1) + \Gamma(M_2) = I_d$, a $\lambda = 0$ Jordan block of $\Gamma(M_2)$ of size $m$ contributes $m - 1$ copies of $-\Delta$ and ONE copy of $(m - 1)\Delta$!), so by Jensen:
$$\sum_{i=1}^d 2^{-\widetilde{\nu}_i} \ge s_2 y^{-1} + (d - s_2) y^{s_2 / (d - s_2)}.$$
Furthermore, by Theorem W2.5 Part 1 ($r_1 = 1 \implies \operatorname{rank}(\Gamma(I_d - M_1)) \ge \binom{N_0}{2}$ and symmetrically $s_2 = 1 \implies r_1 \ge \binom{N_0}{2}$), any pair $(r_1, s_2)$ with $\min(r_1, s_2) = 1$ must satisfy $\max(r_1, s_2) \ge \binom{N_0}{2}$ (for $N_0 \ge 3$). Also by AM-GM, $\bigl(r_1 + (d-r_1)y^{d/(d-r_1)}\bigr)\bigl(s_2 y^{-1} + (d-s_2)y^{s_2/(d-s_2)}\bigr) > \max(r_1, s_2) \cdot d$, immediately eliminating every pair with $\max(r_1, s_2) \ge \lceil d^{\sqrt{2}-1} \rceil$. On the remaining finite set of pairs $(r_1, s_2)$, the log-product $\log_2 A_{r_1}(2^{-\Delta}) + \log_2 B_{s_2}(2^{-\Delta})$ is **strictly convex in $\Delta > 0$** (sum of log-sums of exponentials!), so `exp29` Part 2 certifies its unique global minimum in **80-digit `mpmath.iv`** via derivative sign-bracketing for every $N_0 \in \{2, \dots, 12\}$:

| $N_0$ | $d = N_0^2$ | 80d-IV Certified $\rho_{k=2}$ Floor | Critical $(r_1, s_2)$ | Verdict |
|---:|---:|---:|---|---|
| 2 | 4 | **`0.774397`** | `(1, 1)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 3 | 9 | **`0.840723`** | `(1, 3)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 4 | 16 | **`0.804229`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 5 | 25 | **`0.778321`** | `(6, 1)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 6 | 36 | **`0.759772`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 7 | 49 | **`0.745033`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 8 | 64 | **`0.733164`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 9 | 81 | **`0.723357`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 10 | 100 | **`0.715085`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 11 | 121 | **`0.707991`** | `(2, 2)` | **CLOSED ($> 1/\sqrt{2}$)** |
| 12 | 144 | `0.701824` | `(2, 2)` | Open under this bound alone |

*(Scope caveat: like W2.4–W2.7, Theorems W2.8A–C obstruct the minor-support dual certificate, not actual-rank cancellation beyond minor supports.)*

### 5D.3 Local $GL_5 \times GL_5$ Conjugacy Trap & Certified Non-$P_2(5)$ Baselines (`exp29` Part 3)
`exp29` Part 3 establishes four concrete diagnostics and baselines outside $P_2(5)$ under our 80-digit `mpmath.iv` exact-rational weak-duality Kelley engine:
1. **Sufficient-Only Newton-Polytope Screen Counterexample:** Both $N_0 = 2$ Brauer ($\sum \min = 4 = d$) and its $N_0 = 5$ embedded corner ($\sum \min = 25 = d$) have strictly separated determinant Newton polytopes (`exact gap = 2` at $\tau = (1, -1, 0)$), proving $\sum \min(r_i, s_i) < d$ is sufficient but NOT necessary.
2. **Local $GL_5 \times GL_5$ Conjugacy Trap ($O(4) \times \{1\} \subset S_4 \times S_1$):** The natural 6-piece $S_4 \times S_1$ pencil $[F_4, K_4, R_4, S_b, G_b, R_b]$ on $\mathbb{Q}^4 \oplus \mathbb{Q} e_4$ (`max_prod = 49 <= 94`) appears superficially to break $S_5$-equivariance — yet because $A S_5 A^\top \subset O(4) \times \{1\}$ for any $A \in O(5)$ sending $\mathbf{1}_5/\sqrt{5} \mapsto e_4$, the ENTIRE 8-dim commutant $\operatorname{End}_{O(4)\times \{1\}}$ sits **inside** $(A \otimes A) P_2(5) (A^\top \otimes A^\top)$ (`max resid = 5.11e-15 < 1e-13`), and is therefore **silently closed by Theorem W2.6**!
3. **Genuine 100% Rational Non-$P_2(5)$ Controls in $O(3) \times O(2) \subset S_3 \times S_2$ (ZERO Cyclotomic Descent):** Splitting $\mathbb{Q}^5 = \mathbb{Q}^3 \oplus \mathbb{Q}^2$ yields both a 5-piece pencil $[F_5, K_5, R_3, R_2, R_b]$ (`ranks = [(25,1),(1,25),(4,4),(2,2),(8,8)]`, `max_prod = 64 <= 94`) and an 11-piece noncommuting nilpotent pencil $[F_3, K_3, R_3, F_2, K_2, R_2, S_{32}, S_{23}, G_{32}, G_{23}, R_b]$ ($S_{32}^2 = S_{23}^2 = G_{32}^2 = G_{23}^2 = 0$, $S_{32}S_{23} \ne S_{23}S_{32}$, `max_prod = 64 <= 94`). **Exact 3-line non-$P_2(5)$ proof:** Every $M \in P_2(5)$ with $\operatorname{rank}(M) \le 2$ must vanish on all blocks of multiplicity $\ge 4$, hence lies in $M_2(1) = \operatorname{span}\{I_5, J_5\}^{\otimes 2}$; its $\Gamma$-image is diagonal on eigenspaces of dimensions $\{1, 4, 4, 16\}$, so $\operatorname{rank}(\Gamma(M)) \in \{0,1,4,5,8,9,16,17,20,21,24,25\}$ (NEVER `2`!), and for $\operatorname{rank}(M) = 1$, $\operatorname{rank}(\Gamma(M)) \in \{1,4,5,16,20,25\}$ (NEVER `9`!). Since local $(GL_5 \times GL_5)$-equivalence preserves $(\operatorname{rank}(M), \operatorname{rank}(\Gamma(M)))$, piece `R2` (`(2, 2)`) and `K3` (`(1, 9)`) provably escape **every** $(GL_5 \times GL_5)$-conjugate of $P_2(5)$. Certified via the exact rational $O(3)\times O(2)$ Wedderburn oracle (two $2\times 2$ blocks + four $1\times 1$ scalars, cross-checked against **full $25\times 25$ $\mathbb{Q}[z]$ Bareiss**, `452+452` poly divs):
   - **5-piece rational `[F5, K5, R3, R2, Rb]`:** `0.901566063 <= rho* <= 0.901566951` (`11` cuts, `0.09s`) — **strictly beats both cyclotomic $C_5$ controls over pure $\mathbb{Q}$!**
   - **11-piece noncommuting nilpotent rational:** `0.932320943 <= rho* <= 0.932338357` (`37` cuts, `0.45s`).
4. **Independent Reproduction of Both Cyclotomic $C_5$ Controls:**
   - **7-piece $C_5$ sector pencil** (`max_prod = 63 <= 94`, `26` cuts): `0.92884907 <= rho* <= 0.92886711` (`gap = 1.80e-05`);
   - **21-piece noncommuting $C_5$ frame pencil** (`max_prod = 25 <= 94`, `[short, long] != 0`): exact row profile `[0]*10 + [a]*15` verified across all 5 Fourier blocks; analytic global optimum $\log_2(375)/(4\log_2 5) = \mathbf{0.9206515486}$.

---

## 6. Surviving Mechanisms Beyond the Weight-Count Barrier (Non-Exhaustive Map)

Combining Brito (`2610.00692v1`) with Theorems W2.1–W2.8C leaves **four** open routes to beat $\rho = 1/\sqrt{2}$ (not claimed exhaustive):
1. **Actual matrix rank compression ($\operatorname{rank}(A_s) \ll \dim V_{\le W}$):** A graded or vacuum-valid construction whose pieces factor through weight spaces of dimension $D$, yet whose actual matrices have exponentially smaller rank than $D$ (explicitly excluded from Brito's weight-count model and from Theorem W2.1's weight-count conclusion).
2. **Weight-localized graded operators** ($\alpha > 1/2$, $\gamma < 2^{1/(2\alpha)} - 1$) where at least one of exchange symmetry (a), support (b), or nondegenerate pairing (c) fails on every weight space $V_W$ with $W < E_{\min} - h$ (requiring $\delta + \gamma > (1 + \gamma) 2^{-1/(2\alpha)}$ in general, or $\delta + \gamma \ge 1$ under capacity saturation $r = \lambda / f(E) \to 1$).
3. **Non-regularly-varying dimension profiles** along a sparse sequence of weights (Brito Remark 3.2).
4. **Genuinely ungraded swap-tensor decompositions** with polynomial piece count — inside the fixed-base grouped-power architecture, Theorems W2.4–W2.8C now narrow minor-support certification decisively to **a $k \ge 3$ pencil (all $k = 2$ closed unconditionally for $N_0 \le 11$ by W2.8C!) at local base $N_0 \ge 5$ ($d \ge 25$) outside EVERY $(GL_{N_0}\times GL_{N_0})$-conjugate of $P_2(N_0)$ (and outside $S_{N-1}\times S_1$ for $N \ge 8$ by W2.7!), simultaneously passing the pure-corner rank gate ($r_i s_i \le \lfloor N_0^{2\sqrt{2}} \rfloor$) and exhibiting strict non-normal / nilpotent Smith-valuation overshoot (forced at $N_0 = 5$ by W2.8A, with $\ge 3$ weight levels or 1-sided overshoot forced by W2.8B!)** — OR **(ii) essential signed-cancellation beyond-minor Schur-block vanishing** $[z^\alpha] S_\lambda(M(z)) = 0$ escaping both the pure-corner rank gate and the analytic coefficient-face obstruction!

**Reproducible Commands (from snapshot directory):**
```bash
python3 scripts/exp13_workstream2_allweight_and_plane_partitions.py
python3 scripts/exp14_rank_compression_and_tensor_power.py
python3 scripts/exp20_noncommuting_schur_tensor_hunt.py
python3 scripts/exp23_valuation_oracle_and_n5_tensor_hunt.py
python3 scripts/exp25_partition_algebra_w26_and_global_convex_dual.py
python3 scripts/exp29_capacity_lp_trace_obstruction_and_non_s5_pencils.py
```
