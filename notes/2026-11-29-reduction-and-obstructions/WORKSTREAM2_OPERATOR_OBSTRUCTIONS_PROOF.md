# Workstream 2: Exact Operator-Algebra Rank Obstructions & 2D Plane-Partition Audit

**Epistemic Tag:** Conventional mathematical proofs (`Theorems W2.1`, `W2.2`, `Proposition W2.3`, `Theorem W2.4`) + exact rational & 50-digit `mpmath.iv` machine verification (`exp13`, `exp14`, `exp20`).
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
- **$N_0 = 5$ ($d = 25$):** $\rho_{\min}^{\mathrm{minor}}(5) = \mathbf{0.702678563015\ldots < 1/\sqrt{2}}$ (**first crossing**; $N_0 = 8 \implies 0.6629$, $N_0 \to \infty \implies 1/2$).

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

### Complete Classification of the $N_0 = 2, k = 3$ Noncommuting Ansatz & Beyond-Minor Checks (`exp20` Parts 1–4)
- **Exact-GCM 50-digit certificate verified on 3-piece Brauer:** `rho_hi = 0.96837589771991243601...` (matches and tightens the `1e-9`-slack reference `0.9683758982...` by `5e-10`).
- **Complete branch classification of $M_1 = \Gamma(s t^\top) = (S \otimes T^\top) F$, $M_2 = u v^\top$, $M_3 = I_4 - M_1 - M_2$ ($\operatorname{rank} M_3 \le 2$, $\operatorname{rank} \Gamma M_3 \le 2$, $[M_1, M_2] \ne 0$):**
  Under local equivalence $X = S T^\top$, $\operatorname{rank}(I_4 - M_1) \le 3$ forces $M_1$ to have eigenvalue $+1$ (6 canonical branches: $X = I_2$, $X = -I_2$ [proved commuting-only], Jordan $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $\mathrm{diag}(1, \lambda)$, $\det X = 1$, and $\operatorname{rank} X = 1$). Across all discovered exact rational noncommuting families + signed/skew/nilpotent $k = 3, 4$ pencils:
  - `BranchA` ($X = I_2$, noncommuting shears `[[1,1],[0,1]]`, `[[1,2],[-1,1]]`, etc.) is spectrally identical to Brauer (`rho_hi = 0.9683758977`, exact $t=2$ max `49`, exact $t=3$ max `625 = 25*25`).
  - `BranchC_Jordan` (non-diagonalizable Jordan block $X = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$) achieves genuine beyond-minor rank drops relative to Brauer (`t=2` max `44` vs `49`; `t=3` max `621 = 27*23` vs `625`), yet still sits at naive $\rho_3 = 0.7732 > 1/\sqrt{2}$ (and `rho_hi = 0.971959`).

---

## 6. Surviving Mechanisms Beyond the Weight-Count Barrier (Non-Exhaustive Map)

Combining Brito (`2610.00692v1`) with Theorems W2.1–W2.4 leaves **four** open routes to beat $\rho = 1/\sqrt{2}$ (not claimed exhaustive):
1. **Actual matrix rank compression ($\operatorname{rank}(A_s) \ll \dim V_{\le W}$):** A graded or vacuum-valid construction whose pieces factor through weight spaces of dimension $D$, yet whose actual matrices have exponentially smaller rank than $D$ (explicitly excluded from Brito's weight-count model and from Theorem W2.1's weight-count conclusion).
2. **Weight-localized graded operators** ($\alpha > 1/2$, $\gamma < 2^{1/(2\alpha)} - 1$) where at least one of exchange symmetry (a), support (b), or nondegenerate pairing (c) fails on every weight space $V_W$ with $W < E_{\min} - h$ (requiring $\delta + \gamma > (1 + \gamma) 2^{-1/(2\alpha)}$ in general, or $\delta + \gamma \ge 1$ under capacity saturation $r = \lambda / f(E) \to 1$).
3. **Non-regularly-varying dimension profiles** along a sparse sequence of weights (Brito Remark 3.2).
4. **Genuinely ungraded swap-tensor decompositions** with polynomial piece count — inside the fixed-base grouped-power architecture, Theorem W2.4 narrows this decisively to EITHER **(i) larger local base $N_0 \ge 5$ ($d \ge 25$)** for minor-support certification, OR **(ii) essential signed-cancellation beyond-minor Schur-block vanishing** $[z^\alpha] S_\lambda(M(z)) = 0$ at $N_0 \ge 2$.

**Reproducible Commands (from snapshot directory):**
```bash
python3 scripts/exp13_workstream2_allweight_and_plane_partitions.py
python3 scripts/exp14_rank_compression_and_tensor_power.py
python3 scripts/exp20_noncommuting_schur_tensor_hunt.py
```
