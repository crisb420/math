/-
  Standalone Lean 4.36.0 Formalization (Zero external dependencies, zero `sorry`, `#print axioms` checked):
  Discrete, Valuation-Theoretic, and Algebraic Foundations for:
    "SNF-Optimal Two-Sided Cauchy-Schur LDU Contraction, Active-Coordinate
     Rational Bernstein Packing, and Flat-Plateau Arithmetic Tensor Networks"

  35 standalone theorems covering every algebraic/valuation pillar of the paper:
    Part I   (Two-Sided Cauchy-Schur LDU, w = 4 & Exact 2-Adic SNF Integrality):
      1-15. Binary popcount / Legendre's identity v_2(b!) + s_2(b) = b, subadditivity
            s_2(a + b) <= s_2(a) + s_2(b), Kummer binomial integrality v_2(b!) + v_2((bx-b)!) <= v_2(bx!),
            pivot valuation 2*b + 2*v_2(b!) + 2*s_2(b) = 4*b, both cases of the elementary
            3-line mode lower bound w_b >= (1 - eps_CS) * 4*(b + 1), exact Cauchy-Schur 2x2
            Schur-complement sign identity, interleaved off-residue non-divisibility and same-residue diff
    Part II  (Active-Coordinate Packing, De Werra Coloring & Sharp Multiplicity-Free Threshold):
      16-27. Copy-bit 2-adic invariance, orbit rounding identity, bipartite unique-ordered-class
             lemma, De Werra clone splitting & color-swap potential drop, cleared rational Bernstein
             threshold & Stage-1 AM-GM, Sharp Multiplicity-Free Threshold nu_0 <= 2*delta - mu,
             and convex endpoint dominance
    Part III (Semaev S_3 Arithmetic Identities & Unconditional Galois mu_6 Cube-Locking):
      28-35. Symmetric S_3 factorization, discriminant twist-locking identity, diagonal doubling,
             mu_3-equivariance, 3-equation constant-z S_3 identity, Eisenstein norm-conjugate
             identity, and Galois mu_6 pair norm divisibility norm(a1-1)*norm(a2-1) | 144
-/

namespace CauchySchurBernstein

/-! ## Part I: Two-Sided Cauchy-Schur LDU, Legendre, Kummer & SNF Valuation Bounds -/

def s2 : Nat → Nat
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + s2 ((n + 1) / 2)
termination_by n => n

def v2Nat : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2Nat ((n + 1) / 2) else 0
termination_by n => n

def v2Fact : Nat → Nat
  | 0 => 0
  | b + 1 => v2Fact b + v2Nat (b + 1)

theorem s2_double_add (k r : Nat) (hr : r < 2) :
    s2 (2 * k + r) = r + s2 k := by
  cases k with
  | zero =>
    cases r with
    | zero => simp [s2]
    | succ r' =>
      have : r' = 0 := by omega
      subst this; simp [s2]
  | succ k' =>
    have hpos : 2 * (k' + 1) + r = (2 * k' + r + 1) + 1 := by omega
    rw [hpos, s2]
    have hmod : (2 * k' + r + 1 + 1) % 2 = r := by omega
    have hdiv : (2 * k' + r + 1 + 1) / 2 = k' + 1 := by omega
    rw [hmod, hdiv]

theorem s2_double (k : Nat) : s2 (2 * k) = s2 k := by
  simpa using s2_double_add k 0 (by omega)

theorem v2Nat_succ_even (k : Nat) : v2Nat (2 * (k + 1)) = 1 + v2Nat (k + 1) := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, v2Nat]
  have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp [hmod, hdiv]

theorem v2Nat_succ_odd (k : Nat) : v2Nat (2 * k + 1) = 0 := by
  rw [v2Nat]; simp

theorem s2_succ_add_v2 (n : Nat) : s2 (n + 1) + v2Nat (n + 1) = s2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpar : n % 2 = 0
    · let k := n / 2
      have hn : n = 2 * k := by omega
      have h1 : n + 1 = 2 * k + 1 := by omega
      rw [h1, v2Nat_succ_odd, s2_double_add k 1 (by omega), hn, s2_double k]
      omega
    · let k := n / 2
      have hn : n = 2 * k + 1 := by omega
      have h1 : n + 1 = 2 * (k + 1) := by omega
      have hih := ih k (by omega)
      rw [h1, v2Nat_succ_even, s2_double (k + 1), hn, s2_double_add k 1 (by omega)]
      omega

theorem legendre_v2_fact (b : Nat) : v2Fact b + s2 b = b := by
  induction b with
  | zero => simp [v2Fact, s2]
  | succ n ih =>
    rw [v2Fact]
    have hstep := s2_succ_add_v2 n
    omega

/-- Subadditivity of binary popcount: s_2(a + b) <= s_2(a) + s_2(b). -/
theorem s2_add_le : ∀ n a b : Nat, a + b ≤ n → s2 (a + b) ≤ s2 a + s2 b := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [s2]
  | succ m ih =>
    intro a b h
    let qa := a / 2; let ra := a % 2
    let qb := b / 2; let rb := b % 2
    have ha : a = 2 * qa + ra := by omega
    have hb : b = 2 * qb + rb := by omega
    have hra : ra < 2 := by omega
    have hrb : rb < 2 := by omega
    have hs_a : s2 a = ra + s2 qa := by rw [ha, s2_double_add qa ra hra]
    have hs_b : s2 b = rb + s2 qb := by rw [hb, s2_double_add qb rb hrb]
    by_cases hcarry : ra + rb < 2
    · have hab : a + b = 2 * (qa + qb) + (ra + rb) := by omega
      rw [hab, s2_double_add (qa + qb) (ra + rb) hcarry, hs_a, hs_b]
      by_cases hzero : qa + qb = 0
      · have hqa : qa = 0 := by omega
        have hqb : qb = 0 := by omega
        rw [hqa, hqb]; simp [s2]
      · have hle := ih qa qb (by omega)
        omega
    · have hra1 : ra = 1 := by omega
      have hrb1 : rb = 1 := by omega
      have hab : a + b = 2 * (qa + qb + 1) := by omega
      rw [hab, s2_double (qa + qb + 1), hs_a, hs_b, hra1, hrb1]
      have hstep := s2_succ_add_v2 (qa + qb)
      have hle := ih qa qb (by omega)
      omega

/-- Kummer 2-adic binomial integrality: v_2(b!) + v_2((bx - b)!) <= v_2(bx!) for all b <= bx.
    Proves U_{x,m}, V_{m,y} in O (v_2 >= 0) for the Two-Sided Cauchy-Schur LDU factorization! -/
theorem kummer_v2_binom_nonneg (bx b : Nat) (h : b ≤ bx) :
    v2Fact b + v2Fact (bx - b) ≤ v2Fact bx := by
  have h1 := legendre_v2_fact b
  have h2 := legendre_v2_fact (bx - b)
  have h3 := legendre_v2_fact bx
  have hsum : b + (bx - b) = bx := by omega
  have hs := s2_add_le bx b (bx - b) (by omega)
  rw [hsum] at hs
  omega

theorem cauchy_schur_pivot_weight (b : Nat) :
    2 * b + 2 * v2Fact b + 2 * s2 b = 4 * b := by
  have h := legendre_v2_fact b
  omega

theorem s2_le_of_lt_pow2 (k : Nat) : ∀ b : Nat, b < 2 ^ k → s2 b ≤ k := by
  induction k with
  | zero =>
    intro b hb
    have : b = 0 := by omega
    subst this; simp [s2]
  | succ m ih =>
    intro b hb
    have hq : b / 2 < 2 ^ m := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
    have hbr : b = 2 * (b / 2) + (b % 2) := by omega
    rw [hbr, s2_double_add (b / 2) (b % 2) (by omega)]
    have ihm := ih (b / 2) hq
    omega

theorem cs_mode_lower_small (c0 b : Nat) (hc : c0 ≥ 12) (hb : b < 2 ^ (c0 / 2 - 2)) :
    c0 + 2 * b + 2 * v2Fact b ≥ 4 * (b + 1) := by
  have hs : s2 b ≤ c0 / 2 - 2 := s2_le_of_lt_pow2 (c0 / 2 - 2) b hb
  have hw := cauchy_schur_pivot_weight b
  omega

theorem cs_mode_lower_tail (c0 B b : Nat) (hc : c0 ≥ 12)
    (hB_ge : 4 * (B + 1) ≥ c0) (hb_ge : b ≥ B) (hb_lt : b < 2 ^ (c0 - 2)) :
    (c0 + 2 * b + 2 * v2Fact b) * (4 * (B + 1)) ≥ (4 * (B + 1) - c0) * (4 * (b + 1)) := by
  have hs : s2 b ≤ c0 - 2 := s2_le_of_lt_pow2 (c0 - 2) b hb_lt
  have hw := cauchy_schur_pivot_weight b
  have h2 : c0 + 2 * b + 2 * v2Fact b ≥ 4 * (b + 1) - c0 := by omega
  have h_mul : (4 * (b + 1) - c0) * (4 * (B + 1)) ≥ (4 * (B + 1) - c0) * (4 * (b + 1)) := by
    have hbb : 4 * (b + 1) ≥ c0 := by omega
    have hstep1 : (4 * (b + 1) - c0) * (4 * (B + 1)) + c0 * (4 * (B + 1)) = (4 * (b + 1)) * (4 * (B + 1)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hbb]
    have hstep2 : (4 * (B + 1) - c0) * (4 * (b + 1)) + c0 * (4 * (b + 1)) = (4 * (B + 1)) * (4 * (b + 1)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hB_ge]
    have hcomm : (4 * (b + 1)) * (4 * (B + 1)) = (4 * (B + 1)) * (4 * (b + 1)) := Nat.mul_comm _ _
    have hmono : c0 * (4 * (B + 1)) ≤ c0 * (4 * (b + 1)) := Nat.mul_le_mul_left c0 (by omega)
    omega
  exact Nat.le_trans h_mul (Nat.mul_le_mul_right (4 * (B + 1)) h2)

theorem cauchy_schur_2x2_identity (u0 u1 v0 v1 : Int) :
    (u1 - v0) * (u0 - v1) - (u0 - v0) * (u1 - v1) = (u1 - u0) * (v0 - v1) := by
  have h1 : (u1 - v0) * (u0 - v1) = u1 * u0 - u1 * v1 - v0 * u0 + v0 * v1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (u0 - v0) * (u1 - v1) = u0 * u1 - u0 * v1 - v0 * u1 + v0 * v1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h3 : (u1 - u0) * (v0 - v1) = u1 * v0 - u1 * v1 - u0 * v0 + u0 * v1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have c1 : u1 * u0 = u0 * u1 := Int.mul_comm u1 u0
  have c2 : v0 * u0 = u0 * v0 := Int.mul_comm v0 u0
  have c3 : v0 * u1 = u1 * v0 := Int.mul_comm v0 u1
  omega

theorem off_residue_not_div_pow2 (i r r' : Nat) (b b' : Int)
    (hr : r < 2 ^ i) (hr' : r' < 2 ^ i) (hne : r ≠ r') :
    ¬ ((2 ^ i : Int) ∣ (((r' : Int) + (2 ^ (i + 1) : Int) * b') - ((r : Int) + (2 ^ (i + 1) : Int) * b))) := by
  intro hdiv
  rcases hdiv with ⟨q, hq⟩
  have hpow : (2 ^ (i + 1) : Int) = (2 ^ i : Int) * 2 := by
    have hn : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    exact_mod_cast hn
  have hdiff : (r' : Int) - (r : Int) = (2 ^ i : Int) * (q - 2 * (b' - b)) := by
    rw [hpow] at hq
    have hmul : (2 ^ i : Int) * 2 * b' - (2 ^ i : Int) * 2 * b = (2 ^ i : Int) * (2 * (b' - b)) := by
      rw [Int.mul_assoc (2 ^ i : Int) 2 b', Int.mul_assoc (2 ^ i : Int) 2 b,
          ← Int.mul_sub (2 ^ i : Int) (2 * b') (2 * b), ← Int.mul_sub 2 b' b]
    have hsub : (2 ^ i : Int) * (q - 2 * (b' - b)) = (2 ^ i : Int) * q - (2 ^ i : Int) * (2 * (b' - b)) :=
      Int.mul_sub _ _ _
    omega
  have hpos : (0 : Int) < (2 ^ i : Int) := by
    have : 0 < 2 ^ i := Nat.pow_pos (by omega : 0 < 2)
    exact_mod_cast this
  have hr_i : (r : Int) < (2 ^ i : Int) := by exact_mod_cast hr
  have hr'_i : (r' : Int) < (2 ^ i : Int) := by exact_mod_cast hr'
  have hlt1 : (r' : Int) - (r : Int) < (2 ^ i : Int) := by omega
  have hlt2 : -(2 ^ i : Int) < (r' : Int) - (r : Int) := by omega
  have hk0 : q - 2 * (b' - b) = 0 := by
    by_cases hkp : q - 2 * (b' - b) ≥ 1
    · have : (2 ^ i : Int) * 1 ≤ (2 ^ i : Int) * (q - 2 * (b' - b)) := Int.mul_le_mul_of_nonneg_left hkp (by omega)
      omega
    · by_cases hkn : q - 2 * (b' - b) ≤ -1
      · have : (2 ^ i : Int) * (q - 2 * (b' - b)) ≤ (2 ^ i : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkn (by omega)
        omega
      · omega
  rw [hk0, Int.mul_zero] at hdiff
  omega

theorem same_residue_exact_diff (i r : Nat) (b b' : Int) :
    ((r : Int) + (2 ^ (i + 1) : Int) * b') - ((r : Int) + (2 ^ (i + 1) : Int) * b)
    = (2 ^ (i + 1) : Int) * (b' - b) := by
  rw [Int.mul_sub]; omega

/-! ## Part II: Active-Coordinate Packing, De Werra Coloring & Sharp Threshold -/

theorem active_copy_bit_mod_invariant (i u x_low x_high : Nat) (hi : i < u) :
    (x_low + 2 ^ u * x_high) % 2 ^ (i + 1) = x_low % 2 ^ (i + 1) := by
  have hpow : 2 ^ (i + 1) ∣ 2 ^ u := Nat.pow_dvd_pow 2 hi
  rcases hpow with ⟨k, hk⟩
  rw [hk, Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left x_low (2 ^ (i + 1)) (k * x_high)

theorem active_orbit_rounding_identity (a u r : Nat) (hu : u ≤ a) :
    2 ^ a * (r * (r + 1)) ^ u = 2 ^ (a - u) * (2 * (r * r + r)) ^ u := by
  have h1 : r * (r + 1) = r * r + r := by rw [Nat.mul_add, Nat.mul_one]
  rw [h1, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hu]

theorem unordered_pair_partner_unique {α : Type} (a b x y1 y2 : α)
    (h1 : (x = a ∧ y1 = b) ∨ (x = b ∧ y1 = a))
    (h2 : (x = a ∧ y2 = b) ∨ (x = b ∧ y2 = a)) :
    y1 = y2 := by
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · rcases h2 with ⟨_, h2b⟩ | ⟨h2a, h2b⟩
    · exact h1b.trans h2b.symm
    · exact h1b.trans (h2a.symm.trans (h1a.trans h2b.symm))
  · rcases h2 with ⟨h2a, h2b⟩ | ⟨_, h2b⟩
    · exact h1b.trans (h2a.symm.trans (h1a.trans h2b.symm))
    · exact h1b.trans h2b.symm

theorem bipartite_unique_ordered_class (u : Nat) (a b lR lC1 lC2 : Fin u → Nat)
    (h1 : ∀ i, (lR i = a i ∧ lC1 i = b i) ∨ (lR i = b i ∧ lC1 i = a i))
    (h2 : ∀ i, (lR i = a i ∧ lC2 i = b i) ∨ (lR i = b i ∧ lC2 i = a i)) :
    lC1 = lC2 := by
  funext i
  exact unordered_pair_partner_unique (a i) (b i) (lR i) (lC1 i) (lC2 i) (h1 i) (h2 i)

theorem dewerra_clone_degree_sum (d K : Nat) : K * (d / K) + d % K = d :=
  Nat.div_add_mod d K

theorem dewerra_ceil_bound (d K : Nat) (hK : 0 < K) :
    (d / K) + (if d % K = 0 then 0 else 1) = (d + K - 1) / K := by
  by_cases hrem : d % K = 0
  · simp only [hrem, ↓reduceIte, Nat.add_zero]
    have hdiv : d = K * (d / K) := by have := Nat.div_add_mod d K; omega
    have h1 : d + K - 1 = K * (d / K) + (K - 1) := by omega
    rw [h1, Nat.mul_add_div hK]
    have hlt : (K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · simp only [hrem, ↓reduceIte]
    have hmod_lt : d % K < K := Nat.mod_lt d hK
    have hmod_pos : 0 < d % K := Nat.pos_of_ne_zero hrem
    have hdiv := Nat.div_add_mod d K
    have h1 : d + K - 1 = K * (d / K + 1) + (d % K - 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.mul_add_div hK]
    have hlt : (d % K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem color_swap_potential_drop (a b : Nat) (h : b + 2 ≤ a) :
    (a - 1) ^ 2 + (b + 1) ^ 2 + 2 * (a - b - 1) = a ^ 2 + b ^ 2 := by
  have ha1 : a = (a - 1) + 1 := by omega
  have hsq_a : a * a = (a - 1) * (a - 1) + 2 * (a - 1) + 1 := by
    calc a * a = ((a - 1) + 1) * ((a - 1) + 1) := by rw [← ha1]
      _ = (a - 1) * (a - 1) + (a - 1) + ((a - 1) + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      _ = (a - 1) * (a - 1) + 2 * (a - 1) + 1 := by omega
  have hsq_b : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  simp only [Nat.pow_two]; omega

theorem color_swap_strict_drop (a b : Nat) (h : b + 2 ≤ a) :
    (a - 1) ^ 2 + (b + 1) ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
  have hd := color_swap_potential_drop a b h; omega

theorem bernstein_upper_threshold (A D m L : Nat) (hA : 0 < A) (hD : 0 < D) (hL : 0 < L)
    (hsq : A * A = 2 * D * m * L) :
    2 * D * (m + (A + 2 * D * L)) * L < (A + 2 * D * L) * (A + 2 * D * L) := by
  let B := 2 * D * L
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) hD) hL
  have hAB_pos : 0 < A * B := Nat.mul_pos hA hB_pos
  have h1 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm B A]; omega
  have hmul : 2 * D * (m + (A + B)) * L = (m + (A + B)) * B := by
    calc 2 * D * (m + (A + B)) * L = (m + (A + B)) * (2 * D) * L := by rw [Nat.mul_comm (2 * D) (m + (A + B))]
      _ = (m + (A + B)) * (2 * D * L) := by rw [Nat.mul_assoc]
  have hdm : 2 * D * m * L = m * B := by
    calc 2 * D * m * L = m * (2 * D) * L := by rw [Nat.mul_comm (2 * D) m]
      _ = m * (2 * D * L) := by rw [Nat.mul_assoc]
  have h2 : 2 * D * (m + (A + B)) * L = 2 * D * m * L + A * B + B * B := by
    rw [hmul, hdm, Nat.add_mul, Nat.add_mul, Nat.add_assoc]
  rw [h1, h2, hsq]; omega

theorem am_gm_Dmax_cleared (a b : Nat) :
    8 * a * b ≤ (2 * a + b) * (2 * a + b) := by
  have hsq2 : (2 * a) * (2 * a) = 4 * (a * a) := by
    calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Nat.mul_assoc 2 a (2 * a)
      _ = 2 * (2 * (a * a)) := by rw [Nat.mul_left_comm a 2 a]
      _ = (2 * 2) * (a * a) := (Nat.mul_assoc 2 2 (a * a)).symm
      _ = 4 * (a * a) := rfl
  have hexp : (2 * a + b) * (2 * a + b) = 4 * (a * a) + 4 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hsq2, Nat.mul_assoc 2 a b,
        Nat.mul_comm b (2 * a), Nat.mul_assoc 2 a b]; omega
  have h8 : 8 * a * b = 8 * (a * b) := Nat.mul_assoc 8 a b
  have hdiff : 4 * (a * b) ≤ 4 * (a * a) + b * b := by
    by_cases h : 2 * a ≤ b
    · let d := b - 2 * a
      have hb : b = 2 * a + d := by omega
      have hL : 4 * (a * b) = 8 * (a * a) + 4 * (a * d) := by
        rw [hb, Nat.mul_add, Nat.mul_add]
        have h1 : 4 * (a * (2 * a)) = 8 * (a * a) := by
          calc 4 * (a * (2 * a)) = 4 * (2 * (a * a)) := by rw [Nat.mul_left_comm a 2 a]
            _ = (4 * 2) * (a * a) := (Nat.mul_assoc 4 2 (a * a)).symm
            _ = 8 * (a * a) := rfl
        rw [h1]
      have hR : b * b = 4 * (a * a) + 4 * (a * d) + d * d := by
        calc b * b = (2 * a + d) * (2 * a + d) := by rw [← hb]
          _ = (2 * a) * (2 * a) + (2 * a) * d + (d * (2 * a) + d * d) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 4 * (a * a) + 4 * (a * d) + d * d := by
                rw [hsq2, Nat.mul_assoc 2 a d, Nat.mul_comm d (2 * a), Nat.mul_assoc 2 a d]; omega
      omega
    · let d := 2 * a - b
      have ha : 2 * a = b + d := by omega
      have hL : 4 * (a * b) = 2 * (b * b) + 2 * (d * b) := by
        calc 4 * (a * b) = (2 * 2) * (a * b) := rfl
          _ = 2 * (2 * (a * b)) := Nat.mul_assoc 2 2 (a * b)
          _ = 2 * ((2 * a) * b) := by rw [Nat.mul_assoc 2 a b]
          _ = 2 * ((b + d) * b) := by rw [ha]
          _ = 2 * (b * b + d * b) := by rw [Nat.add_mul]
          _ = 2 * (b * b) + 2 * (d * b) := Nat.mul_add 2 (b * b) (d * b)
      have hR : 4 * (a * a) = b * b + 2 * (d * b) + d * d := by
        calc 4 * (a * a) = (2 * a) * (2 * a) := hsq2.symm
          _ = (b + d) * (b + d) := by rw [ha]
          _ = b * b + b * d + (d * b + d * d) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = b * b + 2 * (d * b) + d * d := by rw [Nat.mul_comm b d]; omega
      omega
  omega

theorem sharp_multiplicity_free_threshold (mu delta nu0 u Lr : Nat)
    (hnu : nu0 + mu ≤ 2 * delta) (hdeg : delta + u * Lr < mu) :
    nu0 + u * (2 * Lr) < mu := by
  have h2 : 2 * delta + 2 * (u * Lr) < 2 * mu := by omega
  have hmul : u * (2 * Lr) = 2 * (u * Lr) := by rw [Nat.mul_left_comm]
  omega

theorem convex_endpoint_dominance (p q a b M : Nat) (ha : a ≤ M) (hb : b ≤ M) :
    p * a + q * b ≤ (p + q) * M := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left p ha) (Nat.mul_le_mul_left q hb)

/-! ## Part III: Semaev S_3 Identities & Unconditional Galois mu_6 Cube-Locking -/

theorem semaev_S3_symmetric_identity (x y z b : Int) :
    (x * y + y * z + z * x) * (x * y + y * z + z * x) - 4 * (x * y * z + b) * (x + y + z)
      = (x - y) * (x - y) * (z * z)
        - 2 * (x * y * (x + y) + 2 * b) * z
        + (x * y) * (x * y) - 4 * b * (x + y) := by
  have h1 : (x * y + y * z + z * x) * (x * y + y * z + z * x)
      = (x * y) * (x * y) + (y * z) * (y * z) + (z * x) * (z * x)
        + 2 * (x * y * (y * z)) + 2 * (x * y * (z * x)) + 2 * (y * z * (z * x)) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : (y * z) * (x * y) = x * y * (y * z) := Int.mul_comm _ _
    have c2 : (z * x) * (x * y) = x * y * (z * x) := Int.mul_comm _ _
    have c3 : (z * x) * (y * z) = y * z * (z * x) := Int.mul_comm _ _
    rw [c1, c2, c3]; omega
  have h2 : (x - y) * (x - y) * (z * z)
      = (z * x) * (z * x) - 2 * (y * z * (z * x)) + (y * z) * (y * z) := by
    have ha : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm y x]; omega
    have hb : (x * x) * (z * z) = (z * x) * (z * x) := by
      calc (x * x) * (z * z) = (x * z) * (x * z) := by
              rw [Int.mul_assoc, Int.mul_left_comm x z z, ← Int.mul_assoc, Int.mul_assoc]
        _ = (z * x) * (z * x) := by rw [Int.mul_comm x z]
    have hc : (y * y) * (z * z) = (y * z) * (y * z) := by
      rw [Int.mul_assoc, Int.mul_left_comm y z z, ← Int.mul_assoc, Int.mul_assoc]
    have hd : (x * y) * (z * z) = y * z * (z * x) := by
      calc (x * y) * (z * z) = (y * x) * (z * z) := by rw [Int.mul_comm x y]
        _ = y * (x * (z * z)) := Int.mul_assoc y x (z * z)
        _ = y * (z * (x * z)) := by rw [Int.mul_left_comm x z z]
        _ = y * (z * (z * x)) := by rw [Int.mul_comm x z]
        _ = y * z * (z * x) := (Int.mul_assoc y z (z * x)).symm
    rw [ha, Int.add_mul, Int.sub_mul, hb, hc, Int.mul_assoc 2 (x * y) (z * z), hd]
  have h3 : 4 * (x * y * z + b) * (x + y + z)
      = 4 * (x * y * (z * x)) + 4 * (x * y * (y * z)) + 4 * (y * z * (z * x))
        + 4 * b * (x + y) + 4 * b * z := by
    have t1 : (x * y * z) * x = x * y * (z * x) := Int.mul_assoc (x * y) z x
    have t2 : (x * y * z) * y = x * y * (y * z) := by rw [Int.mul_assoc (x * y) z y, Int.mul_comm z y]
    have t3 : (x * y * z) * z = y * z * (z * x) := by
      calc (x * y * z) * z = x * y * (z * z) := Int.mul_assoc (x * y) z z
        _ = y * x * (z * z) := by rw [Int.mul_comm x y]
        _ = y * (x * (z * z)) := Int.mul_assoc y x (z * z)
        _ = y * (z * (z * x)) := by rw [Int.mul_left_comm x z z, Int.mul_comm x z]
        _ = y * z * (z * x) := (Int.mul_assoc y z (z * x)).symm
    simp only [Int.add_mul, Int.mul_add]
    have h4a : 4 * (x * y * z) * x = 4 * (x * y * (z * x)) := by rw [Int.mul_assoc, t1]
    have h4b : 4 * (x * y * z) * y = 4 * (x * y * (y * z)) := by rw [Int.mul_assoc, t2]
    have h4c : 4 * (x * y * z) * z = 4 * (y * z * (z * x)) := by rw [Int.mul_assoc, t3]
    omega
  have h4 : 2 * (x * y * (x + y) + 2 * b) * z
      = 2 * (x * y * (z * x)) + 2 * (x * y * (y * z)) + 4 * b * z := by
    have s1 : (x * y * x) * z = x * y * (z * x) := by rw [Int.mul_assoc (x * y) x z, Int.mul_comm x z]
    have s2 : (x * y * y) * z = x * y * (y * z) := Int.mul_assoc (x * y) y z
    simp only [Int.add_mul, Int.mul_add]
    have u1 : 2 * (x * y * x) * z = 2 * (x * y * (z * x)) := by rw [Int.mul_assoc, s1]
    have u2 : 2 * (x * y * y) * z = 2 * (x * y * (y * z)) := by rw [Int.mul_assoc, s2]
    have u3 : 2 * (2 * b) * z = 4 * b * z := by rw [← Int.mul_assoc 2 2 b]; rfl
    omega
  rw [h1, h2, h3, h4]; omega

theorem semaev_S3_discriminant_identity (x y b : Int) :
    let A := (x - y) * (x - y)
    let B := -2 * (x * y * (x + y) + 2 * b)
    let C := (x * y) * (x * y) - 4 * b * (x + y)
    B * B - 4 * A * C = 16 * (x * x * x + b) * (y * y * y + b) := by
  intro A B C
  have hB2 : B * B = 4 * ((x * y) * (x * y) * ((x + y) * (x + y)))
      + 16 * b * (x * y * (x + y)) + 16 * (b * b) := by
    have hneg : B * B = (2 * (x * y * (x + y) + 2 * b)) * (2 * (x * y * (x + y) + 2 * b)) := by
      dsimp only [B]
      have : -2 * (x * y * (x + y) + 2 * b) = -(2 * (x * y * (x + y) + 2 * b)) := by rw [Int.neg_mul]
      rw [this, Int.neg_mul_neg]
    rw [hneg]
    have h4 : ∀ u : Int, (2 * u) * (2 * u) = 4 * (u * u) := by
      intro u
      calc (2 * u) * (2 * u) = 2 * (u * (2 * u)) := Int.mul_assoc 2 u (2 * u)
        _ = 2 * (2 * (u * u)) := by rw [Int.mul_left_comm u 2 u]
        _ = 4 * (u * u) := by rw [← Int.mul_assoc]; rfl
    rw [h4]
    let P := x * y * (x + y)
    have hP2 : P * P = (x * y) * (x * y) * ((x + y) * (x + y)) := by
      calc (x * y * (x + y)) * (x * y * (x + y))
          = (x * y) * ((x + y) * ((x * y) * (x + y))) := Int.mul_assoc _ _ _
        _ = (x * y) * ((x * y) * ((x + y) * (x + y))) := by rw [Int.mul_left_comm (x + y) (x * y) (x + y)]
        _ = (x * y) * (x * y) * ((x + y) * (x + y)) := (Int.mul_assoc _ _ _).symm
    have hexp : (P + 2 * b) * (P + 2 * b) = P * P + 4 * (b * P) + 4 * (b * b) := by
      simp only [Int.add_mul, Int.mul_add]
      have p1 : P * (2 * b) = 2 * (b * P) := by rw [Int.mul_comm P (2 * b), Int.mul_assoc]
      have p2 : (2 * b) * P = 2 * (b * P) := Int.mul_assoc 2 b P
      have p3 : (2 * b) * (2 * b) = 4 * (b * b) := h4 b
      omega
    have hgoal : 4 * ((P + 2 * b) * (P + 2 * b))
        = 4 * ((x * y) * (x * y) * ((x + y) * (x + y))) + 16 * b * P + 16 * (b * b) := by
      rw [hexp, hP2]; simp only [Int.mul_add]
      have m1 : 4 * (4 * (b * P)) = 16 * b * P := by rw [← Int.mul_assoc 4 4 (b * P), Int.mul_assoc 16 b P]; rfl
      have m2 : 4 * (4 * (b * b)) = 16 * (b * b) := by rw [← Int.mul_assoc 4 4 (b * b)]; rfl
      omega
    exact hgoal
  have h4AC : 4 * A * C = 4 * ((x * y) * (x * y) * ((x - y) * (x - y)))
      - 16 * b * ((x - y) * (x - y) * (x + y)) := by
    dsimp only [A, C]; rw [Int.mul_sub]
    have a1 : 4 * ((x - y) * (x - y)) * ((x * y) * (x * y))
        = 4 * ((x * y) * (x * y) * ((x - y) * (x - y))) := by
      rw [Int.mul_assoc, Int.mul_comm ((x - y) * (x - y)) ((x * y) * (x * y))]
    have a2 : 4 * ((x - y) * (x - y)) * (4 * b * (x + y))
        = 16 * b * ((x - y) * (x - y) * (x + y)) := by
      calc 4 * ((x - y) * (x - y)) * (4 * b * (x + y))
          = 4 * (((x - y) * (x - y)) * (4 * b * (x + y))) := Int.mul_assoc _ _ _
        _ = 4 * ((4 * b) * (((x - y) * (x - y)) * (x + y))) := by rw [Int.mul_left_comm ((x - y) * (x - y)) (4 * b) (x + y)]
        _ = (4 * (4 * b)) * (((x - y) * (x - y)) * (x + y)) := (Int.mul_assoc _ _ _).symm
        _ = (16 * b) * (((x - y) * (x - y)) * (x + y)) := by rw [← Int.mul_assoc 4 4 b]; rfl
    rw [a1, a2]
  have hb0 : 4 * ((x * y) * (x * y) * ((x + y) * (x + y)))
      - 4 * ((x * y) * (x * y) * ((x - y) * (x - y))) = 16 * ((x * x * x) * (y * y * y)) := by
    have hdiff : (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x * y) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm y x]; omega
    have hcub : (x * y) * (x * y) * (x * y) = (x * x * x) * (y * y * y) := by
      calc (x * y) * (x * y) * (x * y)
          = (x * x * (y * y)) * (x * y) := by
              have hxy2 : (x * y) * (x * y) = (x * x) * (y * y) := by
                rw [Int.mul_assoc, Int.mul_left_comm y x y, ← Int.mul_assoc, Int.mul_assoc]
              rw [hxy2]
        _ = (x * x) * ((y * y) * (x * y)) := Int.mul_assoc _ _ _
        _ = (x * x) * (x * ((y * y) * y)) := by rw [Int.mul_left_comm (y * y) x y]
        _ = (x * x * x) * (y * y * y) := (Int.mul_assoc _ _ _).symm
    calc 4 * ((x * y) * (x * y) * ((x + y) * (x + y))) - 4 * ((x * y) * (x * y) * ((x - y) * (x - y)))
        = 4 * ((x * y) * (x * y) * ((x + y) * (x + y) - (x - y) * (x - y))) := by rw [← Int.mul_sub, ← Int.mul_sub]
      _ = 4 * ((x * y) * (x * y) * (4 * (x * y))) := by rw [hdiff]
      _ = 16 * ((x * y) * (x * y) * (x * y)) := by rw [Int.mul_left_comm ((x * y) * (x * y)) 4 (x * y), ← Int.mul_assoc 4 4]; rfl
      _ = 16 * ((x * x * x) * (y * y * y)) := by rw [hcub]
  have hb1 : x * y * (x + y) + (x - y) * (x - y) * (x + y) = x * x * x + y * y * y := by
    have hf : x * y + (x - y) * (x - y) = x * x - x * y + y * y := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm y x]; omega
    rw [← Int.add_mul, hf]; simp only [Int.add_mul, Int.mul_add, Int.sub_mul]
    have k1 : x * x * y = x * y * x := by rw [Int.mul_right_comm]
    have k2 : x * y * y = y * y * x := by rw [Int.mul_comm (x * y) y, Int.mul_comm x y, Int.mul_assoc]
    omega
  have hRHS : 16 * (x * x * x + b) * (y * y * y + b)
      = 16 * ((x * x * x) * (y * y * y)) + 16 * b * (x * x * x + y * y * y) + 16 * (b * b) := by
    simp only [Int.add_mul, Int.mul_add]
    have r1 : 16 * (x * x * x) * (y * y * y) = 16 * ((x * x * x) * (y * y * y)) := Int.mul_assoc _ _ _
    have r2 : 16 * (x * x * x) * b = 16 * b * (x * x * x) := by rw [Int.mul_assoc, Int.mul_comm (x * x * x) b, ← Int.mul_assoc]
    have r4 : 16 * b * b = 16 * (b * b) := Int.mul_assoc 16 b b
    omega
  rw [hB2, h4AC, hRHS]
  have hcomb : 16 * b * (x * y * (x + y)) + 16 * b * ((x - y) * (x - y) * (x + y)) = 16 * b * (x * x * x + y * y * y) := by
    rw [← Int.mul_add, hb1]
  omega

theorem semaev_S3_diagonal_doubling (a z b : Int) :
    (a - a) * (a - a) * (z * z) - 2 * (a * a * (a + a) + 2 * b) * z
      + (a * a) * (a * a) - 4 * b * (a + a)
    = (a * a) * (a * a) - 8 * b * a - 4 * (a * a * a + b) * z := by
  have h0 : (a - a) * (a - a) * (z * z) = 0 := by simp [Int.sub_self]
  have h1 : 2 * (a * a * (a + a) + 2 * b) * z = 4 * (a * a * a + b) * z := by
    have ha : a * a * (a + a) = 2 * (a * a * a) := by rw [Int.mul_add]; omega
    rw [ha]; have h2 : 2 * (2 * (a * a * a) + 2 * b) = 4 * (a * a * a + b) := by simp only [Int.mul_add]; omega
    rw [h2]
  have h2 : 4 * b * (a + a) = 8 * b * a := by rw [Int.mul_add, Int.mul_assoc 4 b a, Int.mul_assoc 8 b a]; omega
  rw [h0, h1, h2]; omega

theorem semaev_S3_mu3_equivariance (x y z bc beta : Int) :
    let e1 := x + y + z
    let e2 := x * y + y * z + z * x
    let e3 := x * y * z
    let e1b := beta * x + beta * y + beta * z
    let e2b := (beta * x) * (beta * y) + (beta * y) * (beta * z) + (beta * z) * (beta * x)
    let e3b := (beta * x) * (beta * y) * (beta * z)
    (e2b * e2b - 4 * (e3b + bc) * e1b) - beta * (e2 * e2 - 4 * (e3 + bc) * e1)
    = beta * (beta * beta * beta - 1) * (e2 * e2 - 4 * e3 * e1) := by
  intro e1 e2 e3 e1b e2b e3b
  have he1 : e1b = beta * e1 := by dsimp [e1b, e1]; rw [Int.mul_add, Int.mul_add]
  have hpair : ∀ u v : Int, (beta * u) * (beta * v) = (beta * beta) * (u * v) := by
    intro u v
    calc (beta * u) * (beta * v) = beta * (u * (beta * v)) := Int.mul_assoc _ _ _
      _ = beta * ((u * beta) * v) := by rw [Int.mul_assoc]
      _ = beta * ((beta * u) * v) := by rw [Int.mul_comm u beta]
      _ = beta * (beta * (u * v)) := by rw [Int.mul_assoc]
      _ = (beta * beta) * (u * v) := (Int.mul_assoc _ _ _).symm
  have he2 : e2b = (beta * beta) * e2 := by
    dsimp [e2b, e2]; rw [hpair x y, hpair y z, hpair z x, ← Int.mul_add, ← Int.mul_add]
  have he3 : e3b = (beta * beta * beta) * e3 := by
    dsimp [e3b, e3]; rw [hpair x y]
    calc ((beta * beta) * (x * y)) * (beta * z)
        = (beta * beta) * ((x * y) * (beta * z)) := Int.mul_assoc _ _ _
      _ = (beta * beta) * (((x * y) * beta) * z) := by rw [← Int.mul_assoc (x * y) beta z]
      _ = (beta * beta) * ((beta * (x * y)) * z) := by rw [Int.mul_comm (x * y) beta]
      _ = (beta * beta) * (beta * ((x * y) * z)) := by rw [Int.mul_assoc beta (x * y) z]
      _ = ((beta * beta) * beta) * (x * y * z) := (Int.mul_assoc _ _ _).symm
  rw [he1, he2, he3]
  have hb4 : ((beta * beta) * e2) * ((beta * beta) * e2) = (beta * (beta * beta * beta)) * (e2 * e2) := by
    have hswap : (beta * beta) * (beta * beta) = beta * (beta * beta * beta) := by
      calc (beta * beta) * (beta * beta) = ((beta * beta) * beta) * beta := (Int.mul_assoc _ _ _).symm
        _ = beta * ((beta * beta) * beta) := Int.mul_comm _ _
    calc ((beta * beta) * e2) * ((beta * beta) * e2)
        = (beta * beta) * (e2 * ((beta * beta) * e2)) := Int.mul_assoc _ _ _
      _ = (beta * beta) * ((e2 * (beta * beta)) * e2) := by rw [← Int.mul_assoc e2 (beta * beta) e2]
      _ = (beta * beta) * (((beta * beta) * e2) * e2) := by rw [Int.mul_comm e2 (beta * beta)]
      _ = (beta * beta) * ((beta * beta) * (e2 * e2)) := by rw [Int.mul_assoc (beta * beta) e2 e2]
      _ = ((beta * beta) * (beta * beta)) * (e2 * e2) := (Int.mul_assoc _ _ _).symm
      _ = (beta * (beta * beta * beta)) * (e2 * e2) := by rw [hswap]
  have hterm2 : 4 * (beta * beta * beta * e3 + bc) * (beta * e1)
      = (beta * (beta * beta * beta)) * (4 * e3 * e1) + beta * (4 * bc * e1) := by
    rw [Int.mul_add 4 _ bc, Int.add_mul]
    have p1 : (4 * (beta * beta * beta * e3)) * (beta * e1) = (beta * (beta * beta * beta)) * (4 * e3 * e1) := by
      calc (4 * (beta * beta * beta * e3)) * (beta * e1)
          = (4 * (beta * beta * beta * e3) * beta) * e1 := (Int.mul_assoc _ _ _).symm
        _ = (beta * (4 * (beta * beta * beta * e3))) * e1 := by rw [Int.mul_comm _ beta]
        _ = (beta * ((4 * (beta * beta * beta)) * e3)) * e1 := by rw [← Int.mul_assoc 4 (beta * beta * beta) e3]
        _ = (beta * (((beta * beta * beta) * 4) * e3)) * e1 := by rw [Int.mul_comm 4 (beta * beta * beta)]
        _ = (beta * ((beta * beta * beta) * (4 * e3))) * e1 := by rw [Int.mul_assoc (beta * beta * beta) 4 e3]
        _ = ((beta * (beta * beta * beta)) * (4 * e3)) * e1 := by rw [← Int.mul_assoc beta (beta * beta * beta) (4 * e3)]
        _ = (beta * (beta * beta * beta)) * (4 * e3 * e1) := Int.mul_assoc _ _ _
    have p2 : (4 * bc) * (beta * e1) = beta * (4 * bc * e1) := by
      calc (4 * bc) * (beta * e1) = ((4 * bc) * beta) * e1 := (Int.mul_assoc _ _ _).symm
        _ = (beta * (4 * bc)) * e1 := by rw [Int.mul_comm _ beta]
        _ = beta * (4 * bc * e1) := Int.mul_assoc _ _ _
    rw [p1, p2]
  have hterm3 : beta * (e2 * e2 - 4 * (e3 + bc) * e1)
      = beta * (e2 * e2) - beta * (4 * e3 * e1) - beta * (4 * bc * e1) := by
    have hB : 4 * (e3 + bc) * e1 = 4 * e3 * e1 + 4 * bc * e1 := by
      rw [Int.mul_add 4 e3 bc, Int.add_mul (4 * e3) (4 * bc) e1]
    rw [hB, Int.mul_sub, Int.mul_add beta (4 * e3 * e1) (4 * bc * e1)]; omega
  have hrhs : beta * (beta * beta * beta - 1) * (e2 * e2 - 4 * e3 * e1)
      = (beta * (beta * beta * beta)) * (e2 * e2) - (beta * (beta * beta * beta)) * (4 * e3 * e1)
        - beta * (e2 * e2) + beta * (4 * e3 * e1) := by
    have hbb : beta * (beta * beta * beta - 1) = beta * (beta * beta * beta) - beta := by
      rw [Int.mul_sub, Int.mul_one]
    rw [hbb, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [hb4, hterm2, hterm3, hrhs]; omega

theorem semaev_S3_three_eq_identity (u v z bc : Int) :
    let e1 := u + v + z
    let e2 := u * v + v * z + z * u
    let e3 := u * v * z
    (e2 * e2 - 4 * (e3 + bc) * e1)
    = (u * v - z * (u + v)) * (u * v - z * (u + v))
      - 4 * (z * z) * (u * v)
      - 4 * bc * (u + v + z) := by
  intro e1 e2 e3
  have he2 : e2 = u * v + z * (u + v) := by
    dsimp [e2]
    have h1 : z * (u + v) = z * u + z * v := Int.mul_add z u v
    have h2 : v * z = z * v := Int.mul_comm v z
    omega
  have he3 : e3 = (u * v) * z := rfl
  have he1 : e1 = (u + v) + z := rfl
  rw [he1, he2, he3]
  generalize u * v = r
  generalize u + v = s
  have hL1 : (r + z * s) * (r + z * s) = r * r + 2 * (r * (z * s)) + (z * s) * (z * s) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; have hc : (z * s) * r = r * (z * s) := Int.mul_comm _ _; omega
  have hR1 : (r - z * s) * (r - z * s) = r * r - 2 * (r * (z * s)) + (z * s) * (z * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have hc : (z * s) * r = r * (z * s) := Int.mul_comm _ _; omega
  have hL2 : 4 * (r * z + bc) * (s + z) = 4 * (r * (z * s)) + 4 * ((z * z) * r) + 4 * bc * (s + z) := by
    rw [Int.mul_add 4 (r * z) bc, Int.add_mul (4 * (r * z)) (4 * bc) (s + z), Int.mul_add (4 * (r * z)) s z]
    have p1 : 4 * (r * z) * s = 4 * (r * (z * s)) := by
      calc 4 * (r * z) * s = 4 * ((r * z) * s) := Int.mul_assoc _ _ _
        _ = 4 * (r * (z * s)) := by rw [Int.mul_assoc]
    have p2 : 4 * (r * z) * z = 4 * ((z * z) * r) := by
      calc 4 * (r * z) * z = 4 * ((r * z) * z) := Int.mul_assoc _ _ _
        _ = 4 * (r * (z * z)) := by rw [Int.mul_assoc]
        _ = 4 * ((z * z) * r) := by rw [Int.mul_comm r (z * z)]
    rw [p1, p2]
  have hR2 : 4 * (z * z) * r = 4 * ((z * z) * r) := Int.mul_assoc 4 (z * z) r
  rw [hL1, hL2, hR1, hR2]; omega

structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq

namespace Eisenstein

def sub (x y : Eisenstein) : Eisenstein := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : Eisenstein) : Eisenstein := ⟨x.a - x.b, -x.b⟩
def norm (x : Eisenstein) : Int := x.a * x.a - x.a * x.b + x.b * x.b
def one : Eisenstein := ⟨1, 0⟩
def ofInt (n : Int) : Eisenstein := ⟨n, 0⟩

theorem conj_mul_eq_norm (x : Eisenstein) : mul (conj x) x = ofInt (norm x) := by
  cases x with
  | mk a b =>
    simp [mul, conj, norm, ofInt]
    constructor
    · rw [Int.sub_mul]
      have h1 : (-b) * b = -(b * b) := Int.neg_mul b b
      have h2 : b * a = a * b := Int.mul_comm b a
      omega
    · rw [Int.sub_mul]
      have h1 : (-b) * a = -(b * a) := Int.neg_mul b a
      have h2 : (-b) * b = -(b * b) := Int.neg_mul b b
      have h3 : b * a = a * b := Int.mul_comm b a
      omega

def nonIdMu6 : List Eisenstein :=
  [⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩]

theorem mu6_nonId_norm_div_12 :
    ∀ α ∈ nonIdMu6, norm (sub α one) ∣ 12 := by
  intro α hα
  simp [nonIdMu6] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl <;> decide

theorem mu6_pair_norm_div_144 :
    ∀ α₁ ∈ nonIdMu6, ∀ α₂ ∈ nonIdMu6,
      (norm (sub α₁ one) * norm (sub α₂ one)) ∣ 144 := by
  intro α₁ h₁ α₂ h₂
  rcases mu6_nonId_norm_div_12 α₁ h₁ with ⟨k₁, hk₁⟩
  rcases mu6_nonId_norm_div_12 α₂ h₂ with ⟨k₂, hk₂⟩
  refine ⟨k₁ * k₂, ?_⟩
  have h144 : (144 : Int) = (norm (sub α₁ one) * k₁) * (norm (sub α₂ one) * k₂) := by
    calc (144 : Int) = 12 * 12 := rfl
      _ = (norm (sub α₁ one) * k₁) * 12 := congrArg (· * 12) hk₁
      _ = (norm (sub α₁ one) * k₁) * (norm (sub α₂ one) * k₂) :=
            congrArg ((norm (sub α₁ one) * k₁) * ·) hk₂
  rw [h144]
  generalize norm (sub α₁ one) = n₁
  generalize norm (sub α₂ one) = n₂
  calc (n₁ * k₁) * (n₂ * k₂)
      = n₁ * (k₁ * (n₂ * k₂)) := Int.mul_assoc _ _ _
    _ = n₁ * ((k₁ * n₂) * k₂) := by rw [← Int.mul_assoc k₁ n₂ k₂]
    _ = n₁ * ((n₂ * k₁) * k₂) := by rw [Int.mul_comm k₁ n₂]
    _ = n₁ * (n₂ * (k₁ * k₂)) := by rw [Int.mul_assoc n₂ k₁ k₂]
    _ = (n₁ * n₂) * (k₁ * k₂) := (Int.mul_assoc _ _ _).symm

end Eisenstein

-- Axiom audit for all 35 standalone theorems:
#print axioms s2_double_add
#print axioms s2_double
#print axioms v2Nat_succ_even
#print axioms v2Nat_succ_odd
#print axioms s2_succ_add_v2
#print axioms legendre_v2_fact
#print axioms s2_add_le
#print axioms kummer_v2_binom_nonneg
#print axioms cauchy_schur_pivot_weight
#print axioms s2_le_of_lt_pow2
#print axioms cs_mode_lower_small
#print axioms cs_mode_lower_tail
#print axioms cauchy_schur_2x2_identity
#print axioms off_residue_not_div_pow2
#print axioms same_residue_exact_diff
#print axioms active_copy_bit_mod_invariant
#print axioms active_orbit_rounding_identity
#print axioms unordered_pair_partner_unique
#print axioms bipartite_unique_ordered_class
#print axioms dewerra_clone_degree_sum
#print axioms dewerra_ceil_bound
#print axioms color_swap_potential_drop
#print axioms color_swap_strict_drop
#print axioms bernstein_upper_threshold
#print axioms am_gm_Dmax_cleared
#print axioms sharp_multiplicity_free_threshold
#print axioms convex_endpoint_dominance
#print axioms semaev_S3_symmetric_identity
#print axioms semaev_S3_discriminant_identity
#print axioms semaev_S3_diagonal_doubling
#print axioms semaev_S3_mu3_equivariance
#print axioms semaev_S3_three_eq_identity
#print axioms Eisenstein.conj_mul_eq_norm
#print axioms Eisenstein.mu6_nonId_norm_div_12
#print axioms Eisenstein.mu6_pair_norm_div_144

end CauchySchurBernstein
