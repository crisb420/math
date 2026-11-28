/-
  Standalone Lean 4.36.0 formalization of discrete and algebraic subclaims for:
    "Active-Coordinate Two-Stage Rational Bernstein Packing, Equitable Edge-Coloring,
     and Multiplicity-Free Contraction Bounds for Boolean Tensor Networks"

  Zero external dependencies (pure Lean 4 core + Init), zero `sorry`, verified via `#print axioms`.
  Covers 15 theorems across:
    1. Active-coordinate 2-adic copy-bit invariance and orbit rounding identity
    2. Bipartite unique-ordered-class lemma (scalar and Fin u vector forms)
    3. De Werra clone-splitting degree sum, ceiling identity, and color-swap potential drop
    4. Cleared-denominator rational Bernstein upper-tail threshold and Stage-1 AM-GM bound
    5. Sharp multiplicity-free constraint implication (`nu0 <= 2*delta - mu`)
    6. Convex endpoint dominance for 3-point geometric tail certification
    7. Exact symmetric Semaev S_3 identity, discriminant twist-locking identity,
       and diagonal doubling identity for j = 0 curves y^2 = x^3 + b (a = 0)
-/

namespace ActiveBernsteinPacking

/-! ## 1. Active-Coordinate Copy-Bit Invariance & Rounding Identity -/

theorem active_copy_bit_mod_invariant (i u x_low x_high : Nat) (hi : i < u) :
    (x_low + 2 ^ u * x_high) % 2 ^ (i + 1) = x_low % 2 ^ (i + 1) := by
  have hle : i + 1 ≤ u := hi
  have hpow : 2 ^ (i + 1) ∣ 2 ^ u := Nat.pow_dvd_pow 2 hle
  rcases hpow with ⟨k, hk⟩
  rw [hk, Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left x_low (2 ^ (i + 1)) (k * x_high)

theorem active_orbit_rounding_identity (a u r : Nat) (hu : u ≤ a) :
    2 ^ a * (r * (r + 1)) ^ u = 2 ^ (a - u) * (2 * (r * r + r)) ^ u := by
  have h1 : r * (r + 1) = r * r + r := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h1, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hu]

/-! ## 2. Bipartite Unique-Ordered-Class Lemma -/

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

/-! ## 3. De Werra Clone Splitting & Global Color-Equalization Potential -/

theorem dewerra_clone_degree_sum (d K : Nat) :
    K * (d / K) + d % K = d :=
  Nat.div_add_mod d K

theorem dewerra_ceil_bound (d K : Nat) (hK : 0 < K) :
    (d / K) + (if d % K = 0 then 0 else 1) = (d + K - 1) / K := by
  by_cases hrem : d % K = 0
  · simp only [hrem, ↓reduceIte, Nat.add_zero]
    have hdiv : d = K * (d / K) := by
      have := Nat.div_add_mod d K
      omega
    have h1 : d + K - 1 = K * (d / K) + (K - 1) := by omega
    rw [h1, Nat.mul_add_div hK]
    have hlt : (K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · simp only [hrem, ↓reduceIte]
    have hmod_lt : d % K < K := Nat.mod_lt d hK
    have hmod_pos : 0 < d % K := Nat.pos_of_ne_zero hrem
    have hdiv := Nat.div_add_mod d K
    have h1 : d + K - 1 = K * (d / K + 1) + (d % K - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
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
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  simp only [Nat.pow_two]
  omega

theorem color_swap_strict_drop (a b : Nat) (h : b + 2 ≤ a) :
    (a - 1) ^ 2 + (b + 1) ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
  have hd := color_swap_potential_drop a b h
  omega

/-! ## 4. Rational Bernstein Thresholds & Stage-1 AM-GM -/

theorem bernstein_upper_threshold (A D m L : Nat) (hA : 0 < A) (hD : 0 < D) (hL : 0 < L)
    (hsq : A * A = 2 * D * m * L) :
    2 * D * (m + (A + 2 * D * L)) * L < (A + 2 * D * L) * (A + 2 * D * L) := by
  let B := 2 * D * L
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) hD) hL
  have hAB_pos : 0 < A * B := Nat.mul_pos hA hB_pos
  have h1 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm B A]
    omega
  have hmul : 2 * D * (m + (A + B)) * L = (m + (A + B)) * B := by
    calc 2 * D * (m + (A + B)) * L
        = (m + (A + B)) * (2 * D) * L := by rw [Nat.mul_comm (2 * D) (m + (A + B))]
      _ = (m + (A + B)) * (2 * D * L) := by rw [Nat.mul_assoc]
  have hdm : 2 * D * m * L = m * B := by
    calc 2 * D * m * L = m * (2 * D) * L := by rw [Nat.mul_comm (2 * D) m]
      _ = m * (2 * D * L) := by rw [Nat.mul_assoc]
  have h2 : 2 * D * (m + (A + B)) * L = 2 * D * m * L + A * B + B * B := by
    rw [hmul, hdm, Nat.add_mul, Nat.add_mul, Nat.add_assoc]
  have hlt : 2 * D * (m + (A + B)) * L < (A + B) * (A + B) := by
    rw [h1, h2, hsq]
    omega
  exact hlt

theorem am_gm_Dmax_cleared (a b : Nat) :
    8 * a * b ≤ (2 * a + b) * (2 * a + b) := by
  have hsq2 : (2 * a) * (2 * a) = 4 * (a * a) := by
    calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Nat.mul_assoc 2 a (2 * a)
      _ = 2 * (2 * (a * a)) := by rw [Nat.mul_left_comm a 2 a]
      _ = (2 * 2) * (a * a) := (Nat.mul_assoc 2 2 (a * a)).symm
      _ = 4 * (a * a) := rfl
  have hexp : (2 * a + b) * (2 * a + b) = 4 * (a * a) + 4 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hsq2, Nat.mul_assoc 2 a b,
        Nat.mul_comm b (2 * a), Nat.mul_assoc 2 a b]
    omega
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
          _ = (2 * a) * (2 * a) + (2 * a) * d + (d * (2 * a) + d * d) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 4 * (a * a) + 4 * (a * d) + d * d := by
                rw [hsq2, Nat.mul_assoc 2 a d, Nat.mul_comm d (2 * a), Nat.mul_assoc 2 a d]
                omega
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

/-! ## 5. Sharp Multiplicity-Free Constraint Implication & Convex Endpoint Dominance -/

theorem sharp_multiplicity_free_threshold (mu delta nu0 u Lr : Nat)
    (hnu : nu0 + mu ≤ 2 * delta)
    (hdeg : delta + u * Lr < mu) :
    nu0 + u * (2 * Lr) < mu := by
  have h2 : 2 * delta + 2 * (u * Lr) < 2 * mu := by omega
  have hmul : u * (2 * Lr) = 2 * (u * Lr) := by
    rw [Nat.mul_left_comm]
  omega

theorem convex_endpoint_dominance (p q a b M : Nat) (ha : a ≤ M) (hb : b ≤ M) :
    p * a + q * b ≤ (p + q) * M := by
  have h1 : p * a ≤ p * M := Nat.mul_le_mul_left p ha
  have h2 : q * b ≤ q * M := Nat.mul_le_mul_left q hb
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-! ## 6. Exact Semaev S_3 Algebraic Identities for j = 0 Curves y^2 = x^3 + b (over Int) -/

/-- Exact symmetric factorization of the 3rd Semaev summation polynomial on y^2 = x^3 + b:
    `(x*y + y*z + z*x)^2 - 4*(x*y*z + b)*(x + y + z)
       = (x - y)^2 * z^2 - 2*(x*y*(x + y) + 2*b)*z + (x*y)^2 - 4*b*(x + y)`.
    Verified over `Int` (hence valid over every commutative ring / finite field F_p!). -/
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
    rw [c1, c2, c3]
    omega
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
    have t2 : (x * y * z) * y = x * y * (y * z) := by
      rw [Int.mul_assoc (x * y) z y, Int.mul_comm z y]
    have t3 : (x * y * z) * z = y * z * (z * x) := by
      calc (x * y * z) * z = x * y * (z * z) := Int.mul_assoc (x * y) z z
        _ = y * x * (z * z) := by rw [Int.mul_comm x y]
        _ = y * (x * (z * z)) := Int.mul_assoc y x (z * z)
        _ = y * (z * (z * x)) := by rw [Int.mul_left_comm x z z, Int.mul_comm x z]
        _ = y * z * (z * x) := (Int.mul_assoc y z (z * x)).symm
    simp only [Int.add_mul, Int.mul_add]
    have h4a : 4 * (x * y * z) * x = 4 * (x * y * (z * x)) := by
      rw [Int.mul_assoc, t1]
    have h4b : 4 * (x * y * z) * y = 4 * (x * y * (y * z)) := by
      rw [Int.mul_assoc, t2]
    have h4c : 4 * (x * y * z) * z = 4 * (y * z * (z * x)) := by
      rw [Int.mul_assoc, t3]
    omega
  have h4 : 2 * (x * y * (x + y) + 2 * b) * z
      = 2 * (x * y * (z * x)) + 2 * (x * y * (y * z)) + 4 * b * z := by
    have s1 : (x * y * x) * z = x * y * (z * x) := by
      rw [Int.mul_assoc (x * y) x z, Int.mul_comm x z]
    have s2 : (x * y * y) * z = x * y * (y * z) := Int.mul_assoc (x * y) y z
    simp only [Int.add_mul, Int.mul_add]
    have u1 : 2 * (x * y * x) * z = 2 * (x * y * (z * x)) := by rw [Int.mul_assoc, s1]
    have u2 : 2 * (x * y * y) * z = 2 * (x * y * (y * z)) := by rw [Int.mul_assoc, s2]
    have u3 : 2 * (2 * b) * z = 4 * b * z := by
      rw [← Int.mul_assoc 2 2 b]; rfl
    omega
  rw [h1, h2, h3, h4]
  omega

/-- Exact Twist-Locking Discriminant Identity for S_3(x, y, z) regarded as a quadratic in z:
    `B^2 - 4*A*C = 16 * (x^3 + b) * (y^3 + b)` over `Int` (hence over every F_p)!
    On any odd-order curve y^2 = x^3 + b (where x^3 + b != 0 on F_p), a finite root z in F_p
    for x != y forces (x^3 + b)*(y^3 + b) to be a square, locking x, y, z onto the SAME curve! -/
theorem semaev_S3_discriminant_identity (x y b : Int) :
    let A := (x - y) * (x - y)
    let B := -2 * (x * y * (x + y) + 2 * b)
    let C := (x * y) * (x * y) - 4 * b * (x + y)
    B * B - 4 * A * C = 16 * (x * x * x + b) * (y * y * y + b) := by
  intro A B C
  -- Factor by powers of b:
  -- b^0: 4*(x*y)^2*((x+y)^2 - (x-y)^2) = 16*x^3*y^3
  -- b^1: 16*b*(x+y)*(x*y + (x-y)^2) = 16*b*(x+y)*(x^2 - x*y + y^2) = 16*b*(x^3 + y^3)
  -- b^2: 16*b^2
  have hB2 : B * B = 4 * ((x * y) * (x * y) * ((x + y) * (x + y)))
      + 16 * b * (x * y * (x + y)) + 16 * (b * b) := by
    have hneg : B * B = (2 * (x * y * (x + y) + 2 * b)) * (2 * (x * y * (x + y) + 2 * b)) := by
      dsimp only [B]
      have : -2 * (x * y * (x + y) + 2 * b) = -(2 * (x * y * (x + y) + 2 * b)) := by
        rw [Int.neg_mul]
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
        _ = (x * y) * ((x * y) * ((x + y) * (x + y))) := by
              rw [Int.mul_left_comm (x + y) (x * y) (x + y)]
        _ = (x * y) * (x * y) * ((x + y) * (x + y)) := (Int.mul_assoc _ _ _).symm
    have hexp : (P + 2 * b) * (P + 2 * b) = P * P + 4 * (b * P) + 4 * (b * b) := by
      simp only [Int.add_mul, Int.mul_add]
      have p1 : P * (2 * b) = 2 * (b * P) := by
        rw [Int.mul_comm P (2 * b), Int.mul_assoc]
      have p2 : (2 * b) * P = 2 * (b * P) := Int.mul_assoc 2 b P
      have p3 : (2 * b) * (2 * b) = 4 * (b * b) := h4 b
      omega
    have hgoal : 4 * ((P + 2 * b) * (P + 2 * b))
        = 4 * ((x * y) * (x * y) * ((x + y) * (x + y))) + 16 * b * P + 16 * (b * b) := by
      rw [hexp, hP2]
      simp only [Int.mul_add]
      have m1 : 4 * (4 * (b * P)) = 16 * b * P := by
        rw [← Int.mul_assoc 4 4 (b * P), Int.mul_assoc 16 b P]; rfl
      have m2 : 4 * (4 * (b * b)) = 16 * (b * b) := by
        rw [← Int.mul_assoc 4 4 (b * b)]; rfl
      omega
    exact hgoal
  have h4AC : 4 * A * C = 4 * ((x * y) * (x * y) * ((x - y) * (x - y)))
      - 16 * b * ((x - y) * (x - y) * (x + y)) := by
    dsimp only [A, C]
    rw [Int.mul_sub]
    have a1 : 4 * ((x - y) * (x - y)) * ((x * y) * (x * y))
        = 4 * ((x * y) * (x * y) * ((x - y) * (x - y))) := by
      rw [Int.mul_assoc, Int.mul_comm ((x - y) * (x - y)) ((x * y) * (x * y))]
    have a2 : 4 * ((x - y) * (x - y)) * (4 * b * (x + y))
        = 16 * b * ((x - y) * (x - y) * (x + y)) := by
      calc 4 * ((x - y) * (x - y)) * (4 * b * (x + y))
          = 4 * (((x - y) * (x - y)) * (4 * b * (x + y))) := Int.mul_assoc _ _ _
        _ = 4 * ((4 * b) * (((x - y) * (x - y)) * (x + y))) := by
              rw [Int.mul_left_comm ((x - y) * (x - y)) (4 * b) (x + y)]
        _ = (4 * (4 * b)) * (((x - y) * (x - y)) * (x + y)) := (Int.mul_assoc _ _ _).symm
        _ = (16 * b) * (((x - y) * (x - y)) * (x + y)) := by
              rw [← Int.mul_assoc 4 4 b]; rfl
    rw [a1, a2]
  have hb0 : 4 * ((x * y) * (x * y) * ((x + y) * (x + y)))
      - 4 * ((x * y) * (x * y) * ((x - y) * (x - y)))
      = 16 * ((x * x * x) * (y * y * y)) := by
    have hdiff : (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x * y) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm y x]
      omega
    have hcub : (x * y) * (x * y) * (x * y) = (x * x * x) * (y * y * y) := by
      calc (x * y) * (x * y) * (x * y)
          = (x * x * (y * y)) * (x * y) := by
              have hxy2 : (x * y) * (x * y) = (x * x) * (y * y) := by
                rw [Int.mul_assoc, Int.mul_left_comm y x y, ← Int.mul_assoc, Int.mul_assoc]
              rw [hxy2]
        _ = (x * x) * ((y * y) * (x * y)) := Int.mul_assoc _ _ _
        _ = (x * x) * (x * ((y * y) * y)) := by
              rw [Int.mul_left_comm (y * y) x y]
        _ = (x * x * x) * (y * y * y) := (Int.mul_assoc _ _ _).symm
    calc 4 * ((x * y) * (x * y) * ((x + y) * (x + y)))
          - 4 * ((x * y) * (x * y) * ((x - y) * (x - y)))
        = 4 * ((x * y) * (x * y) * ((x + y) * (x + y) - (x - y) * (x - y))) := by
            rw [← Int.mul_sub, ← Int.mul_sub]
      _ = 4 * ((x * y) * (x * y) * (4 * (x * y))) := by rw [hdiff]
      _ = 16 * ((x * y) * (x * y) * (x * y)) := by
            rw [Int.mul_left_comm ((x * y) * (x * y)) 4 (x * y), ← Int.mul_assoc 4 4]; rfl
      _ = 16 * ((x * x * x) * (y * y * y)) := by rw [hcub]
  have hb1 : x * y * (x + y) + (x - y) * (x - y) * (x + y) = x * x * x + y * y * y := by
    have hf : x * y + (x - y) * (x - y) = x * x - x * y + y * y := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm y x]; omega
    rw [← Int.add_mul, hf]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul]
    have k1 : x * x * y = x * y * x := by rw [Int.mul_right_comm]
    have k2 : x * y * y = y * y * x := by rw [Int.mul_comm (x * y) y, Int.mul_comm x y, Int.mul_assoc]
    omega
  have hRHS : 16 * (x * x * x + b) * (y * y * y + b)
      = 16 * ((x * x * x) * (y * y * y)) + 16 * b * (x * x * x + y * y * y) + 16 * (b * b) := by
    simp only [Int.add_mul, Int.mul_add]
    have r1 : 16 * (x * x * x) * (y * y * y) = 16 * ((x * x * x) * (y * y * y)) := Int.mul_assoc _ _ _
    have r2 : 16 * (x * x * x) * b = 16 * b * (x * x * x) := by
      rw [Int.mul_assoc, Int.mul_comm (x * x * x) b, ← Int.mul_assoc]
    have r3 : 16 * b * (y * y * y) = 16 * b * (y * y * y) := rfl
    have r4 : 16 * b * b = 16 * (b * b) := Int.mul_assoc 16 b b
    omega
  rw [hB2, h4AC, hRHS]
  have hcomb : 16 * b * (x * y * (x + y)) + 16 * b * ((x - y) * (x - y) * (x + y))
      = 16 * b * (x * x * x + y * y * y) := by
    rw [← Int.mul_add, hb1]
  omega

/-- Exact Diagonal Doubling Identity for S_3(a, a, z) on y^2 = x^3 + b:
    `S_3(a, a, z) = a^4 - 8*b*a - 4*(a^3 + b)*z`,
    linear in z with nonzero slope `-4*(a^3 + b)` whenever a^3 + b != 0 (no 2-torsion)! -/
theorem semaev_S3_diagonal_doubling (a z b : Int) :
    (a - a) * (a - a) * (z * z)
      - 2 * (a * a * (a + a) + 2 * b) * z
      + (a * a) * (a * a) - 4 * b * (a + a)
    = (a * a) * (a * a) - 8 * b * a - 4 * (a * a * a + b) * z := by
  have h0 : (a - a) * (a - a) * (z * z) = 0 := by simp [Int.sub_self]
  have h1 : 2 * (a * a * (a + a) + 2 * b) * z = 4 * (a * a * a + b) * z := by
    have ha : a * a * (a + a) = 2 * (a * a * a) := by
      rw [Int.mul_add]; omega
    rw [ha]
    have h2 : 2 * (2 * (a * a * a) + 2 * b) = 4 * (a * a * a + b) := by
      simp only [Int.mul_add]; omega
    rw [h2]
  have h2 : 4 * b * (a + a) = 8 * b * a := by
    rw [Int.mul_add, Int.mul_assoc 4 b a, Int.mul_assoc 8 b a]
    omega
  rw [h0, h1, h2]
  omega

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

end ActiveBernsteinPacking
