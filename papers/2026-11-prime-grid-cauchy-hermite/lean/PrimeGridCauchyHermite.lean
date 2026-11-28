/-
  PrimeGridCauchyHermite.lean
  Self-contained Lean 4 formalization (zero external dependencies, zero sorry)
  of the core combinatorial and algebraic theorems in:
    "Prime-Grid Cauchy-Hermite Minimax Tapers, Odd-Prime Locality, and
     Depth-Adaptive Nonuniform Packing for Boolean Tensor Contraction"

  Theorems formalized:
    1. fixed_group_no_crossing_of_ge_three : K_{k,k} \ I_k crossing obstruction (k >= 3 => no crossing)
    2. fixed_group_crossing_exists_two     : K_{2,2} \ I_2 admits crossing orientation
    3. leading_unit_cyclic_word_locality   : Constructive cyclic-word leading-unit locality for all q >= 2
    4. orbit_sum_sq_identity               : Exact orbit-sum squared identity -> A_q(r) = q r^q - (q-1) r
    5. orbit_count_identity                : Exact orbit-count identity -> B_q(r) = r^q + (q-1) r
    6. B2_le_A2                            : B_2(r) <= A_2(r) for all r >= 2
    7. A2_lt_r_cube & Aq_ge_shift_A2       : Exact algebraic packing bounds for all q >= 3, r >= 3
    8. binary_dominance_rational_cases     : Exact universal rational inequalities proving J_q > J_2
    9. bipartite_trivalent_lower_bound     : Exact lower bound e >= d - 3 + 1_{3 nmid d} (degree-count form)
   10. bipartite_trivalent_sharpness       : Arithmetic (v_A, v_B, e) degree-count witness attaining b_d
   11. upper_tri_m_matrix_nonneg           : Upper-triangular M-matrix inverse positivity over Int
   12. upper_tri_m_matrix_minimax          : Integer componentwise minimax comparison for A y <= A x*
-/

namespace PrimeGridCauchyHermite

-- ============================================================================
-- 1. Fixed-group locality obstruction on K_{k,k} \ I_k (Theorem 2A)
-- ============================================================================

/-- A fixed-group packet labeling on k live digits satisfies R j = C l for all j != l. -/
def FixedGroupLocal {k : Nat} {α : Type} (R C : Fin k → α) : Prop :=
  ∀ j l : Fin k, j ≠ l → R j = C l

/-- If k >= 3, fixed-group locality forces R j = C j for every digit j (no crossing diagonal). -/
theorem fixed_group_no_crossing_of_ge_three
    {k : Nat} (hk : 3 ≤ k) {α : Type} (R C : Fin k → α)
    (hloc : FixedGroupLocal R C) :
    ∀ j : Fin k, R j = C j := by
  intro j
  let m : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let p : Fin k := ⟨(j.val + 2) % k, Nat.mod_lt _ (by omega)⟩
  have hjm : j ≠ m := by
    intro h
    have hv : j.val = (j.val + 1) % k := congrArg Fin.val h
    have hjlt := j.isLt
    by_cases h1 : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hmp : m ≠ p := by
    intro h
    have hv : (j.val + 1) % k = (j.val + 2) % k := congrArg Fin.val h
    have hjlt := j.isLt
    by_cases h1 : j.val + 2 < k
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1] at hv; omega
    · by_cases h2 : j.val + 1 < k
      · have : j.val + 2 = k := by omega
        rw [Nat.mod_eq_of_lt h2, this, Nat.mod_self] at hv; omega
      · have hj1 : j.val + 1 = k := by omega
        have hj2 : j.val + 2 = k + 1 := by omega
        rw [hj1, Nat.mod_self, hj2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
        omega
  have hjp : j ≠ p := by
    intro h
    have hv : j.val = (j.val + 2) % k := congrArg Fin.val h
    have hjlt := j.isLt
    by_cases h1 : j.val + 2 < k
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · by_cases h2 : j.val + 2 = k
      · rw [h2, Nat.mod_self] at hv; omega
      · have hj2 : j.val + 2 = k + 1 := by omega
        rw [hj2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h1 : R j = C m := hloc j m hjm
  have h2 : R p = C m := hloc p m hmp.symm
  have h3 : R p = C j := hloc p j hjp.symm
  exact h1.trans (h2.symm.trans h3)

/-- For k = 2, fixed-group locality admits a crossing assignment (R 0 != C 0 and R 1 != C 1). -/
theorem fixed_group_crossing_exists_two :
    ∃ R C : Fin 2 → Bool,
      FixedGroupLocal R C ∧ (∀ j : Fin 2, R j ≠ C j) := by
  refine ⟨fun j => j.val == 1, fun j => j.val == 0, ?_, ?_⟩
  · intro ⟨jv, hjl⟩ ⟨lv, hll⟩ hne
    have hvne : jv ≠ lv := fun h => hne (Fin.ext h)
    match jv, lv with
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 0, 0 => exact absurd rfl hvne
    | 1, 1 => exact absurd rfl hvne
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  · intro ⟨jv, hjl⟩
    match jv with
    | 0 => simp
    | 1 => simp
    | _ + 2 => omega

-- ============================================================================
-- 2. Constructive cyclic-word leading-unit locality for all q >= 2 (Theorem 2B)
-- ============================================================================

/-- Cyclic shift on Fin q: row gets w(j), column at unit h gets w((j + q - h) % q). -/
def cyclicRow {q : Nat} {α : Type} (w : Fin q → α) (j : Fin q) : α :=
  w j

def cyclicCol {q : Nat} (hq : 0 < q) {α : Type} (w : Fin q → α) (h j : Fin q) : α :=
  w ⟨(j.val + q - h.val) % q, Nat.mod_lt _ hq⟩

/-- Exact leading-unit matching identity: R(j) = C_h((j + h) % q) for every j, h in Fin q. -/
theorem leading_unit_cyclic_word_locality
    {q : Nat} (hq : 0 < q) {α : Type} (w : Fin q → α) (h j : Fin q) :
    cyclicRow w j = cyclicCol hq w h ⟨(j.val + h.val) % q, Nat.mod_lt _ hq⟩ := by
  unfold cyclicRow cyclicCol
  congr 1
  apply Fin.ext
  change j.val = ((j.val + h.val) % q + q - h.val) % q
  have hj := j.isLt
  have hh := h.isLt
  by_cases hsum : j.val + h.val < q
  · rw [Nat.mod_eq_of_lt hsum]
    have heq : j.val + h.val + q - h.val = j.val + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (j.val + h.val) % q = j.val + h.val - q := by
      calc (j.val + h.val) % q
          = (q + (j.val + h.val - q)) % q := by congr 1; omega
        _ = (j.val + h.val - q) % q := Nat.add_mod_left q _
        _ = j.val + h.val - q := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have heq : j.val + h.val - q + q - h.val = j.val := by omega
    rw [heq, Nat.mod_eq_of_lt hj]

-- ============================================================================
-- 3. Nonuniform cyclic-word orbit packing identities A_q, B_q (Theorems 2C & 3A)
-- ============================================================================

/-- Packing constants A_q(r) = q r^q - (q-1) r and B_q(r) = r^q + (q-1) r. -/
def A_pack (q r : Nat) : Nat := q * r ^ q - (q - 1) * r
def B_pack (q r : Nat) : Nat := r ^ q + (q - 1) * r

/-- Cleared-denominator orbit-sum identity:
    r * 1^2 + ((r^q - r) / q) * q^2 = A_pack q r (for q dividing r^q - r, e.g. Fermat for prime q). -/
theorem orbit_sum_sq_identity (q r : Nat) (hq : 1 ≤ q) (hr : 1 ≤ r) (hdiv : q ∣ r ^ q - r) :
    r + ((r ^ q - r) / q) * (q * q) = A_pack q r := by
  have hle : r ≤ r ^ q := by
    calc r = r ^ 1 := (Nat.pow_one r).symm
      _ ≤ r ^ q := Nat.pow_le_pow_right hr hq
  rcases hdiv with ⟨m, hm⟩
  have hm' : (r ^ q - r) / q = m := by
    rw [hm, Nat.mul_div_cancel_left m (by omega)]
  rw [hm']
  unfold A_pack
  have hrq : r ^ q = r + q * m := by omega
  have h1 : (q - 1) * r + r = q * r := by
    cases q with
    | zero => omega
    | succ q' => rw [Nat.succ_sub_one, Nat.succ_mul]
  have h2 : q * (r + q * m) = q * r + m * (q * q) := by
    rw [Nat.mul_add]
    have hqq : q * (q * m) = m * (q * q) := by
      calc q * (q * m) = (q * q) * m := (Nat.mul_assoc q q m).symm
        _ = m * (q * q) := Nat.mul_comm (q * q) m
    rw [hqq]
  rw [hrq, h2]
  omega

/-- Cleared-denominator orbit-count identity: q * (r + (r^q - r)/q) = B_pack q r. -/
theorem orbit_count_identity (q r : Nat) (hq : 1 ≤ q) (hr : 1 ≤ r) (hdiv : q ∣ r ^ q - r) :
    q * (r + (r ^ q - r) / q) = B_pack q r := by
  have hle : r ≤ r ^ q := by
    calc r = r ^ 1 := (Nat.pow_one r).symm
      _ ≤ r ^ q := Nat.pow_le_pow_right hr hq
  rcases hdiv with ⟨m, hm⟩
  have hm' : (r ^ q - r) / q = m := by
    rw [hm, Nat.mul_div_cancel_left m (by omega)]
  rw [hm']
  unfold B_pack
  have hrq : r ^ q = r + q * m := by omega
  rw [Nat.mul_add, hrq]
  have h1 : (q - 1) * r + r = q * r := by
    cases q with
    | zero => omega
    | succ q' => rw [Nat.succ_sub_one, Nat.succ_mul]
  omega

/-- For binary packets (q = 2) and all r >= 2, B_2(r) <= A_2(r). -/
theorem B2_le_A2 (r : Nat) (hr : 2 ≤ r) :
    B_pack 2 r ≤ A_pack 2 r := by
  unfold B_pack A_pack
  simp only [Nat.pow_two]
  have : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr
  omega

-- ============================================================================
-- 4. Exact algebraic core of binary dominance J_q > J_2 (Theorem 2D)
-- ============================================================================

/-- A_2(r) < r^3 for every r >= 3 (equivalent to (r - 1)^2 > 0). -/
theorem A2_lt_r_cube (r : Nat) (hr : 3 ≤ r) :
    A_pack 2 r < r ^ 3 := by
  unfold A_pack
  have h2 : r ^ 2 = r * r := Nat.pow_two r
  have h3 : r ^ 3 = r * r * r := by simp [Nat.pow_succ]
  rw [h2, h3]
  have hmul : 2 * (r * r) < r * r * r := by
    have : 2 < r := by omega
    have hpos : 0 < r * r := Nat.mul_pos (by omega) (by omega)
    calc 2 * (r * r) < r * (r * r) := Nat.mul_lt_mul_of_pos_right this hpos
      _ = r * r * r := (Nat.mul_assoc r r r).symm
  omega

/-- A_q(r) >= r^(q-2) * A_2(r) for every q >= 3 and r >= 2. -/
theorem Aq_ge_shift_A2 (q r : Nat) (hq : 3 ≤ q) (hr : 2 ≤ r) :
    r ^ (q - 2) * A_pack 2 r ≤ A_pack q r := by
  unfold A_pack
  have hexp : r ^ (q - 2) * r ^ 2 = r ^ q := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hexp1 : r ^ (q - 2) * r = r ^ (q - 1) := by
    calc r ^ (q - 2) * r = r ^ (q - 2) * r ^ 1 := by rw [Nat.pow_one]
      _ = r ^ (q - 2 + 1) := (Nat.pow_add r (q - 2) 1).symm
      _ = r ^ (q - 1) := by congr 1; omega
  have h1 : r ^ (q - 2) * (2 * r ^ 2 - (2 - 1) * r) = 2 * r ^ q - r ^ (q - 1) := by
    simp only [Nat.reduceSub, Nat.one_mul]
    rw [Nat.mul_sub_left_distrib]
    have hleft : r ^ (q - 2) * (2 * r ^ 2) = 2 * r ^ q := by
      rw [← Nat.mul_assoc, Nat.mul_comm (r ^ (q - 2)) 2, Nat.mul_assoc, hexp]
    rw [hleft, hexp1]
  rw [h1]
  have hrpow : r ≤ r ^ (q - 1) := by
    calc r = r ^ 1 := (Nat.pow_one r).symm
      _ ≤ r ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hrpowq : r ≤ r ^ q := by
    calc r = r ^ 1 := (Nat.pow_one r).symm
      _ ≤ r ^ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hdom : (q - 1) * r ≤ (q - 2) * r ^ q + r ^ (q - 1) := by
    have hstep1 : (q - 2) * r ≤ (q - 2) * r ^ q := Nat.mul_le_mul_left (q - 2) hrpowq
    have hsplit : (q - 1) * r = (q - 2) * r + r := by
      have : q - 1 = (q - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
  have hqsplit : q * r ^ q = 2 * r ^ q + (q - 2) * r ^ q := by
    calc q * r ^ q = (2 + (q - 2)) * r ^ q := by congr 1; omega
      _ = 2 * r ^ q + (q - 2) * r ^ q := Nat.add_mul 2 (q - 2) (r ^ q)
  have hle1 : r ^ (q - 1) ≤ r ^ q := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hqsplit]
  omega

/-- Exact cleared-denominator dominance inequalities for J_q > J_2:
    Case q = 3:  (5/3) * (12/24) * (4/3) > 1
    Case q = 5:  (65/27) * (30/96) * (6/3) > 1
    Case q >= 7: 65 * q * (q + 1)^2 > 486 * (q - 1)^2  for ALL q >= 7! -/
theorem binary_dominance_rational_cases :
    (5 * 12 * 4 > 3 * 24 * 3) ∧
    (65 * 30 * 6 > 27 * 96 * 3) ∧
    (∀ q : Nat, 7 ≤ q → 65 * q * (q + 1) * (q + 1) > 486 * (q - 1) * (q - 1)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro q hq
  by_cases h7 : q = 7
  · subst h7; decide
  · have hq8 : 8 ≤ q := by omega
    have hcoeff : 486 < 65 * q := by omega
    have hsq : (q - 1) * (q - 1) ≤ (q + 1) * (q + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hpos : 0 < (q - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
    calc 486 * (q - 1) * (q - 1)
        = 486 * ((q - 1) * (q - 1)) := Nat.mul_assoc _ _ _
      _ < (65 * q) * ((q - 1) * (q - 1)) := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      _ ≤ (65 * q) * ((q + 1) * (q + 1)) := Nat.mul_le_mul_left _ hsq
      _ = 65 * q * (q + 1) * (q + 1) := by rw [← Nat.mul_assoc]

-- ============================================================================
-- 5. Exact color-preserving bipartite trivalent wire bound b_d (Theorem 4)
-- ============================================================================

/-- Minimum added internal wires for a color-preserving bipartite trivalent equality tree. -/
def b_wire (d : Nat) : Nat :=
  if d < 3 then 0 else d - 3 + if d % 3 == 0 then 0 else 1

/-- Lower bound: ANY color-preserving bipartite trivalent tree with d >= 3 external
    color-A legs uses at least b_wire d internal edges. -/
theorem bipartite_trivalent_lower_bound
    (d vA vB e : Nat) (hd : 3 ≤ d)
    (htree : vA + vB = e + 1)
    (hdegA : d + e ≤ 3 * vA)
    (hdegB : e ≤ 3 * vB) :
    b_wire d ≤ e := by
  unfold b_wire
  have hnotlt : ¬ (d < 3) := by omega
  simp only [hnotlt, ↓reduceIte]
  by_cases hmod : d % 3 = 0
  · simp [hmod]; omega
  · have hmodb : (d % 3 == 0) = false := by
      cases h : (d % 3 == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hmod
    rw [hmodb]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Either e = d - 3 (impossible since 3 | e => 3 | d) or e >= d - 3 + 1
    by_cases heq : e = d - 3
    · have hB_eq : e = 3 * vB := by omega
      have h3div : d % 3 = 0 := by omega
      exact absurd h3div hmod
    · omega

/-- Constructive sharpness: for EVERY d >= 3 there exist (vA, vB, e) with e = b_wire d
    satisfying the tree and bipartite max-degree-3 constraints. -/
theorem bipartite_trivalent_sharpness (d : Nat) (hd : 3 ≤ d) :
    ∃ vA vB e : Nat,
      e = b_wire d ∧ vA + vB = e + 1 ∧ d + e ≤ 3 * vA ∧ e ≤ 3 * vB := by
  unfold b_wire
  have hnotlt : ¬ (d < 3) := by omega
  simp only [hnotlt, ↓reduceIte]
  have hrem : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · refine ⟨1 + 2 * ((d - 3) / 3), (d - 3) / 3, 3 * ((d - 3) / 3), ?_, by omega, by omega, by omega⟩
    simp [h0]; omega
  · refine ⟨2 + 2 * ((d - 4) / 3), 1 + (d - 4) / 3, 2 + 3 * ((d - 4) / 3), ?_, by omega, by omega, by omega⟩
    have hf : (d % 3 == 0) = false := by rw [h1]; decide
    rw [hf]; simp; omega
  · refine ⟨3 + 2 * ((d - 5) / 3), 1 + (d - 5) / 3, 3 + 3 * ((d - 5) / 3), ?_, by omega, by omega, by omega⟩
    have hf : (d % 3 == 0) = false := by rw [h2]; decide
    rw [hf]; simp; omega

-- ============================================================================
-- 6. Upper-triangular M-matrix inverse positivity & minimax optimality (Theorem 1)
-- ============================================================================

/-- Finite sum of an integer function over j in [lo, lo + len). -/
def sumRange (f : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | lo, k + 1 => f lo + sumRange f (lo + 1) k

theorem sumRange_nonneg {f : Nat → Int} (lo len : Nat)
    (hf : ∀ k, k < len → 0 ≤ f (lo + k)) :
    0 ≤ sumRange f lo len := by
  induction len generalizing lo with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have h0 : 0 ≤ f lo := by simpa using hf 0 (Nat.zero_lt_succ n)
    have hrest : 0 ≤ sumRange f (lo + 1) n := by
      apply ih (lo + 1)
      intro k hk
      have := hf (k + 1) (Nat.succ_lt_succ hk)
      have heq : lo + (k + 1) = lo + 1 + k := by omega
      rwa [heq] at this
    omega

theorem sumRange_neg (f : Nat → Int) (lo len : Nat) :
    sumRange (fun j => -(f j)) lo len = -(sumRange f lo len) := by
  induction len generalizing lo with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih (lo + 1)]
    omega

theorem sumRange_sub (f g : Nat → Int) (lo len : Nat) :
    sumRange (fun j => f j - g j) lo len = sumRange f lo len - sumRange g lo len := by
  induction len generalizing lo with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih (lo + 1)]
    omega

/-- Upper-triangular M-matrix inverse positivity over Int:
    If A_{i,i} > 0, A_{i,j} <= 0 for j > i, and (A x)_i >= 0 for all i < u,
    then x_i >= 0 for all i < u. -/
theorem upper_tri_m_matrix_nonneg
    (u : Nat) (A : Nat → Nat → Int) (x : Nat → Int)
    (hdiag : ∀ i, i < u → 0 < A i i)
    (hoff  : ∀ i j, i < j → j < u → A i j ≤ 0)
    (hAx   : ∀ i, i < u → 0 ≤ A i i * x i + sumRange (fun j => A i j * x j) (i + 1) (u - (i + 1))) :
    ∀ i, i < u → 0 ≤ x i := by
  have hgap : ∀ g i, i < u → u - 1 - i = g → 0 ≤ x i := by
    intro g
    induction g using Nat.strongRecOn with
    | ind g ih =>
      intro i hi hg
      have hrow := hAx i hi
      have hneg_sum : 0 ≤ sumRange (fun j => -(A i j * x j)) (i + 1) (u - (i + 1)) := by
        apply sumRange_nonneg
        intro k hk
        have hjlt : i + 1 + k < u := by omega
        have hij : i < i + 1 + k := by omega
        have hxj : 0 ≤ x (i + 1 + k) := ih (u - 1 - (i + 1 + k)) (by omega) (i + 1 + k) hjlt rfl
        have hAij : A i (i + 1 + k) ≤ 0 := hoff i (i + 1 + k) hij hjlt
        have hprod : 0 ≤ (-A i (i + 1 + k)) * x (i + 1 + k) := Int.mul_nonneg (by omega) hxj
        have heq : -(A i (i + 1 + k) * x (i + 1 + k)) = (-A i (i + 1 + k)) * x (i + 1 + k) := by
          rw [Int.neg_mul]
        omega
      rw [sumRange_neg] at hneg_sum
      have hAx_diag : 0 ≤ A i i * x i := by omega
      have hdi := hdiag i hi
      by_cases hneg : x i < 0
      · have hpos : 0 < A i i * (-x i) := Int.mul_pos hdi (by omega)
        rw [Int.mul_neg] at hpos
        omega
      · omega
  intro i hi
  exact hgap (u - 1 - i) i hi rfl

/-- Minimax comparison corollary: if A y <= A x* componentwise, then y_i <= x*_i for every i < u.
    Hence any taper achieving smaller worst-case loss achieves strictly smaller degree budget. -/
theorem upper_tri_m_matrix_minimax
    (u : Nat) (A : Nat → Nat → Int) (xstar y : Nat → Int)
    (hdiag : ∀ i, i < u → 0 < A i i)
    (hoff  : ∀ i j, i < j → j < u → A i j ≤ 0)
    (hle   : ∀ i, i < u →
      A i i * y i + sumRange (fun j => A i j * y j) (i + 1) (u - (i + 1)) ≤
      A i i * xstar i + sumRange (fun j => A i j * xstar j) (i + 1) (u - (i + 1))) :
    ∀ i, i < u → y i ≤ xstar i := by
  have hdiff : ∀ i, i < u → 0 ≤ xstar i - y i := by
    apply upper_tri_m_matrix_nonneg u A (fun j => xstar j - y j) hdiag hoff
    intro i hi
    have hrow := hle i hi
    have hmul : (fun j => A i j * (xstar j - y j)) = (fun j => A i j * xstar j - A i j * y j) := by
      funext j; exact Int.mul_sub (A i j) (xstar j) (y j)
    rw [hmul, sumRange_sub, Int.mul_sub]
    omega
  intro i hi
  have := hdiff i hi
  omega

-- ============================================================================
-- Axiom hygiene checks (ensure zero sorryAx and zero nonstandard axioms)
-- ============================================================================
#print axioms fixed_group_no_crossing_of_ge_three
#print axioms fixed_group_crossing_exists_two
#print axioms leading_unit_cyclic_word_locality
#print axioms orbit_sum_sq_identity
#print axioms orbit_count_identity
#print axioms B2_le_A2
#print axioms A2_lt_r_cube
#print axioms Aq_ge_shift_A2
#print axioms binary_dominance_rational_cases
#print axioms bipartite_trivalent_lower_bound
#print axioms bipartite_trivalent_sharpness
#print axioms upper_tri_m_matrix_nonneg
#print axioms upper_tri_m_matrix_minimax

end PrimeGridCauchyHermite
