/-!
# ScheduleCert.lean — Standalone Lean 4.36.0 Exact Rational Schedule Arithmetic Certificate

Zero external dependencies (no Mathlib), zero `sorry`, `#print axioms` checked.

**SCOPE STATEMENT (STRICT):**
This file machine-checks ONLY the exact rational schedule arithmetic matching Kaarelson's
`L149_Core.lean` / `L173_E0Quarter.lean` (`stepB`, `chainB`, `top_ok_q`, `top_min_q`, with
`LN2U = 6931471808 / 10^10`, `LN2L = 6931471803 / 10^10`, `RHOU = 707106781187 / 10^12`,
`CC = 2^18 - 5`, `E_n * c1_eff * 5 <= 2999 / 10000`).
It does NOT formalize Theorem A, assumption (R1), Lemma 10.1, prime-density bounds,
or the full ECDLP reduction.

Six schedules certified bit-for-bit by the Lean 4 kernel:
  1. Kaarelson V8x Paper (`schedKPaper`):  log2 L = 62,914,220 (reproduces `E0Q_arith_paper`)
  2. Kaarelson V8x Free  (`schedKFree`):   log2 L = 43,717,832 (reproduces `E0Q_arith_free`)
  3. GenPrime SubGrid S3 Paper (`schedGenPaper`):  log2 L = 15,728,530 (4.00x vs Paper, NO R1)
  4. GenPrime SubGrid S3 Free  (`schedGenFree`):   log2 L =  7,121,528 (6.14x vs Free)
  5. Folded S3 A=0 Paper (`schedFoldPaper`):       log2 L =  1,966,000 (32.00x vs Paper, NO R1)
  6. Folded S3 A=0 Free  (`schedFoldFree`):        log2 L =  1,418,058 (30.83x vs Free)
-/

namespace ScheduleCert

def LN2U_N : Nat := 6931471808
def LN2U_D : Nat := 10000000000
def LN2L_N : Nat := 6931471803
def LN2L_D : Nat := 10000000000
def RHOU_N : Nat := 707106781187
def RHOU_D : Nat := 1000000000000

/-- Exact nonnegative rational inequality `a / b <= c / d` (with `b > 0, d > 0`). -/
def ratLe (a b c d : Nat) : Bool :=
  decide (0 < b) && decide (0 < d) && decide (a * d ≤ c * b)

/-- Exact nonnegative rational inequality `a / b < c / d` (with `b > 0, d > 0`). -/
def ratLt (a b c d : Nat) : Bool :=
  decide (0 < b) && decide (0 < d) && decide (a * d < c * b)

/-- Exact cleared-denominator port of Kaarelson `L149_Core.lean` `stepB false`.
    Checks every single level constraint in exact integer arithmetic:
      (1) 0 < zn/zd <= 1
      (2) LN2U * (1 + 2*x + s) <= (zn/zd)^2 * 2^(s+1)
      (3) 19 + 2*x <= 4*(x + s)  and  2 <= x
      (4) 1 <= (zn/zd)^2 * 2^(2 * min(x+s, 100))
      (5) (RHOU + 3*zn/zd) * (en/ed) + 3 / 2^(min(x, 60)) <= en'/ed'
      (6) en'/ed' <= 1. -/
def stepB (x s zn zd en ed en' ed' : Nat) : Bool :=
  let m := min (x + s) 100
  let t := min x 60
  let p2s1 := 2 ^ (s + 1)
  let p2m2 := 2 ^ (2 * m)
  let p2t := 2 ^ t
  -- (1) 0 < z <= 1
  decide (0 < zn) && decide (0 < zd) && decide (zn ≤ zd) &&
  -- (2) LN2U_N / LN2U_D * (1 + 2x + s) <= (zn^2 * 2^(s+1)) / zd^2
  ratLe (LN2U_N * (1 + 2 * x + s)) LN2U_D (zn * zn * p2s1) (zd * zd) &&
  -- (3) 19 + 2x <= 4(x + s) and 2 <= x
  decide (19 + 2 * x ≤ 4 * (x + s)) && decide (2 ≤ x) &&
  -- (4) 1 <= (zn^2 * 2^(2m)) / zd^2
  decide (zd * zd ≤ zn * zn * p2m2) &&
  -- (5) (RHOU_N/RHOU_D + 3*zn/zd)*(en/ed) + 3/2^t <= en'/ed'
  -- Left numerator over common denominator (RHOU_D * zd * ed * p2t):
  let lhsN := (RHOU_N * zd + 3 * zn * RHOU_D) * en * p2t + 3 * RHOU_D * zd * ed
  let lhsD := RHOU_D * zd * ed * p2t
  ratLe lhsN lhsD en' ed' &&
  -- (6) E_out <= 1
  decide (0 < ed') && decide (en' ≤ ed')

def chainB : Nat → Nat → Nat → List (Nat × Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat)
  | x, en, ed, [] => some (x, en, ed)
  | x, en, ed, (s, zn, zd, en', ed') :: tl =>
      if stepB x s zn zd en ed en' ed' then
        chainB (2 * (x + s)) en' ed' tl
      else
        none

/-- Top-level case-(ii) check at `zeta_top = 2^-20`, plus minimality below `st`. -/
def topOKAndMin (xn st : Nat) : Bool :=
  let ztopD2 := (2 ^ 20) * (2 ^ 20)
  -- LN2U * (1 + 2*xn + st) <= 2^(st + 1) / 2^40
  ratLe (LN2U_N * (1 + 2 * xn + st)) LN2U_D (2 ^ (st + 1)) ztopD2 &&
  -- Minimality: 2^st / 2^40 < LN2L * (1 + 2*xn)  (forbids st - 1 and all smaller s!)
  ratLt (2 ^ st) ztopD2 (LN2L_N * (1 + 2 * xn)) LN2L_D

def certSchedule (x0 e0n e0d : Nat) (sched : List (Nat × Nat × Nat × Nat × Nat))
    (xn st c1n c1d : Nat) : Bool :=
  match chainB x0 e0n e0d sched with
  | none => false
  | some (xf, enf, edf) =>
      decide (xf = xn) &&
      ratLe (enf * c1n * 5) (edf * c1d) 2999 10000 &&
      topOKAndMin xn st

/-- Soundness of `ratLe`: Boolean truth implies exact cleared-integer inequality. -/
theorem ratLe_sound {a b c d : Nat} (h : ratLe a b c d = true) :
    0 < b ∧ 0 < d ∧ a * d ≤ c * b := by
  unfold ratLe at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

-- schedKPaper: x0=18, E0=131073/524288, ell=18, xn=15728490, s_top=64
def schedKPaper : List (Nat × Nat × Nat × Nat × Nat) := [
  (18, 1, 32, 100113583451, 500000000000),
  (21, 1, 64, 150967635943, 1000000000000),
  (24, 1, 128, 110288543083, 1000000000000),
  (27, 1, 256, 39639110283, 500000000000),
  (30, 1, 512, 56522688187, 1000000000000),
  (33, 1, 1024, 40133169921, 1000000000000),
  (36, 1, 2048, 1137489017, 40000000000),
  (39, 1, 4096, 20128982983, 1000000000000),
  (42, 1, 8192, 712035591, 50000000000),
  (45, 1, 16384, 201446229, 20000000000),
  (48, 1, 32768, 7123121877, 1000000000000),
  (51, 1, 65536, 2518566927, 500000000000),
  (54, 1, 131072, 3561906797, 1000000000000),
  (57, 1, 262144, 2518689213, 1000000000000),
  (60, 1, 524288, 356199327, 200000000000),
  (63, 1, 1048576, 629679947, 500000000000),
  (66, 1, 2097152, 890503723, 1000000000000),
  (69, 1, 4194304, 629681859, 1000000000000)
]

-- schedKFree: x0=8, E0=129/512, ell=18, xn=10929394, s_top=63
def schedKFree : List (Nat × Nat × Nat × Nat × Nat) := [
  (13, 35625698513, 1000000000000, 216804531441, 1000000000000),
  (17, 4105658891, 250000000000, 163985459801, 1000000000000),
  (21, 326484551, 50000000000, 23833510759, 200000000000),
  (25, 1225897851, 500000000000, 681125671, 8000000000),
  (27, 1789384347, 1000000000000, 15165155239, 250000000000),
  (31, 643267797, 1000000000000, 21505299751, 500000000000),
  (34, 8114987, 25000000000, 15227485113, 500000000000),
  (37, 32621133, 200000000000, 21549818103, 1000000000000),
  (40, 81770917, 1000000000000, 95270681, 6250000000),
  (44, 28952263, 1000000000000, 10779971119, 1000000000000),
  (47, 579501, 40000000000, 1524611841, 200000000000),
  (49, 10248493, 1000000000000, 84227363, 15625000000),
  (51, 7248351, 1000000000000, 3811812549, 1000000000000),
  (66, 11327, 200000000000, 53907183, 20000000000),
  (66, 801, 10000000000, 1905907381, 1000000000000),
  (79, 313, 250000000000, 1347680041, 1000000000000),
  (79, 1771, 1000000000000, 119119213, 125000000000),
  (79, 313, 125000000000, 336920017, 500000000000)
]

-- schedGenPaper: x0=18, E0=131073/524288, ell=17, xn=7864176, s_top=63
def schedGenPaper : List (Nat × Nat × Nat × Nat × Nat) := [
  (18, 1, 32, 100113583451, 500000000000),
  (21, 1, 64, 150967635943, 1000000000000),
  (24, 1, 128, 110288543083, 1000000000000),
  (27, 1, 256, 39639110283, 500000000000),
  (30, 1, 512, 56522688187, 1000000000000),
  (33, 1, 1024, 40133169921, 1000000000000),
  (36, 1, 2048, 1137489017, 40000000000),
  (39, 1, 4096, 20128982983, 1000000000000),
  (42, 1, 8192, 712035591, 50000000000),
  (45, 1, 16384, 201446229, 20000000000),
  (48, 1, 32768, 7123121877, 1000000000000),
  (51, 1, 65536, 2518566927, 500000000000),
  (54, 1, 131072, 3561906797, 1000000000000),
  (57, 1, 262144, 2518689213, 1000000000000),
  (60, 1, 524288, 356199327, 200000000000),
  (63, 1, 1048576, 629679947, 500000000000),
  (66, 1, 2097152, 890503723, 1000000000000)
]

-- schedGenFree: x0=10, E0=513/2048, ell=16, xn=3560676, s_top=62
def schedGenFree : List (Nat × Nat × Nat × Nat × Nat) := [
  (18, 7180589097, 1000000000000, 46361902511, 250000000000),
  (23, 1185201633, 500000000000, 132450019479, 1000000000000),
  (26, 1330928881, 1000000000000, 94185151611, 1000000000000),
  (29, 351598639, 500000000000, 33398825809, 500000000000),
  (33, 25581631, 100000000000, 47284336213, 1000000000000),
  (37, 91855631, 1000000000000, 16724052389, 500000000000),
  (42, 23160381, 1000000000000, 23653705719, 1000000000000),
  (45, 11634503, 1000000000000, 522703791, 31250000000),
  (63, 1289, 40000000000, 11827438263, 1000000000000),
  (44, 16524311, 500000000000, 4182217221, 500000000000),
  (84, 9, 200000000000, 1478637079, 250000000000),
  (62, 129263, 1000000000000, 1045554879, 250000000000),
  (88, 23, 1000000000000, 2957275781, 1000000000000),
  (57, 731487, 500000000000, 1045561369, 500000000000),
  (97, 1, 500000000000, 1478647069, 1000000000000),
  (44, 264850889, 1000000000000, 1046736233, 1000000000000)
]

-- schedFoldPaper: x0=18, E0=131073/524288, ell=14, xn=982914, s_top=60
def schedFoldPaper : List (Nat × Nat × Nat × Nat × Nat) := [
  (18, 1, 32, 100113583451, 500000000000),
  (21, 1, 64, 150967635943, 1000000000000),
  (24, 1, 128, 110288543083, 1000000000000),
  (27, 1, 256, 39639110283, 500000000000),
  (30, 1, 512, 56522688187, 1000000000000),
  (33, 1, 1024, 40133169921, 1000000000000),
  (36, 1, 2048, 1137489017, 40000000000),
  (39, 1, 4096, 20128982983, 1000000000000),
  (42, 1, 8192, 712035591, 50000000000),
  (45, 1, 16384, 201446229, 20000000000),
  (48, 1, 32768, 7123121877, 1000000000000),
  (51, 1, 65536, 2518566927, 500000000000),
  (54, 1, 131072, 3561906797, 1000000000000),
  (57, 1, 262144, 2518689213, 1000000000000)
]

-- schedFoldFree: x0=8, E0=129/512, ell=14, xn=708944, s_top=59
def schedFoldFree : List (Nat × Nat × Nat × Nat × Nat) := [
  (14, 25607584239, 1000000000000, 209232245847, 1000000000000),
  (17, 8370775733, 500000000000, 158458157119, 1000000000000),
  (22, 2348515417, 500000000000, 114279685983, 1000000000000),
  (24, 704701209, 200000000000, 20503984101, 250000000000),
  (28, 642012149, 500000000000, 58309956163, 1000000000000),
  (34, 230906623, 1000000000000, 41271757879, 1000000000000),
  (37, 116583529, 1000000000000, 2919797469, 100000000000),
  (47, 5180911, 1000000000000, 20646539717, 1000000000000),
  (61, 14361, 250000000000, 72996559, 5000000000),
  (75, 637, 1000000000000, 10323272403, 1000000000000),
  (79, 113, 500000000000, 912456991, 125000000000),
  (53, 1305149, 500000000000, 516169337, 100000000000),
  (57, 923091, 1000000000000, 3649882679, 1000000000000),
  (90, 3, 200000000000, 1290428397, 500000000000)
]

theorem cert_schedKPaper :
    certSchedule 18 131073 524288 schedKPaper 15728490 64 890104 10000 = true ∧
    4 * (15728490 + 64 + 1) = 62914220 ∧
    schedKPaper.length = 18 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert_schedKFree :
    certSchedule 8 129 512 schedKFree 10929394 63 890104 10000 = true ∧
    4 * (10929394 + 63 + 1) = 43717832 ∧
    schedKFree.length = 18 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert_schedGenPaper :
    certSchedule 18 131073 524288 schedGenPaper 7864176 63 57285728 1000000 = true ∧
    2 * (7864176 + 63 + 26) = 15728530 ∧
    schedGenPaper.length = 17 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert_schedGenFree :
    certSchedule 10 513 2048 schedGenFree 3560676 62 57285728 1000000 = true ∧
    2 * (3560676 + 62 + 26) = 7121528 ∧
    schedGenFree.length = 16 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert_schedFoldPaper :
    certSchedule 18 131073 524288 schedFoldPaper 982914 60 23202320 1000000 = true ∧
    2 * (982914 + 60 + 26) = 1966000 ∧
    schedFoldPaper.length = 14 := by
  refine ⟨by decide, by decide, by decide⟩

theorem cert_schedFoldFree :
    certSchedule 8 129 512 schedFoldFree 708944 59 23202320 1000000 = true ∧
    2 * (708944 + 59 + 26) = 1418058 ∧
    schedFoldFree.length = 14 := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms cert_schedKPaper
#print axioms cert_schedKFree
#print axioms cert_schedGenPaper
#print axioms cert_schedGenFree
#print axioms cert_schedFoldPaper
#print axioms cert_schedFoldFree

end ScheduleCert
