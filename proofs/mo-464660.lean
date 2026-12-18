import OMAStatements.S_mo_464660
import Mathlib.Init

open OMA.S_mo_464660

/-!
# Proof of `mo-464660`: Higher Direct Images of Pluricanonical Bundles Need Not Be Torsion-Free

First-principles proof of `OMA.S_mo_464660.main`.
-/

/-! ## Section 1: Regularity and Birkhoff Trivialization of `E -> P^1 x A^1` -/

private theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

private theorem isReg0_laurZero : IsReg0 laurZero := by
  intro _ _
  rfl

private theorem isRegInf_laurZero : IsRegInf laurZero := by
  intro _ _
  rfl

private theorem isReg0_laurMono (k0 : Int) (p : PolyT) (hk0 : 0 ≤ k0) :
    IsReg0 (laurMono k0 p) := by
  intro k hk
  unfold laurMono
  have hne : k ≠ k0 := by omega
  rw [if_neg hne]

private theorem isRegInf_laurMono (k0 : Int) (p : PolyT) (hk0 : k0 ≤ 0) :
    IsRegInf (laurMono k0 p) := by
  intro k hk
  unfold laurMono
  have hne : k ≠ k0 := by omega
  rw [if_neg hne]

private theorem birkhoff_part1 :
    (IsRegInf birkhoffC.a ∧ IsRegInf birkhoffC.b ∧ IsRegInf birkhoffC.c ∧ IsRegInf birkhoffC.d) ∧
    (IsReg0 birkhoffA.a ∧ IsReg0 birkhoffA.b ∧ IsReg0 birkhoffA.c ∧ IsReg0 birkhoffA.d) ∧
    (∀ k : Int, polyEvalZero (glueE.b k) = 0) ∧
    (∀ z zInv t : Int, z * zInv = 1 →
      mat2IntDet (glueEval z zInv t) = 1 ∧
      mat2IntDet (birkhoffCEval zInv t) = t ∧
      mat2IntDet (birkhoffAEval z t) = t ∧
      mat2IntMul (glueEval z zInv t) (birkhoffCEval zInv t) = birkhoffAEval z t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨isRegInf_laurMono 0 polyT (by omega),
           isRegInf_laurZero,
           isRegInf_laurMono (-2) (polyConst (-1)) (by omega),
           isRegInf_laurMono 0 (polyConst 1) (by omega)⟩
  · exact ⟨isReg0_laurZero,
           isReg0_laurMono 0 polyT (by omega),
           isReg0_laurMono 0 (polyConst (-1)) (by omega),
           isReg0_laurMono 2 (polyConst 1) (by omega)⟩
  · intro k
    dsimp only [glueE, laurMono, polyEvalZero]
    by_cases hk : k = 0
    · rw [if_pos hk]; rfl
    · rw [if_neg hk]; rfl
  · intro z zInv t hz
    have hsq1 : (zInv * zInv) * (z * z) = 1 := by
      rw [int_mul4_swap zInv zInv z z, Int.mul_comm zInv z, hz]
      rfl
    have hsq2 : (z * z) * (zInv * zInv) = 1 := by
      rw [int_mul4_swap z z zInv zInv, hz]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [mat2IntDet, glueEval]
      rw [hsq1]
      omega
    · dsimp only [mat2IntDet, birkhoffCEval]
      omega
    · dsimp only [mat2IntDet, birkhoffAEval]
      omega
    · dsimp only [mat2IntMul, glueEval, birkhoffCEval, birkhoffAEval]
      have ha : zInv * zInv * t + t * -(zInv * zInv) = 0 := by
        rw [Int.mul_neg, Int.mul_comm t (zInv * zInv)]
        omega
      have hb : zInv * zInv * 0 + t * 1 = t := by omega
      have hc : 0 * t + z * z * -(zInv * zInv) = -1 := by
        rw [Int.mul_neg, hsq2]
        omega
      have hd : 0 * 0 + z * z * 1 = z * z := by omega
      rw [ha, hb, hc, hd]

/-! ## Section 2: Explicit Nonzero `t`-Torsion in `R^2 f_* O_X(2 K_{X/A^1})` -/

private theorem omega_t_torsion : InCechImage (vec3MulT omegaVec) := by
  refine ⟨(laurZero, laurZero, laurMono 0 (polyConst (-1))),
          (laurZero, laurZero, laurMono 0 (polyConst (-1))),
          ⟨isReg0_laurZero, isReg0_laurZero, isReg0_laurMono 0 (polyConst (-1)) (by omega)⟩,
          ⟨isRegInf_laurZero, isRegInf_laurZero, isRegInf_laurMono 0 (polyConst (-1)) (by omega)⟩,
          ?_⟩
  unfold cechDiff vec3Sub applyM vec3MulT omegaVec
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k d
    dsimp only [laurSub, laurAdd, laurZero, laurShiftZ, laurMulT, laurMono,
      polySub, polyAdd, polyZero, polyMulT, polyConst, polyT]
    by_cases hk : k = -4
    · subst hk
      have h0 : (-4 : Int) - -4 = 0 := rfl
      rw [if_pos h0, if_pos rfl]
      cases d with
      | zero => rfl
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ _ => rfl
    · have hne : k - -4 ≠ 0 := by omega
      rw [if_neg hne, if_neg hk]
      cases d with
      | zero => rfl
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ _ => rfl
  · funext k d
    dsimp only [laurSub, laurAdd, laurZero, laurShiftZ, laurScale, laurMulT, laurMono,
      polySub, polyAdd, polyZero, polyScale, polyMulT, polyConst]
    by_cases hk : k = -2
    · subst hk
      have h0 : (-2 : Int) - -2 = 0 := rfl
      rw [if_pos h0, if_pos rfl]
      cases d with
      | zero => rfl
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ _ => rfl
    · have hne : k - -2 ≠ 0 := by omega
      rw [if_neg hne, if_neg hk]
      cases d with
      | zero => rfl
      | succ _ => rfl
  · funext k d
    dsimp only [laurSub, laurZero, laurMulT, polySub, polyZero, polyMulT]
    cases d with
    | zero => exact Int.sub_self _
    | succ _ => exact Int.sub_self _

private theorem omega_not_coboundary (n : Int) (hn : n ≠ 0) :
    ¬ InCechImage (vec3Scale n omegaVec) := by
  intro ⟨p, q, hp, hq, heq⟩
  have h2 := congrArg (fun v => v.2.1 (-2) 0) heq
  dsimp only [cechDiff, vec3Sub, applyM, vec3Scale, omegaVec,
    laurSub, laurAdd, laurShiftZ, laurScale, laurMulT, laurMono,
    polySub, polyAdd, polyScale, polyMulT] at h2
  have hp2 : p.2.1 (-2) = polyZero := hp.2.1 (-2) (by omega)
  have hq2 : q.2.1 (-2 - -4) = polyZero := hq.2.1 (-2 - -4) (by omega)
  rw [hp2, hq2] at h2
  have hif : ((-2 : Int) = -2) := rfl
  rw [if_pos hif] at h2
  dsimp only [polyZero, polyConst] at h2
  have h00 : (0 : Nat) = 0 := rfl
  rw [if_pos h00] at h2
  omega

/-! ## Section 3: Leray-Serre-Hirzebruch Cohomology, HRR Invariance & Kunneth Jump -/

private theorem sumNat_eq_zero (n : Nat) (f : Nat → Nat) (hf : ∀ j : Nat, j ≤ n → f j = 0) :
    sumNat n f = 0 := by
  induction n with
  | zero =>
    exact hf 0 (by omega)
  | succ k ih =>
    dsimp only [sumNat]
    rw [ih (fun j hj => hf j (by omega)), hf (k + 1) (by omega)]

private theorem le_sumNat_last (n : Nat) (f : Nat → Nat) : f n ≤ sumNat n f := by
  cases n with
  | zero =>
    dsimp only [sumNat]
    omega
  | succ k =>
    dsimp only [sumNat]
    omega

private theorem h1_F0_zero (m : Nat) (_hm : 2 ≤ m) : h1HirzPluricanon 0 m = 0 := by
  unfold h1HirzPluricanon
  apply sumNat_eq_zero
  intro j _
  unfold h1P1
  rw [if_neg]
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem h1_F4_lower (m : Nat) (hm : 2 ≤ m) :
    2 * m - 3 ≤ h1HirzPluricanon 4 m ∧ 1 ≤ h1HirzPluricanon 4 m := by
  unfold h1HirzPluricanon
  have hlast := le_sumNat_last (2 * m - 2)
    (fun j => h1P1 (Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat (j * 4)))
  have hval : h1P1 (Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat ((2 * m - 2) * 4)) = 2 * m - 3 := by
    unfold h1P1
    have hle : Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat ((2 * m - 2) * 4) ≤ -2 := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [if_pos hle]
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [hval] at hlast
  exact ⟨hlast, by omega⟩

private def sumInt : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumInt n f + f (n + 1)

private theorem p1_riemann_roch (d : Int) :
    Int.ofNat (h0P1 d) - Int.ofNat (h1P1 d) = d + 1 := by
  unfold h0P1 h1P1
  by_cases h0 : 0 ≤ d
  · have h1 : ¬ (d ≤ -2) := by omega
    rw [if_pos h0, if_neg h1]
    simp only [Int.ofNat_eq_natCast]
    omega
  · by_cases h1 : d ≤ -2
    · rw [if_neg h0, if_pos h1]
      simp only [Int.ofNat_eq_natCast]
      omega
    · rw [if_neg h0, if_neg h1]
      simp only [Int.ofNat_eq_natCast]
      omega

private theorem sumNat_sub_eq_sumInt (n : Nat) (f g : Nat → Nat) :
    Int.ofNat (sumNat n f) - Int.ofNat (sumNat n g) =
    sumInt n (fun j => Int.ofNat (f j) - Int.ofNat (g j)) := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    dsimp only [sumNat, sumInt]
    simp only [Int.ofNat_eq_natCast] at ih ⊢
    omega

private theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ j : Nat, f j = g j) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => exact h 0
  | succ k ih =>
    dsimp only [sumInt]
    rw [ih, h (k + 1)]

private theorem two_mul_sumInt_linear (n : Nat) (c e : Int) :
    2 * sumInt n (fun j => c - Int.ofNat j * e) =
    2 * Int.ofNat (n + 1) * c - Int.ofNat n * Int.ofNat (n + 1) * e := by
  induction n with
  | zero =>
    dsimp only [sumInt]
    simp only [Int.ofNat_eq_natCast]
    omega
  | succ k ih =>
    dsimp only [sumInt]
    have hmul : 2 * (sumInt k (fun j => c - Int.ofNat j * e) + (c - Int.ofNat (k + 1) * e)) =
        2 * sumInt k (fun j => c - Int.ofNat j * e) + 2 * c - 2 * (Int.ofNat (k + 1) * e) := by
      omega
    rw [hmul, ih]
    have h1 : 2 * Int.ofNat (k + 1 + 1) * c = 2 * Int.ofNat (k + 1) * c + 2 * c := by
      have hcast : Int.ofNat (k + 1 + 1) = Int.ofNat (k + 1) + 1 := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [hcast, Int.mul_add, Int.add_mul]
      omega
    have h2 : Int.ofNat (k + 1) * Int.ofNat (k + 1 + 1) * e =
        Int.ofNat k * Int.ofNat (k + 1) * e + 2 * (Int.ofNat (k + 1) * e) := by
      have hcast : Int.ofNat (k + 1 + 1) = Int.ofNat k + 2 := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [hcast, Int.mul_add, Int.add_mul, Int.mul_comm (Int.ofNat (k + 1)) (Int.ofNat k),
          Int.mul_comm (Int.ofNat (k + 1)) 2, Int.mul_assoc 2 (Int.ofNat (k + 1)) e]
    rw [h1, h2]
    omega

private theorem hrr_hirzebruch_invariance (e m : Nat) (hm : 1 ≤ m) :
    Int.ofNat (h2HirzPluricanon e m) - Int.ofNat (h1HirzPluricanon e m) =
    Int.ofNat ((2 * m - 1) * (2 * m - 1)) := by
  cases m with
  | zero => omega
  | succ k =>
    unfold h2HirzPluricanon h1HirzPluricanon
    have hm1 : k + 1 - 1 = k := by omega
    have h2m2 : 2 * (k + 1) - 2 = 2 * k := by omega
    have h2m1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hm1, h2m2, h2m1, sumNat_sub_eq_sumInt]
    rw [sumInt_congr (2 * k) _ (fun j => Int.ofNat (k * (2 + e)) - Int.ofNat (j * e) + 1)
      (fun j => p1_riemann_roch _)]
    rw [sumInt_congr (2 * k) _
      (fun j => (Int.ofNat (k * (2 + e)) + 1) - Int.ofNat j * Int.ofNat e)
      (fun j => by
        have hmul : Int.ofNat (j * e) = Int.ofNat j * Int.ofNat e := by
          simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
        omega)]
    have hlin := two_mul_sumInt_linear (2 * k) (Int.ofNat (k * (2 + e)) + 1) (Int.ofNat e)
    have hcancel :
        2 * Int.ofNat (2 * k + 1) * (Int.ofNat (k * (2 + e)) + 1) -
        Int.ofNat (2 * k) * Int.ofNat (2 * k + 1) * Int.ofNat e =
        2 * Int.ofNat ((2 * k + 1) * (2 * k + 1)) := by
      have hk : Int.ofNat (k * (2 + e)) = Int.ofNat (2 * k) + Int.ofNat k * Int.ofNat e := by
        have h1 : k * (2 + e) = 2 * k + k * e := by
          rw [Nat.mul_add, Nat.mul_comm k 2]
        rw [h1]
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      have h2k : Int.ofNat (2 * k) = 2 * Int.ofNat k := by
        simp only [Int.ofNat_eq_natCast]
        omega
      have hsq : Int.ofNat ((2 * k + 1) * (2 * k + 1)) =
          Int.ofNat (2 * k + 1) * (Int.ofNat (2 * k) + 1) := by
        have h1 : Int.ofNat (2 * k + 1) = Int.ofNat (2 * k) + 1 := by
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [← h1]
        simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      rw [hk, hsq]
      have hA : 2 * Int.ofNat (2 * k + 1) * (Int.ofNat (2 * k) + Int.ofNat k * Int.ofNat e + 1) =
          2 * Int.ofNat (2 * k + 1) * (Int.ofNat (2 * k) + 1) +
          2 * Int.ofNat (2 * k + 1) * (Int.ofNat k * Int.ofNat e) := by
        have hre : Int.ofNat (2 * k) + Int.ofNat k * Int.ofNat e + 1 =
            (Int.ofNat (2 * k) + 1) + Int.ofNat k * Int.ofNat e := by omega
        rw [hre, Int.mul_add]
      have hB : Int.ofNat (2 * k) * Int.ofNat (2 * k + 1) * Int.ofNat e =
          2 * Int.ofNat (2 * k + 1) * (Int.ofNat k * Int.ofNat e) := by
        rw [h2k, Int.mul_assoc 2 (Int.ofNat k) (Int.ofNat (2 * k + 1)),
            Int.mul_comm (Int.ofNat k) (Int.ofNat (2 * k + 1)),
            ← Int.mul_assoc 2 (Int.ofNat (2 * k + 1)) (Int.ofNat k),
            Int.mul_assoc (2 * Int.ofNat (2 * k + 1)) (Int.ofNat k) (Int.ofNat e)]
      rw [hA, hB, Int.mul_assoc 2 (Int.ofNat (2 * k + 1)) (Int.ofNat (2 * k) + 1)]
      omega
    rw [hcancel] at hlin
    omega

private theorem kunneth_jump_all_degrees (i m : Nat) (_hi : 2 ≤ i) (hm : 2 ≤ m) :
    kunnethJumpDim i 0 m < kunnethJumpDim i 4 m := by
  unfold kunnethJumpDim
  have hh10 : h1HirzPluricanon 0 m = 0 := h1_F0_zero m hm
  have hh14 : 1 ≤ h1HirzPluricanon 4 m := (h1_F4_lower m hm).2
  have hrr0 := hrr_hirzebruch_invariance 0 m (by omega)
  have hrr4 := hrr_hirzebruch_invariance 4 m (by omega)
  simp only [Int.ofNat_eq_natCast] at hrr0 hrr4
  have hh2 : h2HirzPluricanon 0 m ≤ h2HirzPluricanon 4 m := by omega
  by_cases hi3 : 3 ≤ i
  · rw [if_pos hi3, if_pos hi3]
    have hmul : (i - 2) * h2HirzPluricanon 0 m ≤ (i - 2) * h2HirzPluricanon 4 m :=
      Nat.mul_le_mul_left (i - 2) hh2
    omega
  · rw [if_neg hi3, if_neg hi3]
    omega

/-! ## Section 4: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_464660.main := by
  refine ⟨birkhoff_part1, ⟨omega_t_torsion, omega_not_coboundary⟩, ?_⟩
  exact ⟨h1_F0_zero, h1_F4_lower, rfl, hrr_hirzebruch_invariance, kunneth_jump_all_degrees⟩
