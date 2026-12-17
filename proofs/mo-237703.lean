import OMAStatements.S_mo_237703

open OMA.S_mo_237703

namespace OMA.P_mo_237703

-- ============================================================================
-- 1. Finite-Sum Helpers
-- ============================================================================

private theorem natSumInt_congr (f g : Nat → Int) :
    ∀ n : Nat, (∀ k, k < n → f k = g k) → natSumInt n f = natSumInt n g
  | 0, _ => rfl
  | n + 1, h => by
      simp only [natSumInt,
        natSumInt_congr f g n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n)]

private theorem natSumInt_zero (f : Nat → Int) :
    ∀ n : Nat, (∀ k, k < n → f k = 0) → natSumInt n f = 0
  | 0, _ => rfl
  | n + 1, hz => by
      simp only [natSumInt,
        natSumInt_zero f n (fun k hk => hz k (Nat.lt_succ_of_lt hk)),
        hz n (Nat.lt_succ_self n), Int.add_zero]

private theorem natSumInt_succ_front (f : Nat → Int) :
    ∀ n : Nat, natSumInt (n + 1) f = f 0 + natSumInt n (fun k => f (k + 1))
  | 0 => by simp [natSumInt]
  | n + 1 => by
      change natSumInt (n + 1) f + f (n + 1) = f 0 + (natSumInt n (fun k => f (k + 1)) + f (n + 1))
      rw [natSumInt_succ_front f n, Int.add_assoc]

-- ============================================================================
-- 2. Uniqueness of Formal Multiplicative Inverse (Mishchenko Genus Uniqueness)
-- ============================================================================

private theorem fps_inv_unique :
    ∀ (p φ₁ φ₂ : Nat → Int),
      p 0 = 1 → IsFpsInverse p φ₁ → IsFpsInverse p φ₂ → ∀ n : Nat, φ₁ n = φ₂ n := by
  intro p φ₁ φ₂ hp0 h1 h2 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have heq : fpsMul p φ₁ n = fpsMul p φ₂ n := by
        rw [h1 n, h2 n]
      simp only [fpsMul, natSumInt_succ_front, Nat.sub_zero, hp0, Int.one_mul] at heq
      have htail :
          natSumInt n (fun k => p (k + 1) * φ₁ (n - (k + 1))) =
          natSumInt n (fun k => p (k + 1) * φ₂ (n - (k + 1))) := by
        apply natSumInt_congr
        intro k hk
        rw [ih (n - (k + 1)) (by omega)]
      rw [htail] at heq
      omega

-- ============================================================================
-- 3. Symmetry, Unit, and Associativity of the Hirzebruch chi_y FGL
-- ============================================================================

private theorem fglChiY_props :
    ∀ y : Int,
      (∀ i j : Nat, fglChiY y i j = fglChiY y j i) ∧
      (∀ i : Nat, fglChiY y i 0 = if i = 1 then 1 else 0) ∧
      (∀ x z w : Int,
          chiYAssocNumL y x z w = chiYAssocNumR y x z w ∧
          chiYAssocDenL y x z w = chiYAssocDenR y x z w) := by
  intro y
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rcases Decidable.em (i = j + 1) with rfl | h1
    · have hne1 : ¬ (j = j + 1 + 1) := by omega
      simp [fglChiY, hne1]
    · rcases Decidable.em (j = i + 1) with rfl | h2
      · simp [fglChiY, h1]
      · rcases Decidable.em (i = j) with rfl | h3
        · rfl
        · have hne : ¬ (j = i) := fun h => h3 h.symm
          simp [fglChiY, h1, h2, h3, hne]
  · intro i
    cases i with
    | zero => simp [fglChiY]
    | succ i' =>
        cases i' with
        | zero => simp [fglChiY, intPow]
        | succ i'' => simp [fglChiY]
  · intro x z w
    constructor
    · simp only [chiYAssocNumL, chiYAssocNumR, chiYNum, chiYDen,
        Int.mul_add, Int.add_mul,
        Int.mul_one, Int.one_mul, Int.sub_eq_add_neg,
        Int.neg_add, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      ac_rfl
    · simp only [chiYAssocDenL, chiYAssocDenR, chiYNum, chiYDen,
        Int.mul_add, Int.add_mul,
        Int.one_mul, Int.sub_eq_add_neg,
        Int.mul_neg, Int.neg_mul]
      ac_rfl

-- ============================================================================
-- 4. Mishchenko Genera for Additive, Multiplicative, and Hirzebruch chi_y FGLs
-- ============================================================================

private theorem fglAdd_genus : IsFpsInverse (fglPartial2 fglAdd) fpsOne := by
  intro n
  simp only [fpsMul, natSumInt_succ_front, Nat.sub_zero]
  have h0 : fglPartial2 fglAdd 0 = 1 := rfl
  have htail : natSumInt n (fun k => fglPartial2 fglAdd (k + 1) * fpsOne (n - (k + 1))) = 0 := by
    apply natSumInt_zero
    intro k _
    simp [fglPartial2, fglAdd]
  rw [h0, Int.one_mul, htail, Int.add_zero]

private theorem fglMul_genus :
    ∀ β : Int, IsFpsInverse (fglPartial2 (fglMul β)) (intPow β) := by
  intro β n
  cases n with
  | zero =>
      simp [fpsMul, natSumInt, fglPartial2, fglMul, intPow, fpsOne]
  | succ n' =>
      simp only [fpsMul, natSumInt_succ_front, Nat.sub_zero, fpsOne]
      have h0 : fglPartial2 (fglMul β) 0 = 1 := rfl
      have h1 : fglPartial2 (fglMul β) 1 = -β := rfl
      have htail :
          natSumInt n' (fun k => fglPartial2 (fglMul β) (k + 2) * intPow β (n' + 1 - (k + 2))) = 0 := by
        apply natSumInt_zero
        intro k _
        simp [fglPartial2, fglMul]
      rw [h0, h1, htail, Int.add_zero, Int.one_mul]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, intPow, Int.neg_mul,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      omega

private theorem fglChiY_genus :
    ∀ y : Int, IsFpsInverse (fglPartial2 (fglChiY y)) (chiYProj y) := by
  intro y n
  cases n with
  | zero =>
      simp [fpsMul, natSumInt, fglPartial2, fglChiY, chiYProj, intPow, fpsOne]
  | succ n' =>
      cases n' with
      | zero =>
          simp [fpsMul, natSumInt, fglPartial2, fglChiY, chiYProj, intPow, fpsOne]
          omega
      | succ n'' =>
          simp only [fpsMul, natSumInt_succ_front, Nat.sub_zero, fpsOne]
          have h0 : fglPartial2 (fglChiY y) 0 = 1 := by simp [fglPartial2, fglChiY, intPow]
          have h1 : fglPartial2 (fglChiY y) 1 = y - 1 := by simp [fglPartial2, fglChiY, intPow]
          have h2 : fglPartial2 (fglChiY y) 2 = -y := by simp [fglPartial2, fglChiY, intPow]
          have htail :
              natSumInt n'' (fun k =>
                fglPartial2 (fglChiY y) (k + 3) * chiYProj y (n'' + 2 - (k + 3))) = 0 := by
            apply natSumInt_zero
            intro k _
            have hne1 : ¬ (k + 3 = 1 + 1) := by omega
            simp [fglPartial2, fglChiY, hne1]
          rw [h0, h1, h2, htail, Int.add_zero, Int.one_mul]
          have hsub1 : n'' + 2 - 1 = n'' + 1 := by omega
          have hsub2 : n'' + 2 - 2 = n'' := by omega
          rw [hsub1, hsub2]
          have hrec2 : chiYProj y (n'' + 2) = chiYProj y (n'' + 1) + intPow (-y) (n'' + 2) := rfl
          have hrec1 : chiYProj y (n'' + 1) = chiYProj y n'' + intPow (-y) (n'' + 1) := rfl
          have hpow : intPow (-y) (n'' + 2) = (-y) * intPow (-y) (n'' + 1) := rfl
          rw [hrec2, hrec1, hpow]
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
            Int.sub_mul, Int.mul_add, Int.one_mul, Int.neg_mul]
          omega

-- ============================================================================
-- 5. Classical Specializations of chi_y (Todd, L-Genus / Signature, Euler)
-- ============================================================================

private theorem chiY_zero_spec :
    (∀ i j : Nat, fglChiY 0 i j = fglMul 1 i j) ∧ (∀ n : Nat, chiYProj 0 n = 1) := by
  constructor
  · intro i j
    cases i with
    | zero =>
        cases j with
        | zero => simp [fglChiY, fglMul]
        | succ j' =>
            cases j' with
            | zero => simp [fglChiY, fglMul, intPow]
            | succ j'' => simp [fglChiY, fglMul]
    | succ i' =>
        cases i' with
        | zero =>
            cases j with
            | zero => simp [fglChiY, fglMul, intPow]
            | succ j' =>
                cases j' with
                | zero => simp [fglChiY, fglMul, intPow]
                | succ j'' =>
                    cases j'' with
                    | zero => simp [fglChiY, fglMul, intPow]
                    | succ j''' => simp [fglChiY, fglMul]
        | succ i'' =>
            cases j with
            | zero => simp [fglChiY, fglMul]
            | succ j' =>
                cases j' with
                | zero =>
                    cases i'' with
                    | zero => simp [fglChiY, fglMul, intPow]
                    | succ i''' => simp [fglChiY, fglMul]
                | succ j'' =>
                    simp only [fglChiY, fglMul]
                    split
                    · simp [intPow]
                    · split
                      · simp [intPow]
                      · split
                        · simp [intPow]
                        · simp
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [chiYProj, natSumInt] at ih ⊢
        rw [ih]
        simp [intPow]

private theorem intPow_neg_one :
    ∀ k : Nat, intPow (-1) k = if k % 2 = 0 then 1 else -1
  | 0 => rfl
  | k + 1 => by
      simp only [intPow, intPow_neg_one k]
      split <;> split <;> omega

private theorem chiY_one_spec :
    ∀ n : Nat, chiYProj 1 n = if n % 2 = 0 then 1 else 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [chiYProj, natSumInt] at ih ⊢
      rw [ih, intPow_neg_one (n + 1)]
      split <;> split <;> omega

private theorem intPow_one : ∀ k : Nat, intPow 1 k = 1
  | 0 => rfl
  | k + 1 => by simp [intPow, intPow_one k]

private theorem chiY_neg_one_spec :
    ∀ n : Nat, chiYProj (-1) n = (n + 1 : Int) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [chiYProj, natSumInt] at ih ⊢
      have hneg : -(-1 : Int) = 1 := rfl
      rw [ih, hneg, intPow_one (n + 1)]
      omega

end OMA.P_mo_237703

theorem OMA.solution : type_of% @OMA.S_mo_237703.main :=
  ⟨OMA.P_mo_237703.fps_inv_unique,
   OMA.P_mo_237703.fglChiY_props,
   OMA.P_mo_237703.fglAdd_genus,
   OMA.P_mo_237703.fglMul_genus,
   OMA.P_mo_237703.fglChiY_genus,
   OMA.P_mo_237703.chiY_zero_spec,
   OMA.P_mo_237703.chiY_one_spec,
   OMA.P_mo_237703.chiY_neg_one_spec⟩
