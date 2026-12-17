import OMAStatements.S_mo_323921
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_323921

namespace OMA.P_mo_323921

private lemma inSemigroup_iff (n : ℕ) :
    inSemigroup n ↔ (n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n) := by
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      rcases c with _ | _ | c <;> rcases d with _ | _ | d <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | hn)
    · exact ⟨0, 0, 0, 0, rfl⟩
    · exact ⟨1, 0, 0, 0, rfl⟩
    · exact ⟨0, 1, 0, 0, rfl⟩
    · exact ⟨0, 0, 1, 0, rfl⟩
    · exact ⟨0, 0, 0, 1, rfl⟩
    · have hq : 2 ≤ n / 5 := by omega
      have hr : n % 5 < 5 := Nat.mod_lt n (by decide)
      have hdiv : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
      interval_cases hmod : n % 5
      · exact ⟨n / 5, 0, 0, 0, by omega⟩
      · exact ⟨n / 5 - 1, 1, 0, 0, by omega⟩
      · exact ⟨n / 5 - 1, 0, 1, 0, by omega⟩
      · exact ⟨n / 5 - 1, 0, 0, 1, by omega⟩
      · exact ⟨n / 5 - 2, 0, 2, 0, by omega⟩

private lemma inSemigroupInt_iff (z : ℤ) :
    inSemigroupInt z ↔ (z = 0 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ 10 ≤ z) := by
  constructor
  · rintro ⟨n, rfl, hn⟩
    rw [inSemigroup_iff] at hn
    omega
  · intro hz
    refine ⟨z.toNat, by omega, ?_⟩
    rw [inSemigroup_iff]
    omega

private lemma inSemigroupInt_add {x y : ℤ} (hx : inSemigroupInt x) (hy : inSemigroupInt y) :
    inSemigroupInt (x + y) := by
  rcases hx with ⟨nx, rfl, ax, bx, cx, dx, hnx⟩
  rcases hy with ⟨ny, rfl, ay, by_, cy, dy, hny⟩
  refine ⟨nx + ny, by omega, ax + ay, bx + by_, cx + cy, dx + dy, by omega⟩

private lemma syzMat_mulVec_iff (v : Fin 5 → ℚ) :
    syzMat.mulVec v = 0 ↔ (v 2 = v 1 - v 0 ∧ v 4 = v 1 + v 3) := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, syzMat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1
    constructor <;> linarith
  · rintro ⟨h2, h4⟩
    ext i
    fin_cases i <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, syzMat]; linarith)

private lemma jacMat_mulVec_zero (c : Fin 4 → ℚ) :
    jacMat.mulVec c 0 = -c 0 + 2 * c 1 - c 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacMat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma jacMat_mulVec_one (c : Fin 4 → ℚ) :
    jacMat.mulVec c 1 = -c 0 + c 1 + c 2 - c 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacMat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma jacMat_mulVec_two (c : Fin 4 → ℚ) :
    jacMat.mulVec c 2 = -c 1 + 2 * c 2 - c 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacMat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma jacMat_mulVec_three (c : Fin 4 → ℚ) :
    jacMat.mulVec c 3 = 3 * c 0 - c 2 - c 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacMat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma jacMat_mulVec_four (c : Fin 4 → ℚ) :
    jacMat.mulVec c 4 = 2 * c 0 + c 1 - 2 * c 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacMat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma syz_mul_jac : syzMat * jacMat = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [syzMat, jacMat] <;> norm_num

private lemma jacSub_le_homSub (d : ℤ) : JacSub d ≤ HomSub d := by
  rintro v ⟨c, hc, rfl⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    have hnot : ∀ j : Fin 4, inSemigroupInt (genWeight i - varWeight j) → c j = 0 := by
      intro j hdiff
      apply hc j
      intro hj
      apply hi
      have heq : genWeight i + d = (varWeight j + d) + (genWeight i - varWeight j) := by ring
      rw [heq]
      exact inSemigroupInt_add hj hdiff
    fin_cases i
    · have hc0 : c 0 = 0 := hnot 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hnot 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hnot 2 (by rw [inSemigroupInt_iff]; decide)
      change jacMat.mulVec c 0 = 0
      rw [jacMat_mulVec_zero, hc0, hc1, hc2]; ring
    · have hc0 : c 0 = 0 := hnot 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hnot 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hnot 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hnot 3 (by rw [inSemigroupInt_iff]; decide)
      change jacMat.mulVec c 1 = 0
      rw [jacMat_mulVec_one, hc0, hc1, hc2, hc3]; ring
    · have hc1 : c 1 = 0 := hnot 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hnot 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hnot 3 (by rw [inSemigroupInt_iff]; decide)
      change jacMat.mulVec c 2 = 0
      rw [jacMat_mulVec_two, hc1, hc2, hc3]; ring
    · have hc0 : c 0 = 0 := hnot 0 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hnot 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hnot 3 (by rw [inSemigroupInt_iff]; decide)
      change jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_three, hc0, hc2, hc3]; ring
    · have hc0 : c 0 = 0 := hnot 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hnot 1 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hnot 3 (by rw [inSemigroupInt_iff]; decide)
      change jacMat.mulVec c 4 = 0
      rw [jacMat_mulVec_four, hc0, hc1, hc3]; ring
  · change syzMat.mulVec (jacMat.mulVec c) = 0
    rw [Matrix.mulVec_mulVec, syz_mul_jac, Matrix.zero_mulVec]

private lemma finrank_T1_eq_zero_of_le (d : ℤ) (h : HomSub d ≤ JacSub d) :
    Module.finrank ℚ (T1Space d) = 0 := by
  have htop : (JacSub d).comap (HomSub d).subtype = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact h x.2
  have : Subsingleton (T1Space d) := by
    rw [T1Space, htop]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

private lemma homSub_eq_bot_of_lt_neg_ten (d : ℤ) (hd : d < -10) :
    HomSub d ≤ JacSub d := by
  intro v hv
  have hsyz := (syzMat_mulVec_iff v).mp hv.2
  have hv_zero : ∀ i : Fin 5, ¬ (genWeight i + d = 0 ∨ genWeight i + d = 5 ∨
      genWeight i + d = 6 ∨ genWeight i + d = 7 ∨ genWeight i + d = 8 ∨
      10 ≤ genWeight i + d) → v i = 0 := by
    intro i hi
    exact hv.1 i (by rw [inSemigroupInt_iff]; exact hi)
  have h01234 : v = 0 := by
    have hv0_or : d = -12 ∨ v 0 = 0 := by
      by_cases h : d = -12
      · exact Or.inl h
      · exact Or.inr (hv_zero 0 (by simp [genWeight]; omega))
    have hv1_or : d = -13 ∨ v 1 = 0 := by
      by_cases h : d = -13
      · exact Or.inl h
      · exact Or.inr (hv_zero 1 (by simp [genWeight]; omega))
    have hv2_or : d = -14 ∨ v 2 = 0 := by
      by_cases h : d = -14
      · exact Or.inl h
      · exact Or.inr (hv_zero 2 (by simp [genWeight]; omega))
    have hv3_or : d = -15 ∨ v 3 = 0 := by
      by_cases h : d = -15
      · exact Or.inl h
      · exact Or.inr (hv_zero 3 (by simp [genWeight]; omega))
    have hv4_or : d = -16 ∨ d = -11 ∨ v 4 = 0 := by
      by_cases h1 : d = -16
      · exact Or.inl h1
      · by_cases h2 : d = -11
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hv_zero 4 (by simp [genWeight]; omega)))
    have h0 : v 0 = 0 := by
      rcases hv0_or with rfl | h
      · rcases hv1_or with h1 | h1; · omega
        rcases hv2_or with h2 | h2; · omega
        linarith [hsyz.1]
      · exact h
    have h1 : v 1 = 0 := by
      rcases hv1_or with rfl | h
      · rcases hv2_or with h2 | h2; · omega
        linarith [hsyz.1]
      · exact h
    have h2 : v 2 = 0 := by linarith [hsyz.1]
    have h3 : v 3 = 0 := by
      rcases hv3_or with rfl | h
      · rcases hv4_or with h4 | h4 | h4
        · omega
        · omega
        · linarith [hsyz.2]
      · exact h
    have h4 : v 4 = 0 := by linarith [hsyz.2]
    ext i
    fin_cases i <;> assumption
  rw [h01234]
  exact Submodule.zero_mem _

private lemma homSub_le_jacSub_of_ge_neg_one (d : ℤ) (hd : -1 ≤ d) :
    HomSub d ≤ JacSub d := by
  intro v hv
  have hsyz := (syzMat_mulVec_iff v).mp hv.2
  by_cases h1 : d = 1
  · subst h1
    refine ⟨![(-v 0 + 2 * v 1 + 3 * v 3) / 8, (v 0 + 2 * v 1 + v 3) / 4,
              (-3 * v 0 + 6 * v 1 + v 3) / 8, 0], ?_, ?_⟩
    · intro j hj
      fin_cases j
      · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
      · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
      · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
      · rfl
    · ext i
      fin_cases i
      · change jacMat.mulVec _ 0 = v 0; rw [jacMat_mulVec_zero]; simp; ring
      · change jacMat.mulVec _ 1 = v 1; rw [jacMat_mulVec_one]; simp; ring
      · change jacMat.mulVec _ 2 = v 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
      · change jacMat.mulVec _ 3 = v 3; rw [jacMat_mulVec_three]; simp; ring
      · change jacMat.mulVec _ 4 = v 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
  · by_cases h2 : d = 2
    · subst h2
      refine ⟨![(v 0 - 2 * v 1 + 2 * v 3) / 7, (4 * v 0 - v 1 + v 3) / 7,
                0, (3 * v 0 - 6 * v 1 - v 3) / 7], ?_, ?_⟩
      · intro j hj
        fin_cases j
        · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
        · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
        · rfl
        · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v 0; rw [jacMat_mulVec_zero]; simp; ring
        · change jacMat.mulVec _ 1 = v 1; rw [jacMat_mulVec_one]; simp; ring
        · change jacMat.mulVec _ 2 = v 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 3 = v 3; rw [jacMat_mulVec_three]; simp; ring
        · change jacMat.mulVec _ 4 = v 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
    · by_cases h3 : d = 3
      · subst h3
        refine ⟨![(-2 * v 0 - v 1 + v 3) / 6, 0,
                  (-4 * v 0 + v 1 - v 3) / 6, (-2 * v 0 - 4 * v 1 - 2 * v 3) / 6], ?_, ?_⟩
        · intro j hj
          fin_cases j
          · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
          · rfl
          · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
          · exfalso; exact hj (by rw [inSemigroupInt_iff]; decide)
        · ext i
          fin_cases i
          · change jacMat.mulVec _ 0 = v 0; rw [jacMat_mulVec_zero]; simp; ring
          · change jacMat.mulVec _ 1 = v 1; rw [jacMat_mulVec_one]; simp; ring
          · change jacMat.mulVec _ 2 = v 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
          · change jacMat.mulVec _ 3 = v 3; rw [jacMat_mulVec_three]; simp; ring
          · change jacMat.mulVec _ 4 = v 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
      · refine ⟨![0, (2 * v 0 + v 1 - v 3) / 5,
                  (-v 0 + 2 * v 1 - 2 * v 3) / 5, (v 0 - 2 * v 1 - 3 * v 3) / 5], ?_, ?_⟩
        · intro j hj
          fin_cases j
          · rfl
          · exfalso; exact hj (by rw [inSemigroupInt_iff]; simp [varWeight]; omega)
          · exfalso; exact hj (by rw [inSemigroupInt_iff]; simp [varWeight]; omega)
          · exfalso; exact hj (by rw [inSemigroupInt_iff]; simp [varWeight]; omega)
        · ext i
          fin_cases i
          · change jacMat.mulVec _ 0 = v 0; rw [jacMat_mulVec_zero]; simp; ring
          · change jacMat.mulVec _ 1 = v 1; rw [jacMat_mulVec_one]; simp; ring
          · change jacMat.mulVec _ 2 = v 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
          · change jacMat.mulVec _ 3 = v 3; rw [jacMat_mulVec_three]; simp; ring
          · change jacMat.mulVec _ 4 = v 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]

private lemma finrank_T1_eq_of_linearMap (d : ℤ) (k : ℕ)
    (L : HomSub d →ₗ[ℚ] (Fin k → ℚ))
    (hker : LinearMap.ker L = (JacSub d).comap (HomSub d).subtype)
    (hsurj : Function.Surjective L) :
    Module.finrank ℚ (T1Space d) = k := by
  let e : T1Space d ≃ₗ[ℚ] (Fin k → ℚ) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_T1_neg10 : Module.finrank ℚ (T1Space (-10)) = 1 := by
  let L : HomSub (-10) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![v.1 3]
      map_add' := fun u v => by ext i; fin_cases i; rfl
      map_smul' := fun c v => by ext i; fin_cases i; rfl }
  refine finrank_T1_eq_of_linearMap (-10) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv0 : v.1 0 = 0 := v.2.1 0 (by rw [inSemigroupInt_iff]; decide)
    have hv1 : v.1 1 = 0 := v.2.1 1 (by rw [inSemigroupInt_iff]; decide)
    have hv2 : v.1 2 = 0 := v.2.1 2 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have hv3 : v.1 3 = 0 := congr_fun hL 0
      have hv4 : v.1 4 = 0 := by linarith [hsyz.2]
      have hvz : v.1 = 0 := by ext i; fin_cases i <;> assumption
      rw [hvz]
      exact Submodule.zero_mem _
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hc 3 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change v.1 3 = 0
      rw [← hcv]; change jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_three, hc0, hc2, hc3]; ring
  · intro a
    refine ⟨⟨![0, 0, 0, a 0, a 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; rfl

private lemma finrank_T1_neg9 : Module.finrank ℚ (T1Space (-9)) = 1 := by
  let L : HomSub (-9) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![v.1 3]
      map_add' := fun u v => by ext i; fin_cases i; rfl
      map_smul' := fun c v => by ext i; fin_cases i; rfl }
  refine finrank_T1_eq_of_linearMap (-9) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv0 : v.1 0 = 0 := v.2.1 0 (by rw [inSemigroupInt_iff]; decide)
    have hv1 : v.1 1 = 0 := v.2.1 1 (by rw [inSemigroupInt_iff]; decide)
    have hv2 : v.1 2 = 0 := by linarith [hsyz.1]
    constructor
    · intro hL
      have hv3 : v.1 3 = 0 := congr_fun hL 0
      have hv4 : v.1 4 = 0 := by linarith [hsyz.2]
      have hvz : v.1 = 0 := by ext i; fin_cases i <;> assumption
      rw [hvz]
      exact Submodule.zero_mem _
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hc 3 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change v.1 3 = 0
      rw [← hcv]; change jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_three, hc0, hc2, hc3]; ring
  · intro a
    refine ⟨⟨![0, 0, 0, a 0, a 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; rfl

private lemma finrank_T1_neg8 : Module.finrank ℚ (T1Space (-8)) = 1 := by
  let L : HomSub (-8) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![v.1 1 - v.1 3]
      map_add' := fun u v => by ext i; fin_cases i; simp; ring
      map_smul' := fun c v => by ext i; fin_cases i; simp; ring }
  refine finrank_T1_eq_of_linearMap (-8) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv0 : v.1 0 = 0 := v.2.1 0 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have h13 : v.1 1 - v.1 3 = 0 := congr_fun hL 0
      refine ⟨![0, 0, 0, -v.1 1], ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | rfl | (exfalso; exact hj (by rw [inSemigroupInt_iff]; decide))
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v.1 0; rw [jacMat_mulVec_zero]; simp [hv0]
        · change jacMat.mulVec _ 1 = v.1 1; rw [jacMat_mulVec_one]; simp
        · change jacMat.mulVec _ 2 = v.1 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 3 = v.1 3; rw [jacMat_mulVec_three]; simp; linarith
        · change jacMat.mulVec _ 4 = v.1 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hc 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change v.1 1 - v.1 3 = 0
      rw [← hcv]
      change jacMat.mulVec c 1 - jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_one, jacMat_mulVec_three, hc0, hc1, hc2]; ring
  · intro a
    refine ⟨⟨![0, a 0, a 0, 0, a 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; simp [L]

private lemma finrank_T1_neg7 : Module.finrank ℚ (T1Space (-7)) = 1 := by
  let L : HomSub (-7) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![v.1 0 + v.1 1]
      map_add' := fun u v => by ext i; fin_cases i; simp; ring
      map_smul' := fun c v => by ext i; fin_cases i; simp; ring }
  refine finrank_T1_eq_of_linearMap (-7) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv4 : v.1 4 = 0 := v.2.1 4 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have h01 : v.1 0 + v.1 1 = 0 := congr_fun hL 0
      refine ⟨![0, 0, v.1 1, 0], ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | rfl | (exfalso; exact hj (by rw [inSemigroupInt_iff]; decide))
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v.1 0; rw [jacMat_mulVec_zero]; simp; linarith
        · change jacMat.mulVec _ 1 = v.1 1; rw [jacMat_mulVec_one]; simp
        · change jacMat.mulVec _ 2 = v.1 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 3 = v.1 3; rw [jacMat_mulVec_three]; simp; linarith [hsyz.2]
        · change jacMat.mulVec _ 4 = v.1 4; rw [jacMat_mulVec_four]; simp [hv4]
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hc 1 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hc 3 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change v.1 0 + v.1 1 = 0
      rw [← hcv]
      change jacMat.mulVec c 0 + jacMat.mulVec c 1 = 0
      rw [jacMat_mulVec_zero, jacMat_mulVec_one, hc0, hc1, hc3]; ring
  · intro a
    refine ⟨⟨![a 0, 0, -a 0, 0, 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; simp [L]

private lemma finrank_T1_neg6 : Module.finrank ℚ (T1Space (-6)) = 1 := by
  let L : HomSub (-6) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![v.1 0 - 2 * v.1 1]
      map_add' := fun u v => by ext i; fin_cases i; simp; ring
      map_smul' := fun c v => by ext i; fin_cases i; simp; ring }
  refine finrank_T1_eq_of_linearMap (-6) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv3 : v.1 3 = 0 := v.2.1 3 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have h01 : v.1 0 - 2 * v.1 1 = 0 := congr_fun hL 0
      refine ⟨![0, v.1 1, 0, 0], ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | rfl | (exfalso; exact hj (by rw [inSemigroupInt_iff]; decide))
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v.1 0; rw [jacMat_mulVec_zero]; simp; linarith
        · change jacMat.mulVec _ 1 = v.1 1; rw [jacMat_mulVec_one]; simp
        · change jacMat.mulVec _ 2 = v.1 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 3 = v.1 3; rw [jacMat_mulVec_three]; simp [hv3]
        · change jacMat.mulVec _ 4 = v.1 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hc 3 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change v.1 0 - 2 * v.1 1 = 0
      rw [← hcv]
      change jacMat.mulVec c 0 - 2 * jacMat.mulVec c 1 = 0
      rw [jacMat_mulVec_zero, jacMat_mulVec_one, hc0, hc2, hc3]; ring
  · intro a
    refine ⟨⟨![a 0, 0, -a 0, 0, 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; simp [L]

private lemma finrank_T1_neg5 : Module.finrank ℚ (T1Space (-5)) = 1 := by
  let L : HomSub (-5) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![3 * v.1 0 + v.1 3]
      map_add' := fun u v => by ext i; fin_cases i; simp; ring
      map_smul' := fun c v => by ext i; fin_cases i; simp; ring }
  refine finrank_T1_eq_of_linearMap (-5) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv2 : v.1 2 = 0 := v.2.1 2 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have h03 : 3 * v.1 0 + v.1 3 = 0 := congr_fun hL 0
      refine ⟨![-v.1 0, 0, 0, 0], ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | rfl | (exfalso; exact hj (by rw [inSemigroupInt_iff]; decide))
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v.1 0; rw [jacMat_mulVec_zero]; simp
        · change jacMat.mulVec _ 1 = v.1 1; rw [jacMat_mulVec_one]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 2 = v.1 2; rw [jacMat_mulVec_two]; simp [hv2]
        · change jacMat.mulVec _ 3 = v.1 3; rw [jacMat_mulVec_three]; simp; linarith
        · change jacMat.mulVec _ 4 = v.1 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.1, hsyz.2]
    · rintro ⟨c, hc, hcv⟩
      have hc1 : c 1 = 0 := hc 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hc 3 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change 3 * v.1 0 + v.1 3 = 0
      rw [← hcv]
      change 3 * jacMat.mulVec c 0 + jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_zero, jacMat_mulVec_three, hc1, hc2, hc3]; ring
  · intro a
    refine ⟨⟨![0, 0, 0, a 0, a 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; simp [L]

private lemma finrank_T1_neg4 : Module.finrank ℚ (T1Space (-4)) = 2 := by
  let L : HomSub (-4) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v.1 0, v.1 3]
      map_add' := fun u v => by ext i; fin_cases i <;> rfl
      map_smul' := fun c v => by ext i; fin_cases i <;> rfl }
  refine finrank_T1_eq_of_linearMap (-4) 2 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv1 : v.1 1 = 0 := v.2.1 1 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have hv0 : v.1 0 = 0 := congr_fun hL 0
      have hv3 : v.1 3 = 0 := congr_fun hL 1
      have hv2 : v.1 2 = 0 := by linarith [hsyz.1]
      have hv4 : v.1 4 = 0 := by linarith [hsyz.2]
      have hvz : v.1 = 0 := by ext i; fin_cases i <;> assumption
      rw [hvz]
      exact Submodule.zero_mem _
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hc 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      have hc3 : c 3 = 0 := hc 3 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      · change v.1 0 = 0
        rw [← hcv]; change jacMat.mulVec c 0 = 0
        rw [jacMat_mulVec_zero, hc0, hc1, hc2]; ring
      · change v.1 3 = 0
        rw [← hcv]; change jacMat.mulVec c 3 = 0
        rw [jacMat_mulVec_three, hc0, hc2, hc3]; ring
  · intro a
    refine ⟨⟨![a 0, 0, -a 0, a 1, a 1], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i <;> rfl

private lemma finrank_T1_neg3 : Module.finrank ℚ (T1Space (-3)) = 1 := by
  let L : HomSub (-3) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![v.1 1 - v.1 3]
      map_add' := fun u v => by ext i; fin_cases i; simp; ring
      map_smul' := fun c v => by ext i; fin_cases i; simp; ring }
  refine finrank_T1_eq_of_linearMap (-3) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    have hv0 : v.1 0 = 0 := v.2.1 0 (by rw [inSemigroupInt_iff]; decide)
    constructor
    · intro hL
      have h13 : v.1 1 - v.1 3 = 0 := congr_fun hL 0
      refine ⟨![0, 0, 0, -v.1 1], ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | rfl | (exfalso; exact hj (by rw [inSemigroupInt_iff]; decide))
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v.1 0; rw [jacMat_mulVec_zero]; simp [hv0]
        · change jacMat.mulVec _ 1 = v.1 1; rw [jacMat_mulVec_one]; simp
        · change jacMat.mulVec _ 2 = v.1 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 3 = v.1 3; rw [jacMat_mulVec_three]; simp; linarith
        · change jacMat.mulVec _ 4 = v.1 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hc 1 (by rw [inSemigroupInt_iff]; decide)
      have hc2 : c 2 = 0 := hc 2 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change v.1 1 - v.1 3 = 0
      rw [← hcv]
      change jacMat.mulVec c 1 - jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_one, jacMat_mulVec_three, hc0, hc1, hc2]; ring
  · intro a
    refine ⟨⟨![0, a 0, a 0, 0, a 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> first | rfl | (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; simp [L]

private lemma finrank_T1_neg2 : Module.finrank ℚ (T1Space (-2)) = 1 := by
  let L : HomSub (-2) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v => ![2 * v.1 0 + v.1 1 - v.1 3]
      map_add' := fun u v => by ext i; fin_cases i; simp; ring
      map_smul' := fun c v => by ext i; fin_cases i; simp; ring }
  refine finrank_T1_eq_of_linearMap (-2) 1 L ?_ ?_
  · ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hsyz := (syzMat_mulVec_iff v.1).mp v.2.2
    constructor
    · intro hL
      have h013 : 2 * v.1 0 + v.1 1 - v.1 3 = 0 := congr_fun hL 0
      refine ⟨![0, 0, -v.1 0, -v.1 0 - v.1 1], ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | rfl | (exfalso; exact hj (by rw [inSemigroupInt_iff]; decide))
      · ext i
        fin_cases i
        · change jacMat.mulVec _ 0 = v.1 0; rw [jacMat_mulVec_zero]; simp
        · change jacMat.mulVec _ 1 = v.1 1; rw [jacMat_mulVec_one]; simp
        · change jacMat.mulVec _ 2 = v.1 2; rw [jacMat_mulVec_two]; simp; linarith [hsyz.1]
        · change jacMat.mulVec _ 3 = v.1 3; rw [jacMat_mulVec_three]; simp; linarith
        · change jacMat.mulVec _ 4 = v.1 4; rw [jacMat_mulVec_four]; simp; linarith [hsyz.2]
    · rintro ⟨c, hc, hcv⟩
      have hc0 : c 0 = 0 := hc 0 (by rw [inSemigroupInt_iff]; decide)
      have hc1 : c 1 = 0 := hc 1 (by rw [inSemigroupInt_iff]; decide)
      ext i; fin_cases i
      change 2 * v.1 0 + v.1 1 - v.1 3 = 0
      rw [← hcv]
      change 2 * jacMat.mulVec c 0 + jacMat.mulVec c 1 - jacMat.mulVec c 3 = 0
      rw [jacMat_mulVec_zero, jacMat_mulVec_one, jacMat_mulVec_three, hc0, hc1]; ring
  · intro a
    refine ⟨⟨![0, a 0, a 0, 0, a 0], ?_, ?_⟩, ?_⟩
    · intro i hi
      fin_cases i <;> (exfalso; exact hi (by rw [inSemigroupInt_iff]; decide))
    · rw [syzMat_mulVec_iff]; simp
    · ext i; fin_cases i; simp [L]

private lemma sum_finrank_T1 :
    ∑ k ∈ Finset.range 9, Module.finrank ℚ (T1Space ((k : ℤ) - 10)) = 10 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show ((0 : ℕ) : ℤ) - 10 = -10 by decide,
      show ((1 : ℕ) : ℤ) - 10 = -9 by decide,
      show ((2 : ℕ) : ℤ) - 10 = -8 by decide,
      show ((3 : ℕ) : ℤ) - 10 = -7 by decide,
      show ((4 : ℕ) : ℤ) - 10 = -6 by decide,
      show ((5 : ℕ) : ℤ) - 10 = -5 by decide,
      show ((6 : ℕ) : ℤ) - 10 = -4 by decide,
      show ((7 : ℕ) : ℤ) - 10 = -3 by decide,
      show ((8 : ℕ) : ℤ) - 10 = -2 by decide,
      finrank_T1_neg10, finrank_T1_neg9, finrank_T1_neg8, finrank_T1_neg7,
      finrank_T1_neg6, finrank_T1_neg5, finrank_T1_neg4, finrank_T1_neg3, finrank_T1_neg2]

end OMA.P_mo_323921

theorem OMA.solution : type_of% @OMA.S_mo_323921.main := by
  refine ⟨⟨OMA.P_mo_323921.inSemigroup_iff, ?_, ?_⟩, ⟨?_, ?_, OMA.P_mo_323921.syz_mul_jac⟩,
    ⟨?_, OMA.P_mo_323921.jacSub_le_homSub, ?_, OMA.P_mo_323921.sum_finrank_T1⟩, ?_⟩
  · intro n hn
    rw [OMA.P_mo_323921.inSemigroup_iff, OMA.P_mo_323921.inSemigroup_iff]
    omega
  · refine ⟨{1, 2, 3, 4, 9}, by decide, ?_⟩
    intro n
    rw [OMA.P_mo_323921.inSemigroup_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · funext i j
    change beMatrix j i = -(beMatrix i j)
    fin_cases i <;> fin_cases j <;> simp [beMatrix]
  · funext i
    fin_cases i <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, beMatrix, curveGens]; ring)
  · refine ⟨{0, 2, 3, 4, 5}, by decide, ?_⟩
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) h
      · have := h 0; rw [OMA.P_mo_323921.inSemigroup_iff] at this; omega
      · have := h 3; rw [OMA.P_mo_323921.inSemigroup_iff] at this; omega
      · have := h 2; rw [OMA.P_mo_323921.inSemigroup_iff] at this; omega
      · have := h 1; rw [OMA.P_mo_323921.inSemigroup_iff] at this; omega
      · have := h 0; rw [OMA.P_mo_323921.inSemigroup_iff] at this; omega
    · intro hk
      by_contra hnot
      apply hk
      intro j
      rw [OMA.P_mo_323921.inSemigroup_iff]
      have hj := j.isLt
      omega
  · intro d hd
    rcases hd with hlt | hge
    · exact OMA.P_mo_323921.finrank_T1_eq_zero_of_le d
        (OMA.P_mo_323921.homSub_eq_bot_of_lt_neg_ten d hlt)
    · exact OMA.P_mo_323921.finrank_T1_eq_zero_of_le d
        (OMA.P_mo_323921.homSub_le_jacSub_of_ge_neg_one d hge)
  · intro degN degTP4 degTC lenQ g hg hTC hlen hrel
    rw [OMA.P_mo_323921.sum_finrank_T1] at hlen
    omega
