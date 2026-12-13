import OMAStatements.S_mo_296890
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_296890

private lemma det_fin_four {F : Type*} [CommRing F] (M : Matrix (Fin 4) (Fin 4) F) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove]
  ring

private lemma part1_pfaffian (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F]
    (Ω : Matrix (Fin 4) (Fin 4) F) (hΩ : Ω.transpose = -Ω) :
    let pf : Matrix (Fin 4) (Fin 4) F → F := fun M =>
      M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2
    Ω.det = (pf Ω) ^ 2 ∧
    ∀ (Q : Matrix (Fin 4) (Fin 4) F), pf (Q.transpose * Ω * Q) = Q.det * pf Ω := by
  intro pf
  have hskew : ∀ i j : Fin 4, Ω j i = -Ω i j := fun i j => by
    have h := congr_fun (congr_fun hΩ i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ i : Fin 4, Ω i i = 0 := fun i => by
    have h := hskew i i
    linarith
  have h00 : Ω 0 0 = 0 := hdiag 0
  have h11 : Ω 1 1 = 0 := hdiag 1
  have h22 : Ω 2 2 = 0 := hdiag 2
  have h33 : Ω 3 3 = 0 := hdiag 3
  have h10 : Ω 1 0 = -Ω 0 1 := hskew 0 1
  have h20 : Ω 2 0 = -Ω 0 2 := hskew 0 2
  have h30 : Ω 3 0 = -Ω 0 3 := hskew 0 3
  have h21 : Ω 2 1 = -Ω 1 2 := hskew 1 2
  have h31 : Ω 3 1 = -Ω 1 3 := hskew 1 3
  have h32 : Ω 3 2 = -Ω 2 3 := hskew 2 3
  constructor
  · rw [det_fin_four]
    simp only [pf, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
    ring
  · intro Q
    rw [det_fin_four]
    simp only [pf, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
    ring

private lemma part2_gauss_bonnet (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F] :
    (∀ (wPos wNeg rho s : F), 0 ≤ wPos → 0 ≤ wNeg →
        let rSq : F := wPos + wNeg + 2 * rho + s ^ 2 / 6
        let ricSq : F := rho + s ^ 2 / 4
        let gb : F := rSq - 4 * ricSq + s ^ 2
        gb = wPos + wNeg - 2 * rho + s ^ 2 / 6 ∧
        (rho = 0 →
          0 ≤ gb ∧
          (gb = 0 ↔ wPos = 0 ∧ wNeg = 0 ∧ s = 0) ∧
          |wPos - wNeg| ≤ gb ∧
          (|wPos - wNeg| = gb ↔ s = 0 ∧ (wPos = 0 ∨ wNeg = 0)))) ∧
     (∃ (wPos wNeg rho s : F),
        0 ≤ wPos ∧ 0 ≤ wNeg ∧ 0 < rho ∧ s ≠ 0 ∧
        (wPos + wNeg + 2 * rho + s ^ 2 / 6) - 4 * (rho + s ^ 2 / 4) + s ^ 2 = 0) ∧
     (∀ c : F, 0 < c →
        ∃ (wPos wNeg rho s : F),
          0 ≤ wPos ∧ 0 ≤ wNeg ∧ 0 < rho ∧
          (wPos + wNeg + 2 * rho + s ^ 2 / 6) - 4 * (rho + s ^ 2 / 4) + s ^ 2 = c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro wPos wNeg rho s hwP hwN rSq ricSq gb
    have hgb : gb = wPos + wNeg - 2 * rho + s ^ 2 / 6 := by
      simp only [gb, rSq, ricSq]
      ring
    refine ⟨hgb, fun hrho => ?_⟩
    have hgb0 : gb = wPos + wNeg + s ^ 2 / 6 := by
      rw [hgb, hrho]; ring
    have hs2 : 0 ≤ s ^ 2 / 6 := by
      have : 0 ≤ s ^ 2 := sq_nonneg s
      linarith
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · constructor
      · intro h0
        have hwP0 : wPos = 0 := by linarith
        have hwN0 : wNeg = 0 := by linarith
        have hs20 : s ^ 2 = 0 := by linarith
        exact ⟨hwP0, hwN0, sq_eq_zero_iff.mp hs20⟩
      · rintro ⟨rfl, rfl, rfl⟩
        rw [hgb0]; ring
    · rw [abs_le]
      constructor <;> linarith
    · constructor
      · intro heq
        rcases le_total wNeg wPos with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at heq
          have hwN0 : wNeg = 0 := by linarith
          have hs20 : s ^ 2 = 0 := by linarith
          exact ⟨sq_eq_zero_iff.mp hs20, Or.inr hwN0⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at heq
          have hwP0 : wPos = 0 := by linarith
          have hs20 : s ^ 2 = 0 := by linarith
          exact ⟨sq_eq_zero_iff.mp hs20, Or.inl hwP0⟩
      · rintro ⟨rfl, rfl | rfl⟩
        · rw [hgb0, zero_sub, abs_neg, abs_of_nonneg hwN]; ring
        · rw [hgb0, sub_zero, abs_of_nonneg hwP]; ring
  · -- Non-flat, non-Einstein vanishing Pfaffian: S²(1) × ℝ²
    refine ⟨2 / 3, 2 / 3, 1, 2, by norm_num, by norm_num, zero_lt_one, by norm_num, by ring⟩
  · -- Arbitrary positive constant Pfaffian with ρ > 0 (non-Einstein)
    intro c hc
    refine ⟨c + 2, 0, 1, 0, by linarith, le_rfl, zero_lt_one, by ring⟩

private lemma part3_chern_bmy (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F]
    (n : ℕ) (κ : Fin n → F) :
    let c₁ : F := ∑ i : Fin n, κ i
    let c₂ : F := (c₁ ^ 2 - ∑ i : Fin n, (κ i) ^ 2) / 2
    2 * (((n : F) - 1) * c₁ ^ 2 - 2 * (n : F) * c₂) =
      ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 ∧
    2 * (n : F) * c₂ ≤ ((n : F) - 1) * c₁ ^ 2 ∧
    (2 * (n : F) * c₂ = ((n : F) - 1) * c₁ ^ 2 ↔ ∀ i j : Fin n, κ i = κ j) := by
  intro c₁ c₂
  have hsum_id : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 =
      2 * (n : F) * (∑ i : Fin n, (κ i) ^ 2) - 2 * c₁ ^ 2 := by
    have hexp : ∀ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 =
        (n : F) * (κ i) ^ 2 - 2 * (κ i * c₁) + ∑ j : Fin n, (κ j) ^ 2 := by
      intro i
      have h1 : ∀ j : Fin n, (κ i - κ j) ^ 2 = (κ i) ^ 2 - (2 * κ i) * κ j + (κ j) ^ 2 := by
        intro j; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp only [c₁]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [c₁]
    ring
  have hid : 2 * (((n : F) - 1) * c₁ ^ 2 - 2 * (n : F) * c₂) =
      ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 := by
    rw [hsum_id]
    simp only [c₂]
    ring
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨hid, by linarith, ?_⟩
  constructor
  · intro heq i j
    have hzero : ∑ a : Fin n, ∑ b : Fin n, (κ a - κ b) ^ 2 = 0 := by linarith
    have hi : ∑ b : Fin n, (κ i - κ b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp hzero i (Finset.mem_univ i)
    have hij : (κ i - κ j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro hall
    have hzero : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hall i j, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    linarith

private lemma part4_volume_independence (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F] :
    (∀ (rSq ricSq s : F),
        -3 * rSq + 8 * ricSq + 5 * s ^ 2 =
          -3 * (rSq - 4 * ricSq + s ^ 2) - 4 * ricSq + 8 * s ^ 2) ∧
     (∃ (rSq ricSq s : F),
        rSq - 4 * ricSq + s ^ 2 = 0 ∧ -3 * rSq + 8 * ricSq + 5 * s ^ 2 ≠ 0) := by
  refine ⟨fun rSq ricSq s => by ring, ⟨4, 2, 2, by ring, by norm_num⟩⟩

end OMA.S_mo_296890

theorem OMA.solution : type_of% @OMA.S_mo_296890.main :=
  fun F _ _ _ =>
    ⟨OMA.S_mo_296890.part1_pfaffian F,
     OMA.S_mo_296890.part2_gauss_bonnet F,
     OMA.S_mo_296890.part3_chern_bmy F,
     OMA.S_mo_296890.part4_volume_independence F⟩
