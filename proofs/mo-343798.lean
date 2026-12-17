import OMAStatements.S_mo_343798
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Proof of MathOverflow 343798: Archimedean L-Factors for GSp(4)
-/

namespace OMA.S_mo_343798

private lemma J4_transpose : J4.transpose = -J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4]

private lemma J4_mul_J4 : J4 * J4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma isGSp4_J4 : isGSp4 J4 1 := by
  unfold isGSp4
  rw [J4_transpose, neg_mul, J4_mul_J4, neg_neg, one_mul, one_smul]

private lemma isGSp4_gsp4Diag (t₁ t₂ ν : ℂ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    isGSp4 (gsp4Diag t₁ t₂ ν) ν := by
  unfold isGSp4 gsp4Diag
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, Matrix.mul_apply, Fin.sum_univ_four]
  · field_simp [ht₁]
  · field_simp [ht₂]
  · field_simp [ht₁]
  · field_simp [ht₂]

private lemma stdBasisVec_mem (k : Fin 5) : stdBasisVec k ∈ stdSpace := by
  fin_cases k <;>
    refine ⟨?_, ?_⟩ <;>
    (try (ext i j; fin_cases i <;> fin_cases j <;> simp [stdBasisVec])) <;>
    simp [J4, stdBasisVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]

private noncomputable def stdToFin5 : stdSpace →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun X := ![X.1 0 2, X.1 0 1, X.1 2 3, X.1 0 3, X.1 1 2]
  map_add' X Y := by
    ext k
    fin_cases k <;> simp
  map_smul' c X := by
    ext k
    fin_cases k <;> simp

private noncomputable def fin5ToStd : (Fin 5 → ℂ) →ₗ[ℂ] stdSpace where
  toFun v :=
    ⟨v 0 • stdBasisVec 0 + v 1 • stdBasisVec 1 + v 2 • stdBasisVec 2 +
      v 3 • stdBasisVec 3 + v 4 • stdBasisVec 4,
      by
        refine stdSpace.add_mem (stdSpace.add_mem (stdSpace.add_mem (stdSpace.add_mem ?_ ?_) ?_) ?_) ?_
        · exact stdSpace.smul_mem _ (stdBasisVec_mem 0)
        · exact stdSpace.smul_mem _ (stdBasisVec_mem 1)
        · exact stdSpace.smul_mem _ (stdBasisVec_mem 2)
        · exact stdSpace.smul_mem _ (stdBasisVec_mem 3)
        · exact stdSpace.smul_mem _ (stdBasisVec_mem 4)⟩
  map_add' v w := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, add_smul]
    abel
  map_smul' c v := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]
    rfl

private noncomputable def stdEquivFin5 : stdSpace ≃ₗ[ℂ] (Fin 5 → ℂ) :=
  LinearEquiv.ofLinearMap stdToFin5 fin5ToStd
    (by
      ext v k
      fin_cases k <;>
        simp [stdToFin5, fin5ToStd, stdBasisVec])
    (by
      ext X i j
      have hskew : ∀ a b : Fin 4, X.1 b a = -X.1 a b := by
        intro a b
        have h := congr_fun (congr_fun X.2.1 a) b
        simpa [Matrix.transpose_apply] using h
      have hdiag : ∀ a : Fin 4, X.1 a a = 0 := by
        intro a
        have h := hskew a a
        have h2 : X.1 a a + X.1 a a = 0 := by
          calc X.1 a a + X.1 a a = X.1 a a + -X.1 a a := by rw [← h]
            _ = 0 := add_neg_cancel _
        have hmul : (2 : ℂ) * X.1 a a = 0 := by
          rw [two_mul]
          exact h2
        exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
      have htr : X.1 2 0 + X.1 3 1 - X.1 0 2 - X.1 1 3 = 0 := by
        have h := X.2.2
        simp [J4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four] at h
        linear_combination h
      have h13 : X.1 1 3 = -X.1 0 2 := by
        have h20 : X.1 2 0 = -X.1 0 2 := hskew 0 2
        have h31 : X.1 3 1 = -X.1 1 3 := hskew 1 3
        rw [h20, h31] at htr
        linear_combination -(1 / 2 : ℂ) * htr
      fin_cases i <;> fin_cases j <;>
        simp [stdToFin5, fin5ToStd, stdBasisVec]
      · exact (hdiag 0).symm
      · exact (hskew 0 1).symm
      · exact (hdiag 1).symm
      · exact h13.symm
      · exact (hskew 0 2).symm
      · exact (hskew 1 2).symm
      · exact (hdiag 2).symm
      · exact (hskew 0 3).symm
      · rw [hskew 1 3, h13, neg_neg]
      · exact (hskew 2 3).symm
      · exact (hdiag 3).symm)

private lemma finrank_stdSpace : Module.finrank ℂ stdSpace = 5 := by
  rw [stdEquivFin5.finrank_eq, Module.finrank_fin_fun]

private lemma stdAction_mem (g : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂ)
    (hg : isGSp4 g ν) (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : X ∈ stdSpace) :
    stdAction g ν X ∈ stdSpace := by
  rcases hX with ⟨hX1, hX2⟩
  refine ⟨?_, ?_⟩
  · unfold stdAction
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX1, neg_mul, mul_neg, smul_neg, Matrix.mul_assoc]
  · unfold stdAction
    rw [Matrix.mul_smul, Matrix.trace_smul]
    have hcyc : Matrix.trace (J4 * (g * X * g.transpose)) =
        Matrix.trace (g.transpose * J4 * g * X) := by
      rw [Matrix.mul_assoc g X g.transpose, ← Matrix.mul_assoc J4 g (X * g.transpose),
        ← Matrix.mul_assoc (J4 * g) X g.transpose, Matrix.trace_mul_comm (J4 * g * X) g.transpose,
        ← Matrix.mul_assoc g.transpose (J4 * g) X, ← Matrix.mul_assoc g.transpose J4 g]
    rw [hcyc, hg, Matrix.smul_mul, Matrix.trace_smul, hX2, smul_zero, smul_zero]

private lemma stdAction_gsp4Diag (t₁ t₂ ν : ℂ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hν : ν ≠ 0) :
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 0) = stdBasisVec 0 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 1) = (ν⁻¹ * t₁ * t₂) • stdBasisVec 1 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 2) = (ν * t₁⁻¹ * t₂⁻¹) • stdBasisVec 2 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 3) = (t₁ * t₂⁻¹) • stdBasisVec 3 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 4) = (t₁⁻¹ * t₂) • stdBasisVec 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]
    · field_simp [ht₁, hν]
    · field_simp [ht₂, hν]
    · field_simp [ht₁, hν]
    · field_simp [ht₂, hν]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]
    · field_simp [ht₁, ht₂, hν]
    · field_simp [ht₁, ht₂, hν]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]
    · field_simp [ht₂, hν]
    · field_simp [ht₂, hν]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]
    · field_simp [ht₁, hν]
    · field_simp [ht₁, hν]

private lemma stdAction_J4_0 : stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 := by
  unfold stdAction
  rw [inv_one, one_smul, J4_transpose, mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

private lemma stdAction_J4_1 : stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 := by
  unfold stdAction
  rw [inv_one, one_smul, J4_transpose, mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

private lemma stdAction_J4_2 : stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 := by
  unfold stdAction
  rw [inv_one, one_smul, J4_transpose, mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

private lemma stdAction_J4_3 : stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 := by
  unfold stdAction
  rw [inv_one, one_smul, J4_transpose, mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

private lemma stdAction_J4_4 : stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3 := by
  unfold stdAction
  rw [inv_one, one_smul, J4_transpose, mul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

private lemma stdAction_J4 :
    stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 ∧
    stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 ∧
    stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 ∧
    stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 ∧
    stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3 :=
  ⟨stdAction_J4_0, stdAction_J4_1, stdAction_J4_2, stdAction_J4_3, stdAction_J4_4⟩

private lemma gammaC_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz) ?_
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp only [Complex.add_re, Complex.one_re]
  linarith

private lemma lFactors_properties (k₁ k₂ : ℕ) (hk₂ : 2 ≤ k₂) (hk : k₂ ≤ k₁) :
    (∀ s : ℂ, spinLFactor k₁ k₂ s =
      Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2) *
      Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2 + 1) *
      (Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2) *
       Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2 + 1))) ∧
    (∀ s : ℂ, stdLFactor k₁ k₂ s =
      Complex.Gammaℝ s *
      (Complex.Gammaℝ (s + (k₁ : ℂ) - 1) * Complex.Gammaℝ (s + (k₁ : ℂ) - 1 + 1)) *
      (Complex.Gammaℝ (s + (k₂ : ℂ) - 2) * Complex.Gammaℝ (s + (k₂ : ℂ) - 2 + 1))) ∧
    Differentiable ℂ (fun s => (spinLFactor k₁ k₂ s)⁻¹) ∧
    Differentiable ℂ (fun s => (stdLFactor k₁ k₂ s)⁻¹) ∧
    (∀ s : ℂ, 0 < s.re → spinLFactor k₁ k₂ s ≠ 0 ∧ stdLFactor k₁ k₂ s ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    unfold spinLFactor
    rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℝ_mul_Gammaℝ_add_one]
  · intro s
    unfold stdLFactor
    rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℝ_mul_Gammaℝ_add_one]
  · have h1 : Differentiable ℂ (fun s : ℂ =>
        (Complex.Gammaℂ (s + ((k₁ + k₂ : ℂ) - 3) / 2))⁻¹) :=
      Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add (differentiable_const _))
    have h2 : Differentiable ℂ (fun s : ℂ =>
        (Complex.Gammaℂ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2))⁻¹) :=
      Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add (differentiable_const _))
    have heq : (fun s => (spinLFactor k₁ k₂ s)⁻¹) =
        (fun s => (Complex.Gammaℂ (s + ((k₁ + k₂ : ℂ) - 3) / 2))⁻¹ *
          (Complex.Gammaℂ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2))⁻¹) := by
      ext s
      unfold spinLFactor
      rw [mul_inv]
    rw [heq]
    exact h1.mul h2
  · have h0 : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) :=
      Complex.differentiable_Gammaℝ_inv
    have h1 : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ (s + (k₁ : ℂ) - 1))⁻¹) :=
      Complex.differentiable_Gammaℂ_inv.comp
        ((differentiable_id.add (differentiable_const _)).sub (differentiable_const _))
    have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ (s + (k₂ : ℂ) - 2))⁻¹) :=
      Complex.differentiable_Gammaℂ_inv.comp
        ((differentiable_id.add (differentiable_const _)).sub (differentiable_const _))
    have heq : (fun s => (stdLFactor k₁ k₂ s)⁻¹) =
        (fun s => ((Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℂ (s + (k₁ : ℂ) - 1))⁻¹) *
          (Complex.Gammaℂ (s + (k₂ : ℂ) - 2))⁻¹) := by
      ext s
      unfold stdLFactor
      rw [mul_inv, mul_inv]
    rw [heq]
    exact (h0.mul h1).mul h2
  · intro s hs
    have hk₂' : (2 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
    have hk' : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk
    refine ⟨?_, ?_⟩
    · unfold spinLFactor
      refine mul_ne_zero (gammaC_ne_zero_of_re_pos ?_) (gammaC_ne_zero_of_re_pos ?_)
      · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
          Complex.re_ofNat]
        linarith
      · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
          Complex.one_re]
        linarith
    · unfold stdLFactor
      refine mul_ne_zero (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (gammaC_ne_zero_of_re_pos ?_)) (gammaC_ne_zero_of_re_pos ?_)
      · simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith
      · simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
        linarith

end OMA.S_mo_343798

theorem OMA.solution : type_of% @OMA.S_mo_343798.main :=
  ⟨OMA.S_mo_343798.J4_transpose, OMA.S_mo_343798.J4_mul_J4, OMA.S_mo_343798.isGSp4_J4,
    OMA.S_mo_343798.isGSp4_gsp4Diag, OMA.S_mo_343798.finrank_stdSpace,
    OMA.S_mo_343798.stdAction_mem, OMA.S_mo_343798.stdBasisVec_mem,
    OMA.S_mo_343798.stdAction_gsp4Diag, OMA.S_mo_343798.stdAction_J4,
    OMA.S_mo_343798.lFactors_properties⟩
