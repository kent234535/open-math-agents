import OMAStatements.S_mo_121477

/-!
# Proof for MathOverflow 121477

We prove both statements for a positive definite real `2 × 2` matrix `H`:
1. A matrix `A` maps the unit disk `ellipse 1 = {x | x ⬝ᵥ x ≤ 1}` into `ellipse H` iff
   `(A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ x` for all `x : Fin 2 → ℝ` (by homogeneity via
   rescaling nonzero `x` by `(√(x ⬝ᵥ x))⁻¹`), which is equivalent to `(1 - Aᵀ * H * A).PosSemidef`.
2. Explicitly factoring `H = Cᵀ * C` with upper-triangular `2 × 2` Cholesky factor
   `C = !![√(H 0 0), H 0 1 / √(H 0 0); 0, √(H.det / H 0 0)]` gives `C.det = √(H.det) > 0`
   and `ellipse H = (Matrix.toLin' C) ⁻¹' ellipse 1`, so `addHaar_preimage_linearMap`
   yields `volume (ellipse H) = ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1)`.
-/

open Matrix MeasureTheory
open scoped Matrix

namespace OMA.S_mo_121477_Proof

private lemma mulVec_quad_eq {H A : Matrix (Fin 2) (Fin 2) ℝ} (x : Fin 2 → ℝ) :
    (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x) := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

end OMA.S_mo_121477_Proof

open Matrix MeasureTheory in
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  have hH_pd := Matrix.posDef_iff_dotProduct_mulVec.mp hH
  have hHT : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH_pd.1
  have h01 : H 1 0 = H 0 1 := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hHT
  refine ⟨?_, ?_⟩
  · intro A
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hHerm : (1 - Aᵀ * H * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hHT, Matrix.mul_assoc]
    constructor
    · rintro hsub
      refine ⟨hHerm, fun x => ?_⟩
      change 0 ≤ x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        ← OMA.S_mo_121477_Proof.mulVec_quad_eq]
      by_cases hx : x = 0
      · subst hx; simp
      · have hx2 : 0 < x ⬝ᵥ x := by
          have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
            by_contra h
            push Not at h
            exact hx (by ext i; fin_cases i <;> simp [h])
          simp only [dotProduct, Fin.sum_univ_two]
          rcases hne with h0 | h1
          · have : 0 < x 0 * x 0 := mul_self_pos.mpr h0
            nlinarith [mul_self_nonneg (x 1)]
          · have : 0 < x 1 * x 1 := mul_self_pos.mpr h1
            nlinarith [mul_self_nonneg (x 0)]
        let r : ℝ := Real.sqrt (x ⬝ᵥ x)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hx2
        have hr_sq : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hx2.le
        let y : Fin 2 → ℝ := r⁻¹ • x
        have hy_mem : y ∈ OMA.S_mo_121477.ellipse 1 := by
          show y ⬝ᵥ (1 *ᵥ y) ≤ 1
          rw [Matrix.one_mulVec]
          simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hcalc : r⁻¹ * (r⁻¹ * (x ⬝ᵥ x)) = 1 := by
            rw [← hr_sq]
            field_simp [hr_pos.ne']
          rw [hcalc]
        have hAy : A *ᵥ y ∈ OMA.S_mo_121477.ellipse H := hsub ⟨y, hy_mem, rfl⟩
        have hAy' : (A *ᵥ y) ⬝ᵥ (H *ᵥ (A *ᵥ y)) ≤ 1 := hAy
        simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hAy'
        have hbound : (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ r * r := by
          have h1 : r * (r * (r⁻¹ * (r⁻¹ * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)))))) ≤ r * (r * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAy' hr_pos.le) hr_pos.le
          have h2 : r * (r * (r⁻¹ * (r⁻¹ * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)))))) =
              (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
            field_simp [hr_pos.ne']
          linarith
        linarith
    · rintro ⟨_, hpos⟩ y ⟨x, hx, rfl⟩
      have hx' : x ⬝ᵥ x ≤ 1 := by simpa [OMA.S_mo_121477.ellipse, Matrix.one_mulVec] using hx
      have hpx := hpos x
      change 0 ≤ x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) at hpx
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        ← OMA.S_mo_121477_Proof.mulVec_quad_eq] at hpx
      change (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ 1
      linarith
  · have ha_pos : 0 < H 0 0 := by
      have he0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
        intro h
        have := congrFun h 0
        norm_num at this
      have hdot := hH_pd.2 he0
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using hdot
    have hdet_pos : 0 < H.det := hH.det_pos
    have hdet_eq : H.det = H 0 0 * H 1 1 - H 0 1 * H 0 1 := by
      rw [Matrix.det_fin_two, h01]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.sqrt (H 0 0), H 0 1 / Real.sqrt (H 0 0);
        0, Real.sqrt (H.det / H 0 0)]
    have hCC : Cᵀ * C = H := by
      have hsq : Real.sqrt (H 0 0) ≠ 0 := Real.sqrt_ne_zero'.mpr ha_pos
      have hsq1 : Real.sqrt (H 0 0) * Real.sqrt (H 0 0) = H 0 0 := Real.mul_self_sqrt ha_pos.le
      have hsq2 : Real.sqrt (H.det / H 0 0) * Real.sqrt (H.det / H 0 0) = H.det / H 0 0 :=
        Real.mul_self_sqrt (div_nonneg hdet_pos.le ha_pos.le)
      have hi : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by omega
      ext i j
      rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
      · simp [C, Matrix.mul_apply, Fin.sum_univ_two, hsq1]
      · simp [C, Matrix.mul_apply, Fin.sum_univ_two]
        rw [mul_div_cancel₀ _ hsq]
      · simp [C, Matrix.mul_apply, Fin.sum_univ_two, h01]
        rw [div_mul_cancel₀ _ hsq]
      · simp [C, Matrix.mul_apply, Fin.sum_univ_two]
        rw [div_mul_div_comm, hsq1, hsq2, hdet_eq]
        field_simp [ha_pos.ne']
        ring
    have hCdet : C.det = Real.sqrt H.det := by
      rw [Matrix.det_fin_two]
      simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, sub_zero]
      rw [← Real.sqrt_mul ha_pos.le, mul_div_cancel₀ _ ha_pos.ne']
    have hpre : OMA.S_mo_121477.ellipse H = ⇑(Matrix.toLin' C) ⁻¹' OMA.S_mo_121477.ellipse 1 := by
      ext x
      simp only [Set.mem_preimage, OMA.S_mo_121477.ellipse, Set.mem_ofPred_eq,
        Matrix.toLin'_apply, Matrix.one_mulVec]
      nth_rw 1 [← hCC]
      rw [← Matrix.mul_one Cᵀ]
      rw [← OMA.S_mo_121477_Proof.mulVec_quad_eq]
      simp [Matrix.one_mulVec]
    have hdet_lin_ne : LinearMap.det (Matrix.toLin' C) ≠ 0 := by
      rw [LinearMap.det_toLin', hCdet]
      exact (Real.sqrt_pos.mpr hdet_pos).ne'
    rw [hpre, MeasureTheory.Measure.addHaar_preimage_linearMap volume hdet_lin_ne,
      LinearMap.det_toLin', hCdet, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdet_pos))]
