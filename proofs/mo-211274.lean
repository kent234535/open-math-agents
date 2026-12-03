import OMAStatements.S_mo_211274

open OMA.S_mo_211274 Matrix
open scoped ComplexOrder

private noncomputable def squareMap (A : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j =>
    if j = 0 then (((A 0 0).re * ((A 0 0).re - 1)) ^ 2 : ℝ) else 0

private theorem squareMap_psd (A : Matrix (Fin 1) (Fin 1) ℂ) : (squareMap A).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [hi, if_true]
    change (0 : ℂ) ≤ (((A 0 0).re * ((A 0 0).re - 1)) ^ 2 : ℝ)
    rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  · simp [hi]

private theorem squareMap_plus :
    squareMap (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 0 := by
  norm_num [squareMap, Matrix.diagonal_apply]

private theorem squareMap_minus :
    squareMap (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 4 := by
  norm_num [squareMap, Matrix.diagonal_apply, Matrix.neg_apply]

/-- The two-block amplification of this positive diagonal-valued map is indefinite. -/
theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  refine ⟨1, 2, squareMap, fun A _ => squareMap_psd A,
    fun A _ => (squareMap_psd A).isHermitian, ?_, ?_, ?_⟩
  · intro h
    let u (p : Fin 2 × Fin 1) : ℂ := if p.1 = 0 then 1 else -1
    let v (p : Fin 2 × Fin 2) : ℂ := if p.2 = 0 then (if p.1 = 0 then 1 else -1) else 0
    let A := Matrix.vecMulVec u (star u)
    have hA : A.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
    have hbad := (h 2 A hA).dotProduct_mulVec_nonneg v
    have hvalue : star v ⬝ᵥ (amplify squareMap A *ᵥ v) = (-8 : ℂ) := by
      norm_num [A, u, v, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        amplify, squareMap, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
    rw [hvalue, Complex.nonneg_iff] at hbad
    norm_num at hbad
  · rintro ⟨L, hL⟩
    have heq : squareMap (-1 : Matrix (Fin 1) (Fin 1) ℂ) =
        -squareMap (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      calc
        _ = L (-1) := (hL _).symm
        _ = -L 1 := map_neg L 1
        _ = _ := by rw [hL]
    have hbad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
    change squareMap (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      -(squareMap (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) at hbad
    norm_num [squareMap_minus, squareMap_plus] at hbad
  · refine ⟨-1, fun c h => ?_⟩
    have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
    have hc₀ : (4 : ℂ) = c := by
      simpa [squareMap_minus, Matrix.smul_apply, smul_eq_mul] using h₀
    have hc₁ : (0 : ℂ) = c := by
      simpa [squareMap, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] using h₁
    have hbad : (4 : ℂ) = 0 := hc₀.trans hc₁.symm
    norm_num at hbad
