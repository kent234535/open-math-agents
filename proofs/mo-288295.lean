import OMAStatements.S_mo_288295

open OMA.S_mo_288295

/-- For two distinct points, the determinant has a simple zero at scale zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hne
  let c : ℝ := ‖x 0 - x 1‖ ^ 2
  have hc : 0 < c := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hform : (fun l : ℝ => (gaussKernel x l).det) = fun l => 1 - Real.exp ((-2 * c) * l) := by
    funext l
    rw [Matrix.det_fin_two]
    simp [gaussKernel, Matrix.of_apply]
    rw [norm_sub_rev (x 1) (x 0), ← Real.exp_add]
    change Real.exp (-(l * c) + -(l * c)) = Real.exp (-(2 * c * l))
    congr 1
    ring
  have hlin : HasDerivAt (fun l : ℝ => (-2 * c) * l) (-2 * c) 0 := by
    simpa [id] using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * c)
  have hd : HasDerivAt (fun l : ℝ => 1 - Real.exp ((-2 * c) * l)) (2 * c) 0 := by
    simpa using hlin.exp.const_sub (1 : ℝ)
  refine ⟨?_, ?_⟩
  · change iteratedDeriv 1 (fun l : ℝ => (gaussKernel x l).det) 0 ≠ 0
    rw [iteratedDeriv_one, hform, hd.deriv]
    positivity
  · intro k hk
    change iteratedDeriv k (fun l : ℝ => (gaussKernel x l).det) 0 ≠ 0 at hk
    change 1 ≤ k
    by_contra! hn
    have hk₀ : k = 0 := by omega
    subst k
    exact hk (by simp [iteratedDeriv_zero, hform])
