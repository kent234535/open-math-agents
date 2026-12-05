import OMAStatements.S_mo_109471

/-!
# Projection onto a hyperplane in a real inner product space (Proof)

We prove `OMA.S_mo_109471.main`. For `b != 0` and `v = (c / ||b||^2) • b`, bilinearity of
the real inner product gives `<b, v> = c`, and whenever `<b, x> = c`, expanding `||x - v||^2`
and `||v||^2` yields the Pythagorean identity `||x||^2 = ||v||^2 + ||x - v||^2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  dsimp only
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hbn2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hbn
  have hv_inner : inner ℝ b ((c / ‖b‖ ^ 2) • b) = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hbn2]
  refine ⟨hv_inner, fun hx => ?_⟩
  have hxv : inner ℝ x ((c / ‖b‖ ^ 2) • b) = c ^ 2 / ‖b‖ ^ 2 := by
    rw [inner_smul_right, real_inner_comm, hx]
    ring
  have hv_norm : ‖(c / ‖b‖ ^ 2) • b‖ ^ 2 = c ^ 2 / ‖b‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hbn]
  have hsub : ‖x - (c / ‖b‖ ^ 2) • b‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * inner ℝ x ((c / ‖b‖ ^ 2) • b) + ‖(c / ‖b‖ ^ 2) • b‖ ^ 2 :=
    norm_sub_sq_real x ((c / ‖b‖ ^ 2) • b)
  linarith
