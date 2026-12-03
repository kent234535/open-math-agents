import OMAStatements.S_mo_319946

open OMA.S_mo_319946

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private noncomputable def shiftedQuad (a x : Line) : ℝ :=
  ‖x‖ ^ 2 / 2 - inner ℝ x a

private theorem shiftedQuad_uniform (a : Line) : IsUniformlyConvex 2 1 (shiftedQuad a) := by
  intro x z t ht
  have h₀ : 0 ≤ t := ht.1
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  unfold shiftedQuad
  rw [Real.rpow_two, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, one_mul, mul_pow]
  apply le_of_eq
  ring

private theorem shiftedQuad_conj (a y : Line) :
    fenchelConjugate (shiftedQuad a) y = ‖y + a‖ ^ 2 / 2 := by
  unfold fenchelConjugate
  have hcomplete (x : Line) :
      inner ℝ x y - shiftedQuad a x = ‖y + a‖ ^ 2 / 2 - ‖x - (y + a)‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real, inner_add_right]
    unfold shiftedQuad
    ring
  have hg : IsGreatest (Set.range fun x => inner ℝ x y - shiftedQuad a x) (‖y + a‖ ^ 2 / 2) := by
    refine ⟨⟨y + a, ?_⟩, ?_⟩
    · change inner ℝ (y + a) y - shiftedQuad a (y + a) = ‖y + a‖ ^ 2 / 2
      rw [hcomplete]
      simp
    rintro _ ⟨x, rfl⟩
    change inner ℝ x y - shiftedQuad a x ≤ ‖y + a‖ ^ 2 / 2
    rw [hcomplete]
    linarith [sq_nonneg ‖x - (y + a)‖]
  exact hg.csSup_eq

private theorem shiftedQuad_grad (a : Line) :
    gradient (fenchelConjugate (shiftedQuad a)) 0 = a := by
  rw [show fenchelConjugate (shiftedQuad a) = (fun y => ‖y + a‖ ^ 2 / 2) from
    funext (shiftedQuad_conj a)]
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have ha : HasFDerivAt (fun y : Line => y + a) (ContinuousLinearMap.id ℝ Line) 0 :=
    (hasFDerivAt_id (0 : Line)).add_const a
  have hraw := ha.norm_sq.const_mul (1 / 2 : ℝ)
  have hscale : (1 / 2 : ℝ) • (2 • (innerSL ℝ ((0 : Line) + a)).comp
      (ContinuousLinearMap.id ℝ Line)) = innerSL ℝ a := by
    ext z
    simp [two_smul]
    ring
  rw [hscale] at hraw
  have hform : (fun y : Line => ‖y + a‖ ^ 2 / 2) =
      (fun y : Line => (1 / 2 : ℝ) * ‖y + a‖ ^ 2) := by
    funext y
    ring
  rw [hform]
  exact hraw

/-- A linear tilt moves the minimizer of a strictly convex quadratic. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, _, hh⟩ := h 1 2 1 (by norm_num) (by norm_num)
  let a : Line := EuclideanSpace.single 0 1
  have hunit : ‖a‖ = 1 := by simp [a, EuclideanSpace.single, PiLp.norm_single]
  have hv (x : Line) : |shiftedQuad 0 x - shiftedQuad a x| ≤ 1 * ‖x‖ := by
    have he : shiftedQuad 0 x - shiftedQuad a x = inner ℝ x a := by
      simp [shiftedQuad]
    rw [he]
    simpa [hunit] using abs_real_inner_le_norm x a
  have hc := hh (shiftedQuad 0) (shiftedQuad a) 1 (shiftedQuad_uniform 0)
    (shiftedQuad_uniform a) (by norm_num) hv 0
  have himpossible : (1 : ℝ) ≤ 0 := by simpa [shiftedQuad_grad, hunit] using hc
  exact (not_le_of_gt zero_lt_one) himpossible
