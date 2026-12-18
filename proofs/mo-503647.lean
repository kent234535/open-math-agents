import OMAStatements.S_mo_503647

open OMA.S_mo_503647

private theorem disc_order (s : DiscSection) :
    meromorphicOrderAt s.value 0 = (s.exponent : WithTop ℤ) := by
  have hu : AnalyticAt ℂ (fun z => Complex.exp (s.logUnit z)) 0 := s.analytic.cexp'
  have hf : MeromorphicAt s.value 0 :=
    (analyticAt_id.meromorphicAt.zpow s.exponent).mul hu.meromorphicAt
  apply (meromorphicOrderAt_eq_int_iff hf).mpr
  refine ⟨_, hu, Complex.exp_ne_zero _, ?_⟩
  exact Filter.Eventually.of_forall fun z => by simp only [DiscSection.value, sub_zero, smul_eq_mul]

private theorem disc_index (s : DiscSection) (b : BoundaryLog)
    (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
    meromorphicOrderAt s.value 0 = (winding b : WithTop ℤ) := by
  let l := fun t : ℝ => (s.exponent : ℂ) * (t * periodC) + s.logUnit (circleParam t)
  have hc : Continuous circleParam := by unfold circleParam; fun_prop
  have hl : Continuous l :=
    (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)).add (s.cont.comp hc)
  have he (t : ℝ) : Complex.exp (b.path t - l t) = 1 := by
    rw [Complex.exp_sub, h]
    simp only [l, Complex.exp_add, Complex.exp_int_mul, DiscSection.value, circleParam]
    exact div_self (mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
  have hconst : b.path 1 - l 1 = b.path 0 - l 0 :=
    Complex.isCoveringMap_exp.const_of_comp (b.cont.sub hl)
      (fun t u => Subtype.ext ((he t).trans (he u).symm)) 1 0
  have hperiod : Complex.exp periodC = 1 := Complex.exp_two_pi_mul_I
  simp only [l, circleParam, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul,
    hperiod, Complex.exp_zero, mul_zero, zero_add] at hconst
  have hw : b.path 1 = b.path 0 + (winding b : ℂ) * periodC :=
    Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)
  have hdiff : (s.exponent : ℂ) * periodC = (winding b : ℂ) * periodC := by
    rw [hw] at hconst
    linear_combination -hconst
  have hp : periodC ≠ 0 :=
    mul_ne_zero (mul_ne_zero (two_ne_zero) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hidx : s.exponent = winding b := Int.cast_inj.mp (mul_right_cancel₀ hp hdiff)
  rw [disc_order, hidx]

theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  refine ⟨disc_index, ?_⟩
  intro I F inst ν s b h
  have hp : degree s = obstruction b (curveChain ν) := by
    unfold degree curveChain
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [disc_index (s i) (b (ν i)) (h i), WithTop.untopD_coe]
    exact (FreeAbelianGroup.lift_apply_of (fun j => winding (b j)) (ν i)).symm
  refine ⟨hp, ?_⟩
  intro B hc hd k hk hb
  have hz := hc _ hb
  rw [map_zsmul, smul_eq_mul, ← hp] at hz
  exact mul_ne_zero hk hd hz
