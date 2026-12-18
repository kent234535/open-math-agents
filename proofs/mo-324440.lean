import OMAStatements.S_mo_324440

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_324440.main := by
  intro F hF
  have heq : ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal ((F x) ^ 2) ∂volume =
      ∫⁻ _ in Set.Ici (1 : ℝ), (1 : ENNReal) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
    rw [hF x hx]
    norm_num
  rw [heq, setLIntegral_one, Real.volume_Ici]
