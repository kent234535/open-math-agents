import OMAStatements.S_mo_282749

open OMA.S_mo_282749 Filter Topology

private noncomputable def rationalLoss (x y : Space 1) : ℝ :=
  (x 0 - y 0 - 1) ^ 2 / (1 + (x 0 - y 0 - 1) ^ 2)

private theorem rationalLoss_diagonal (θ : Space 1) : grad₁ rationalLoss θ θ ≠ 0 := by
  intro h
  have h₀ := congrFun h (0 : Fin 1)
  change deriv (fun t => rationalLoss (θ + Pi.single 0 t) θ) 0 = 0 at h₀
  have hfun : (fun t => rationalLoss (θ + Pi.single 0 t) θ) =
      (fun t : ℝ => (t - 1) ^ 2 / (1 + (t - 1) ^ 2)) := by
    funext t
    have harg : (θ + Pi.single (0 : Fin 1) t : Space 1) (0 : Fin 1) - θ 0 - 1 = t - 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    unfold rationalLoss
    rw [harg]
  have hline : HasDerivAt (fun t : ℝ => t - 1) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).sub_const 1
  have hsquare : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (-2) 0 := by
    have hh := hline.fun_pow 2
    norm_num at hh
    with_unfolding_all exact hh
  have hden : 1 + ((0 : ℝ) - 1) ^ 2 ≠ 0 := by norm_num
  have hrat : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / (1 + (t - 1) ^ 2)) (-1 / 2) 0 := by
    have hh := hsquare.fun_div (hsquare.const_add (1 : ℝ)) hden
    norm_num at hh ⊢
    with_unfolding_all exact hh
  rw [hfun, hrat.deriv] at h₀
  norm_num at h₀

/-- The diagonal misses the stationary set even though every first-variable slice has a minimum. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282749.main) := by
  intro h
  have hnonneg (x y : Space 1) : 0 ≤ rationalLoss x y := by
    unfold rationalLoss
    positivity
  have hx : ¬ ∀ y, ConvexOn ℝ Set.univ (fun x => rationalLoss x y) := by
    intro hconv
    have hj := (hconv 0).2
      (Set.mem_univ (fun _ : Fin 1 => (1 : ℝ)))
      (Set.mem_univ (fun _ : Fin 1 => (3 : ℝ)))
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    norm_num [rationalLoss, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  have hy : ¬ ∀ x, ConvexOn ℝ Set.univ (rationalLoss x) := by
    intro hconv
    have hj := (hconv 0).2
      (Set.mem_univ (fun _ : Fin 1 => (-1 : ℝ)))
      (Set.mem_univ (fun _ : Fin 1 => (-3 : ℝ)))
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    norm_num [rationalLoss, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  have hdiff (y : Space 1) : Differentiable ℝ (fun x => rationalLoss x y) := by
    have hsquare : Differentiable ℝ (fun a : ℝ => (a - y 0 - 1) ^ 2) := by fun_prop
    have hden (a : ℝ) : 1 + (a - y 0 - 1) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hquot := hsquare.div (hsquare.const_add (1 : ℝ)) hden
    have heval : Differentiable ℝ (fun x : Space 1 => x 0) := by fun_prop
    exact hquot.comp heval
  let β (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)
  have hb (t : ℕ) : 0 < β t := by dsimp [β]; positivity
  have hlim : Tendsto (fun t => β t / (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [β, div_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨θ, hθ, _⟩ :=
    h 1 (by norm_num) rationalLoss hnonneg hx hy hdiff (fun _ => 1) β (fun _ => by norm_num) hb hlim (0, 0)
  exact rationalLoss_diagonal θ hθ
