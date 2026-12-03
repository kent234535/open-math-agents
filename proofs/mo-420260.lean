import OMAStatements.S_mo_420260

open OMA.S_mo_420260 Set

private def cuspBase (x : ℝ) : ℝ := -x ^ 2 * (x + 3)

private noncomputable def cuspPerturb (e : ℝ) (p : Plane) : ℝ :=
  |e| / (1 + |p.1|) - |e|

private theorem cuspBaseDeriv (x : ℝ) :
    HasDerivAt cuspBase (-3 * x * (x + 2)) x := by
  have hs : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
    simpa [id] using ((hasDerivAt_id x).fun_pow 2).fun_neg
  have hl : HasDerivAt (fun t : ℝ => t + 3) 1 x := (hasDerivAt_id x).add_const 3
  have hm : HasDerivAt cuspBase (-(2 * x) * (x + 3) + -x ^ 2 * 1) x :=
    hs.fun_mul hl
  convert hm using 1
  ring

private theorem rayDerivative (e s x c : ℝ) (hn : 1 + s * x ≠ 0) :
    HasDerivAt (fun t => cuspBase t + c + (|e| / (1 + s * t) - |e|))
      (-3 * x * (x + 2) - |e| * s / (1 + s * x) ^ 2) x := by
  have hden : HasDerivAt (fun t : ℝ => 1 + s * t) s x := by
    simpa [id] using ((hasDerivAt_id x).const_mul s).const_add (1 : ℝ)
  have hfrac : HasDerivAt (fun t : ℝ => |e| / (1 + s * t) - |e|)
      (-(|e| * s / (1 + s * x) ^ 2)) x := by
    simpa only [zero_mul, zero_sub, neg_div] using
      ((hasDerivAt_const x |e|).fun_div hden hn).sub_const |e|
  simpa only [sub_eq_add_neg] using ((cuspBaseDeriv x).add_const c).fun_add hfrac

private theorem noCriticalNearCusp {e : ℝ} (he : 0 < |e|) {p : Plane}
    (hp : |p.1| < 1) : ¬ HasFDerivAt (𝕜 := ℝ) (Perturbed cuspBase cuspPerturb e) 0 p := by
  intro h
  have hline : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  let g : ℝ → ℝ := fun t => Perturbed cuspBase cuspPerturb e (t, p.2)
  have hg : HasDerivAt g 0 p.1 := by
    have h_at : p = (p.1, p.2) := rfl
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq p.1 h hline h_at
    rw [zero_apply] at hcomp
    with_unfolding_all exact hcomp
  have hp2 : 0 < p.1 + 2 := by
    have hh := neg_abs_le p.1
    linarith
  by_cases hx : 0 ≤ p.1
  · have hden : 0 < 1 + 1 * p.1 := by linarith
    have hd : HasDerivWithinAt g
        (-3 * p.1 * (p.1 + 2) - |e| * 1 / (1 + 1 * p.1) ^ 2) (Ici p.1) p.1 := by
      refine (rayDerivative e 1 p.1 (cuspBase p.2) hden.ne').hasDerivWithinAt.congr_of_mem
        (fun t ht => ?_) (show p.1 ∈ Ici p.1 by simp)
      have ht' : 0 ≤ t := hx.trans (mem_Ici.mp ht)
      simp [g, Perturbed, cuspPerturb, abs_of_nonneg ht']
    have hu := uniqueDiffWithinAt_Ici p.1
    have hzero := hg.hasDerivWithinAt.derivWithin hu
    have hneg : -3 * p.1 * (p.1 + 2) - |e| * 1 / (1 + 1 * p.1) ^ 2 < 0 := by
      have hfirst : -3 * p.1 * (p.1 + 2) ≤ 0 := by nlinarith [mul_nonneg hx hp2.le]
      have hsecond : 0 < |e| * 1 / (1 + 1 * p.1) ^ 2 :=
        div_pos (by simpa using he) (pow_pos hden 2)
      linarith
    linarith [hd.derivWithin hu]
  · have hx' : p.1 < 0 := lt_of_not_ge hx
    have hden : 0 < 1 + (-1) * p.1 := by linarith
    have hd : HasDerivWithinAt g
        (-3 * p.1 * (p.1 + 2) - |e| * (-1) / (1 + (-1) * p.1) ^ 2) (Iic p.1) p.1 := by
      refine (rayDerivative e (-1) p.1 (cuspBase p.2) hden.ne').hasDerivWithinAt.congr_of_mem
        (fun t ht => ?_) (show p.1 ∈ Iic p.1 by simp)
      have ht' : t ≤ 0 := (mem_Iic.mp ht).trans hx'.le
      simp [g, Perturbed, cuspPerturb, abs_of_nonpos ht']
    have hu := uniqueDiffWithinAt_Iic p.1
    have hzero := hg.hasDerivWithinAt.derivWithin hu
    have hpos : 0 < -3 * p.1 * (p.1 + 2) - |e| * (-1) / (1 + (-1) * p.1) ^ 2 := by
      have hfirst : 0 < -3 * p.1 * (p.1 + 2) := by nlinarith [mul_neg_of_neg_of_pos hx' hp2]
      have hsecond : |e| * (-1) / (1 + (-1) * p.1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by simpa using neg_neg_of_pos he) (pow_pos hden 2)
      linarith
    linarith [hd.derivWithin hu]

/-- A bounded continuous cusp prevents a critical point near the mixed extremum. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := by
  intro h
  have hf : Continuous cuspBase := by unfold cuspBase; fun_prop
  have hmax : StrictPeak cuspBase 0 := by
    refine ⟨1, by norm_num, fun t ht ht' => ?_⟩
    have hnear : |t| < 1 := by simpa using ht'
    have ht₀ : t ≠ 0 := by simpa [abs_pos] using ht
    have hfactor : 0 < t + 3 := by linarith [neg_abs_le t]
    have hprod := mul_pos (sq_pos_of_ne_zero ht₀) hfactor
    simp [cuspBase]
    nlinarith
  have hmin : StrictPeak (fun t => -cuspBase t) (-2) := by
    refine ⟨1, by norm_num, fun t ht ht' => ?_⟩
    have hnear : |t + 2| < 1 := by simpa [sub_neg_eq_add] using ht'
    have ht₀ : t + 2 ≠ 0 := by simpa [abs_pos, sub_neg_eq_add] using ht
    have hfactor : 0 < 1 - t := by linarith [le_abs_self (t + 2)]
    have hprod := mul_pos (sq_pos_of_ne_zero ht₀) hfactor
    change -cuspBase t < -cuspBase (-2)
    norm_num [cuspBase]
    nlinarith
  have hc : ∀ e, Continuous (cuspPerturb e) := by
    intro e
    apply Continuous.sub _ continuous_const
    exact continuous_const.div (continuous_const.add continuous_fst.abs)
      (fun p => ne_of_gt (by positivity))
  have hunif : ∀ d > 0, ∃ η > 0, ∀ e, 0 < |e| → |e| < η →
      ∀ p, |cuspPerturb e p| < d := by
    intro d hd
    refine ⟨d, hd, fun e _ he p => ?_⟩
    have hden : 0 < 1 + |p.1| := by positivity
    have hlow : 0 ≤ |e| / (1 + |p.1|) := by positivity
    have hupp : |e| / (1 + |p.1|) ≤ |e| := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (abs_nonneg e) (abs_nonneg p.1)]
    unfold cuspPerturb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hnear⟩ := h cuspBase 0 (-2) cuspPerturb hf hmax hmin hc hunif 1 (by norm_num)
  have he : 0 < η / 2 := by positivity
  have hea : 0 < |η / 2| := abs_pos.mpr he.ne'
  obtain ⟨p, hp, hs⟩ := hnear (η / 2) hea (by rw [abs_of_pos he]; linarith)
  have hpx : |p.1| < 1 := by
    rw [Prod.dist_eq, max_lt_iff] at hp
    simpa [Real.dist_eq] using hp.1
  exact noCriticalNearCusp hea hpx hs.1
