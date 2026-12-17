import OMAStatements.S_mo_322437
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_mo_322437

/-! ### Part 1 & Part 3: The `D^1` (non-`C^1`) homeomorphism `d1ChartMap` -/

private lemma hasDerivAt_d1ChartMap_zero : HasDerivAt d1ChartMap 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 : d1ChartMap 0 = 0 := by simp [d1ChartMap]
  have hsub : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (d1ChartMap (0 + t) - d1ChartMap 0) - 1) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => (1 / 10 : ℝ) * |t|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htne : t ≠ 0 := ht
      have hcalc : t⁻¹ • (d1ChartMap (0 + t) - d1ChartMap 0) - 1 =
          (1 / 10 : ℝ) * (t / (1 + t ^ 2)) * Real.sin (1 / t) := by
        rw [h0, zero_add, sub_zero]
        simp only [smul_eq_mul, d1ChartMap]
        field_simp [htne]
        ring
      have hden : 1 ≤ 1 + t ^ 2 := by nlinarith
      have hden_pos : 0 < 1 + t ^ 2 := by linarith
      have habs_den : |1 + t ^ 2| = 1 + t ^ 2 := abs_of_pos hden_pos
      have hdiv_le : |t| / (1 + t ^ 2) ≤ |t| := div_le_self (abs_nonneg t) hden
      have hsin : |Real.sin (1 / t)| ≤ 1 := Real.abs_sin_le_one (1 / t)
      rw [hcalc, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), abs_div, habs_den]
      calc
        (1 / 10 : ℝ) * (|t| / (1 + t ^ 2)) * |Real.sin (1 / t)|
            ≤ (1 / 10 : ℝ) * (|t| / (1 + t ^ 2)) * 1 := by gcongr
        _ = (1 / 10 : ℝ) * (|t| / (1 + t ^ 2)) := mul_one _
        _ ≤ (1 / 10 : ℝ) * |t| := by gcongr
    · have hlim : Filter.Tendsto (fun t : ℝ => (1 / 10 : ℝ) * |t|) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => (1 / 10 : ℝ) * |t|) := continuous_const.mul continuous_abs
        simpa using hc.tendsto 0
      exact hlim.mono_left nhdsWithin_le_nhds
  simpa using hsub.add_const (1 : ℝ)

private lemma hasDerivAt_d1ChartMap_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt d1ChartMap
      (1 + (1 / 10 : ℝ) *
        (2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x) - (1 / (1 + x ^ 2)) * Real.cos (1 / x))) x := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1x2 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x :=
    hnum.const_add (1 : ℝ)
  have hrat : HasDerivAt (fun y : ℝ => y ^ 2 / (1 + y ^ 2))
      ((2 * x * (1 + x ^ 2) - x ^ 2 * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
    hnum.div h1x2 hden
  have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (1 / y)) (Real.cos (1 / x) * -(1 / x ^ 2)) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hprod := (hrat.const_mul (1 / 10 : ℝ)).mul hsin
  have hfull := (hasDerivAt_id x).add hprod
  have hval : 1 + ((1 / 10 : ℝ) * ((2 * x * (1 + x ^ 2) - x ^ 2 * (2 * x)) / (1 + x ^ 2) ^ 2) *
      Real.sin (1 / x) + (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) *
      (Real.cos (1 / x) * -(1 / x ^ 2))) =
      1 + (1 / 10 : ℝ) *
        (2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x) - (1 / (1 + x ^ 2)) * Real.cos (1 / x)) := by
    field_simp [hx, hden]
    ring
  rw [← hval]
  exact hfull

private lemma differentiable_d1ChartMap : Differentiable ℝ d1ChartMap := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact hasDerivAt_d1ChartMap_zero.differentiableAt
  · exact (hasDerivAt_d1ChartMap_ne hx).differentiableAt

private lemma deriv_d1ChartMap_ge (x : ℝ) : (4 / 5 : ℝ) ≤ deriv d1ChartMap x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasDerivAt_d1ChartMap_zero.deriv]
    norm_num
  · rw [(hasDerivAt_d1ChartMap_ne hx).deriv]
    have hden_pos : 0 < 1 + x ^ 2 := by positivity
    have hden_ge1 : 1 ≤ 1 + x ^ 2 := by nlinarith
    have h2x : |2 * x| ≤ 1 + x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hterm1 : |2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x)| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hden_pos 2)]
      have hfrac : |2 * x| / (1 + x ^ 2) ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hden_pos 2)]
        nlinarith
      calc
        |2 * x| / (1 + x ^ 2) ^ 2 * |Real.sin (1 / x)|
            ≤ 1 * 1 := by gcongr; exact Real.abs_sin_le_one (1 / x)
        _ = 1 := mul_one 1
    have hterm2 : |(1 / (1 + x ^ 2)) * Real.cos (1 / x)| ≤ 1 := by
      rw [abs_mul, abs_div, abs_one, abs_of_pos hden_pos]
      have hfrac : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ hden_ge1 hden_pos.le
      calc
        1 / (1 + x ^ 2) * |Real.cos (1 / x)|
            ≤ 1 * 1 := by gcongr; exact Real.abs_cos_le_one (1 / x)
        _ = 1 := mul_one 1
    have habs : |2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x) -
        (1 / (1 + x ^ 2)) * Real.cos (1 / x)| ≤ 2 := by
      calc
        |2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x) -
            (1 / (1 + x ^ 2)) * Real.cos (1 / x)|
            ≤ |2 * x / (1 + x ^ 2) ^ 2 * Real.sin (1 / x)| +
              |(1 / (1 + x ^ 2)) * Real.cos (1 / x)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hterm1 hterm2
        _ = 2 := by norm_num
    have hlow := (abs_le.mp habs).1
    linarith

private lemma strictMono_d1ChartMap : StrictMono d1ChartMap :=
  strictMono_of_deriv_pos fun x => lt_of_lt_of_le (by norm_num) (deriv_d1ChartMap_ge x)

private lemma surjective_d1ChartMap : Function.Surjective d1ChartMap := by
  intro y
  have hbound : ∀ x : ℝ, |d1ChartMap x - x| ≤ 1 / 10 := by
    intro x
    have hsub : d1ChartMap x - x = (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) * Real.sin (1 / x) := by
      simp [d1ChartMap]
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10),
        abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    have hfrac : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc
      (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) * |Real.sin (1 / x)|
          ≤ (1 / 10 : ℝ) * 1 * 1 := by gcongr; exact Real.abs_sin_le_one (1 / x)
      _ = 1 / 10 := by norm_num
  have hlow : d1ChartMap (y - 1) ≤ y := by
    have := (abs_le.mp (hbound (y - 1))).2
    linarith
  have hhigh : y ≤ d1ChartMap (y + 1) := by
    have := (abs_le.mp (hbound (y + 1))).1
    linarith
  have hmem : y ∈ d1ChartMap '' Set.Icc (y - 1) (y + 1) :=
    intermediate_value_Icc (by linarith) differentiable_d1ChartMap.continuous.continuousOn
      ⟨hlow, hhigh⟩
  rcases hmem with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private lemma not_continuous_deriv_d1ChartMap : ¬ Continuous (deriv d1ChartMap) := by
  intro hcont
  let x : ℕ → ℝ := fun n => 1 / (2 * Real.pi * ((n : ℝ) + 1))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * ((n : ℝ) + 1))
        Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
      exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hcomp : x = (fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => 2 * Real.pi * ((n : ℝ) + 1)) := by
      ext n
      simp [x, one_div]
    rw [hcomp]
    exact tendsto_inv_atTop_zero.comp hmul
  have hlim1 : Filter.Tendsto (fun n => deriv d1ChartMap (x n)) Filter.atTop (nhds 1) := by
    have h0 : deriv d1ChartMap 0 = 1 := hasDerivAt_d1ChartMap_zero.deriv
    rw [← h0]
    exact (hcont.tendsto 0).comp hx_tendsto
  have hformula : ∀ n : ℕ, deriv d1ChartMap (x n) = 1 - (1 / 10 : ℝ) * (1 + (x n) ^ 2)⁻¹ := by
    intro n
    have hxne : x n ≠ 0 := by
      dsimp [x]
      positivity
    rw [(hasDerivAt_d1ChartMap_ne hxne).deriv]
    have hinv : 1 / x n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [x]
      push_cast
      field_simp
    have hsin : Real.sin (1 / x n) = 0 := by
      have hinv2 : 1 / x n = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
        rw [hinv]
        push_cast
        ring
      rw [hinv2]
      exact Real.sin_nat_mul_pi (2 * (n + 1))
    have hcos : Real.cos (1 / x n) = 1 := by
      rw [hinv]
      exact Real.cos_nat_mul_two_pi (n + 1)
    rw [hsin, hcos, one_div]
    ring
  have hlim2 : Filter.Tendsto (fun n => deriv d1ChartMap (x n)) Filter.atTop (nhds (9 / 10 : ℝ)) := by
    simp_rw [hformula]
    have hsq : Filter.Tendsto (fun n => 1 + (x n) ^ 2) Filter.atTop (nhds (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx_tendsto.pow 2)
    have hinv : Filter.Tendsto (fun n => (1 + (x n) ^ 2)⁻¹) Filter.atTop (nhds (1 : ℝ)) := by
      simpa using hsq.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hsub : Filter.Tendsto (fun n => 1 - (1 / 10 : ℝ) * (1 + (x n) ^ 2)⁻¹)
        Filter.atTop (nhds (1 - (1 / 10 : ℝ) * 1)) :=
      tendsto_const_nhds.sub (hinv.const_mul (1 / 10 : ℝ))
    norm_num at hsub
    exact hsub
  have heq : (1 : ℝ) = 9 / 10 := tendsto_nhds_unique hlim1 hlim2
  norm_num at heq

private lemma d1ChartMap_homeo_exists :
    ∃ φ : ℝ ≃ₜ ℝ,
      (∀ x : ℝ, φ x = d1ChartMap x) ∧
      Differentiable ℝ φ ∧
      Differentiable ℝ φ.symm ∧
      ¬ ContDiff ℝ 1 φ ∧
      ¬ ContDiff ℝ 1 φ.symm := by
  let φ : ℝ ≃ₜ ℝ := (strictMono_d1ChartMap.orderIsoOfSurjective d1ChartMap surjective_d1ChartMap).toHomeomorph
  have hφ_eq : ∀ x : ℝ, φ x = d1ChartMap x := fun _ => rfl
  have hφ_diff : Differentiable ℝ φ := differentiable_d1ChartMap
  have hφ_symm_diff : Differentiable ℝ φ.symm := by
    intro y
    have hderiv : HasDerivAt φ (deriv d1ChartMap (φ.symm y)) (φ.symm y) :=
      (differentiable_d1ChartMap (φ.symm y)).hasDerivAt
    have hne : deriv d1ChartMap (φ.symm y) ≠ 0 := by
      have := deriv_d1ChartMap_ge (φ.symm y)
      linarith
    have hinv : HasDerivAt φ.symm (deriv d1ChartMap (φ.symm y))⁻¹ y :=
      hderiv.of_local_left_inverse φ.symm.continuous.continuousAt hne
        (Filter.Eventually.of_forall φ.apply_symm_apply)
    exact hinv.differentiableAt
  have hnotC1 : ¬ ContDiff ℝ 1 φ := by
    intro hC1
    rw [contDiff_one_iff_deriv] at hC1
    exact not_continuous_deriv_d1ChartMap hC1.2
  have hsymm_notC1 : ¬ ContDiff ℝ 1 φ.symm := by
    intro hC1
    rw [contDiff_one_iff_deriv] at hC1
    have hinv_eq : ∀ x : ℝ, deriv φ.symm (φ x) = (deriv d1ChartMap x)⁻¹ := by
      intro x
      have hderiv : HasDerivAt φ (deriv d1ChartMap x) x :=
        (differentiable_d1ChartMap x).hasDerivAt
      have hne : deriv d1ChartMap x ≠ 0 := by
        have := deriv_d1ChartMap_ge x
        linarith
      have hinv : HasDerivAt φ.symm (deriv d1ChartMap x)⁻¹ (φ x) := by
        have hderiv' : HasDerivAt φ (deriv d1ChartMap x) (φ.symm (φ x)) := by
          simpa using hderiv
        exact hderiv'.of_local_left_inverse φ.symm.continuous.continuousAt hne
          (Filter.Eventually.of_forall φ.apply_symm_apply)
      exact hinv.deriv
    have hderiv_eq : deriv d1ChartMap = fun x => (deriv φ.symm (φ x))⁻¹ := by
      ext x
      rw [hinv_eq x, inv_inv]
    have hne_symm : ∀ x : ℝ, deriv φ.symm (φ x) ≠ 0 := by
      intro x
      rw [hinv_eq x]
      have := deriv_d1ChartMap_ge x
      positivity
    have hcont : Continuous (deriv d1ChartMap) := by
      rw [hderiv_eq]
      exact (hC1.2.comp φ.continuous).inv₀ hne_symm
    exact not_continuous_deriv_d1ChartMap hcont
  exact ⟨φ, hφ_eq, hφ_diff, hφ_symm_diff, hnotC1, hsymm_notC1⟩

private lemma not_continuous_tangent_d1ChartMap :
    ¬ Continuous (fun p : ℝ × ℝ => (d1ChartMap p.1, deriv d1ChartMap p.1 * p.2)) := by
  intro hcont
  have hsec : Continuous (fun x : ℝ => (x, (1 : ℝ))) :=
    continuous_id.prodMk continuous_const
  have hcomp : Continuous (fun x : ℝ => deriv d1ChartMap x * 1) :=
    continuous_snd.comp (hcont.comp hsec)
  have hderiv : Continuous (deriv d1ChartMap) := by
    simpa only [mul_one] using hcomp
  exact not_continuous_deriv_d1ChartMap hderiv

/-! ### Part 2: Failure of the Inverse Function Theorem in `D^1` -/

private lemma hasDerivAt_d1NonInjMap_zero : HasDerivAt d1NonInjMap 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 : d1NonInjMap 0 = 0 := by simp [d1NonInjMap]
  have hsub : Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (d1NonInjMap (0 + t) - d1NonInjMap 0) - 1)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => 2 * |t|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htne : t ≠ 0 := ht
      have hcalc : t⁻¹ • (d1NonInjMap (0 + t) - d1NonInjMap 0) - 1 =
          2 * t * Real.sin (1 / t) := by
        rw [h0, zero_add, sub_zero]
        simp only [smul_eq_mul, d1NonInjMap]
        field_simp [htne]
        ring
      rw [hcalc, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * |t| * |Real.sin (1 / t)| ≤ 2 * |t| * 1 := by gcongr; exact Real.abs_sin_le_one (1 / t)
        _ = 2 * |t| := mul_one _
    · have hlim : Filter.Tendsto (fun t : ℝ => (2 : ℝ) * |t|) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => (2 : ℝ) * |t|) := continuous_const.mul continuous_abs
        simpa using hc.tendsto 0
      exact hlim.mono_left nhdsWithin_le_nhds
  simpa using hsub.add_const (1 : ℝ)

private lemma hasDerivAt_d1NonInjMap_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt d1NonInjMap (1 + 4 * x * Real.sin (1 / x) - 2 * Real.cos (1 / x)) x := by
  have hsq : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
    have hval : (2 : ℝ) * ((2 : ℕ) * x ^ (2 - 1)) = 4 * x := by
      norm_num
      ring
    rw [← hval]
    exact h
  have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (1 / y)) (Real.cos (1 / x) * -(1 / x ^ 2)) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hfull := (hasDerivAt_id x).add (hsq.mul hsin)
  have hval : 1 + (4 * x * Real.sin (1 / x) + 2 * x ^ 2 * (Real.cos (1 / x) * -(1 / x ^ 2))) =
      1 + 4 * x * Real.sin (1 / x) - 2 * Real.cos (1 / x) := by
    field_simp [hx]
    ring
  rw [← hval]
  exact hfull

private lemma differentiable_d1NonInjMap : Differentiable ℝ d1NonInjMap := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact hasDerivAt_d1NonInjMap_zero.differentiableAt
  · exact (hasDerivAt_d1NonInjMap_ne hx).differentiableAt

private lemma not_injOn_d1NonInjMap (ε : ℝ) (hε : 0 < ε) :
    ¬ Set.InjOn d1NonInjMap (Set.Ioo (-ε) ε) := by
  intro hinj
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.pi * ε))
  let b : ℝ := 1 / (2 * Real.pi * ((n : ℝ) + 1))
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_lt : b < ε := by
    dsimp [b]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / (2 * Real.pi * ε) < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hinv_b : 1 / b = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [b]
    push_cast
    field_simp
  have hsin_b : Real.sin (1 / b) = 0 := by
    have hinv2 : 1 / b = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      rw [hinv_b]
      push_cast
      ring
    rw [hinv2]
    exact Real.sin_nat_mul_pi (2 * (n + 1))
  have hcos_b : Real.cos (1 / b) = 1 := by
    rw [hinv_b]
    exact Real.cos_nat_mul_two_pi (n + 1)
  have hgb : d1NonInjMap b = b := by
    rw [d1NonInjMap, hsin_b]
    ring
  have hderiv_b : HasDerivAt d1NonInjMap (-1) b := by
    have h := hasDerivAt_d1NonInjMap_ne hb_ne
    rw [hsin_b, hcos_b] at h
    convert h using 1
    ring
  have hslope : Filter.Tendsto (fun h : ℝ => h⁻¹ * (d1NonInjMap (b + h) - d1NonInjMap b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht => ne_of_gt ht
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_b).mono_left (nhdsWithin_mono 0 hsub)
    simpa [smul_eq_mul] using h0
  have hev1 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      h⁻¹ * (d1NonInjMap (b + h) - d1NonInjMap b) < 0 :=
    hslope.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hadd_cont : Continuous (fun h : ℝ => b + h) := continuous_const.add continuous_id
  have hev2 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), b + h < ε := by
    have hlim : Filter.Tendsto (fun h : ℝ => b + h) (nhdsWithin 0 (Set.Ioi 0)) (nhds b) := by
      simpa using (hadd_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact hlim.eventually (gt_mem_nhds hb_lt)
  have hev3 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d1NonInjMap (b + h) := by
    have hlim : Filter.Tendsto (fun h : ℝ => d1NonInjMap (b + h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (d1NonInjMap b)) := by
      have hcomp : Continuous (fun h : ℝ => d1NonInjMap (b + h)) :=
        differentiable_d1NonInjMap.continuous.comp hadd_cont
      simpa using (hcomp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact hlim.eventually (lt_mem_nhds (by rwa [hgb]))
  have hev4 : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, ⟨⟨⟨hneg, hltε⟩, hpos_g⟩, hhpos⟩⟩ := (hev1.and hev2 |>.and hev3 |>.and hev4).exists
  let c : ℝ := b + h
  have hbc : b < c := by dsimp [c]; linarith
  have hgc_lt : d1NonInjMap c < d1NonInjMap b := by
    have hmul : h * (h⁻¹ * (d1NonInjMap c - d1NonInjMap b)) < 0 :=
      mul_neg_of_pos_of_neg hhpos hneg
    rw [← mul_assoc, mul_inv_cancel₀ hhpos.ne', one_mul] at hmul
    linarith
  have hg0 : d1NonInjMap 0 = 0 := by simp [d1NonInjMap]
  have hmem : d1NonInjMap c ∈ d1NonInjMap '' Set.Icc 0 b :=
    intermediate_value_Icc hb_pos.le differentiable_d1NonInjMap.continuous.continuousOn
      ⟨by linarith [hg0, hpos_g], hgc_lt.le⟩
  rcases hmem with ⟨a, ⟨ha0, hab⟩, haeq⟩
  have ha_mem : a ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hc_mem : c ∈ Set.Ioo (-ε) ε := ⟨by linarith, hltε⟩
  have hac : a = c := hinj ha_mem hc_mem haeq
  linarith

/-! ### Part 4: Automatic `C^{k-1}` regularity of `D^k` maps (`k ≥ 1`) -/

private lemma contDiff_pred_of_differentiable_iteratedFDeriv
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (hk : 1 ≤ k) (f : E → F)
    (hdiff : ∀ m : ℕ, m < k → Differentiable ℝ (iteratedFDeriv ℝ m f)) :
    ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f := by
  rw [contDiff_iff_continuous_differentiable]
  refine ⟨?_, ?_⟩
  · intro m hm
    have hmlt : m < k := by
      have hm' : m ≤ k - 1 := by exact_mod_cast hm
      omega
    exact (hdiff m hmlt).continuous
  · intro m hm
    have hmlt : m < k := by
      have hm' : m < k - 1 := by exact_mod_cast hm
      omega
    exact hdiff m hmlt

end OMA.S_mo_322437

theorem OMA.solution : type_of% @OMA.S_mo_322437.main :=
  ⟨OMA.S_mo_322437.d1ChartMap_homeo_exists,
   ⟨OMA.S_mo_322437.differentiable_d1NonInjMap,
    OMA.S_mo_322437.hasDerivAt_d1NonInjMap_zero,
    OMA.S_mo_322437.not_injOn_d1NonInjMap⟩,
   OMA.S_mo_322437.not_continuous_tangent_d1ChartMap,
   OMA.S_mo_322437.contDiff_pred_of_differentiable_iteratedFDeriv⟩
