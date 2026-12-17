import OMAStatements.S_mo_389782
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_389782
open scoped Topology unitInterval

namespace MO389782Proof

/-! ### Section 1: Periodicity, antiderivatives, and joint continuity -/

private lemma deriv_periodic {γ v : ℝ → ℂ}
    (hper : ∀ t, γ (t + 1) = γ t) (hderiv : ∀ t, HasDerivAt γ (v t) t) (t : ℝ) :
    v (t + 1) = v t := by
  have h1 : HasDerivAt (fun s => γ (s + 1)) (v (t + 1)) t :=
    (hderiv (t + 1)).comp_add_const t (1 : ℝ)
  have h2 : HasDerivAt (fun s => γ (s + 1)) (v t) t := by
    have heq : (fun s => γ (s + 1)) = γ := funext hper
    rw [heq]
    exact hderiv t
  exact h1.unique h2

private lemma integral_zero_of_immersed {p : C(ℝ, ℂ) × C(ℝ, ℂ)} (hp : p ∈ ImmersedCircles) :
    ∫ t in (0 : ℝ)..1, p.2 t = 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hp.2.1 t) (p.2.continuous.intervalIntegrable 0 1)
  rw [hftc]
  have h01 : p.1 1 = p.1 0 := by simpa using hp.1 0
  rw [h01, sub_self]

private noncomputable def antideriv (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, v s

private lemma hasDerivAt_antideriv {v : ℝ → ℂ} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (antideriv v) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    (hv.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hv.continuousAt

private lemma antideriv_periodic {v : ℝ → ℂ} (hv : Continuous v)
    (hper : ∀ t, v (t + 1) = v t) (hmean : ∫ s in (0 : ℝ)..1, v s = 0) (t : ℝ) :
    antideriv v (t + 1) = antideriv v t := by
  unfold antideriv
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (hv.intervalIntegrable 0 1)
    (hv.intervalIntegrable 1 (t + 1))).symm
  rw [hsplit, hmean, zero_add]
  have hshift : ∫ s in (1 : ℝ)..(t + 1), v s = ∫ s in (0 : ℝ)..t, v (s + 1) := by
    have h := (intervalIntegral.integral_comp_add_right v 1 (a := 0) (b := t)).symm
    simp only [zero_add] at h
    exact h
  rw [hshift]
  exact intervalIntegral.integral_congr (fun s _ => hper s)

private lemma continuous_antideriv_uncurry {α : Type*} [TopologicalSpace α]
    (V : α → ℝ → ℂ) (hV : Continuous (fun q : α × ℝ => V q.1 q.2)) :
    Continuous (fun q : α × ℝ => antideriv (V q.1) q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, t₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := |t₀| + 1
  have hM_pos : 0 < M := by positivity
  let K : Set ℝ := Set.Icc (-M) M
  have hK : IsCompact K := isCompact_Icc
  have hV_a₀ : Continuous (V a₀) := hV.comp (continuous_const.prodMk continuous_id)
  -- Bound ‖V a₀ s‖ on K
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ‖V a₀ s‖ ≤ C := by
    obtain ⟨s₁, _, hs₁⟩ := hK.exists_isMaxOn ⟨0, by simp [K]; linarith⟩
      hV_a₀.norm.continuousOn
    refine ⟨‖V a₀ s₁‖ + 1, by positivity, fun s hs => ?_⟩
    have hle : ‖V a₀ s‖ ≤ ‖V a₀ s₁‖ := hs₁ hs
    linarith
  -- Neighborhood U of a₀ where ‖V a s - V a₀ s‖ < ε / (2 * M) for all s ∈ K
  have htube : ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, ∀ s ∈ K, ‖V a s - V a₀ s‖ ≤ ε / (2 * M) := by
    have hcont : Continuous (fun q : α × ℝ => ‖V q.1 q.2 - V a₀ q.2‖) :=
      (hV.sub (hV_a₀.comp continuous_snd)).norm
    have hopen : IsOpen { q : α × ℝ | ‖V q.1 q.2 - V a₀ q.2‖ < ε / (2 * M) } :=
      isOpen_lt hcont continuous_const
    have hsub : {a₀} ×ˢ K ⊆ { q : α × ℝ | ‖V q.1 q.2 - V a₀ q.2‖ < ε / (2 * M) } := by
      rintro ⟨a, s⟩ ⟨rfl, _⟩
      simp [div_pos hε (by positivity : (0 : ℝ) < 2 * M)]
    obtain ⟨U, W, hU, _, ha₀, hKW, hUW⟩ := generalized_tube_lemma isCompact_singleton hK hopen hsub
    exact ⟨U, hU.mem_nhds (ha₀ rfl), fun a ha s hs => le_of_lt (hUW (Set.mk_mem_prod ha (hKW hs)))⟩
  obtain ⟨U, hU, hU_bound⟩ := htube
  let δ : ℝ := min 1 (ε / (2 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos two_pos hC.1))
  have hmem : U ×ˢ Metric.ball t₀ δ ∈ 𝓝 (a₀, t₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU (Metric.ball_mem_nhds t₀ hδ)
  filter_upwards [hmem] with ⟨a, t⟩ ⟨ha, ht⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht_lt1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_K : |t| ≤ M := by
    have : |t| ≤ |t - t₀| + |t₀| := by
      simpa [sub_add_cancel] using abs_add_le (t - t₀) t₀
    linarith
  have hVa : Continuous (V a) := hV.comp (continuous_const.prodMk continuous_id)
  rw [dist_eq_norm]
  unfold antideriv
  have hdiff : (∫ s in (0 : ℝ)..t, V a s) - (∫ s in (0 : ℝ)..t₀, V a₀ s) =
      (∫ s in (0 : ℝ)..t, (V a s - V a₀ s)) + (∫ s in t₀..t, V a₀ s) := by
    rw [intervalIntegral.integral_sub (hVa.intervalIntegrable 0 t) (hV_a₀.intervalIntegrable 0 t)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hV_a₀.intervalIntegrable 0 t₀)
      (hV_a₀.intervalIntegrable t₀ t)
    rw [← hadj]
    ring
  rw [hdiff]
  have h1 : ‖∫ s in (0 : ℝ)..t, (V a s - V a₀ s)‖ ≤ (ε / (2 * M)) * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    apply hU_bound a ha s
    have hs' : |s| ≤ |t| := by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIoc_of_le h0t] at hs
        rw [abs_of_nonneg (le_of_lt hs.1), abs_of_nonneg h0t]
        exact hs.2
      · rw [Set.uIoc_of_ge ht0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]
        linarith [hs.1]
    exact ⟨by linarith [abs_le.mp (le_trans hs' ht_K)], by linarith [abs_le.mp (le_trans hs' ht_K)]⟩
  have h2 : ‖∫ s in t₀..t, V a₀ s‖ ≤ C * |t - t₀| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    apply hC.2 s
    have hs_abs : |s| ≤ M := by
      rcases le_total t₀ t with hle | hle
      · rw [Set.uIoc_of_le hle] at hs
        have h1' : -M ≤ t₀ := by linarith [abs_le.mp (le_refl |t₀|)]
        have h2' : t ≤ M := (abs_le.mp ht_K).2
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [Set.uIoc_of_ge hle] at hs
        have h1' : -M ≤ t := (abs_le.mp ht_K).1
        have h2' : t₀ ≤ M := by linarith [abs_le.mp (le_refl |t₀|)]
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact abs_le.mp hs_abs
  have h1' : (ε / (2 * M)) * |t - 0| ≤ ε / 2 := by
    rw [sub_zero]
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    calc (ε / (2 * M)) * |t| ≤ (ε / (2 * M)) * M :=
          mul_le_mul_of_nonneg_left ht_K (by positivity)
      _ = ε / 2 := by field_simp [hM_ne]
  have h2' : C * |t - t₀| < ε / 2 := by
    have hlt : |t - t₀| < ε / (2 * C) := lt_of_lt_of_le ht (min_le_right _ _)
    have hC_ne : C ≠ 0 := ne_of_gt hC.1
    calc C * |t - t₀| < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hlt hC.1
      _ = ε / 2 := by field_simp [hC_ne]
  calc ‖(∫ s in (0 : ℝ)..t, (V a s - V a₀ s)) + (∫ s in t₀..t, V a₀ s)‖
      ≤ ‖∫ s in (0 : ℝ)..t, (V a s - V a₀ s)‖ + ‖∫ s in t₀..t, V a₀ s‖ := norm_add_le _ _
    _ ≤ ε / 2 + C * |t - t₀| := by linarith
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private noncomputable def mkCurve {α : Type*} [TopologicalSpace α] {n : ℤ}
    (V : α → ℝ → ℂ)
    (hV : Continuous (fun q : α × ℝ => V q.1 q.2))
    (hper : ∀ a t, V a (t + 1) = V a t)
    (hmean : ∀ a, ∫ s in (0 : ℝ)..1, V a s = 0)
    (hne : ∀ a t, V a t ≠ 0)
    (hturn : ∀ a, HasTurningNumber
      (⟨antideriv (V a), (continuous_antideriv_uncurry V hV).comp (continuous_const.prodMk continuous_id)⟩,
       ⟨V a, hV.comp (continuous_const.prodMk continuous_id)⟩) n) :
    C(α, ImmersedCirclesComponent n) where
  toFun a :=
    ⟨(⟨antideriv (V a), (continuous_antideriv_uncurry V hV).comp (continuous_const.prodMk continuous_id)⟩,
      ⟨V a, hV.comp (continuous_const.prodMk continuous_id)⟩),
     ⟨⟨antideriv_periodic (hV.comp (continuous_const.prodMk continuous_id)) (hper a) (hmean a),
       hasDerivAt_antideriv (hV.comp (continuous_const.prodMk continuous_id)),
       hne a⟩,
      hturn a⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_antideriv_uncurry V hV)
    · exact ContinuousMap.continuous_of_continuous_uncurry _ hV

/-! ### Section 2: Base direction and canonical normalized angle lift -/

private noncomputable def baseDir (n : ℤ) : C(ImmersedCirclesComponent n, Circle) where
  toFun p := ⟨p.1.2 0 / (‖p.1.2 0‖ : ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (p.2.1.2.2 0))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hev : Continuous (fun p : ImmersedCirclesComponent n => p.1.2 0) :=
      (continuous_eval_const (0 : ℝ)).comp (continuous_snd.comp continuous_subtype_val)
    exact hev.div (Complex.continuous_ofReal.comp hev.norm)
      (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (p.2.1.2.2 0)))

private noncomputable def angleLift {n : ℤ} (p : ImmersedCirclesComponent n) (t : ℝ) : ℝ :=
  (Classical.choose p.2.2) t - (Classical.choose p.2.2) 0

private lemma angleLift_continuous {n : ℤ} (p : ImmersedCirclesComponent n) :
    Continuous (angleLift p) :=
  (Classical.choose_spec p.2.2).1.sub continuous_const

private lemma angleLift_zero {n : ℤ} (p : ImmersedCirclesComponent n) :
    angleLift p 0 = 0 :=
  sub_self _

private lemma angleLift_one {n : ℤ} (p : ImmersedCirclesComponent n) :
    angleLift p 1 = 2 * Real.pi * n :=
  (Classical.choose_spec p.2.2).2.2

private lemma angleLift_polar {n : ℤ} (p : ImmersedCirclesComponent n) (t : ℝ) :
    p.1.2 t = (baseDir n p : ℂ) * (‖p.1.2 t‖ : ℂ) * Complex.exp ((angleLift p t : ℂ) * Complex.I) := by
  have hspec := (Classical.choose_spec p.2.2).2.1
  have h0 := hspec 0
  have hne0 : (‖p.1.2 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (p.2.1.2.2 0))
  have hbase : (baseDir n p : ℂ) = Complex.exp ((Classical.choose p.2.2 0 : ℂ) * Complex.I) := by
    change p.1.2 0 / (‖p.1.2 0‖ : ℂ) = _
    rw [div_eq_iff hne0, mul_comm]
    exact h0
  conv_lhs => rw [hspec t]
  rw [hbase]
  have hexp_eq : Complex.exp ((Classical.choose p.2.2 0 : ℂ) * Complex.I) * (‖p.1.2 t‖ : ℂ) *
      Complex.exp ((angleLift p t : ℂ) * Complex.I) =
      (‖p.1.2 t‖ : ℂ) * (Complex.exp ((Classical.choose p.2.2 0 : ℂ) * Complex.I) *
      Complex.exp ((angleLift p t : ℂ) * Complex.I)) := by ring
  rw [hexp_eq, ← Complex.exp_add]
  congr 2
  unfold angleLift
  push_cast
  ring

private lemma angleLift_exp {n : ℤ} (p : ImmersedCirclesComponent n) (t : ℝ) :
    Complex.exp ((angleLift p t : ℂ) * Complex.I) =
      p.1.2 t / ((baseDir n p : ℂ) * (‖p.1.2 t‖ : ℂ)) := by
  have hne : (baseDir n p : ℂ) * (‖p.1.2 t‖ : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact Circle.coe_ne_zero _
    · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (p.2.1.2.2 t))
  rw [eq_div_iff hne, mul_comm]
  exact (angleLift_polar p t).symm

private lemma angleLift_add_one {n : ℤ} (p : ImmersedCirclesComponent n) (t : ℝ) :
    angleLift p (t + 1) = angleLift p t + 2 * Real.pi * n := by
  have hper : ∀ s, p.1.2 (s + 1) = p.1.2 s := deriv_periodic p.2.1.1 p.2.1.2.1
  have hexp : ∀ s, Complex.exp (((angleLift p (s + 1) - angleLift p s : ℝ) : ℂ) * Complex.I) = 1 := by
    intro s
    have h1 : Complex.exp ((angleLift p (s + 1) : ℂ) * Complex.I) =
        Complex.exp ((angleLift p s : ℂ) * Complex.I) := by
      rw [angleLift_exp, angleLift_exp, hper s]
    have hsub : ((angleLift p (s + 1) - angleLift p s : ℝ) : ℂ) * Complex.I =
        (angleLift p (s + 1) : ℂ) * Complex.I - (angleLift p s : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have hcont : Continuous (fun s => (angleLift p (s + 1) - angleLift p s) / (2 * Real.pi)) :=
    (((angleLift_continuous p).comp (continuous_id.add continuous_const)).sub
      (angleLift_continuous p)).div_const _
  have hint : ∀ s, ∃ k : ℤ, (angleLift p (s + 1) - angleLift p s) / (2 * Real.pi) = k := by
    intro s
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp s)
    refine ⟨k, ?_⟩
    have hmul : ((angleLift p (s + 1) - angleLift p s : ℝ) : ℂ) = k * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    have hreal : angleLift p (s + 1) - angleLift p s = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hmul
    rw [hreal, mul_div_cancel_right₀ _ (by positivity)]
  -- A continuous function ℝ → ℝ taking only integer values is constant
  have hconst : (angleLift p (t + 1) - angleLift p t) / (2 * Real.pi) =
      (angleLift p (0 + 1) - angleLift p 0) / (2 * Real.pi) := by
    obtain ⟨k₀, hk₀⟩ := hint 0
    have hclopen : IsClopen { s : ℝ | (angleLift p (s + 1) - angleLift p s) / (2 * Real.pi) = k₀ } := by
      refine ⟨?_, ?_⟩
      · exact isClosed_eq hcont continuous_const
      · have heq : { s : ℝ | (angleLift p (s + 1) - angleLift p s) / (2 * Real.pi) = k₀ } =
            { s : ℝ | |(angleLift p (s + 1) - angleLift p s) / (2 * Real.pi) - k₀| < 1 / 2 } := by
          ext s
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hs; rw [hs, sub_self, abs_zero]; norm_num
          · intro hs
            obtain ⟨k, hk⟩ := hint s
            rw [hk] at hs ⊢
            have hdiff : |(k - k₀ : ℤ)| < (1 : ℝ) / 2 := by simpa using hs
            have : (k - k₀ : ℤ) = 0 := by
              by_contra hne
              have hge : (1 : ℝ) ≤ |(k - k₀ : ℤ)| := by
                exact_mod_cast Int.one_le_abs hne
              linarith
            exact_mod_cast sub_eq_zero.mp this
        rw [heq]
        exact isOpen_lt (hcont.sub continuous_const).abs continuous_const
    have huniv := isClopen_iff.mp hclopen
    rcases huniv with hemp | hall
    · exfalso
      have h0mem : (0 : ℝ) ∈ (∅ : Set ℝ) := hemp ▸ hk₀
      exact h0mem
    · have htmem : t ∈ { s : ℝ | (angleLift p (s + 1) - angleLift p s) / (2 * Real.pi) = k₀ } := by
        rw [hall]; trivial
      exact htmem.trans hk₀.symm
  rw [zero_add, angleLift_zero, sub_zero, angleLift_one] at hconst
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiff : angleLift p (t + 1) - angleLift p t = 2 * Real.pi * n := by
    have := congrArg (· * (2 * Real.pi)) hconst
    field_simp [hpi] at this ⊢
    linarith
  linarith

private lemma norm_exp_I_sub_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) - 1 =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(x / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : (((x / 2 : ℝ) : ℂ) * Complex.I + ((-(x / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(x / 2) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin (x / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma abs_le_pi_div_two_mul_norm_exp_sub_one {x : ℝ} (hx : |x| ≤ Real.pi) :
    |x| ≤ (Real.pi / 2) * ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := by
  rw [norm_exp_I_sub_one]
  have hhalf : 0 ≤ |x| / 2 ∧ |x| / 2 ≤ Real.pi / 2 := ⟨by positivity, by linarith⟩
  have hsin : 2 / Real.pi * (|x| / 2) ≤ Real.sin (|x| / 2) :=
    Real.mul_le_sin hhalf.1 hhalf.2
  have habs_sin : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h]))]
    · rw [abs_of_nonpos h]
      have hneg : -x / 2 = -(x / 2) := by ring
      rw [hneg, Real.sin_neg, abs_of_nonpos]
      have hnn : 0 ≤ Real.sin (-x / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h])
      rw [hneg, Real.sin_neg] at hnn
      linarith
  rw [habs_sin]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc |x| = (Real.pi / 2) * (2 * (2 / Real.pi * (|x| / 2))) := by field_simp
    _ ≤ (Real.pi / 2) * (2 * Real.sin (|x| / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

private lemma continuous_angleLift_uncurry (n : ℤ) :
    Continuous (fun q : ImmersedCirclesComponent n × ℝ => angleLift q.1 q.2) := by
  let u : ImmersedCirclesComponent n → ℝ → ℂ :=
    fun p t => p.1.2 t / ((baseDir n p : ℂ) * (‖p.1.2 t‖ : ℂ))
  have hu : Continuous (fun q : ImmersedCirclesComponent n × ℝ => u q.1 q.2) := by
    have hev : Continuous (fun q : ImmersedCirclesComponent n × ℝ => q.1.1.2 q.2) :=
      continuous_eval.comp
        ((continuous_snd.comp continuous_subtype_val).prodMap continuous_id)
    have hbase : Continuous (fun q : ImmersedCirclesComponent n × ℝ => (baseDir n q.1 : ℂ)) :=
      continuous_subtype_val.comp ((baseDir n).continuous.comp continuous_fst)
    exact hev.div (hbase.mul (Complex.continuous_ofReal.comp hev.norm)) (fun q =>
      mul_ne_zero (Circle.coe_ne_zero _)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (q.1.2.1.2.2 q.2))))
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, t₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := |t₀| + 1
  let K : Set ℝ := Set.Icc (-M) M
  have hK : IsCompact K := isCompact_Icc
  let η : ℝ := min 1 (ε / (2 * Real.pi))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have htube : ∃ U ∈ 𝓝 p₀, ∀ p ∈ U, ∀ t ∈ K, ‖u p t - u p₀ t‖ < η := by
    let g : ImmersedCirclesComponent n × ℝ → ℝ := fun q => ‖u q.1 q.2 - u p₀ q.2‖
    have hg : Continuous g :=
      (hu.sub ((hu.comp (continuous_const.prodMk continuous_id)).comp continuous_snd)).norm
    have hopen : IsOpen (g ⁻¹' Set.Iio η) := isOpen_Iio.preimage hg
    have hsub : {p₀} ×ˢ K ⊆ g ⁻¹' Set.Iio η := by
      rintro ⟨p, t⟩ ⟨hp, _⟩
      simp only [Set.mem_singleton_iff] at hp
      subst hp
      simpa [g] using hη
    obtain ⟨U, W, hU, _, hp₀, hKW, hUW⟩ := generalized_tube_lemma isCompact_singleton hK hopen hsub
    exact ⟨U, hU.mem_nhds (hp₀ rfl), fun p hp t ht => hUW (Set.mk_mem_prod hp (hKW ht))⟩
  obtain ⟨U, hU, hU_bound⟩ := htube
  have hcont_t₀ : ContinuousAt (angleLift p₀) t₀ := (angleLift_continuous p₀).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_t₀ (ε / 2) (half_pos hε)
  let δ' : ℝ := min 1 δ
  have hδ' : 0 < δ' := lt_min zero_lt_one hδ_pos
  have hmem : U ×ˢ Metric.ball t₀ δ' ∈ 𝓝 (p₀, t₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU (Metric.ball_mem_nhds t₀ hδ')
  filter_upwards [hmem] with ⟨p, t⟩ ⟨hp, ht⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht_K : t ∈ K := by
    have h1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have h2 : |t| ≤ |t - t₀| + |t₀| := by simpa [sub_add_cancel] using abs_add_le (t - t₀) t₀
    exact abs_le.mp (by linarith)
  -- Show |angleLift p s - angleLift p₀ s| < π for all s ∈ K
  have hlt_pi : ∀ s ∈ K, |angleLift p s - angleLift p₀ s| < Real.pi := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁K, hs₁⟩ := hnot
    let d : ℝ → ℝ := fun s => angleLift p s - angleLift p₀ s
    have hd_cont : Continuous d := (angleLift_continuous p).sub (angleLift_continuous p₀)
    have h0K : (0 : ℝ) ∈ K := ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩
    have hd0 : d 0 = 0 := by simp [d, angleLift_zero]
    -- By IVT on [min 0 s₁, max 0 s₁], there is s₂ ∈ K with |d s₂| = π
    have hs₂ : ∃ s₂ ∈ K, |d s₂| = Real.pi := by
      have hconn : IsPreconnected (Set.uIcc 0 s₁) := isPreconnected_uIcc
      have hmem_im : Real.pi ∈ (fun s => |d s|) '' Set.uIcc 0 s₁ := by
        have h0_in : (0 : ℝ) ∈ (fun s => |d s|) '' Set.uIcc 0 s₁ :=
          ⟨0, Set.left_mem_uIcc, by simp [hd0]⟩
        have hs1_in : |d s₁| ∈ (fun s => |d s|) '' Set.uIcc 0 s₁ :=
          ⟨s₁, Set.right_mem_uIcc, rfl⟩
        exact (hconn.image _ hd_cont.abs.continuousOn).Icc_subset h0_in hs1_in ⟨le_of_lt Real.pi_pos, hs₁⟩
      obtain ⟨s₂, hs₂_u, hs₂_eq⟩ := hmem_im
      exact ⟨s₂, Set.uIcc_subset_Icc h0K hs₁K hs₂_u, hs₂_eq⟩
    obtain ⟨s₂, hs₂K, hs₂_eq⟩ := hs₂
    have hnorm2 : ‖Complex.exp ((d s₂ : ℂ) * Complex.I) - 1‖ = 2 := by
      rw [norm_exp_I_sub_one]
      have : |Real.sin (d s₂ / 2)| = 1 := by
        rcases abs_eq (le_of_lt Real.pi_pos) |>.mp hs₂_eq with hpos | hneg
        · rw [hpos, Real.sin_pi_div_two, abs_one]
        · rw [hneg, neg_div, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one]
      rw [this, mul_one]
    have hnorm_u : ‖Complex.exp ((d s₂ : ℂ) * Complex.I) - 1‖ = ‖u p s₂ - u p₀ s₂‖ := by
      have hu1 : u p s₂ = Complex.exp ((angleLift p s₂ : ℂ) * Complex.I) := (angleLift_exp p s₂).symm
      have hu0 : u p₀ s₂ = Complex.exp ((angleLift p₀ s₂ : ℂ) * Complex.I) := (angleLift_exp p₀ s₂).symm
      rw [hu1, hu0]
      have hfac : Complex.exp ((angleLift p s₂ : ℂ) * Complex.I) -
          Complex.exp ((angleLift p₀ s₂ : ℂ) * Complex.I) =
          Complex.exp ((angleLift p₀ s₂ : ℂ) * Complex.I) *
            (Complex.exp ((d s₂ : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; dsimp [d]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hlt1 : ‖u p s₂ - u p₀ s₂‖ < 1 := lt_of_lt_of_le (hU_bound p hp s₂ hs₂K) (min_le_left _ _)
    linarith
  have hbd1 : |angleLift p t - angleLift p₀ t| < ε / 2 := by
    have hnorm_eq : ‖Complex.exp (((angleLift p t - angleLift p₀ t : ℝ) : ℂ) * Complex.I) - 1‖ =
        ‖u p t - u p₀ t‖ := by
      have hu1 : u p t = Complex.exp ((angleLift p t : ℂ) * Complex.I) := (angleLift_exp p t).symm
      have hu0 : u p₀ t = Complex.exp ((angleLift p₀ t : ℂ) * Complex.I) := (angleLift_exp p₀ t).symm
      rw [hu1, hu0]
      have hfac : Complex.exp ((angleLift p t : ℂ) * Complex.I) -
          Complex.exp ((angleLift p₀ t : ℂ) * Complex.I) =
          Complex.exp ((angleLift p₀ t : ℂ) * Complex.I) *
            (Complex.exp (((angleLift p t - angleLift p₀ t : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hle := abs_le_pi_div_two_mul_norm_exp_sub_one (le_of_lt (hlt_pi t ht_K))
    rw [hnorm_eq] at hle
    have hlt_eta : ‖u p t - u p₀ t‖ < ε / (2 * Real.pi) :=
      lt_of_lt_of_le (hU_bound p hp t ht_K) (min_le_right _ _)
    have hpi : 0 < Real.pi := Real.pi_pos
    calc |angleLift p t - angleLift p₀ t|
        ≤ (Real.pi / 2) * ‖u p t - u p₀ t‖ := hle
      _ < (Real.pi / 2) * (ε / (2 * Real.pi)) := mul_lt_mul_of_pos_left hlt_eta (by positivity)
      _ = ε / 4 := by field_simp; ring
      _ < ε / 2 := by linarith
  have hbd2 : |angleLift p₀ t - angleLift p₀ t₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ (lt_of_lt_of_le ht (min_le_right _ _))
  rw [Real.dist_eq]
  calc |angleLift p t - angleLift p₀ t₀|
      = |(angleLift p t - angleLift p₀ t) + (angleLift p₀ t - angleLift p₀ t₀)| := by ring_nf
    _ ≤ |angleLift p t - angleLift p₀ t| + |angleLift p₀ t - angleLift p₀ t₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hbd1 hbd2
    _ = ε := by ring

/-! ### Section 3: Standard immersed circles of turning number `n` -/

private noncomputable def stdVel0 (t : ℝ) : ℂ :=
  ((Real.cos (2 * Real.pi * t) : ℂ) + Complex.I * (Real.cos (4 * Real.pi * t) : ℂ)) / (1 + Complex.I)

private lemma one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private lemma stdVel0_ne_zero (t : ℝ) : stdVel0 t ≠ 0 := by
  unfold stdVel0
  apply div_ne_zero _ one_add_I_ne_zero
  intro h
  have hre : Real.cos (2 * Real.pi * t) = 0 := by
    have := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] using this
  have him : Real.cos (4 * Real.pi * t) = 0 := by
    have := congrArg Complex.im h
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, Complex.zero_im] using this
  have hdouble : Real.cos (4 * Real.pi * t) = 2 * (Real.cos (2 * Real.pi * t)) ^ 2 - 1 := by
    have : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
    rw [this, Real.cos_two_mul]
  rw [hre, him] at hdouble
  norm_num at hdouble

private lemma stdVel0_zero : stdVel0 0 = 1 := by
  unfold stdVel0
  simp [div_self one_add_I_ne_zero]

private lemma stdVel0_periodic (t : ℝ) : stdVel0 (t + 1) = stdVel0 t := by
  unfold stdVel0
  have h1 : Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have h2 : Real.cos (4 * Real.pi * (t + 1)) = Real.cos (4 * Real.pi * t) := by
    have : 4 * Real.pi * (t + 1) = 4 * Real.pi * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  rw [h1, h2]

private lemma stdVel0_integral : ∫ t in (0 : ℝ)..1, stdVel0 t = 0 := by
  unfold stdVel0
  rw [intervalIntegral.integral_div]
  have h1 : ∫ t in (0 : ℝ)..1, (Real.cos (2 * Real.pi * t) : ℂ) = 0 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => ((Real.sin (2 * Real.pi * s) / (2 * Real.pi) : ℝ) : ℂ))
          (Real.cos (2 * Real.pi * t) : ℂ) t := by
      intro t _
      have hr : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * t)) t := by
        have hc := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * Real.pi))
        have hdiv := hc.div_const (2 * Real.pi)
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have heq : Real.cos (2 * Real.pi * t) * (2 * Real.pi * 1) / (2 * Real.pi) =
            Real.cos (2 * Real.pi * t) := by
          rw [mul_one, mul_div_cancel_right₀ _ hpi]
        rwa [heq] at hdiv
      exact hr.ofReal_comp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  have h2 : ∫ t in (0 : ℝ)..1, (Real.cos (4 * Real.pi * t) : ℂ) = 0 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => ((Real.sin (4 * Real.pi * s) / (4 * Real.pi) : ℝ) : ℂ))
          (Real.cos (4 * Real.pi * t) : ℂ) t := by
      intro t _
      have hr : HasDerivAt (fun s : ℝ => Real.sin (4 * Real.pi * s) / (4 * Real.pi))
          (Real.cos (4 * Real.pi * t)) t := by
        have hc := (Real.hasDerivAt_sin (4 * Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul (4 * Real.pi))
        have hdiv := hc.div_const (4 * Real.pi)
        have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
        have heq : Real.cos (4 * Real.pi * t) * (4 * Real.pi * 1) / (4 * Real.pi) =
            Real.cos (4 * Real.pi * t) := by
          rw [mul_one, mul_div_cancel_right₀ _ hpi]
        rwa [heq] at hdiv
      exact hr.ofReal_comp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
    have hsin4 : Real.sin (4 * Real.pi) = 0 := by
      have : (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) := by ring
      rw [this, Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul]
    simp [hsin4]
  have hc1 : IntervalIntegrable (fun t : ℝ => (Real.cos (2 * Real.pi * t) : ℂ)) MeasureTheory.volume 0 1 :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  have hc2 : IntervalIntegrable (fun t : ℝ => Complex.I * (Real.cos (4 * Real.pi * t) : ℂ)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul, h1, h2]
  simp

private lemma stdVel0_turning :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, stdVel0 t = (‖stdVel0 t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 0 := by
  let w : ℝ → ℂ := fun t =>
    Complex.I * ((Real.cos (2 * Real.pi * t) : ℂ) + Complex.I * (Real.cos (4 * Real.pi * t) : ℂ))
  have hw_cont : Continuous w :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))
  have hw_slit : ∀ t, w t ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    by_cases h : Real.cos (2 * Real.pi * t) = 0
    · left
      have hdouble : Real.cos (4 * Real.pi * t) = 2 * (Real.cos (2 * Real.pi * t)) ^ 2 - 1 := by
        have : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
        rw [this, Real.cos_two_mul]
      rw [h] at hdouble
      have hre : (w t).re = -Real.cos (4 * Real.pi * t) := by
        simp only [w, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
          zero_add, zero_sub]
      linarith
    · right
      have him : (w t).im = Real.cos (2 * Real.pi * t) := by
        simp only [w, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
          zero_add, add_zero, sub_zero]
      rw [him]
      exact h
  refine ⟨fun t => Complex.arg (w t) - 3 * Real.pi / 4, ?_, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg (hw_slit t)).comp hw_cont.continuousAt).sub continuous_const
  · intro t
    have hpolar := Complex.norm_mul_exp_arg_mul_I (w t)
    have h1I : (1 + Complex.I : ℂ) = (Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      have hcos : Complex.cos (((Real.pi / 4 : ℝ) : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
      have hsin : Complex.sin (((Real.pi / 4 : ℝ) : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
      rw [hcos, hsin]
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      apply Complex.ext <;> simp [mul_add, div_eq_mul_inv] <;> nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      have hcos : Complex.cos (((Real.pi / 2 : ℝ) : ℂ)) = 0 := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
      have hsin : Complex.sin (((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
      rw [hcos, hsin]; simp
    have hnorm_w : ‖stdVel0 t‖ = ‖w t‖ / Real.sqrt 2 := by
      unfold stdVel0
      rw [norm_div]
      have h1 : ‖w t‖ = ‖(Real.cos (2 * Real.pi * t) : ℂ) + Complex.I * (Real.cos (4 * Real.pi * t) : ℂ)‖ := by
        simp [w]
      have h2 : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [h1I, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h1, h2]
    have hnum : (Real.cos (2 * Real.pi * t) : ℂ) + Complex.I * (Real.cos (4 * Real.pi * t) : ℂ) =
        -Complex.I * w t := by
      simp [w, ← mul_assoc]
    rw [hnorm_w]
    unfold stdVel0
    conv_lhs => rw [hnum, h1I, ← hpolar]
    have hnegI : (-Complex.I : ℂ) = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero,
        ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
      simp
    rw [hnegI]
    have hsq0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [div_eq_iff (mul_ne_zero hsq0 (Complex.exp_ne_zero _))]
    have hexp_comb : Complex.exp (((Complex.arg (w t) - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (w t) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
          (↑‖w t‖ * Complex.exp ((Complex.arg (w t) : ℂ) * Complex.I))
        = ↑‖w t‖ * (Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg (w t) : ℂ) * Complex.I)) := by ring
      _ = ↑‖w t‖ * (Complex.exp (((Complex.arg (w t) - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by rw [hexp_comb]
      _ = (((‖w t‖ / Real.sqrt 2 : ℝ) : ℂ)) *
          Complex.exp (((Complex.arg (w t) - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
          ((Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
            have hmul : (‖w t‖ : ℂ) = (((‖w t‖ / Real.sqrt 2 : ℝ) : ℂ)) * (Real.sqrt 2 : ℂ) := by
              rw [Complex.ofReal_div, div_mul_cancel₀ _ hsq0]
            conv_lhs => rw [hmul]
            ring
  · have hw01 : w 1 = w 0 := by
      simp only [w]
      have h1 : Real.cos (2 * Real.pi * 1) = Real.cos (2 * Real.pi * 0) := by
        simp [Real.cos_two_pi]
      have h2 : Real.cos (4 * Real.pi * 1) = Real.cos (4 * Real.pi * 0) := by
        have : (4 * Real.pi * 1 : ℝ) = 0 + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.cos_add_nat_mul_two_pi]; simp
      rw [h1, h2]
    dsimp only
    rw [hw01, sub_self]

private noncomputable def stdVel (n : ℤ) (u : Circle) (t : ℝ) : ℂ :=
  if n = 0 then (u : ℂ) * stdVel0 t
  else (u : ℂ) * Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)

private lemma stdVel_continuous (n : ℤ) :
    Continuous (fun q : Circle × ℝ => stdVel n q.1 q.2) := by
  by_cases hn : n = 0
  · simp only [stdVel, hn, ↓reduceIte]
    refine (continuous_subtype_val.comp continuous_fst).mul ?_
    unfold stdVel0
    exact (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_snd))))).div_const _)
  · simp only [stdVel, hn, ↓reduceIte]
    refine (continuous_subtype_val.comp continuous_fst).mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul continuous_const)

private lemma stdVel_periodic (n : ℤ) (u : Circle) (t : ℝ) :
    stdVel n u (t + 1) = stdVel n u t := by
  by_cases hn : n = 0
  · simp only [stdVel, hn, ↓reduceIte, stdVel0_periodic]
  · simp only [stdVel, hn, ↓reduceIte]
    congr 1
    have hsplit : (((2 * Real.pi * (n : ℝ) * (t + 1) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdVel_integral (n : ℤ) (u : Circle) :
    ∫ t in (0 : ℝ)..1, stdVel n u t = 0 := by
  by_cases hn : n = 0
  · simp only [stdVel, hn, ↓reduceIte, intervalIntegral.integral_const_mul, stdVel0_integral, mul_zero]
  · simp only [stdVel, hn, ↓reduceIte, intervalIntegral.integral_const_mul]
    have hne : (2 * Real.pi * (n : ℝ) : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      have h1 : (2 * Real.pi * (n : ℝ)) ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn)
      exact_mod_cast h1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ => Complex.exp (((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I) /
            ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => (((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I))
          ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.const_mul ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I)
        have heq_f : (fun s : ℝ => ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) * (s : ℂ)) =
            (fun s : ℝ => (((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I)) := by
          ext s; push_cast; ring
        rw [heq_f, mul_one] at h2
        exact h2
      have hexp := hlin.cexp.div_const ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I)
      have heq_d : Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I) *
          ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) /
          ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I) :=
        mul_div_cancel_right₀ _ hne
      rw [heq_d] at hexp
      exact hexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).intervalIntegrable 0 1)]
    have h1 : Complex.exp (((2 * Real.pi * (n : ℝ) * 1 : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (((2 * Real.pi * (n : ℝ) * 1 : ℝ) : ℂ) * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

private lemma stdVel_ne_zero (n : ℤ) (u : Circle) (t : ℝ) : stdVel n u t ≠ 0 := by
  by_cases hn : n = 0
  · simp only [stdVel, hn, ↓reduceIte]
    exact mul_ne_zero (Circle.coe_ne_zero u) (stdVel0_ne_zero t)
  · simp only [stdVel, hn, ↓reduceIte]
    exact mul_ne_zero (Circle.coe_ne_zero u) (Complex.exp_ne_zero _)

private lemma stdVel_zero (n : ℤ) (u : Circle) : stdVel n u 0 = (u : ℂ) := by
  by_cases hn : n = 0
  · simp [stdVel, hn, stdVel0_zero]
  · simp [stdVel, hn]

private lemma stdVel_turning (n : ℤ) (u : Circle) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, stdVel n u t = (‖stdVel n u t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * n := by
  have hu : (u : ℂ) = Complex.exp ((Complex.arg (u : ℂ) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h.symm
  by_cases hn : n = 0
  · subst hn
    obtain ⟨θ₀, hθ₀_cont, hθ₀_pol, hθ₀_diff⟩ := stdVel0_turning
    refine ⟨fun t => Complex.arg (u : ℂ) + θ₀ t, continuous_const.add hθ₀_cont, ?_, ?_⟩
    · intro t
      simp only [stdVel, ↓reduceIte]
      rw [norm_mul, Circle.norm_coe, one_mul]
      conv_lhs => rw [hu, hθ₀_pol t]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    · simp only [Int.cast_zero, mul_zero]; linarith
  · refine ⟨fun t => Complex.arg (u : ℂ) + 2 * Real.pi * (n : ℝ) * t,
      continuous_const.add (continuous_const.mul continuous_id), ?_, ?_⟩
    · intro t
      simp only [stdVel, hn, ↓reduceIte]
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.ofReal_one, one_mul]
      conv_lhs => rw [hu]
      push_cast
      rw [add_mul, Complex.exp_add]
    · ring

private noncomputable def stdCurve (n : ℤ) : C(Circle, ImmersedCirclesComponent n) :=
  mkCurve (stdVel n) (stdVel_continuous n) (stdVel_periodic n) (stdVel_integral n)
    (stdVel_ne_zero n) (fun u => stdVel_turning n u)

private lemma baseDir_comp_stdCurve (n : ℤ) :
    (baseDir n).comp (stdCurve n) = ContinuousMap.id Circle := by
  ext u
  change (stdVel n u 0 / (‖stdVel n u 0‖ : ℂ)) = (u : ℂ)
  rw [stdVel_zero, Circle.norm_coe, Complex.ofReal_one, div_one]

/-! ### Section 4: Exponential-tilt zero-mean projection -/

private def HasZeroInIntConv (w : ℝ → ℂ) : Prop :=
  ∀ ξ : Circle, ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < ((star (ξ : ℂ)) * w t).re

private lemma hasZeroInIntConv_of_integral_zero {w : ℝ → ℂ}
    (hw : Continuous w) (hne : ∀ t, w t ≠ 0) (hmean : ∫ t in (0 : ℝ)..1, w t = 0) :
    HasZeroInIntConv w := by
  intro ξ
  by_contra hnot
  push Not at hnot
  let f : ℝ → ℝ := fun t => ((star (ξ : ℂ)) * w t).re
  let g : ℝ → ℝ := fun t => ((star (ξ : ℂ)) * w t).im
  have hf_cont : Continuous f := Complex.continuous_re.comp (continuous_const.mul hw)
  have hg_cont : Continuous g := Complex.continuous_im.comp (continuous_const.mul hw)
  have hmul_int : ∫ t in (0 : ℝ)..1, (star (ξ : ℂ)) * w t = 0 := by
    rw [intervalIntegral.integral_const_mul, hmean, mul_zero]
  have hmul_cont : Continuous (fun t => (star (ξ : ℂ)) * w t) := continuous_const.mul hw
  have hf_int : ∫ t in (0 : ℝ)..1, f t = 0 := by
    have h := congrArg Complex.re hmul_int
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hmul_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    change Complex.reCLM (∫ t in (0 : ℝ)..1, (star (ξ : ℂ)) * w t) = 0 at h
    rw [← hcomm] at h
    exact h
  have hg_int : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have h := congrArg Complex.im hmul_int
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hmul_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    change Complex.imCLM (∫ t in (0 : ℝ)..1, (star (ξ : ℂ)) * w t) = 0 at h
    rw [← hcomm] at h
    exact h
  -- Since f ≤ 0 on [0, 1] and ∫₀¹ f = 0, f = 0 on [0, 1]
  have hf_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
    intro t ht
    by_contra hft
    have hlt : f t < 0 := lt_of_le_of_ne (hnot t ht) hft
    have hneg_pos : 0 < -f t := neg_pos.mpr hlt
    have hneg_int : 0 < ∫ s in (0 : ℝ)..1, (-f s) :=
      intervalIntegral.integral_pos zero_lt_one (hf_cont.neg.continuousOn)
        (fun s hs => neg_nonneg.mpr (hnot s (Set.Ioc_subset_Icc_self hs))) ⟨t, ht, hneg_pos⟩
    rw [intervalIntegral.integral_neg, hf_int, neg_zero] at hneg_int
    exact lt_irrefl 0 hneg_int
  -- Therefore g ≠ 0 on [0, 1]
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht hgt
    have hprod : (star (ξ : ℂ)) * w t = 0 := Complex.ext (hf_zero t ht) hgt
    have hξne : (star (ξ : ℂ)) ≠ 0 := star_ne_zero.mpr (Circle.coe_ne_zero ξ)
    exact (mul_ne_zero hξne (hne t)) hprod
  -- By IVT, g has constant strict sign on [0, 1], contradicting ∫₀¹ g = 0
  have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
  rcases lt_or_gt_of_ne (hg_ne 0 ⟨le_refl 0, zero_le_one⟩) with hg0 | hg0
  · have hg_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have h0_mem : (0 : ℝ) ∈ g '' Set.Icc 0 1 :=
        (hconn.image g hg_cont.continuousOn).Icc_subset
          ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩ ⟨t, ht, rfl⟩ ⟨le_of_lt hg0, hge⟩
      obtain ⟨s, hs, hgs⟩ := h0_mem
      exact hg_ne s hs hgs
    have hpos : 0 < ∫ s in (0 : ℝ)..1, (-g s) :=
      intervalIntegral.integral_pos zero_lt_one (hg_cont.neg.continuousOn)
        (fun s hs => neg_nonneg.mpr (le_of_lt (hg_neg s (Set.Ioc_subset_Icc_self hs))))
        ⟨0, ⟨le_refl 0, zero_le_one⟩, neg_pos.mpr hg0⟩
    rw [intervalIntegral.integral_neg, hg_int, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < g t := by
      intro t ht
      by_contra hle
      push Not at hle
      have h0_mem : (0 : ℝ) ∈ g '' Set.Icc 0 1 :=
        (hconn.image g hg_cont.continuousOn).Icc_subset
          ⟨t, ht, rfl⟩ ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩ ⟨hle, le_of_lt hg0⟩
      obtain ⟨s, hs, hgs⟩ := h0_mem
      exact hg_ne s hs hgs
    have hpos : 0 < ∫ s in (0 : ℝ)..1, g s :=
      intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn
        (fun s hs => le_of_lt (hg_pos s (Set.Ioc_subset_Icc_self hs)))
        ⟨0, ⟨le_refl 0, zero_le_one⟩, hg0⟩
    rw [hg_int] at hpos
    exact lt_irrefl 0 hpos

private noncomputable def tiltEnergy (w : ℝ → ℂ) (z : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp ((star z * w t).re)

private lemma tiltEnergy_zero (w : ℝ → ℂ) : tiltEnergy w 0 = 1 := by
  simp [tiltEnergy]

private lemma tiltEnergy_continuous {α : Type*} [TopologicalSpace α]
    (W : α → ℝ → ℂ) (hW : Continuous (fun q : α × ℝ => W q.1 q.2)) :
    Continuous (fun q : α × ℂ => tiltEnergy (W q.1) q.2) := by
  -- Use continuous_antideriv_uncurry-style bound or direct uniform continuity on [0, 1]
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, z₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let F : (α × ℂ) × ℝ → ℝ := fun q => Real.exp ((star q.1.2 * W q.1.1 q.2).re)
  have hF : Continuous F :=
    Real.continuous_exp.comp
      (Complex.continuous_re.comp
        ((continuous_star.comp (continuous_snd.comp continuous_fst)).mul
          (hW.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
  have hopen : IsOpen { q : (α × ℂ) × ℝ | |F q - F ((a₀, z₀), q.2)| < ε } :=
    isOpen_lt (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hsub : {(a₀, z₀)} ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      { q : (α × ℂ) × ℝ | |F q - F ((a₀, z₀), q.2)| < ε } := by
    rintro ⟨⟨a, z⟩, t⟩ ⟨h1, _⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using hε
  obtain ⟨U, V, hU, _, hmem, hIV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  filter_upwards [hU.mem_nhds (hmem rfl)] with ⟨a, z⟩ haz
  rw [Real.dist_eq]
  unfold tiltEnergy
  have hcont1 : Continuous (fun t => F ((a, z), t)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hcont0 : Continuous (fun t => F ((a₀, z₀), t)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont0.intervalIntegrable 0 1)]
  have hle : |∫ t in (0 : ℝ)..1, (F ((a, z), t) - F ((a₀, z₀), t))| < ε := by
    have hlt_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F ((a, z), t) - F ((a₀, z₀), t)| < ε :=
      fun t ht => hUV ⟨haz, hIV ht⟩
    obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_refl 0, zero_le_one⟩⟩
      (hcont1.sub hcont0).abs.continuousOn
    have hbound : ‖∫ t in (0 : ℝ)..1, (F ((a, z), t) - F ((a₀, z₀), t))‖ ≤
        |F ((a, z), t₁) - F ((a₀, z₀), t₁)| * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hmax (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at ht)))
    rw [Real.norm_eq_abs] at hbound
    calc |∫ t in (0 : ℝ)..1, (F ((a, z), t) - F ((a₀, z₀), t))|
        ≤ |F ((a, z), t₁) - F ((a₀, z₀), t₁)| * |1 - 0| := hbound
      _ = |F ((a, z), t₁) - F ((a₀, z₀), t₁)| := by norm_num
      _ < ε := hlt_pt t₁ ht₁
  exact hle

private lemma tiltEnergy_strict_midpoint {w : ℝ → ℂ} (hw : Continuous w)
    (hconv : HasZeroInIntConv w) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    2 * tiltEnergy w ((z₁ + z₂) / 2) < tiltEnergy w z₁ + tiltEnergy w z₂ := by
  let m : ℂ := (z₁ + z₂) / 2
  let d : ℂ := (z₂ - z₁) / 2
  have hd_ne : d ≠ 0 := by
    intro h
    apply hne
    have : z₂ - z₁ = 0 := by
      have := congrArg (· * 2) h
      simpa [d] using this
    exact (sub_eq_zero.mp this).symm
  let ξ : Circle := ⟨d / (‖d‖ : ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hd_ne)⟩
  obtain ⟨t₀, ht₀, hpos₀⟩ := hconv ξ
  have hd_pos : 0 < (star d * w t₀).re := by
    have heq : star d * w t₀ = (‖d‖ : ℂ) * (star (ξ : ℂ) * w t₀) := by
      have hξ : (ξ : ℂ) = d / (‖d‖ : ℂ) := rfl
      have hnd : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd_ne)
      have hstar_xi : star (ξ : ℂ) = star d / (‖d‖ : ℂ) := by
        rw [hξ, star_div₀]
        congr 1
        exact Complex.conj_ofReal _
      rw [hstar_xi]
      have : (‖d‖ : ℂ) * (star d / (‖d‖ : ℂ) * w t₀) = ((‖d‖ : ℂ) / (‖d‖ : ℂ)) * (star d * w t₀) := by ring
      rw [this, div_self hnd, one_mul]
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (norm_pos_iff.mpr hd_ne) hpos₀
  let φ : ℝ → ℝ := fun t =>
    Real.exp ((star z₁ * w t).re) + Real.exp ((star z₂ * w t).re) -
      2 * Real.exp ((star m * w t).re)
  have hφ_eq : ∀ t, φ t = Real.exp ((star m * w t).re) *
      (Real.exp ((star d * w t).re / 2) - Real.exp (-((star d * w t).re / 2))) ^ 2 := by
    intro t
    have h1 : (star z₁ * w t).re = (star m * w t).re - (star d * w t).re := by
      have : z₁ = m - d := by dsimp [m, d]; ring
      rw [this, star_sub, sub_mul, Complex.sub_re]
    have h2 : (star z₂ * w t).re = (star m * w t).re + (star d * w t).re := by
      have : z₂ = m + d := by dsimp [m, d]; ring
      rw [this, star_add, add_mul, Complex.add_re]
    change Real.exp ((star z₁ * w t).re) + Real.exp ((star z₂ * w t).re) - 2 * Real.exp ((star m * w t).re) = _
    rw [h1, h2, Real.exp_sub, Real.exp_add]
    set a := (star m * w t).re
    set b := (star d * w t).re
    have hexp_b : Real.exp b = Real.exp (b / 2) * Real.exp (b / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_nb : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : Real.exp (b / 2) * Real.exp (-(b / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hdiv : Real.exp a / Real.exp b = Real.exp a * Real.exp (-b) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hdiv, hexp_b, hexp_nb]
    calc Real.exp a * (Real.exp (-(b / 2)) * Real.exp (-(b / 2))) +
          Real.exp a * (Real.exp (b / 2) * Real.exp (b / 2)) - 2 * Real.exp a
        = Real.exp a * ((Real.exp (b / 2) - Real.exp (-(b / 2))) ^ 2 +
            2 * (Real.exp (b / 2) * Real.exp (-(b / 2)) - 1)) := by ring
      _ = Real.exp a * (Real.exp (b / 2) - Real.exp (-(b / 2))) ^ 2 := by rw [hprod]; ring
  have hφ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ t := by
    intro t _
    rw [hφ_eq t]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
  have hφ_pos : 0 < φ t₀ := by
    rw [hφ_eq t₀]
    apply mul_pos (Real.exp_pos _)
    apply sq_pos_of_ne_zero
    intro hzero
    have heq := sub_eq_zero.mp hzero
    have harg := Real.exp_injective heq
    linarith [hd_pos]
  have hφ_cont : Continuous φ :=
    ((Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))).add
      (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw)))).sub
      (continuous_const.mul (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))))
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, φ t :=
    intervalIntegral.integral_pos zero_lt_one hφ_cont.continuousOn (fun t ht => hφ_nonneg t (Set.Ioc_subset_Icc_self ht)) ⟨t₀, ht₀, hφ_pos⟩
  have h1 : IntervalIntegrable (fun t => Real.exp ((star z₁ * w t).re)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => Real.exp ((star z₂ * w t).re)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun t => 2 * Real.exp ((star m * w t).re)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw)))).intervalIntegrable _ _
  have hsplit : ∫ t in (0 : ℝ)..1, φ t =
      tiltEnergy w z₁ + tiltEnergy w z₂ - 2 * tiltEnergy w m := by
    change ∫ t in (0 : ℝ)..1, (Real.exp ((star z₁ * w t).re) + Real.exp ((star z₂ * w t).re) - 2 * Real.exp ((star m * w t).re)) = _
    rw [intervalIntegral.integral_sub (h1.add h2) hm, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul]
    rfl
  linarith

private lemma tiltEnergy_unique_min {w : ℝ → ℂ} (hw : Continuous w)
    (hconv : HasZeroInIntConv w) {z₁ z₂ : ℂ}
    (h1 : ∀ z, tiltEnergy w z₁ ≤ tiltEnergy w z)
    (h2 : ∀ z, tiltEnergy w z₂ ≤ tiltEnergy w z) : z₁ = z₂ := by
  by_contra hne
  have hstrict := tiltEnergy_strict_midpoint hw hconv hne
  have hm1 := h1 ((z₁ + z₂) / 2)
  have hm2 := h2 ((z₁ + z₂) / 2)
  linarith

private lemma tiltEnergy_isMin_zero_of_integral_zero {w : ℝ → ℂ} (hw : Continuous w)
    (hmean : ∫ t in (0 : ℝ)..1, w t = 0) (z : ℂ) :
    tiltEnergy w 0 ≤ tiltEnergy w z := by
  rw [tiltEnergy_zero]
  have hle : ∀ t, 1 + (star z * w t).re ≤ Real.exp ((star z * w t).re) :=
    fun t => by linarith [Real.add_one_le_exp ((star z * w t).re)]
  have hcont_l : Continuous (fun t => 1 + (star z * w t).re) :=
    continuous_const.add (Complex.continuous_re.comp (continuous_const.mul hw))
  have hcont_r : Continuous (fun t => Real.exp ((star z * w t).re)) :=
    Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))
  have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (hcont_l.intervalIntegrable 0 1) (hcont_r.intervalIntegrable 0 1) (fun t _ => hle t)
  have hre_zero : ∫ t in (0 : ℝ)..1, (star z * w t).re = 0 := by
    have hmul : ∫ t in (0 : ℝ)..1, star z * w t = 0 := by
      rw [intervalIntegral.integral_const_mul, hmean, mul_zero]
    have h := congrArg Complex.re hmul
    have hmul_cont : Continuous (fun t => star z * w t) := continuous_const.mul hw
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hmul_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    change Complex.reCLM (∫ t in (0 : ℝ)..1, star z * w t) = 0 at h
    rw [← hcomm] at h
    exact h
  have hcont_re : Continuous (fun t => (star z * w t).re) :=
    Complex.continuous_re.comp (continuous_const.mul hw)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hcont_re.intervalIntegrable 0 1),
    intervalIntegral.integral_const, hre_zero] at hint_le
  simpa [tiltEnergy] using hint_le

private lemma integral_tilted_eq_zero_of_isMin {w : ℝ → ℂ} (hw : Continuous w)
    {z₀ : ℂ} (hmin : ∀ z, tiltEnergy w z₀ ≤ tiltEnergy w z) :
    ∫ t in (0 : ℝ)..1, (Real.exp ((star z₀ * w t).re) : ℂ) * w t = 0 := by
  -- For every d : ℂ, show (star d * ∫ exp(...) w).re ≥ 0
  have hdir : ∀ d : ℂ, 0 ≤ (star d * ∫ t in (0 : ℝ)..1, (Real.exp ((star z₀ * w t).re) : ℂ) * w t).re := by
    intro d
    obtain ⟨t₂, _, hmax_b⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_refl 0, zero_le_one⟩⟩
      (Complex.continuous_re.comp (continuous_const.mul hw)).abs.continuousOn
    let B : ℝ := |(star d * w t₂).re| + 1
    have hB_pos : 0 < B := by positivity
    obtain ⟨t₃, _, hmax_e⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_refl 0, zero_le_one⟩⟩
      (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))).continuousOn
    let E : ℝ := Real.exp ((star z₀ * w t₃).re)
    have hE_nonneg : 0 ≤ E := le_of_lt (Real.exp_pos _)
    have hgoal_le : ∀ s : ℝ, 0 < s → s ≤ 1 / B →
        0 ≤ (∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re) +
          s * (E * B ^ 2 * Real.exp 1) := by
      intro s hs hsB
      have h0 := sub_nonneg.mpr (hmin (z₀ + (s : ℂ) * d))
      have hcont1 : Continuous (fun t => Real.exp ((star (z₀ + (s : ℂ) * d) * w t).re)) :=
        Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))
      have hcont0 : Continuous (fun t => Real.exp ((star z₀ * w t).re)) :=
        Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))
      have hdiff_eq : tiltEnergy w (z₀ + (s : ℂ) * d) - tiltEnergy w z₀ =
          ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) *
            (Real.exp (s * (star d * w t).re) - 1) := by
        unfold tiltEnergy
        rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) (hcont0.intervalIntegrable 0 1)]
        apply intervalIntegral.integral_congr
        intro t _
        have hre : (star (z₀ + (s : ℂ) * d) * w t).re =
            (star z₀ * w t).re + s * (star d * w t).re := by
          have h1 : star (z₀ + (s : ℂ) * d) * w t = star z₀ * w t + (s : ℂ) * (star d * w t) := by
            rw [star_add, star_mul]
            simp only [Complex.star_def, Complex.conj_ofReal]
            ring
          rw [h1, Complex.add_re]
          congr 1
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        dsimp only
        rw [hre, Real.exp_add]
        ring
      -- For |x| ≤ 1, exp x - 1 ≤ x + x^2 * exp 1
      have hexp_ub : ∀ x : ℝ, |x| ≤ 1 → Real.exp x - 1 ≤ x + x ^ 2 * Real.exp 1 := by
        intro x hx
        have h1 : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp 1 := by
          have hsub : Real.exp x - 1 - x ≤ x ^ 2 * Real.exp 1 := by
            have hbound := Real.exp_bound (x := x) (n := 2) hx (by norm_num)
            have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
              simp [Finset.sum_range_succ]
            rw [hsum] at hbound
            have hle := (abs_le.mp hbound).2
            have hcoef : (|x| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) : ℝ) ≤ x ^ 2 * Real.exp 1 := by
              have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
              rw [hsq]
              norm_num [Nat.factorial]
              nlinarith [sq_nonneg x]
            linarith
          linarith
        linarith
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Real.exp ((star z₀ * w t).re) * (Real.exp (s * (star d * w t).re) - 1) ≤
          Real.exp ((star z₀ * w t).re) * (s * (star d * w t).re) +
            s ^ 2 * (E * B ^ 2 * Real.exp 1) := by
        intro t ht
        have hb : |(star d * w t).re| ≤ B := by
          have := hmax_b ht; dsimp at this; linarith
        have hx : |s * (star d * w t).re| ≤ 1 := by
          rw [abs_mul, abs_of_pos hs]
          calc s * |(star d * w t).re| ≤ (1 / B) * B :=
                mul_le_mul hsB hb (abs_nonneg _) (by positivity)
            _ = 1 := by field_simp
        have h1 := hexp_ub _ hx
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos ((star z₀ * w t).re)))
        have he_le : Real.exp ((star z₀ * w t).re) ≤ E := hmax_e ht
        have hsq_le : (s * (star d * w t).re) ^ 2 ≤ s ^ 2 * B ^ 2 := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg ((star d * w t).re)]) hb
        have h3 : Real.exp ((star z₀ * w t).re) * ((s * (star d * w t).re) ^ 2 * Real.exp 1) ≤
            s ^ 2 * (E * B ^ 2 * Real.exp 1) := by
          have := mul_le_mul he_le (mul_le_mul_of_nonneg_right hsq_le (le_of_lt (Real.exp_pos 1)))
            (by positivity) hE_nonneg
          linarith
        linarith
      have hcont_lin : Continuous (fun t => Real.exp ((star z₀ * w t).re) * (s * (star d * w t).re)) :=
        hcont0.mul (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hw)))
      have hcont_lhs : Continuous (fun t => Real.exp ((star z₀ * w t).re) * (Real.exp (s * (star d * w t).re) - 1)) :=
        hcont0.mul ((Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hw)))).sub continuous_const)
      have hcont_rhs : Continuous (fun t => Real.exp ((star z₀ * w t).re) * (s * (star d * w t).re) + s ^ 2 * (E * B ^ 2 * Real.exp 1)) :=
        hcont_lin.add continuous_const
      have hint_ub := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) hpt
      rw [hdiff_eq] at h0
      have hcomb := le_trans h0 hint_ub
      rw [intervalIntegral.integral_add (hcont_lin.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const] at hcomb
      have hpull : ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (s * (star d * w t).re) =
          s * ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _; ring
      rw [hpull] at hcomb
      simp only [sub_zero, one_smul] at hcomb
      have hdiv : 0 ≤ ((s * ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re) +
          s ^ 2 * (E * B ^ 2 * Real.exp 1)) / s := div_nonneg hcomb (le_of_lt hs)
      have hsimp : ((s * ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re) +
          s ^ 2 * (E * B ^ 2 * Real.exp 1)) / s =
          (∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re) +
          s * (E * B ^ 2 * Real.exp 1) := by
        rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hs), sq, mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt hs)]
      linarith
    -- Let s → 0⁺
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re := by
      by_contra hlt
      push Not at hlt
      set L := ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re
      let K := E * B ^ 2 * Real.exp 1 + 1
      have hK_pos : 0 < K := by positivity
      let s := min (1 / B) ((-L) / (2 * K))
      have hs_pos : 0 < s := lt_min (by positivity) (div_pos (neg_pos.mpr hlt) (by positivity))
      have h1 := hgoal_le s hs_pos (min_le_left _ _)
      have hs2 : s ≤ (-L) / (2 * K) := min_le_right _ _
      have h2 : s * (E * B ^ 2 * Real.exp 1) ≤ s * K :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs_pos)
      have h3 : s * K ≤ (-L) / 2 := by
        calc s * K ≤ ((-L) / (2 * K)) * K := mul_le_mul_of_nonneg_right hs2 (le_of_lt hK_pos)
          _ = (-L) / 2 := by field_simp
      linarith
    -- Identify the real integral with (star d * ∫ exp(...) w).re
    have hcomm : (star d * ∫ t in (0 : ℝ)..1, (Real.exp ((star z₀ * w t).re) : ℂ) * w t).re =
        ∫ t in (0 : ℝ)..1, Real.exp ((star z₀ * w t).re) * (star d * w t).re := by
      rw [← intervalIntegral.integral_const_mul]
      have hcont_c : Continuous (fun t => star d * ((Real.exp ((star z₀ * w t).re) : ℂ) * w t)) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw)))).mul hw)
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (hcont_c.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      change Complex.reCLM (∫ t in (0 : ℝ)..1, star d * ((Real.exp ((star z₀ * w t).re) : ℂ) * w t)) = _
      rw [← hcomm]
      apply intervalIntegral.integral_congr
      intro t _
      change (star d * ((Real.exp ((star z₀ * w t).re) : ℂ) * w t)).re = _
      have : star d * ((Real.exp ((star z₀ * w t).re) : ℂ) * w t) =
          (Real.exp ((star z₀ * w t).re) : ℂ) * (star d * w t) := by ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hcomm]
    exact hnonneg
  set J := ∫ t in (0 : ℝ)..1, (Real.exp ((star z₀ * w t).re) : ℂ) * w t
  have hre : J.re = 0 := by
    have h1 := hdir 1
    have h2 := hdir (-1)
    simp only [star_one, one_mul, star_neg, neg_mul, Complex.neg_re] at h1 h2
    linarith
  have him : J.im = 0 := by
    have h1 := hdir Complex.I
    have h2 := hdir (-Complex.I)
    simp only [Complex.star_def, Complex.conj_I, star_neg, neg_mul, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg] at h1 h2
    linarith
  exact Complex.ext hre him

private lemma uniform_coercivity {w₀ : ℝ → ℂ} (hw₀ : Continuous w₀)
    (hconv : HasZeroInIntConv w₀) :
    ∃ δ > 0, ∃ L > 0, ∀ w : ℝ → ℂ, Continuous w →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t - w₀ t‖ ≤ δ) →
      ∀ z : ℂ, L * Real.exp (‖z‖ * δ) ≤ tiltEnergy w z := by
  -- For each ξ ∈ Circle, find a subinterval of [0, 1] of positive length where ⟨ξ', w₀(t)⟩ ≥ 2 δ_ξ
  have hloc : ∀ ξ : Circle, ∃ U : Set Circle, IsOpen U ∧ ξ ∈ U ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∃ δ > 0,
        ∀ ξ' ∈ U, ∀ t ∈ Set.Icc a b, 2 * δ ≤ ((star (ξ' : ℂ)) * w₀ t).re := by
    intro ξ
    obtain ⟨t₀, ht₀, hpos⟩ := hconv ξ
    let δ : ℝ := ((star (ξ : ℂ)) * w₀ t₀).re / 4
    have hδ : 0 < δ := by positivity
    have hcont : Continuous (fun q : Circle × ℝ => ((star (q.1 : ℂ)) * w₀ q.2).re) :=
      Complex.continuous_re.comp
        ((continuous_star.comp (continuous_subtype_val.comp continuous_fst)).mul
          (hw₀.comp continuous_snd))
    have hopen : IsOpen { q : Circle × ℝ | 2 * δ < ((star (q.1 : ℂ)) * w₀ q.2).re } :=
      isOpen_lt continuous_const hcont
    have hmem : (ξ, t₀) ∈ { q : Circle × ℝ | 2 * δ < ((star (q.1 : ℂ)) * w₀ q.2).re } := by
      change 2 * δ < ((star (ξ : ℂ)) * w₀ t₀).re
      have h4 : ((star (ξ : ℂ)) * w₀ t₀).re = 4 * δ := by dsimp [δ]; ring
      linarith
    obtain ⟨U, V, hU, hV, hξU, ht₀V, hUV⟩ := isOpen_prod_iff.mp hopen ξ t₀ hmem
    obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hV t₀ ht₀V
    let a : ℝ := max 0 (t₀ - r / 2)
    let b : ℝ := min 1 (t₀ + r / 2)
    have hab : a < b := by
      dsimp [a, b]
      rcases ht₀ with ⟨h0, h1⟩
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [hr_pos, h0]⟩, ⟨by linarith [hr_pos, h1], by linarith [hr_pos]⟩⟩
    refine ⟨U, hU, hξU, a, b, le_max_left _ _, hab, min_le_left _ _, δ, hδ, ?_⟩
    intro ξ' hξ' t ht
    have htV : t ∈ V := by
      apply hrV
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ha' : t₀ - r / 2 ≤ t := le_trans (le_max_right _ _) ht.1
      have hb' : t ≤ t₀ + r / 2 := le_trans ht.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact le_of_lt (hUV (Set.mk_mem_prod hξ' htV))
  choose U hU_open hξU a b ha hab hb δ hδ hbound using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun ξ _ => Set.mem_iUnion.mpr ⟨ξ, hξU ξ⟩)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : (1 : Circle) ∈ (Set.univ : Set Circle) := Set.mem_univ _
    have h2 := hs h1
    simp [h] at h2
  let δ₀ : ℝ := s.inf' hs_ne δ
  let L₀ : ℝ := s.inf' hs_ne (fun ξ => b ξ - a ξ)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr (fun ξ _ => hδ ξ)
  have hL₀ : 0 < L₀ := (Finset.lt_inf'_iff hs_ne).mpr (fun ξ _ => sub_pos.mpr (hab ξ))
  refine ⟨δ₀, hδ₀, L₀, hL₀, ?_⟩
  intro w hw hclose z
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, zero_mul, Real.exp_zero, mul_one, tiltEnergy_zero]
    obtain ⟨ξ₁, hξ₁⟩ := hs_ne
    have hle1 : L₀ ≤ b ξ₁ - a ξ₁ := Finset.inf'_le (fun ξ => b ξ - a ξ) hξ₁
    linarith [ha ξ₁, hb ξ₁]
  · let ξ : Circle := ⟨z / (‖z‖ : ℂ), by
      change _ ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hz)⟩
    have hξ_mem := hs (Set.mem_univ ξ)
    simp only [Set.mem_iUnion] at hξ_mem
    obtain ⟨ξ₀, hξ₀s, hξU₀⟩ := hξ_mem
    have hδ_le : δ₀ ≤ δ ξ₀ := Finset.inf'_le δ hξ₀s
    have hL_le : L₀ ≤ b ξ₀ - a ξ₀ := Finset.inf'_le (fun ξ => b ξ - a ξ) hξ₀s
    have hpt : ∀ t ∈ Set.Icc (a ξ₀) (b ξ₀), ‖z‖ * δ₀ ≤ (star z * w t).re := by
      intro t ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (ha ξ₀) ht.1, le_trans ht.2 (hb ξ₀)⟩
      have h1 : 2 * δ₀ ≤ ((star (ξ : ℂ)) * w₀ t).re :=
        le_trans (by linarith) (hbound ξ₀ ξ hξU₀ t ht)
      have h2 : |((star (ξ : ℂ)) * (w t - w₀ t)).re| ≤ δ₀ := by
        calc |((star (ξ : ℂ)) * (w t - w₀ t)).re|
            ≤ ‖(star (ξ : ℂ)) * (w t - w₀ t)‖ := Complex.abs_re_le_norm _
          _ = ‖star (ξ : ℂ)‖ * ‖w t - w₀ t‖ := norm_mul _ _
          _ = ‖w t - w₀ t‖ := by rw [norm_star, Circle.norm_coe, one_mul]
          _ ≤ δ₀ := hclose t ht01
      have h3 : δ₀ ≤ ((star (ξ : ℂ)) * w t).re := by
        have hdiff : ((star (ξ : ℂ)) * (w t - w₀ t)).re =
            ((star (ξ : ℂ)) * w t).re - ((star (ξ : ℂ)) * w₀ t).re := by
          rw [mul_sub, Complex.sub_re]
        linarith [(abs_le.mp h2).1]
      have hz_eq : star z * w t = (‖z‖ : ℂ) * (star (ξ : ℂ) * w t) := by
        have hξe : (ξ : ℂ) = z / (‖z‖ : ℂ) := rfl
        rw [hξe, star_div₀, Complex.star_def, Complex.conj_ofReal]
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        field_simp [hnz]
      rw [hz_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg z)
    have hcont_e : Continuous (fun t => Real.exp ((star z * w t).re)) :=
      Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_const.mul hw))
    have hsub_int : ∫ t in a ξ₀..b ξ₀, Real.exp ((star z * w t).re) ≤ tiltEnergy w z := by
      unfold tiltEnergy
      have h0a : 0 ≤ ∫ t in (0 : ℝ)..a ξ₀, Real.exp ((star z * w t).re) :=
        intervalIntegral.integral_nonneg (ha ξ₀) (fun t _ => le_of_lt (Real.exp_pos _))
      have hb1 : 0 ≤ ∫ t in b ξ₀..1, Real.exp ((star z * w t).re) :=
        intervalIntegral.integral_nonneg (hb ξ₀) (fun t _ => le_of_lt (Real.exp_pos _))
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont_e.intervalIntegrable 0 (a ξ₀))
        (hcont_e.intervalIntegrable (a ξ₀) (b ξ₀))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont_e.intervalIntegrable 0 (b ξ₀))
        (hcont_e.intervalIntegrable (b ξ₀) 1)
      linarith
    have hconst_int : (b ξ₀ - a ξ₀) * Real.exp (‖z‖ * δ₀) ≤
        ∫ t in a ξ₀..b ξ₀, Real.exp ((star z * w t).re) := by
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt (hab ξ₀))
        intervalIntegrable_const (hcont_e.intervalIntegrable (a ξ₀) (b ξ₀))
        (fun t ht => Real.exp_le_exp.mpr (hpt t ht))
      simpa [intervalIntegral.integral_const] using hmono
    calc L₀ * Real.exp (‖z‖ * δ₀)
        ≤ (b ξ₀ - a ξ₀) * Real.exp (‖z‖ * δ₀) :=
          mul_le_mul_of_nonneg_right hL_le (le_of_lt (Real.exp_pos _))
      _ ≤ ∫ t in a ξ₀..b ξ₀, Real.exp ((star z * w t).re) := hconst_int
      _ ≤ tiltEnergy w z := hsub_int

private lemma exists_tiltMin {w : ℝ → ℂ} (hw : Continuous w) (hconv : HasZeroInIntConv w) :
    ∃ z₀ : ℂ, ∀ z : ℂ, tiltEnergy w z₀ ≤ tiltEnergy w z := by
  obtain ⟨δ, hδ, L, hL, hcoerc⟩ := uniform_coercivity hw hconv
  let R : ℝ := max 1 (Real.log (2 / L) / δ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hcont : Continuous (tiltEnergy w) :=
    (tiltEnergy_continuous (fun _ : Unit => w) (hw.comp continuous_snd)).comp
      ((continuous_const (y := Unit.unit)).prodMk continuous_id)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩ hcont.continuousOn
  refine ⟨z₀, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
  · exact hz₀_min hz
  · have hnorm_gt : R < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h1 : tiltEnergy w z₀ ≤ 1 := by
      simpa [tiltEnergy_zero] using hz₀_min (Metric.mem_closedBall_self (le_of_lt hR_pos))
    have h2 : 2 ≤ tiltEnergy w z := by
      have hlog : Real.log (2 / L) ≤ ‖z‖ * δ := by
        have hle : Real.log (2 / L) / δ ≤ ‖z‖ := le_trans (le_max_right _ _) (le_of_lt hnorm_gt)
        exact (div_le_iff₀ hδ).mp hle
      have hexp : 2 / L ≤ Real.exp (‖z‖ * δ) := by
        rw [← Real.exp_log (div_pos two_pos hL)]
        exact Real.exp_le_exp.mpr hlog
      have hco := hcoerc w hw (fun _ _ => by simp [le_of_lt hδ]) z
      calc (2 : ℝ) = L * (2 / L) := by field_simp
        _ ≤ L * Real.exp (‖z‖ * δ) := mul_le_mul_of_nonneg_left hexp (le_of_lt hL)
        _ ≤ tiltEnergy w z := hco
    linarith

private noncomputable def tiltMin (w : ℝ → ℂ) : ℂ :=
  open Classical in
  if h : Continuous w ∧ HasZeroInIntConv w then Classical.choose (exists_tiltMin h.1 h.2) else 0

private lemma tiltMin_isMin {w : ℝ → ℂ} (hw : Continuous w) (hconv : HasZeroInIntConv w) :
    ∀ z : ℂ, tiltEnergy w (tiltMin w) ≤ tiltEnergy w z := by
  unfold tiltMin
  rw [dif_pos ⟨hw, hconv⟩]
  exact Classical.choose_spec (exists_tiltMin hw hconv)

private lemma tiltMin_eq_zero_of_integral_zero {w : ℝ → ℂ} (hw : Continuous w)
    (hconv : HasZeroInIntConv w) (hmean : ∫ t in (0 : ℝ)..1, w t = 0) :
    tiltMin w = 0 :=
  tiltEnergy_unique_min hw hconv (tiltMin_isMin hw hconv)
    (tiltEnergy_isMin_zero_of_integral_zero hw hmean)

private lemma continuous_tiltMin {α : Type*} [TopologicalSpace α]
    (W : α → ℝ → ℂ) (hW : Continuous (fun q : α × ℝ => W q.1 q.2))
    (hconv : ∀ a, HasZeroInIntConv (W a)) :
    Continuous (fun a => tiltMin (W a)) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hWa₀ : Continuous (W a₀) := hW.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, L, hL, hcoerc⟩ := uniform_coercivity hWa₀ (hconv a₀)
  let R : ℝ := max (‖tiltMin (W a₀)‖ + 1) (Real.log (2 / L) / δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Step 1: Neighborhood U₁ of a₀ where ‖W a t - W a₀ t‖ ≤ δ on [0, 1]
  have hU₁ : ∃ U₁ ∈ 𝓝 a₀, ∀ a ∈ U₁, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖W a t - W a₀ t‖ ≤ δ := by
    have hcont : Continuous (fun q : α × ℝ => ‖W q.1 q.2 - W a₀ q.2‖) :=
      (hW.sub (hWa₀.comp continuous_snd)).norm
    have hopen : IsOpen { q : α × ℝ | ‖W q.1 q.2 - W a₀ q.2‖ < δ } :=
      isOpen_lt hcont continuous_const
    have hsub : {a₀} ×ˢ Set.Icc (0 : ℝ) 1 ⊆ { q : α × ℝ | ‖W q.1 q.2 - W a₀ q.2‖ < δ } := by
      rintro ⟨a, t⟩ ⟨rfl, _⟩; simpa using hδ
    obtain ⟨U₁, V₁, hU₁, _, ha₀, hIV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
    exact ⟨U₁, hU₁.mem_nhds (ha₀ rfl), fun a ha t ht => le_of_lt (hUV (Set.mk_mem_prod ha (hIV ht)))⟩
  obtain ⟨U₁, hU₁_nhds, hU₁_bd⟩ := hU₁
  -- For a ∈ U₁, tiltMin (W a) ∈ closedBall 0 R
  have hball_R : ∀ a ∈ U₁, tiltMin (W a) ∈ Metric.closedBall (0 : ℂ) R := by
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hWa : Continuous (W a) := hW.comp (continuous_const.prodMk continuous_id)
    have h1 : tiltEnergy (W a) (tiltMin (W a)) ≤ 1 := by
      simpa [tiltEnergy_zero] using tiltMin_isMin hWa (hconv a) 0
    have h2 : 2 ≤ tiltEnergy (W a) (tiltMin (W a)) := by
      have hlog : Real.log (2 / L) ≤ ‖tiltMin (W a)‖ * δ := by
        have hle : Real.log (2 / L) / δ ≤ ‖tiltMin (W a)‖ :=
          le_trans (by linarith [le_max_right (‖tiltMin (W a₀)‖ + 1) (Real.log (2 / L) / δ + 1)]) (le_of_lt hgt)
        exact (div_le_iff₀ hδ).mp hle
      have hexp : 2 / L ≤ Real.exp (‖tiltMin (W a)‖ * δ) := by
        rw [← Real.exp_log (div_pos two_pos hL)]
        exact Real.exp_le_exp.mpr hlog
      have hco := hcoerc (W a) hWa (hU₁_bd a ha) (tiltMin (W a))
      calc (2 : ℝ) = L * (2 / L) := by field_simp
        _ ≤ L * Real.exp (‖tiltMin (W a)‖ * δ) := mul_le_mul_of_nonneg_left hexp (le_of_lt hL)
        _ ≤ tiltEnergy (W a) (tiltMin (W a)) := hco
    linarith
  -- Step 2: Compact annulus K = closedBall 0 R \ ball (tiltMin (W a₀)) ε
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R \ Metric.ball (tiltMin (W a₀)) ε
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).diff Metric.isOpen_ball
  by_cases hK_emp : K = ∅
  · filter_upwards [hU₁_nhds] with a ha
    have hmem := hball_R a ha
    by_contra hnot
    have : tiltMin (W a) ∈ K := ⟨hmem, hnot⟩
    rw [hK_emp] at this
    exact this
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_emp
    have hE_cont : Continuous (fun q : α × ℂ => tiltEnergy (W q.1) q.2) :=
      tiltEnergy_continuous W hW
    have hE0_cont : Continuous (tiltEnergy (W a₀)) :=
      hE_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨z₁, hz₁K, hz₁_min⟩ := hK_comp.exists_isMinOn hK_ne hE0_cont.continuousOn
    have hz₁_ne : z₁ ≠ tiltMin (W a₀) := by
      intro heq
      exact hz₁K.2 (heq ▸ Metric.mem_ball_self hε)
    have hgap : 0 < tiltEnergy (W a₀) z₁ - tiltEnergy (W a₀) (tiltMin (W a₀)) := by
      have hle := tiltMin_isMin hWa₀ (hconv a₀) z₁
      have hne_val : tiltEnergy (W a₀) z₁ ≠ tiltEnergy (W a₀) (tiltMin (W a₀)) := by
        intro heq
        apply hz₁_ne
        exact tiltEnergy_unique_min hWa₀ (hconv a₀)
          (fun z => by rw [heq]; exact tiltMin_isMin hWa₀ (hconv a₀) z)
          (tiltMin_isMin hWa₀ (hconv a₀))
      linarith [lt_of_le_of_ne hle hne_val.symm]
    let η : ℝ := (tiltEnergy (W a₀) z₁ - tiltEnergy (W a₀) (tiltMin (W a₀))) / 3
    have hη : 0 < η := by positivity
    -- Neighborhood U₂ of a₀ where |tiltEnergy (W a) z - tiltEnergy (W a₀) z| < η on closedBall 0 R
    have hU₂ : ∃ U₂ ∈ 𝓝 a₀, ∀ a ∈ U₂, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        |tiltEnergy (W a) z - tiltEnergy (W a₀) z| < η := by
      let g : α × ℂ → ℝ := fun q => |tiltEnergy (W q.1) q.2 - tiltEnergy (W a₀) q.2|
      have hg : Continuous g := (hE_cont.sub (hE0_cont.comp continuous_snd)).abs
      have hopen : IsOpen (g ⁻¹' Set.Iio η) := isOpen_Iio.preimage hg
      have hsub : {a₀} ×ˢ Metric.closedBall (0 : ℂ) R ⊆ g ⁻¹' Set.Iio η := by
        rintro ⟨a, z⟩ ⟨ha, _⟩
        simp only [Set.mem_singleton_iff] at ha
        subst ha
        simpa [g] using hη
      obtain ⟨U₂, V₂, hU₂, _, ha₀, hRV, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall 0 R) hopen hsub
      exact ⟨U₂, hU₂.mem_nhds (ha₀ rfl), fun a ha z hz => hUV (Set.mk_mem_prod ha (hRV hz))⟩
    obtain ⟨U₂, hU₂_nhds, hU₂_bd⟩ := hU₂
    filter_upwards [Filter.inter_mem hU₁_nhds hU₂_nhds] with a ⟨ha1, ha2⟩
    have hmemR := hball_R a ha1
    by_contra hnot
    have hmemK : tiltMin (W a) ∈ K := ⟨hmemR, hnot⟩
    have hWa : Continuous (W a) := hW.comp (continuous_const.prodMk continuous_id)
    have h0_memR : tiltMin (W a₀) ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_left (‖tiltMin (W a₀)‖ + 1) (Real.log (2 / L) / δ + 1)]
    have hbd_a := (abs_lt.mp (hU₂_bd a ha2 (tiltMin (W a)) hmemR)).1
    have hbd_0 := (abs_lt.mp (hU₂_bd a ha2 (tiltMin (W a₀)) h0_memR)).2
    have hmin_a := tiltMin_isMin hWa (hconv a) (tiltMin (W a₀))
    have hmin_K : tiltEnergy (W a₀) z₁ ≤ tiltEnergy (W a₀) (tiltMin (W a)) := hz₁_min hmemK
    have hη_def : 3 * η = tiltEnergy (W a₀) z₁ - tiltEnergy (W a₀) (tiltMin (W a₀)) := by
      dsimp [η]; ring
    linarith

private noncomputable def zeroMeanVel (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp ((star (tiltMin w) * w t).re) : ℂ) * w t

private lemma zeroMeanVel_eq_self {w : ℝ → ℂ} (hw : Continuous w) (hconv : HasZeroInIntConv w)
    (hmean : ∫ t in (0 : ℝ)..1, w t = 0) (t : ℝ) :
    zeroMeanVel w t = w t := by
  unfold zeroMeanVel
  rw [tiltMin_eq_zero_of_integral_zero hw hconv hmean]
  simp

private lemma zeroMeanVel_integral {w : ℝ → ℂ} (hw : Continuous w) (hconv : HasZeroInIntConv w) :
    ∫ t in (0 : ℝ)..1, zeroMeanVel w t = 0 :=
  integral_tilted_eq_zero_of_isMin hw (tiltMin_isMin hw hconv)

private lemma zeroMeanVel_periodic {w : ℝ → ℂ} (hper : ∀ t, w (t + 1) = w t) (t : ℝ) :
    zeroMeanVel w (t + 1) = zeroMeanVel w t := by
  simp [zeroMeanVel, hper t]

private lemma zeroMeanVel_ne_zero {w : ℝ → ℂ} (hne : ∀ t, w t ≠ 0) (t : ℝ) :
    zeroMeanVel w t ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))) (hne t)

private lemma zeroMeanVel_continuous {α : Type*} [TopologicalSpace α]
    (W : α → ℝ → ℂ) (hW : Continuous (fun q : α × ℝ => W q.1 q.2))
    (hconv : ∀ a, HasZeroInIntConv (W a)) :
    Continuous (fun q : α × ℝ => zeroMeanVel (W q.1) q.2) := by
  unfold zeroMeanVel
  refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (Complex.continuous_re.comp
      ((continuous_star.comp ((continuous_tiltMin W hW hconv).comp continuous_fst)).mul hW)))).mul hW

private lemma zeroMeanVel_turning {w : ℝ → ℂ} {n : ℤ}
    (hturn : ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, w t = (‖w t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * n) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, zeroMeanVel w t =
        (‖zeroMeanVel w t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * n := by
  obtain ⟨θ, hθ_cont, hθ_pol, hθ_diff⟩ := hturn
  refine ⟨θ, hθ_cont, fun t => ?_, hθ_diff⟩
  unfold zeroMeanVel
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)),
    Complex.ofReal_mul, mul_assoc]
  congr 1
  exact hθ_pol t

/-! ### Section 5: Explicit homotopies and Smale's theorem -/

/-- Auxiliary continuous piecewise-linear map on `[0, 1]` extended by `φ(τ, t + k) = φ(τ, t) + k`,
deforming `t` at `τ = 0` to `max 0 (2t - 1)` at `τ = 1`. -/
private noncomputable def reparam (τ : I) (t : ℝ) : ℝ :=
  (⌊t⌋ : ℝ) + (1 - (τ : ℝ)) * Int.fract t + (τ : ℝ) * max 0 (2 * Int.fract t - 1)

private lemma reparam_add_one (τ : I) (t : ℝ) : reparam τ (t + 1) = reparam τ t + 1 := by
  unfold reparam
  rw [Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

private lemma reparam_zero (t : ℝ) : reparam 0 t = t := by
  unfold reparam
  simp [Int.floor_add_fract]

private lemma reparam_continuous : Continuous (fun q : I × ℝ => reparam q.1 q.2) := by
  -- Show continuity on every open interval (k - 1/2, k + 1/2) or directly via floor/fract
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, t₀⟩
  by_cases hint : Int.fract t₀ = 0
  · -- Near an integer k = ⌊t₀⌋, split into t ≥ k and t < k
    have ht₀ : t₀ = (⌊t₀⌋ : ℝ) := by
      have := Int.floor_add_fract t₀
      linarith
    set k : ℤ := ⌊t₀⌋
    have hcont_ge : ContinuousWithinAt (fun q : I × ℝ => reparam q.1 q.2)
        { q | (k : ℝ) ≤ q.2 } (τ₀, t₀) := by
      have heq : ∀ᶠ q : I × ℝ in 𝓝[{ q | (k : ℝ) ≤ q.2 }] (τ₀, t₀),
          reparam q.1 q.2 = (k : ℝ) + (1 - (q.1 : ℝ)) * (q.2 - k) +
            (q.1 : ℝ) * max 0 (2 * (q.2 - k) - 1) := by
        have hopen : IsOpen { q : I × ℝ | q.2 < (k : ℝ) + 1 } :=
          isOpen_lt continuous_snd continuous_const
        have hmem : { q : I × ℝ | q.2 < (k : ℝ) + 1 } ∈ 𝓝 (τ₀, t₀) :=
          hopen.mem_nhds (by change t₀ < (k : ℝ) + 1; linarith)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with q hlt hge
        have hfl : ⌊q.2⌋ = k := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
        simp [reparam, Int.fract, hfl]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq ?_
      · exact ((continuous_const.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.sub continuous_const))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.max ((continuous_const.mul (continuous_snd.sub continuous_const)).sub continuous_const)))).continuousWithinAt
      · dsimp only [reparam]
        rw [hint, ← ht₀, sub_self]
    have hcont_le : ContinuousWithinAt (fun q : I × ℝ => reparam q.1 q.2)
        { q | q.2 ≤ (k : ℝ) } (τ₀, t₀) := by
      have heq : ∀ᶠ q : I × ℝ in 𝓝[{ q | q.2 ≤ (k : ℝ) }] (τ₀, t₀),
          reparam q.1 q.2 = ((k - 1 : ℤ) : ℝ) + (1 - (q.1 : ℝ)) * (q.2 - (k - 1 : ℤ)) +
            (q.1 : ℝ) * max 0 (2 * (q.2 - (k - 1 : ℤ)) - 1) := by
        have hopen : IsOpen { q : I × ℝ | ((k - 1 : ℤ) : ℝ) < q.2 } :=
          isOpen_lt continuous_const continuous_snd
        have hmem : { q : I × ℝ | ((k - 1 : ℤ) : ℝ) < q.2 } ∈ 𝓝 (τ₀, t₀) :=
          hopen.mem_nhds (by change ((k - 1 : ℤ) : ℝ) < t₀; push_cast; linarith)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with q hgt hle
        rcases eq_or_lt_of_le hle with heq_k | hlt
        · rw [heq_k]
          have hfl : ⌊(k : ℝ)⌋ = k := Int.floor_intCast k
          have hmax : max (0 : ℝ) (2 * ((k : ℝ) - ((k - 1 : ℤ) : ℝ)) - 1) = 1 := by
            push_cast; norm_num
          have hmax_neg : max (0 : ℝ) (-1) = 0 := by norm_num
          simp only [reparam, Int.fract, hfl, sub_self, mul_zero, add_zero, hmax, zero_sub, hmax_neg]
          push_cast; ring
        · have hfl : ⌊q.2⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨le_of_lt hgt, by push_cast; linarith⟩
          simp [reparam, Int.fract, hfl]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq ?_
      · exact ((continuous_const.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.sub continuous_const))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.max ((continuous_const.mul (continuous_snd.sub continuous_const)).sub continuous_const)))).continuousWithinAt
      · have hmax : max (0 : ℝ) (2 * (t₀ - ((k - 1 : ℤ) : ℝ)) - 1) = 1 := by
          rw [ht₀]; push_cast; norm_num
        dsimp only [reparam]
        rw [hint, hmax]
        change (k : ℝ) + (1 - (τ₀ : ℝ)) * 0 + (τ₀ : ℝ) * max 0 (2 * 0 - 1) =
          ((k - 1 : ℤ) : ℝ) + (1 - (τ₀ : ℝ)) * (t₀ - ((k - 1 : ℤ) : ℝ)) + (τ₀ : ℝ) * 1
        have hm0 : max (0 : ℝ) (2 * 0 - 1) = 0 := by norm_num
        rw [hm0, ht₀]; push_cast; ring
    have hunion := hcont_ge.union hcont_le
    have hcov : ({ q : I × ℝ | (k : ℝ) ≤ q.2 } ∪ { q : I × ℝ | q.2 ≤ (k : ℝ) }) = Set.univ := by
      ext q; simp [le_total]
    rw [hcov, continuousWithinAt_univ] at hunion
    exact hunion
  · -- t₀ is not an integer, so ⌊t⌋ is locally constant
    have hlt1 : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) (by
      intro h; apply hint; rw [Int.fract, h, sub_self])
    have hlt2 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hopen : IsOpen { q : I × ℝ | (⌊t₀⌋ : ℝ) < q.2 ∧ q.2 < (⌊t₀⌋ : ℝ) + 1 } :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    have heq : ∀ᶠ q : I × ℝ in 𝓝 (τ₀, t₀),
        reparam q.1 q.2 = (⌊t₀⌋ : ℝ) + (1 - (q.1 : ℝ)) * (q.2 - ⌊t₀⌋) +
          (q.1 : ℝ) * max 0 (2 * (q.2 - ⌊t₀⌋) - 1) := by
      filter_upwards [hopen.mem_nhds ⟨hlt1, hlt2⟩] with q ⟨h1, h2⟩
      have hfl : ⌊q.2⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt h1, h2⟩
      simp [reparam, Int.fract, hfl]
    refine ContinuousAt.congr_of_eventuallyEq ?_ heq
    exact ((continuous_const.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_snd.sub continuous_const))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.max ((continuous_const.mul (continuous_snd.sub continuous_const)).sub continuous_const)))).continuousAt

private lemma reparam_surj_Icc (τ : I) :
    Set.Icc (0 : ℝ) 1 ⊆ reparam τ '' Set.Icc (0 : ℝ) 1 := by
  have hcont : Continuous (reparam τ) := reparam_continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : reparam τ 0 = 0 := by simp [reparam]
  have h1 : reparam τ 1 = 1 := by simpa [h0] using reparam_add_one τ 0
  exact (isPreconnected_Icc.image _ hcont.continuousOn).Icc_subset
    ⟨0, ⟨le_refl 0, zero_le_one⟩, h0⟩ ⟨1, ⟨zero_le_one, le_refl 1⟩, h1⟩

/-- Double-loop angle profile `β` on `[0, 1]`, extended `1`-periodically, going from `0` to `2π`
and back to `0` on `[0, 1/2]` and staying `0` on `[1/2, 1]`. -/
private noncomputable def doubleLoop (t : ℝ) : ℝ :=
  let s := Int.fract t
  if s ≤ 1 / 4 then 8 * Real.pi * s
  else if s ≤ 1 / 2 then 8 * Real.pi * (1 / 2 - s)
  else 0

private lemma doubleLoop_add_one (t : ℝ) : doubleLoop (t + 1) = doubleLoop t := by
  simp [doubleLoop, Int.fract_add_one]

private lemma doubleLoop_continuous : Continuous doubleLoop := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hint : Int.fract t₀ = 0
  · have ht₀ : t₀ = (⌊t₀⌋ : ℝ) := by have := Int.floor_add_fract t₀; linarith
    set k : ℤ := ⌊t₀⌋
    have hge : ContinuousWithinAt doubleLoop { t | (k : ℝ) ≤ t } t₀ := by
      have heq : ∀ᶠ t in 𝓝[{ t | (k : ℝ) ≤ t }] t₀, doubleLoop t = 8 * Real.pi * (t - k) := by
        have hmem : { t : ℝ | t < (k : ℝ) + 1 / 4 } ∈ 𝓝 t₀ :=
          (isOpen_lt continuous_id continuous_const).mem_nhds (by change t₀ < (k : ℝ) + 1 / 4; linarith)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t hlt hge
        have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hge, by change t < (k : ℝ) + 1 / 4 at hlt; linarith⟩
        have hfr : Int.fract t = t - k := by simp [Int.fract, hfl]
        have hle : Int.fract t ≤ 1 / 4 := by rw [hfr]; linarith
        unfold doubleLoop; rw [if_pos hle, hfr]
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt heq ?_
      change doubleLoop t₀ = 8 * Real.pi * (t₀ - k)
      unfold doubleLoop
      rw [hint, ← ht₀, sub_self]
      norm_num
    have hle : ContinuousWithinAt doubleLoop { t | t ≤ (k : ℝ) } t₀ := by
      have heq : ∀ᶠ t in 𝓝[{ t | t ≤ (k : ℝ) }] t₀, doubleLoop t = 0 := by
        have hmem : { t : ℝ | (k : ℝ) - 1 / 4 < t } ∈ 𝓝 t₀ :=
          (isOpen_lt continuous_const continuous_id).mem_nhds (by change (k : ℝ) - 1 / 4 < t₀; linarith)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t hgt hle
        rcases eq_or_lt_of_le hle with heq_k | hlt
        · rw [heq_k]; simp [doubleLoop]
        · have hfl : ⌊t⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by change (k : ℝ) - 1 / 4 < t at hgt; push_cast; linarith, by push_cast; linarith⟩
          have hfr : 1 / 2 < Int.fract t := by
            rw [Int.fract, hfl]; push_cast; linarith
          have h1 : ¬ Int.fract t ≤ 1 / 4 := by linarith
          have h2 : ¬ Int.fract t ≤ 1 / 2 := by linarith
          unfold doubleLoop; rw [if_neg h1, if_neg h2]
      refine ContinuousWithinAt.congr_of_eventuallyEq continuous_const.continuousWithinAt heq ?_
      simp [doubleLoop, hint]
    have hunion := hge.union hle
    have hcov : ({ t : ℝ | (k : ℝ) ≤ t } ∪ { t : ℝ | t ≤ (k : ℝ) }) = Set.univ := by
      ext t; simp [le_total]
    rw [hcov, continuousWithinAt_univ] at hunion
    exact hunion
  · have hlt1 : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) (by
      intro h; apply hint; rw [Int.fract, h, sub_self])
    have hlt2 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hopen : IsOpen { t : ℝ | (⌊t₀⌋ : ℝ) < t ∧ t < (⌊t₀⌋ : ℝ) + 1 } :=
      (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
    have heq : ∀ᶠ t in 𝓝 t₀,
        doubleLoop t = max 0 (min (8 * Real.pi * (t - ⌊t₀⌋)) (8 * Real.pi * (1 / 2 - (t - ⌊t₀⌋)))) := by
      filter_upwards [hopen.mem_nhds ⟨hlt1, hlt2⟩] with t ⟨h1, h2⟩
      have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt h1, h2⟩
      have hfr : Int.fract t = t - ⌊t₀⌋ := by simp [Int.fract, hfl]
      dsimp only [doubleLoop]
      rw [hfr]
      have hpi : 0 < Real.pi := Real.pi_pos
      split_ifs with ha hb
      · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
      · rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
      · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    refine ContinuousAt.congr_of_eventuallyEq ?_ heq
    exact (continuous_const.max ((continuous_const.mul (continuous_id.sub continuous_const)).min
      (continuous_const.mul (continuous_const.sub (continuous_id.sub continuous_const))))).continuousAt

/-- Stage 0: translate `γ(0)` to `0` while keeping `γ'` fixed. -/
private noncomputable def stage0 (n : ℤ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (ImmersedCirclesComponent n))
      (mkCurve (fun p t => p.1.2 t)
        (continuous_eval.comp
          ((continuous_snd.comp continuous_subtype_val).prodMap continuous_id))
        (fun p => deriv_periodic p.2.1.1 p.2.1.2.1)
        (fun p => integral_zero_of_immersed p.2.1)
        (fun p => p.2.1.2.2)
        (fun p => p.2.2)) where
  toFun q :=
    ⟨(⟨fun t => (1 - (q.1 : ℝ) : ℂ) * q.2.1.1 0 + antideriv q.2.1.2 t,
       continuous_const.add (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_antideriv q.2.1.2.continuous t).continuousAt)⟩,
      q.2.1.2),
     ⟨⟨fun t => by
         dsimp
         rw [antideriv_periodic q.2.1.2.continuous (deriv_periodic q.2.2.1.1 q.2.2.1.2.1)
           (integral_zero_of_immersed q.2.2.1) t],
       fun t => by
         have hd := (hasDerivAt_const t ((1 - (q.1 : ℝ) : ℂ) * q.2.1.1 0)).add (hasDerivAt_antideriv q.2.1.2.continuous t)
         rw [zero_add] at hd
         exact hd,
       q.2.2.1.2.2⟩,
      q.2.2.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have h1 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
          (1 - (r.1.1 : ℝ) : ℂ) * r.1.2.1.1 0) :=
        (continuous_const.sub (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).mul
          ((continuous_eval_const (0 : ℝ)).comp
            (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
      have h2 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
          antideriv r.1.2.1.2 r.2) :=
        (continuous_antideriv_uncurry (fun p : ImmersedCirclesComponent n => p.1.2)
          (continuous_eval.comp
            ((continuous_snd.comp continuous_subtype_val).prodMap continuous_id))).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact h1.add h2
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  map_zero_left p := by
    apply Subtype.ext
    apply Prod.ext
    · ext t
      change (1 - (0 : ℝ) : ℂ) * p.1.1 0 + antideriv p.1.2 t = p.1.1 t
      simp only [Complex.ofReal_zero, sub_zero, one_mul, antideriv]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => p.2.1.2.1 s)
        (p.1.2.continuous.intervalIntegrable 0 t)]
      ring
    · rfl
  map_one_left p := by
    apply Subtype.ext
    apply Prod.ext
    · ext t
      change (1 - (1 : ℝ) : ℂ) * p.1.1 0 + antideriv p.1.2 t = antideriv p.1.2 t
      simp
    · rfl

/-- Raw velocity family for Stage 1 (time reparameterization). -/
private noncomputable def stage1Raw {n : ℤ} (q : I × ImmersedCirclesComponent n) (t : ℝ) : ℂ :=
  q.2.1.2 (reparam q.1 t)

private lemma stage1Raw_continuous (n : ℤ) :
    Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => stage1Raw r.1 r.2) := by
  unfold stage1Raw
  exact continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (reparam_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

private lemma stage1Raw_hasZero (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    HasZeroInIntConv (stage1Raw q) := by
  intro ξ
  have h0 := hasZeroInIntConv_of_integral_zero q.2.1.2.continuous q.2.2.1.2.2
    (integral_zero_of_immersed q.2.2.1) ξ
  obtain ⟨s, hs, hpos⟩ := h0
  obtain ⟨t, ht, hts⟩ := reparam_surj_Icc q.1 hs
  exact ⟨t, ht, by simpa [stage1Raw, hts] using hpos⟩

private lemma stage1Raw_turning (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, stage1Raw q t = (‖stage1Raw q t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * n := by
  obtain ⟨θ, hθ_cont, hθ_pol, hθ_diff⟩ := q.2.2.2
  refine ⟨fun t => θ (reparam q.1 t),
    hθ_cont.comp (reparam_continuous.comp (continuous_const.prodMk continuous_id)),
    fun t => hθ_pol (reparam q.1 t), ?_⟩
  have h0 : reparam q.1 0 = 0 := by simp [reparam]
  have h1 : reparam q.1 1 = 1 := by simpa [h0] using reparam_add_one q.1 0
  dsimp only
  rw [h1, h0]
  exact hθ_diff

private noncomputable def stage1Curve (n : ℤ) :
    C(I × ImmersedCirclesComponent n, ImmersedCirclesComponent n) :=
  mkCurve (fun q t => zeroMeanVel (stage1Raw q) t)
    (zeroMeanVel_continuous stage1Raw (stage1Raw_continuous n) (stage1Raw_hasZero n))
    (fun q t => zeroMeanVel_periodic (fun s => by
      dsimp [stage1Raw]; rw [reparam_add_one]; exact deriv_periodic q.2.2.1.1 q.2.2.1.2.1 _) t)
    (fun q => zeroMeanVel_integral ((stage1Raw_continuous n).comp (continuous_const.prodMk continuous_id))
      (stage1Raw_hasZero n q))
    (fun q t => zeroMeanVel_ne_zero (fun s => q.2.2.1.2.2 _) t)
    (fun q => zeroMeanVel_turning (stage1Raw_turning n q))

/-- Raw velocity family for Stage 2 (grow the double-loop on `[0, 1/2]`). -/
private noncomputable def stage2Raw {n : ℤ} (q : I × ImmersedCirclesComponent n) (t : ℝ) : ℂ :=
  q.2.1.2 (reparam 1 t) * Complex.exp ((((q.1 : ℝ) * doubleLoop t : ℝ) : ℂ) * Complex.I)

private lemma stage2Raw_continuous (n : ℤ) :
    Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => stage2Raw r.1 r.2) := by
  unfold stage2Raw
  have h1 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => r.1.2.1.2 (reparam 1 r.2)) :=
    continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (reparam_continuous.comp (continuous_const.prodMk continuous_snd)))
  have h2 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
      Complex.exp ((((r.1.1 : ℝ) * doubleLoop r.2 : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (doubleLoop_continuous.comp continuous_snd))).mul continuous_const)
  exact h1.mul h2

private lemma stage2Raw_hasZero (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    HasZeroInIntConv (stage2Raw q) := by
  intro ξ
  have h0 := hasZeroInIntConv_of_integral_zero q.2.1.2.continuous q.2.2.1.2.2
    (integral_zero_of_immersed q.2.2.1) ξ
  obtain ⟨s, hs, hpos⟩ := h0
  -- Choose t = (s + 1) / 2 ∈ [1/2, 1], where reparam 1 t = s and doubleLoop t = 0
  let t : ℝ := (s + 1) / 2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith [hs.1], by dsimp [t]; linarith [hs.2]⟩
  have hdl : doubleLoop t = 0 := by
    by_cases hs1 : s = 1
    · have ht1 : t = 1 := by dsimp [t]; linarith
      rw [ht1]; simp [doubleLoop]
    · have ht_lt1 : t < 1 := by dsimp [t]; linarith [lt_of_le_of_ne hs.2 hs1]
      have ht_ge : (1 / 2 : ℝ) ≤ t := by dsimp [t]; linarith [hs.1]
      have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [ht.1], by simp [ht_lt1]⟩
      have hfr : Int.fract t = t := by simp [Int.fract, hfl]
      by_cases ht_half : t = 1 / 2
      · dsimp only [doubleLoop]; rw [hfr, ht_half]; norm_num
      · have h1 : ¬ Int.fract t ≤ 1 / 4 := by linarith
        have h2 : ¬ Int.fract t ≤ 1 / 2 := by
          have : 1 / 2 < t := lt_of_le_of_ne ht_ge (Ne.symm ht_half)
          linarith
        unfold doubleLoop; rw [if_neg h1, if_neg h2]
  have hrep : reparam 1 t = s := by
    by_cases hs1 : s = 1
    · have ht1 : t = 1 := by dsimp [t]; linarith
      rw [ht1, hs1]
      have h0' : reparam 1 0 = 0 := by simp [reparam]
      simpa [h0'] using reparam_add_one 1 0
    · have ht_lt1 : t < 1 := by dsimp [t]; linarith [lt_of_le_of_ne hs.2 hs1]
      have ht_ge : (1 / 2 : ℝ) ≤ t := by dsimp [t]; linarith [hs.1]
      have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [ht.1], by simp [ht_lt1]⟩
      have hfr : Int.fract t = t := by simp [Int.fract, hfl]
      simp only [reparam, Set.Icc.coe_one, sub_self, zero_mul, one_mul, hfl, Int.cast_zero, zero_add, hfr]
      rw [max_eq_right (by linarith)]
      dsimp [t]; ring
  refine ⟨t, ht, ?_⟩
  unfold stage2Raw
  rw [hrep, hdl]
  simpa using hpos

private lemma stage2Raw_turning (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, stage2Raw q t = (‖stage2Raw q t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * n := by
  obtain ⟨θ, hθ_cont, hθ_pol, hθ_diff⟩ := q.2.2.2
  refine ⟨fun t => θ (reparam 1 t) + (q.1 : ℝ) * doubleLoop t,
    (hθ_cont.comp (reparam_continuous.comp (continuous_const.prodMk continuous_id))).add
      (continuous_const.mul doubleLoop_continuous),
    fun t => ?_, ?_⟩
  · unfold stage2Raw
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    conv_lhs => rw [hθ_pol (reparam 1 t)]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc]
  · have h0 : reparam 1 0 = 0 := by simp [reparam]
    have h1 : reparam 1 1 = 1 := by simpa [h0] using reparam_add_one 1 0
    have hd0 : doubleLoop 0 = 0 := by simp [doubleLoop]
    have hd1 : doubleLoop 1 = 0 := by simp [doubleLoop]
    dsimp only
    rw [h1, h0, hd1, hd0]
    linarith

private noncomputable def stage2Curve (n : ℤ) :
    C(I × ImmersedCirclesComponent n, ImmersedCirclesComponent n) :=
  mkCurve (fun q t => zeroMeanVel (stage2Raw q) t)
    (zeroMeanVel_continuous stage2Raw (stage2Raw_continuous n) (stage2Raw_hasZero n))
    (fun q t => zeroMeanVel_periodic (fun s => by
      dsimp [stage2Raw]; rw [reparam_add_one, doubleLoop_add_one]
      congr 1; exact deriv_periodic q.2.2.1.1 q.2.2.1.2.1 _) t)
    (fun q => zeroMeanVel_integral ((stage2Raw_continuous n).comp (continuous_const.prodMk continuous_id))
      (stage2Raw_hasZero n q))
    (fun q t => zeroMeanVel_ne_zero (fun s => mul_ne_zero (q.2.2.1.2.2 _) (Complex.exp_ne_zero _)) t)
    (fun q => zeroMeanVel_turning (stage2Raw_turning n q))

/-- Raw velocity family for Stage 3: linearly interpolate radius and normalized angle
of `stage2Raw (1, p)` to `stage2Raw (1, stdCurve n (baseDir n p))`. -/
private noncomputable def stage3Raw {n : ℤ} (q : I × ImmersedCirclesComponent n) (t : ℝ) : ℂ :=
  let p := q.2
  let pStd := stdCurve n (baseDir n p)
  let r := (1 - (q.1 : ℝ)) * ‖p.1.2 (reparam 1 t)‖ + (q.1 : ℝ) * ‖pStd.1.2 (reparam 1 t)‖
  let θ := (1 - (q.1 : ℝ)) * angleLift p (reparam 1 t) +
    (q.1 : ℝ) * angleLift pStd (reparam 1 t) + doubleLoop t
  (baseDir n p : ℂ) * (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma stage3Raw_continuous (n : ℤ) :
    Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => stage3Raw r.1 r.2) := by
  unfold stage3Raw
  have hrep : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => reparam 1 r.2) :=
    reparam_continuous.comp (continuous_const.prodMk continuous_snd)
  have hbase : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => (baseDir n r.1.2 : ℂ)) :=
    continuous_subtype_val.comp ((baseDir n).continuous.comp (continuous_snd.comp continuous_fst))
  have hpStd : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
      stdCurve n (baseDir n r.1.2)) :=
    (stdCurve n).continuous.comp ((baseDir n).continuous.comp (continuous_snd.comp continuous_fst))
  have hr1 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => ‖r.1.2.1.2 (reparam 1 r.2)‖) :=
    (continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk hrep)).norm
  have hr2 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
      ‖(stdCurve n (baseDir n r.1.2)).1.2 (reparam 1 r.2)‖) :=
    (continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp hpStd)).prodMk hrep)).norm
  have hτ : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => (r.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hθ1 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ => angleLift r.1.2 (reparam 1 r.2)) :=
    (continuous_angleLift_uncurry n).comp ((continuous_snd.comp continuous_fst).prodMk hrep)
  have hθ2 : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
      angleLift (stdCurve n (baseDir n r.1.2)) (reparam 1 r.2)) :=
    (continuous_angleLift_uncurry n).comp (hpStd.prodMk hrep)
  have hr : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
      (((1 - (r.1.1 : ℝ)) * ‖r.1.2.1.2 (reparam 1 r.2)‖ +
        (r.1.1 : ℝ) * ‖(stdCurve n (baseDir n r.1.2)).1.2 (reparam 1 r.2)‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (((continuous_const.sub hτ).mul hr1).add (hτ.mul hr2))
  have hθ : Continuous (fun r : (I × ImmersedCirclesComponent n) × ℝ =>
      Complex.exp ((((1 - (r.1.1 : ℝ)) * angleLift r.1.2 (reparam 1 r.2) +
        (r.1.1 : ℝ) * angleLift (stdCurve n (baseDir n r.1.2)) (reparam 1 r.2) +
        doubleLoop r.2 : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((((continuous_const.sub hτ).mul hθ1).add (hτ.mul hθ2)).add
          (doubleLoop_continuous.comp continuous_snd))).mul continuous_const)
  exact (hbase.mul hr).mul hθ

private lemma stage3Raw_r_pos {n : ℤ} (q : I × ImmersedCirclesComponent n) (t : ℝ) :
    0 < (1 - (q.1 : ℝ)) * ‖q.2.1.2 (reparam 1 t)‖ +
      (q.1 : ℝ) * ‖(stdCurve n (baseDir n q.2)).1.2 (reparam 1 t)‖ := by
  have h1 : 0 < ‖q.2.1.2 (reparam 1 t)‖ := norm_pos_iff.mpr (q.2.2.1.2.2 _)
  have h2 : 0 < ‖(stdCurve n (baseDir n q.2)).1.2 (reparam 1 t)‖ :=
    norm_pos_iff.mpr ((stdCurve n (baseDir n q.2)).2.1.2.2 _)
  have hτ0 : 0 ≤ (q.1 : ℝ) := q.1.2.1
  have hτ1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
  rcases eq_or_lt_of_le hτ0 with hzero | hpos
  · rw [← hzero]; linarith
  · linarith [mul_nonneg (sub_nonneg.mpr hτ1) (le_of_lt h1), mul_pos hpos h2]

private lemma stage3Raw_hasZero (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    HasZeroInIntConv (stage3Raw q) := by
  intro ξ
  -- On [0, 1/4], reparam 1 t = 0, so angleLift = 0 and doubleLoop t = 8πt covers [0, 2π]
  let u : Circle := baseDir n q.2
  have hα : ∃ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Complex.exp ((α : ℂ) * Complex.I) = (ξ : ℂ) / (u : ℂ) := by
    let w : ℂ := (ξ : ℂ) / (u : ℂ)
    have hnw : ‖w‖ = 1 := by
      simp [w, Circle.norm_coe]
    have hpol := Complex.norm_mul_exp_arg_mul_I w
    rw [hnw, Complex.ofReal_one, one_mul] at hpol
    by_cases hneg : 0 ≤ Complex.arg w
    · exact ⟨Complex.arg w, ⟨hneg, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩, hpol⟩
    · refine ⟨Complex.arg w + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hpol
  obtain ⟨α, hα_mem, hα_eq⟩ := hα
  let t : ℝ := α / (8 * Real.pi)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨div_nonneg hα_mem.1 (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [hα_mem.2]
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_mem.1, by linarith [ht_mem.2]⟩
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [ht_mem.1], by simp; linarith [ht_mem.2]⟩
  have hfr : Int.fract t = t := by simp [Int.fract, hfl]
  have hrep : reparam 1 t = 0 := by
    simp only [reparam, Set.Icc.coe_one, sub_self, zero_mul, one_mul, hfl, Int.cast_zero, zero_add, hfr]
    exact max_eq_left (by linarith [ht_mem.2])
  have hdl : doubleLoop t = α := by
    simp only [doubleLoop, hfr, ht_mem.2, ↓reduceIte]
    dsimp [t]
    have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  refine ⟨t, ht01, ?_⟩
  dsimp only [stage3Raw]
  rw [hrep, angleLift_zero, angleLift_zero, hdl]
  have hsimp_θ : ((1 - (q.1 : ℝ)) * 0 + (q.1 : ℝ) * 0 + α : ℝ) = α := by ring
  rw [hsimp_θ, hα_eq]
  have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  set r0 : ℝ := (1 - (q.1 : ℝ)) * ‖q.2.1.2 0‖ + (q.1 : ℝ) * ‖(stdCurve n u).1.2 0‖
  have hprod : star (ξ : ℂ) * ((u : ℂ) * (r0 : ℂ) * ((ξ : ℂ) / (u : ℂ))) = (r0 : ℂ) := by
    have hξ : star (ξ : ℂ) * (ξ : ℂ) = 1 := by
      have h1 : (ξ : ℂ) * star (ξ : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        simp
      rw [mul_comm]; exact h1
    calc star (ξ : ℂ) * ((u : ℂ) * (r0 : ℂ) * ((ξ : ℂ) / (u : ℂ)))
        = (star (ξ : ℂ) * (ξ : ℂ)) * ((u : ℂ) / (u : ℂ)) * (r0 : ℂ) := by ring
      _ = (r0 : ℂ) := by rw [hξ, div_self hu_ne, one_mul, one_mul]
  change 0 < (star (ξ : ℂ) * ((u : ℂ) * (r0 : ℂ) * ((ξ : ℂ) / (u : ℂ)))).re
  rw [hprod]
  have hrpos := stage3Raw_r_pos q t
  rw [hrep] at hrpos
  simpa using hrpos

private lemma stage3Raw_periodic (n : ℤ) (q : I × ImmersedCirclesComponent n) (t : ℝ) :
    stage3Raw q (t + 1) = stage3Raw q t := by
  dsimp only [stage3Raw]
  rw [reparam_add_one, doubleLoop_add_one]
  have hper1 := deriv_periodic q.2.2.1.1 q.2.2.1.2.1 (reparam 1 t)
  have hper2 := deriv_periodic (stdCurve n (baseDir n q.2)).2.1.1 (stdCurve n (baseDir n q.2)).2.1.2.1 (reparam 1 t)
  rw [hper1, hper2, angleLift_add_one, angleLift_add_one]
  congr 1
  have hadd : ((((1 - (q.1 : ℝ)) * (angleLift q.2 (reparam 1 t) + 2 * Real.pi * ↑n) +
      (q.1 : ℝ) * (angleLift (stdCurve n (baseDir n q.2)) (reparam 1 t) + 2 * Real.pi * ↑n) +
      doubleLoop t : ℝ) : ℂ) * Complex.I) =
      ((((1 - (q.1 : ℝ)) * angleLift q.2 (reparam 1 t) +
        (q.1 : ℝ) * angleLift (stdCurve n (baseDir n q.2)) (reparam 1 t) +
        doubleLoop t : ℝ) : ℂ) * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stage3Raw_ne_zero (n : ℤ) (q : I × ImmersedCirclesComponent n) (t : ℝ) :
    stage3Raw q t ≠ 0 := by
  unfold stage3Raw
  exact mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (stage3Raw_r_pos q t)))) (Complex.exp_ne_zero _)

private lemma stage3Raw_turning (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t : ℝ, stage3Raw q t = (‖stage3Raw q t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * n := by
  let u : Circle := baseDir n q.2
  have hu : (u : ℂ) = Complex.exp ((Complex.arg (u : ℂ) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h.symm
  refine ⟨fun t => Complex.arg (u : ℂ) +
      ((1 - (q.1 : ℝ)) * angleLift q.2 (reparam 1 t) +
        (q.1 : ℝ) * angleLift (stdCurve n u) (reparam 1 t) + doubleLoop t),
    continuous_const.add ((((continuous_const.mul ((angleLift_continuous q.2).comp
      (reparam_continuous.comp (continuous_const.prodMk continuous_id)))).add
      (continuous_const.mul ((angleLift_continuous (stdCurve n u)).comp
        (reparam_continuous.comp (continuous_const.prodMk continuous_id)))))).add
      doubleLoop_continuous),
    fun t => ?_, ?_⟩
  · dsimp only [stage3Raw]
    have hrpos := stage3Raw_r_pos q t
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hrpos), Complex.norm_exp_ofReal_mul_I, mul_one]
    set r : ℝ := (1 - (q.1 : ℝ)) * ‖q.2.1.2 (reparam 1 t)‖ +
      (q.1 : ℝ) * ‖(stdCurve n u).1.2 (reparam 1 t)‖
    set φ : ℝ := (1 - (q.1 : ℝ)) * angleLift q.2 (reparam 1 t) +
      (q.1 : ℝ) * angleLift (stdCurve n u) (reparam 1 t) + doubleLoop t
    change (u : ℂ) * (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp (((Complex.arg (u : ℂ) + φ : ℝ) : ℂ) * Complex.I)
    have hexp_add : Complex.exp ((((u : ℂ).arg + φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((u : ℂ).arg : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    conv_lhs => rw [hu]
    rw [hexp_add]
    ring
  · dsimp only
    have h0 : reparam 1 0 = 0 := by simp [reparam]
    have h1 : reparam 1 1 = 1 := by simpa [h0] using reparam_add_one 1 0
    have hd0 : doubleLoop 0 = 0 := by simp [doubleLoop]
    have hd1 : doubleLoop 1 = 0 := by simp [doubleLoop]
    rw [h1, h0, hd1, hd0, angleLift_zero, angleLift_zero, angleLift_one, angleLift_one]
    ring

private lemma stage3Raw_continuous_t (n : ℤ) (q : I × ImmersedCirclesComponent n) :
    Continuous (stage3Raw q) := by
  unfold stage3Raw
  have hrep : Continuous (fun t : ℝ => reparam 1 t) :=
    reparam_continuous.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun t : ℝ =>
      ((1 - (q.1 : ℝ)) * ‖q.2.1.2 (reparam 1 t)‖ +
        (q.1 : ℝ) * ‖(stdCurve n (baseDir n q.2)).1.2 (reparam 1 t)‖ : ℝ)) :=
    (continuous_const.mul ((q.2.1.2.continuous.comp hrep).norm)).add
      (continuous_const.mul (((stdCurve n (baseDir n q.2)).1.2.continuous.comp hrep).norm))
  have hθ : Continuous (fun t : ℝ =>
      ((1 - (q.1 : ℝ)) * angleLift q.2 (reparam 1 t) +
        (q.1 : ℝ) * angleLift (stdCurve n (baseDir n q.2)) (reparam 1 t) + doubleLoop t : ℝ)) :=
    ((continuous_const.mul ((angleLift_continuous q.2).comp hrep)).add
      (continuous_const.mul ((angleLift_continuous (stdCurve n (baseDir n q.2))).comp hrep))).add
      doubleLoop_continuous
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hr)).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hθ).mul continuous_const))

private noncomputable def stage3Curve (n : ℤ) :
    C(I × ImmersedCirclesComponent n, ImmersedCirclesComponent n) :=
  mkCurve (fun q => zeroMeanVel (stage3Raw q))
    (zeroMeanVel_continuous stage3Raw (stage3Raw_continuous n) (stage3Raw_hasZero n))
    (fun q t => zeroMeanVel_periodic (stage3Raw_periodic n q) t)
    (fun q => zeroMeanVel_integral (stage3Raw_continuous_t n q) (stage3Raw_hasZero n q))
    (fun q t => zeroMeanVel_ne_zero (stage3Raw_ne_zero n q) t)
    (fun q => zeroMeanVel_turning (stage3Raw_turning n q))

/-- Assembling the homotopy equivalence `ImmersedCirclesComponent n ≃ₕ Circle`. -/
private noncomputable def immersedHomotopyEquiv (n : ℤ) :
    ContinuousMap.HomotopyEquiv (ImmersedCirclesComponent n) Circle := by
  let F : C(ImmersedCirclesComponent n, Circle) := baseDir n
  let G : C(Circle, ImmersedCirclesComponent n) := stdCurve n
  -- Define intermediate maps
  let f0 : C(ImmersedCirclesComponent n, ImmersedCirclesComponent n) :=
    mkCurve (fun p t => p.1.2 t)
      (continuous_eval.comp
        ((continuous_snd.comp continuous_subtype_val).prodMap continuous_id))
      (fun p => deriv_periodic p.2.1.1 p.2.1.2.1)
      (fun p => integral_zero_of_immersed p.2.1)
      (fun p => p.2.1.2.2)
      (fun p => p.2.2)
  let f1 : C(ImmersedCirclesComponent n, ImmersedCirclesComponent n) :=
    (stage1Curve n).comp (ContinuousMap.const _ (1 : I) |>.prodMk (ContinuousMap.id _))
  let f2 : C(ImmersedCirclesComponent n, ImmersedCirclesComponent n) :=
    (stage2Curve n).comp (ContinuousMap.const _ (1 : I) |>.prodMk (ContinuousMap.id _))
  -- Homotopy id ~ f0
  have h0 : (ContinuousMap.id (ImmersedCirclesComponent n)).Homotopic f0 := ⟨stage0 n⟩
  -- Homotopy f0 ~ f1
  have h1 : f0.Homotopic f1 := ⟨{
    toFun := stage1Curve n
    continuous_toFun := (stage1Curve n).continuous
    map_zero_left := fun p => by
      apply Subtype.ext
      have hv : (fun t => zeroMeanVel (stage1Raw (0, p)) t) = (fun t => p.1.2 t) := by
        ext t
        have hraw : stage1Raw (0, p) = p.1.2 := by ext s; simp [stage1Raw, reparam_zero]
        rw [hraw]
        exact zeroMeanVel_eq_self p.1.2.continuous
          (hasZeroInIntConv_of_integral_zero p.1.2.continuous p.2.1.2.2 (integral_zero_of_immersed p.2.1))
          (integral_zero_of_immersed p.2.1) t
      apply Prod.ext
      · ext t; change antideriv (fun s => zeroMeanVel (stage1Raw (0, p)) s) t = antideriv p.1.2 t
        rw [hv]
      · ext t; exact congrFun hv t
    map_one_left := fun _ => rfl }⟩
  -- Homotopy f1 ~ f2
  have h2 : f1.Homotopic f2 := ⟨{
    toFun := stage2Curve n
    continuous_toFun := (stage2Curve n).continuous
    map_zero_left := fun p => by
      apply Subtype.ext
      have hraw : stage2Raw (0, p) = stage1Raw (1, p) := by
        ext s; simp [stage2Raw, stage1Raw]
      apply Prod.ext
      · ext t
        change antideriv (fun s => zeroMeanVel (stage2Raw (0, p)) s) t =
          antideriv (fun s => zeroMeanVel (stage1Raw (1, p)) s) t
        rw [hraw]
      · ext t
        change zeroMeanVel (stage2Raw (0, p)) t = zeroMeanVel (stage1Raw (1, p)) t
        rw [hraw]
    map_one_left := fun _ => rfl }⟩
  -- Homotopy f2 ~ f2 ∘ G ∘ F
  have h3 : f2.Homotopic (f2.comp (G.comp F)) := ⟨{
    toFun := stage3Curve n
    continuous_toFun := (stage3Curve n).continuous
    map_zero_left := fun p => by
      apply Subtype.ext
      have hraw : stage3Raw (0, p) = stage2Raw (1, p) := by
        ext s
        simp only [stage3Raw, stage2Raw, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_mul,
          zero_mul, add_zero]
        have hpol := angleLift_polar p (reparam 1 s)
        conv_rhs => rw [hpol]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      apply Prod.ext
      · ext t
        change antideriv (fun s => zeroMeanVel (stage3Raw (0, p)) s) t =
          antideriv (fun s => zeroMeanVel (stage2Raw (1, p)) s) t
        rw [hraw]
      · ext t
        change zeroMeanVel (stage3Raw (0, p)) t = zeroMeanVel (stage2Raw (1, p)) t
        rw [hraw]
    map_one_left := fun p => by
      apply Subtype.ext
      have hraw : stage3Raw (1, p) = stage2Raw (1, G (F p)) := by
        ext s
        simp only [stage3Raw, stage2Raw, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
        have hbase : baseDir n (G (F p)) = baseDir n p := by
          have := congrArg (fun h : C(Circle, Circle) => h (F p)) (baseDir_comp_stdCurve n)
          exact this
        have hpol := angleLift_polar (G (F p)) (reparam 1 s)
        rw [hbase] at hpol
        conv_rhs => rw [hpol]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
      apply Prod.ext
      · ext t
        change antideriv (fun s => zeroMeanVel (stage3Raw (1, p)) s) t =
          antideriv (fun s => zeroMeanVel (stage2Raw (1, G (F p))) s) t
        rw [hraw]
      · ext t
        change zeroMeanVel (stage3Raw (1, p)) t = zeroMeanVel (stage2Raw (1, G (F p))) t
        rw [hraw] }⟩
  -- Combine: id ~ f2 ~ f2 ∘ (G ∘ F) ~ id ∘ (G ∘ F) = G ∘ F
  have hid_f2 : (ContinuousMap.id (ImmersedCirclesComponent n)).Homotopic f2 :=
    (h0.trans h1).trans h2
  have hcomp_gf : (f2.comp (G.comp F)).Homotopic (G.comp F) := by
    obtain ⟨H⟩ := hid_f2.symm
    exact ⟨{
      toFun := fun q => H (q.1, G (F q.2))
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk ((G.comp F).continuous.comp continuous_snd))
      map_zero_left := fun p => H.map_zero_left (G (F p))
      map_one_left := fun p => H.map_one_left (G (F p)) }⟩
  have hleft : (G.comp F).Homotopic (ContinuousMap.id (ImmersedCirclesComponent n)) :=
    ((hid_f2.trans h3).trans hcomp_gf).symm
  have hright : (F.comp G).Homotopic (ContinuousMap.id Circle) := by
    rw [baseDir_comp_stdCurve n]
  exact
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright }

end MO389782Proof

theorem OMA.solution : type_of% @OMA.S_mo_389782.main :=
  fun n => ⟨MO389782Proof.immersedHomotopyEquiv n⟩
