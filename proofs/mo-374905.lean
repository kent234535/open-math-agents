import OMAStatements.S_mo_374905

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace OMA.S_mo_374905

/-- A heat kernel with its pole outside the spatial interval. -/
private noncomputable def heat (t x : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * Real.exp (-(x - 2) ^ 2 / (4 * t))

private noncomputable def slope (t x : ℝ) : ℝ := -(x - 2) / (2 * t)

private lemma heat_x {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heat t) (heat t x * slope t x) x := by
  have h := (((hasDerivAt_id x).sub_const 2).pow 2).neg.div_const (4 * t)
  convert! h.exp.const_mul (t ^ (-(1 : ℝ) / 2)) using 1 <;> try rfl
  simp only [heat, slope, Pi.neg_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  field_simp [ht.ne']
  <;> ring

private lemma heat_xx {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (heat t)) (heat t x * (slope t x ^ 2 - 1 / (2 * t))) x := by
  have hs : HasDerivAt (slope t) (-1 / (2 * t)) x := by
    exact (((hasDerivAt_id x).sub_const 2).neg.div_const (2 * t))
  rw [show deriv (heat t) = fun y => heat t y * slope t y from
    funext fun y => (heat_x ht y).deriv]
  convert! (heat_x ht x).mul hs using 1 <;> try rfl
  ring

private lemma heat_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heat s x) (heat t x * (slope t x ^ 2 - 1 / (2 * t))) t := by
  have hr := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')
  have he := (hasDerivAt_const t (-(x - 2) ^ 2)).div ((hasDerivAt_id t).const_mul 4)
    (show 4 * t ≠ 0 by positivity)
  convert! hr.mul he.exp using 1 <;> try rfl
  simp only [heat, slope, Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one]
  rw [Real.rpow_sub_one ht.ne']
  field_simp [ht.ne']
  <;> ring

private lemma heat_initial {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t => heat t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ heat t x ∧ heat t x ≤ 4 * Real.sqrt t := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change 0 < t at ht
    have hsq : 1 ≤ (x - 2) ^ 2 := by nlinarith [hx.2, sq_nonneg (x - 1)]
    have hz : (1 : ℝ) ≤ (x - 2) ^ 2 := hsq
    have harg : 1 / (4 * t) ≤ (x - 2) ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_right hz (by positivity)
    have hle : (1 : ℝ) / (4 * t) ≤ Real.exp ((x - 2) ^ 2 / (4 * t)) :=
      harg.trans (by linarith [Real.add_one_le_exp ((x - 2) ^ 2 / (4 * t))])
    have he : Real.exp (-(x - 2) ^ 2 / (4 * t)) ≤ 4 * t := by
      rw [neg_div, Real.exp_neg]
      simpa using (inv_le_inv₀ (Real.exp_pos ((x - 2) ^ 2 / (4 * t)))
        (show 0 < 1 / (4 * t) by positivity)).mpr hle
    have hr : t ^ (-(1 : ℝ) / 2) = (Real.sqrt t)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    rw [heat, hr]
    refine ⟨by positivity, (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_⟩
    field_simp [hs]
    nlinarith [Real.sq_sqrt ht.le]
  have hz : Tendsto (fun t : ℝ => 4 * Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => 4 * Real.sqrt t) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

private noncomputable def linearA : State →L[ℝ] State :=
  (0 : State →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma linear_hyperbolic (p : State) : StrictHyperbolic (fderiv ℝ linearFlux p) := by
  have h : HasFDerivAt linearFlux linearA p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  rw [h.fderiv]
  refine ⟨0, 1, zero_lt_one, ⟨(1, 0), by simp, ?_⟩, ⟨(0, 1), by simp, ?_⟩⟩ <;>
    simp [linearA]

private lemma heat_nonunique :
    ∃ U V : ℝ → ℝ → State, IntervalSolution U ∧ IntervalSolution V ∧ U 1 0 ≠ V 1 0 := by
  let V : ℝ → ℝ → State := fun t x => (if t = 0 then 0 else heat t x, 0)
  have hlocal (t x : ℝ) (ht : 0 < t) :
      (fun s => (V s x).1) =ᶠ[𝓝 t] (fun s => heat s x) := by
    filter_upwards [eventually_ne_nhds ht.ne'] with s hs
    simp [V, hs]
  have hv (t : ℝ) (ht : 0 < t) : (fun x => (V t x).1) = heat t := by
    funext x
    simp [V, ht.ne']
  refine ⟨fun _ _ => 0, V, ?_, ?_, ?_⟩
  · simp [IntervalSolution]
  · refine ⟨?_, ?_, ?_⟩
    · intro t x ht _
      rw [(heat_t ht x).congr_of_eventuallyEq (hlocal t x ht) |>.deriv, hv t ht, (heat_xx ht x).deriv]
      simp [V]
    · intro t x ht _
      rw [hv t ht]
      exact ⟨((heat_t ht x).congr_of_eventuallyEq (hlocal t x ht)).differentiableAt,
        differentiableAt_const _, (heat_xx ht x).differentiableAt,
        by simp [V], (heat_x ht x).differentiableAt, differentiableAt_const _⟩
    · intro x hx
      constructor
      · simp [V]
      · have hc := (heat_initial hx).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
        exact hc.congr' (by
          filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
          simp [V, (show 0 < t from ht).ne'])
  · intro h
    have h1 := congrArg Prod.fst h
    have hp : 0 < heat 1 0 := by unfold heat; positivity
    exact hp.ne' (by simpa [V] using h1.symm)

private noncomputable def gap (p : State) : ℝ := p.1 ^ 2 + p.2 ^ 2

private noncomputable def offdiag (p : State) : ℝ := p.1 * (2 * p.2) + 1

private noncomputable def jac (p : State) : State →L[ℝ] State :=
  (gap p • ContinuousLinearMap.fst ℝ ℝ ℝ + offdiag p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

private lemma flux_derivative (p : State) : HasFDerivAt flux (jac p) p := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h₃ := (((h₁.pow 3).const_mul (1 / 3)).add (h₁.mul (h₂.pow 2))).add h₂
  convert! h₃.prodMk (hasFDerivAt_const (0 : ℝ) p) using 1
  · ext q <;> simp [flux] <;> ring
  · ext q <;> simp [jac, gap, offdiag] <;> ring

private lemma flux_hyperbolic (p : State) : StrictHyperbolic (fderiv ℝ flux p) ↔ p ≠ 0 := by
  rw [(flux_derivative p).fderiv]
  constructor
  · rintro ⟨a, b, hab, ⟨v, hv, he⟩, ⟨w, hw, hf⟩⟩ rfl
    have zero_eigen (c : ℝ) (z : State) (hz : z ≠ 0) (h : jac 0 z = c • z) : c = 0 := by
      by_contra hn
      have h₂ : c * z.2 = 0 := by simpa [jac] using (congrArg Prod.snd h).symm
      have hz₂ := (mul_eq_zero.mp h₂).resolve_left hn
      have h₁ : z.2 = c * z.1 := by simpa [jac, gap, offdiag] using congrArg Prod.fst h
      have hz₁ := (mul_eq_zero.mp (h₁.symm.trans hz₂)).resolve_left hn
      exact hz (Prod.ext hz₁ hz₂)
    rw [zero_eigen a v hv he, zero_eigen b w hw hf] at hab
    exact (lt_irrefl _ hab)
  · intro hp
    have hg : 0 < gap p := by
      by_contra! h
      have h₁ : p.1 = 0 := by unfold gap at h; nlinarith [sq_nonneg p.2]
      have h₂ : p.2 = 0 := by unfold gap at h; nlinarith [sq_nonneg p.1]
      exact hp (Prod.ext h₁ h₂)
    refine ⟨0, gap p, hg, ⟨(-offdiag p, gap p), ?_, ?_⟩, ⟨(1, 0), by simp, ?_⟩⟩
    · exact fun h => hg.ne' (congrArg Prod.snd h)
    · ext <;> simp [jac] <;> ring
    · simp [jac]

private lemma initial_support {d : ℝ} (hd : 0 < d) :
    tsupport (initial d) = Icc (-1 : ℝ) 1 := by
  rw [tsupport, show Function.support (initial d) = Ioc (-1 : ℝ) 1 by
    ext x
    by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [initial, hx, hd.ne']]
  exact closure_Ioc (by norm_num)


private lemma integrable_test {g ψ : ℝ → ℝ} (hg : Measurable g) (hm : Measurable ψ)
    (hi : Integrable ψ) {B : ℝ} (hb : ∀ᵐ x : ℝ, ‖g x‖ ≤ B) :
    Integrable (fun x => g x * ψ x) := by
  refine (hi.norm.const_mul B).mono' (hg.mul hm).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  simpa only [norm_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (ψ x))

private lemma norm_test {g ψ : ℝ → ℝ} (hi : Integrable ψ) {B : ℝ}
    (hb : ∀ᵐ x : ℝ, ‖g x‖ ≤ B) :
    ‖pairing g ψ‖ ≤ B * ∫ x, ‖ψ x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul B) ?_
  filter_upwards [hb] with x hx
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg (ψ x)))

private lemma initial_test {d : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hzero : φ (-1) = 1) (hone : φ 1 = 0) :
    pairing (fun x => (initial d x).2) (deriv φ) = -d := by
  have hd : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  unfold pairing
  simp only [initial, ← Set.indicator_mul_left]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
      (hd.intervalIntegrable (-1) 1), hzero, hone]
  ring

private noncomputable def nonlinearPart (p : State) : ℝ := p.1 ^ 3 / 3 + p.1 * p.2 ^ 2

private lemma norm_nonlinear {p : State} {D : ℝ} (hD : 0 ≤ D) (hp : ‖p‖ ≤ D) :
    ‖nonlinearPart p‖ ≤ 2 * D ^ 3 := by
  have h₁ : ‖p.1‖ ≤ D := (norm_fst_le p).trans hp
  have h₂ : ‖p.2‖ ≤ D := (norm_snd_le p).trans hp
  have hb₁ := pow_le_pow_left₀ (norm_nonneg p.1) h₁ 3
  have hb₂ := mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg p.2) h₂ 2)
    (by positivity : 0 ≤ ‖p.2‖ ^ 2) hD
  calc
    ‖nonlinearPart p‖ ≤ ‖p.1 ^ 3 / 3‖ + ‖p.1 * p.2 ^ 2‖ := norm_add_le _ _
    _ = ‖p.1‖ ^ 3 / 3 + ‖p.1‖ * ‖p.2‖ ^ 2 := by
      rw [norm_div, norm_pow, norm_mul, norm_pow]
      norm_num
    _ ≤ 2 * D ^ 3 := by nlinarith

/-- The frozen second component supplies a fixed boundary term of size `d`.
The small-amplitude assumption makes the cubic flux too small to cancel it. -/
private lemma weak_failure (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ d ∈ Ioo (0 : ℝ) ε, ¬ ∃ U : ℝ → ℝ → State, WeakSolution d U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x : ℝ, ‖U t x‖ ≤ C * d := by
  let r := 1 / (8 * (C + 1))
  have hpos : 0 < r := by dsimp [r]; positivity
  have hr : r < 1 := by
    dsimp [r]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hrC : C * (2 * r) ≤ 1 / 4 := by
    unfold r
    field_simp
    nlinarith
  let b : ContDiffBump (-1 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : ℝ → ℝ := b
  have hφ : ContDiff ℝ ∞ φ := b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hφ0 : φ (-1) = 1 := b.one_of_mem_closedBall (by simp [b]; positivity)
  have hφ1 : φ 1 = 0 := by
    by_contra h
    have hx : (1 : ℝ) ∈ Function.support b := h
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hx
    norm_num at hx
    change (2 : ℝ) < r at hx
    linarith
  have hψ : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hψi : Integrable (deriv φ) :=
    hψ.continuous.integrable_of_hasCompactSupport hφc.deriv
  have hφL : (∫ x, ‖φ x‖) ≤ 2 * r := by
    let S := Metric.ball (-1 : ℝ) r
    have hSi : Integrable (S.indicator fun _ => (1 : ℝ)) := by
      rw [integrable_indicator_iff measurableSet_ball]
      simp [Real.volume_ball, ENNReal.mul_lt_top]
    have hh := integral_mono hφi.norm hSi (fun x => ?_)
    · calc
        (∫ x, ‖φ x‖) ≤ ∫ x, S.indicator (fun _ => (1 : ℝ)) x := hh
        _ = 2 * r := by
          rw [integral_indicator measurableSet_ball]
          simp [hpos.le]
    · rw [Real.norm_of_nonneg b.nonneg]
      by_cases hx : x ∈ S
      · simpa [hx] using b.le_one (x := x)
      · have hz : φ x = 0 := by
          by_contra hn
          have hs : x ∈ Function.support b := hn
          rw [b.support_eq] at hs
          exact hx hs
        change b x = 0 at hz
        simp [hx, hz]
  let K := ∫ x, ‖deriv φ x‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let A := 2 * C ^ 3 * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let d := min (ε / 2) (1 / (4 * (A + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hbound : d * (4 * (A + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hdA : d * A ≤ 1 / 4 := by nlinarith
  have hd1 : d ≤ 1 := by nlinarith
  have hsmall : 2 * (C * d) ^ 3 * K ≤ d / 4 := by
    calc
      2 * (C * d) ^ 3 * K = (d * A) * d * d := by unfold A; ring
      _ ≤ (1 / 4 : ℝ) * 1 * d := by gcongr
      _ = d / 4 := by ring
  refine ⟨d, ⟨hd, hdε⟩, ?_⟩
  rintro ⟨U, ⟨hU, hw⟩, hbU⟩
  let D := C * d
  let R := fun t => pairing (fun x => nonlinearPart (U t x)) (deriv φ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hRmeas : Measurable R := by
    have hN : Measurable nonlinearPart := by unfold nonlinearPart; fun_prop
    have hM : Measurable (fun z : ℝ × ℝ => nonlinearPart (U z.1 z.2) * deriv φ z.2) :=
      (hN.comp hU).mul (hψ.continuous.measurable.comp measurable_snd)
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  have hboundR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖R t‖ ≤ d / 4 := by
    apply le_trans (norm_test hψi ?_) hsmall
    filter_upwards [hbU t ht] with x hx
    exact norm_nonlinear hD hx
  have htime : ‖∫ t in (0 : ℝ)..1, R t‖ ≤ d / 4 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hconst : IntegrableOn (fun _ : ℝ => d / 4) (Ioc (0 : ℝ) 1) := by
      simp [Real.volume_Ioc]
    have hmem : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    have h := norm_integral_le_of_norm_le hconst (hmem.mono fun t ht => hboundR t (Ioc_subset_Icc_self ht))
    simpa [Real.volume_Ioc] using h
  have hconst : IntervalIntegrable (fun _ : ℝ => -d) volume 0 1 := intervalIntegrable_const
  have hRi : IntervalIntegrable R volume 0 1 := by
    refine IntervalIntegrable.mono_fun hconst hRmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht
    rw [norm_neg, Real.norm_of_nonneg hd.le]
    exact (hboundR t (Ioc_subset_Icc_self ht)).trans (by linarith)
  have hflux (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      pairing (fun x => (flux (U t x)).1) (deriv φ) = R t + (-d) := by
    have hm : Measurable (U t) := hU.comp (measurable_const.prodMk measurable_id)
    have hN : Measurable nonlinearPart := by unfold nonlinearPart; fun_prop
    have hi := integrable_test (hN.comp hm) hψ.continuous.measurable hψi
      ((hbU t ht).mono fun x hx => norm_nonlinear hD hx)
    have hj := integrable_test (measurable_snd.comp hm) hψ.continuous.measurable hψi
      ((hbU t ht).mono fun x hx => (norm_snd_le (U t x)).trans hx)
    have hv := (hw t ht (deriv φ) hψ hφc.deriv).2
    rw [initial_test hφ hφ0 hφ1] at hv
    calc
      pairing (fun x => (flux (U t x)).1) (deriv φ) =
          (∫ x, nonlinearPart (U t x) * deriv φ x + (U t x).2 * deriv φ x) := by
        unfold pairing
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          unfold flux nonlinearPart
          ring
      _ = R t + pairing (fun x => (U t x).2) (deriv φ) := integral_add hi hj
      _ = R t + (-d) := by rw [hv]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hresult := (hw 1 h1 φ hφ hφc).1
  have heq : pairing (fun x => (U 1 x).1) φ = (∫ t in (0 : ℝ)..1, R t) - d := by
    rw [hresult]
    calc
      _ = ∫ t in (0 : ℝ)..1, R t + (-d) := by
        apply intervalIntegral.integral_congr
        intro t ht
        apply hflux
        simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
      _ = _ := by
        rw [intervalIntegral.integral_add hRi hconst, intervalIntegral.integral_const]
        simp [sub_eq_add_neg]
  have hend : ‖pairing (fun x => (U 1 x).1) φ‖ ≤ d / 4 := by
    calc
      _ ≤ D * (∫ x, ‖φ x‖) :=
        norm_test hφi ((hbU 1 h1).mono fun x hx => (norm_fst_le (U 1 x)).trans hx)
      _ ≤ D * (2 * r) := mul_le_mul_of_nonneg_left hφL hD
      _ ≤ d / 4 := by
        calc
          D * (2 * r) = (C * (2 * r)) * d := by unfold D; ring
          _ ≤ (1 / 4 : ℝ) * d := mul_le_mul_of_nonneg_right hrC hd.le
          _ = d / 4 := by ring
  rw [heq, Real.norm_eq_abs] at hend
  rw [Real.norm_eq_abs] at htime
  linarith [(abs_le.mp hend).1, (abs_le.mp htime).2]


private lemma initial_variation {d : ℝ} (hd : 0 < d) :
    eVariationOn (initial d) univ ≤ ENNReal.ofReal (2 * d) := by
  let step (a x : ℝ) := if a < x then d else 0
  have hm (a : ℝ) : Monotone (step a) := by
    intro x y hxy
    by_cases hx : a < x
    · simp [step, hx, hx.trans_le hxy]
    · by_cases hy : a < y <;> simp [step, hx, hy, hd.le]
  have hlo (a x : ℝ) : 0 ≤ step a x := by by_cases h : a < x <;> simp [step, h, hd.le]
  have hhi (a x : ℝ) : step a x ≤ d := by by_cases h : a < x <;> simp [step, h, hd.le]
  have hs (x : ℝ) : initial d x = (0, step (-1) x - step 1 x) := by
    by_cases hx : -1 < x
    · by_cases hy : 1 < x
      · simp [initial, step, hx, hy, not_le.mpr hy]
      · simp [initial, step, hx, hy, le_of_not_gt hy]
    · have hy : ¬ 1 < x := fun h => hx ((show (-1 : ℝ) < 1 by norm_num).trans h)
      simp [initial, step, hx, hy]
  apply iSup_le
  rintro ⟨n, u, hu, -⟩
  let inc (a : ℝ) (i : ℕ) := step a (u (i + 1)) - step a (u i)
  have hinc (a : ℝ) (i : ℕ) : 0 ≤ inc a i :=
    sub_nonneg.mpr (hm a (hu (Nat.le_succ i)))
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (inc (-1) i + inc 1 i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hs, hs, edist_dist, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [show (step (-1) (u (i + 1)) - step 1 (u (i + 1))) -
          (step (-1) (u i) - step 1 (u i)) = inc (-1) i + (-inc 1 i) by unfold inc; ring]
      simpa [abs_of_nonneg (hinc (-1) i), abs_of_nonneg (hinc 1 i)] using abs_add_le (inc (-1) i) (-inc 1 i)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (inc (-1) i + inc 1 i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (hinc (-1) i) (hinc 1 i))]
    _ ≤ ENNReal.ofReal (2 * d) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_add_distrib]
      dsimp only [inc]
      rw [Finset.sum_range_sub (fun i => step (-1) (u i)),
        Finset.sum_range_sub (fun i => step 1 (u i))]
      linarith [hlo (-1) (u 0), hlo 1 (u 0), hhi (-1) (u n), hhi 1 (u n)]

private lemma amplitude_of_variation {f : ℝ → State} {B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable f) (hv : eVariationOn f univ ≤ ENNReal.ofReal B) (x : ℝ) :
    ‖f x‖ ≤ B := by
  by_contra! hx
  have hconst : Integrable (fun _ : ℝ => ‖f x‖ - B) := by
    apply hi.norm.mono' aestronglyMeasurable_const
    filter_upwards with y
    have he := (eVariationOn.edist_le f (mem_univ x) (mem_univ y)).trans hv
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hB] at he
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.le)]
    have ht : ‖f x‖ ≤ dist (f x) (f y) + ‖f y‖ := by
      simpa only [sub_add_cancel, dist_eq_norm] using norm_add_le (f x - f y) (f y)
    linarith
  rw [integrable_const_iff] at hconst
  have hfinite : IsFiniteMeasure (volume : Measure ℝ) :=
    hconst.resolve_left (sub_pos.mpr hx).ne'
  simpa [Real.volume_univ] using hfinite.measure_univ_lt_top

private lemma variation_failure (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ d ∈ Ioo (0 : ℝ) ε, ¬ ∃ U : ℝ → ℝ → State, WeakSolution d U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (U t) ∧
        eVariationOn (U t) univ ≤ ENNReal.ofReal (C * (2 * d)) := by
  obtain ⟨d, hd, hn⟩ := weak_failure (2 * C) ε (by positivity) hε
  refine ⟨d, hd, ?_⟩
  rintro ⟨U, hweak, hU⟩
  apply hn
  refine ⟨U, hweak, fun t ht => Eventually.of_forall fun x => ?_⟩
  have hb : 0 ≤ C * (2 * d) := by have := hd.1; positivity
  simpa [mul_left_comm, mul_comm] using amplitude_of_variation hb (hU t ht).1 (hU t ht).2 x

end OMA.S_mo_374905

open OMA.S_mo_374905 in
theorem OMA.solution : type_of% @OMA.S_mo_374905.main :=
  ⟨⟨by unfold linearFlux; fun_prop, linear_hyperbolic, heat_nonunique⟩,
   ⟨by unfold flux; fun_prop, flux_hyperbolic, fun _ h => ⟨initial_support h, initial_variation h⟩,
     variation_failure⟩⟩
