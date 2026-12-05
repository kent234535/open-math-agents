import OMAStatements.S_mo_304896

/-!
Proof of `OMA.S_mo_304896.main`:
For a compact metric space `X` and a bounded Borel measurable function `f : X → ℝ`,
the zero-integral set `{μ : ProbabilityMeasure X | ∫ x, f x ∂μ = 0}` is weak*-closed
if and only if either `f` is continuous, or `f` has constant sign and `{x | f x = 0}`
is closed.

* Backward direction (`←`):
  - If `f` is continuous and bounded, integration against `f` is continuous on
    `ProbabilityMeasure X`, so the preimage of `{0}` is closed.
  - If `f` has constant sign and `Z₀ := {x | f x = 0}` is closed, then either `Z₀ = ∅`
    (so no probability measure annihilates `f`, giving the empty closed set) or
    `Z₀.Nonempty`, in which case replacing `f` by the bounded continuous function
    `g x := min 1 (Metric.infDist x Z₀)` preserves `Z₀` and hence preserves the exact
    set of annihilating probability measures.
* Forward direction (`→`):
  - If `f` has constant sign and `{x | f x = 0}` is not closed, a sequence in `Z₀`
    converging to `x₀ ∉ Z₀` yields Dirac measures contradicting closedness.
  - If `f` takes both signs and is discontinuous, extracting a subsequence `x n → x₀`
    with `f (x n) → ℓ ≠ f x₀` and balancing each `δ_{x n}` with a Dirac mass of
    opposite sign (`y_neg` or `y_pos`, or pure `δ_{x n}` if `f (x n) = 0`) produces
    weak*-convergent annihilating probability measures whose limit fails to annihilate `f`.
-/

namespace OMA.P_mo_304896

open MeasureTheory Set Filter Topology

/-- Construct a `BoundedContinuousFunction X ℝ` from a continuous bounded function. -/
noncomputable def mkBCF {X : Type*} [TopologicalSpace X] (g : X → ℝ)
    (hg : Continuous g) (B : ℝ) (hB : ∀ x, |g x| ≤ B) :
    BoundedContinuousFunction X ℝ where
  toFun := g
  continuous_toFun := hg
  map_bounded' := ⟨2 * |B|, fun x y => by
    calc
      dist (g x) (g y) = |g x - g y| := Real.dist_eq _ _
      _ ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ |B| + |B| := add_le_add ((hB x).trans (le_abs_self B)) ((hB y).trans (le_abs_self B))
      _ = 2 * |B| := by ring⟩

/-- For any bounded continuous `g : X → ℝ`, the integral map `μ ↦ ∫ x, g x ∂μ` is
continuous on `ProbabilityMeasure X`. -/
lemma continuous_integral_of_continuous_bounded {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (g : X → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ x, |g x| ≤ B) :
    Continuous (fun μ : ProbabilityMeasure X => ∫ x, g x ∂(μ : Measure X)) := by
  let bcf := mkBCF g hg B hB
  change Continuous (fun μ : ProbabilityMeasure X => ∫ x, bcf x ∂(μ : Measure X))
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (continuous_id.continuousAt (x := μ))) bcf

/-- A bounded measurable function on a probability space is integrable. -/
lemma integrable_of_bounded {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

/-- Convex combination `θ • δ_a + (1 - θ) • δ_b` as a `ProbabilityMeasure X`. -/
noncomputable def convexDirac {X : Type*} [MeasurableSpace X]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal θ • Measure.dirac a + ENNReal.ofReal (1 - θ) • Measure.dirac b, by
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1)]
    norm_num⟩

/-- Integral of any bounded measurable function against `convexDirac`. -/
lemma integral_convexDirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : X)
    (h : X → ℝ) (hh : Measurable h) (B : ℝ) (hB : ∀ x, |h x| ≤ B) :
    ∫ x, h x ∂(convexDirac θ hθ0 hθ1 a b : Measure X) = θ * h a + (1 - θ) * h b := by
  have hintA : Integrable h (Measure.dirac a) := integrable_of_bounded h hh B hB (Measure.dirac a)
  have hintB : Integrable h (Measure.dirac b) := integrable_of_bounded h hh B hB (Measure.dirac b)
  have h1 : Integrable h (ENNReal.ofReal θ • Measure.dirac a) :=
    hintA.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable h (ENNReal.ofReal (1 - θ) • Measure.dirac b) :=
    hintB.smul_measure ENNReal.ofReal_ne_top
  have ha : ∫ x, h x ∂Measure.dirac a = h a := by
    simp [integral_dirac', hh.stronglyMeasurable]
  have hb : ∫ x, h x ∂Measure.dirac b = h b := by
    simp [integral_dirac', hh.stronglyMeasurable]
  change ∫ x, h x ∂(ENNReal.ofReal θ • Measure.dirac a +
      ENNReal.ofReal (1 - θ) • Measure.dirac b) = _
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ha, hb, ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1),
    smul_eq_mul, smul_eq_mul]

/-- Weak* convergence of `convexDirac (θ n) (x n) y` to `convexDirac θ₀ x₀ y`. -/
lemma tendsto_convexDirac {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (θ : ℕ → ℝ) (hθ : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1)
    (θ₀ : ℝ) (hθ₀0 : 0 ≤ θ₀) (hθ₀1 : θ₀ ≤ 1) (hθ_lim : Tendsto θ atTop (𝓝 θ₀))
    (x : ℕ → X) (x₀ : X) (hx_lim : Tendsto x atTop (𝓝 x₀)) (y : X) :
    Tendsto (fun n => convexDirac (θ n) (hθ n).1 (hθ n).2 (x n) y)
      atTop (𝓝 (convexDirac θ₀ hθ₀0 hθ₀1 x₀ y)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hB : ∃ B : ℝ, ∀ z, |g z| ≤ B := by
    obtain ⟨C, hC⟩ := g.map_bounded'
    refine ⟨|g x₀| + C, fun z => ?_⟩
    have hdist : |g z - g x₀| ≤ C := by
      simpa [Real.dist_eq] using hC z x₀
    have htri : |g z| ≤ |g z - g x₀| + |g x₀| := by
      simpa using abs_add_le (g z - g x₀) (g x₀)
    linarith
  obtain ⟨B, hB⟩ := hB
  have heq : ∀ n, ∫ z, g z ∂(convexDirac (θ n) (hθ n).1 (hθ n).2 (x n) y : Measure X) =
      θ n * g (x n) + (1 - θ n) * g y := fun n =>
    integral_convexDirac (θ n) (hθ n).1 (hθ n).2 (x n) y g g.continuous.measurable B hB
  have heq0 : ∫ z, g z ∂(convexDirac θ₀ hθ₀0 hθ₀1 x₀ y : Measure X) =
      θ₀ * g x₀ + (1 - θ₀) * g y :=
    integral_convexDirac θ₀ hθ₀0 hθ₀1 x₀ y g g.continuous.measurable B hB
  simp_rw [heq, heq0]
  have hg_lim : Tendsto (fun n => g (x n)) atTop (𝓝 (g x₀)) :=
    g.continuous.continuousAt.tendsto.comp hx_lim
  exact (hθ_lim.mul hg_lim).add ((tendsto_const_nhds.sub hθ_lim).mul tendsto_const_nhds)

/-- Non-negative bounded measurable function with closed zero set gives a closed
annihilator set in `ProbabilityMeasure X`. -/
lemma closed_of_nonneg_closed_zero {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hZ : IsClosed {x | f x = 0}) :
    IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  let Z₀ : Set X := {x | f x = 0}
  have hZ₀ : IsClosed Z₀ := hZ
  by_cases hne : Z₀.Nonempty
  · let g : X → ℝ := fun x => min 1 (Metric.infDist x Z₀)
    have hg_cont : Continuous g := continuous_const.min (Metric.continuous_infDist_pt Z₀)
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x => le_min zero_le_one Metric.infDist_nonneg
    have hg_bound : ∀ x, |g x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (hg_nonneg x)]
      exact min_le_left _ _
    have hg_zero : ∀ x, g x = 0 ↔ f x = 0 := by
      intro x
      change min 1 (Metric.infDist x Z₀) = 0 ↔ x ∈ Z₀
      constructor
      · intro hx
        have hmin : Metric.infDist x Z₀ = 0 := by
          rcases min_eq_iff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
          · norm_num at h1
          · exact h2
        rw [← hZ₀.closure_eq]
        exact (Metric.mem_closure_iff_infDist_zero hne).mpr hmin
      · intro hx
        have hdist : Metric.infDist x Z₀ = 0 := Metric.infDist_zero_of_mem hx
        simp [hdist]
    have hset : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} =
        {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} := by
      ext μ
      change ∫ x, f x ∂(μ : Measure X) = 0 ↔ ∫ x, g x ∂(μ : Measure X) = 0
      have hintf : Integrable f (μ : Measure X) := integrable_of_bounded f hf B hB _
      have hintg : Integrable g (μ : Measure X) :=
        integrable_of_bounded g hg_cont.measurable 1 hg_bound _
      rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf0) hintf,
        integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nonneg) hintg]
      simp only [Filter.EventuallyEq, Filter.Eventually, Pi.zero_apply]
      constructor <;> intro h <;> filter_upwards [h] with x hx
      · exact (hg_zero x).mpr hx
      · exact (hg_zero x).mp hx
    rw [hset]
    exact isClosed_singleton.preimage
      (continuous_integral_of_continuous_bounded g hg_cont 1 hg_bound)
  · have hpos : ∀ x, 0 < f x := fun x =>
      lt_of_le_of_ne (hf0 x) (Ne.symm fun hx => hne ⟨x, hx⟩)
    have hempty : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hint
      have hintf : Integrable f (μ : Measure X) := integrable_of_bounded f hf B hB _
      have hae : f =ᵐ[(μ : Measure X)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf0) hintf).mp hint
      have hzero_ae : ∀ᵐ x ∂(μ : Measure X), False := by
        filter_upwards [hae] with x hx
        exact (hpos x).ne' hx
      have huniv : (μ : Measure X) Set.univ = 0 := by
        refine measure_mono_null (fun x _ => ?_) hzero_ae
        show ¬ False
        exact not_false
      have hone : (μ : Measure X) Set.univ = 1 := measure_univ
      rw [huniv] at hone
      exact zero_ne_one hone
    rw [hempty]
    exact isClosed_empty

/-- Backward direction of `main`. -/
lemma backward_dir {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (h : Continuous f ∨ (((∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) ∧ IsClosed {x | f x = 0})) :
    IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  rcases h with hf_cont | ⟨hsign, hZ⟩
  · exact isClosed_singleton.preimage
      (continuous_integral_of_continuous_bounded f hf_cont B hB)
  · rcases hsign with hf_nonneg | hf_nonpos
    · exact closed_of_nonneg_closed_zero f hf B hB hf_nonneg hZ
    · have hneg : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} =
          {μ : ProbabilityMeasure X | ∫ x, (-f) x ∂(μ : Measure X) = 0} := by
        ext μ
        simp [integral_neg]
      rw [hneg]
      refine closed_of_nonneg_closed_zero (-f) hf.neg B (fun x => by simpa using hB x)
        (fun x => neg_nonneg.mpr (hf_nonpos x)) ?_
      have hZ_eq : {x | (-f) x = 0} = {x | f x = 0} := by
        ext x
        simp
      rw [hZ_eq]
      exact hZ

/-- Forward direction of `main`. -/
lemma forward_dir {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (hClosed : IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}) :
    Continuous f ∨ (((∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) ∧ IsClosed {x | f x = 0}) := by
  by_contra hnot
  have hnot_cont : ¬ Continuous f := fun hc => hnot (Or.inl hc)
  have hnot_signZ : ¬ (((∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) ∧ IsClosed {x | f x = 0}) :=
    fun h => hnot (Or.inr h)
  by_cases hsign : (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)
  · have hnotZ : ¬ IsClosed {x | f x = 0} := fun hz => hnot_signZ ⟨hsign, hz⟩
    have hseq : ∃ u : ℕ → X, ∃ x₀ : X, (∀ n, u n ∈ {x | f x = 0}) ∧
        Tendsto u atTop (𝓝 x₀) ∧ x₀ ∉ {x | f x = 0} := by
      by_contra hall
      apply hnotZ
      refine IsSeqClosed.isClosed ?_
      intro u x₀ hu hlim
      by_contra hx
      exact hall ⟨u, x₀, hu, hlim, hx⟩
    obtain ⟨u, x₀, huZ, hu_lim, hx₀⟩ := hseq
    let μ₀ := convexDirac 1 zero_le_one le_rfl x₀ x₀
    let ν := fun n => convexDirac 1 zero_le_one le_rfl (u n) x₀
    have hν_mem : ∀ n, ν n ∈ {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
      intro n
      change ∫ x, f x ∂(convexDirac 1 zero_le_one le_rfl (u n) x₀ : Measure X) = 0
      rw [integral_convexDirac 1 zero_le_one le_rfl (u n) x₀ f hf B hB]
      have hfu : f (u n) = 0 := huZ n
      simp [hfu]
    have hν_lim : Tendsto ν atTop (𝓝 μ₀) :=
      tendsto_convexDirac (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 1 zero_le_one le_rfl
        tendsto_const_nhds u x₀ hu_lim x₀
    have hμ₀_mem : μ₀ ∈ {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} :=
      hClosed.mem_of_tendsto hν_lim (Eventually.of_forall hν_mem)
    change ∫ x, f x ∂(convexDirac 1 zero_le_one le_rfl x₀ x₀ : Measure X) = 0 at hμ₀_mem
    rw [integral_convexDirac 1 zero_le_one le_rfl x₀ x₀ f hf B hB] at hμ₀_mem
    have hfx₀ : f x₀ = 0 := by linarith
    exact hx₀ hfx₀
  · push Not at hsign
    obtain ⟨⟨y_neg, hy_neg⟩, ⟨y_pos, hy_pos⟩⟩ := hsign
    have hnot_seq : ¬ SeqContinuous f := fun hs => hnot_cont hs.continuous
    simp only [SeqContinuous, not_forall] at hnot_seq
    obtain ⟨u, x₀, hu_lim, hnot_flim⟩ := hnot_seq
    rw [Metric.tendsto_nhds] at hnot_flim
    push Not at hnot_flim
    obtain ⟨ε, hε, hfreq⟩ := hnot_flim
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hsub_mem : ∀ k, f (u (φ k)) ∈ Set.Icc (-B) B := fun k => by
      exact Set.mem_Icc.mpr (abs_le.mp (hB (u (φ k))))
    obtain ⟨ℓ, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hsub_mem
    let x : ℕ → X := fun n => u (φ (ψ n))
    have hx_lim : Tendsto x atTop (𝓝 x₀) :=
      hu_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hfx_lim : Tendsto (fun n => f (x n)) atTop (𝓝 ℓ) := hψ_lim
    have hdist_ge : ∀ n, ε ≤ |f (x n) - f x₀| := fun n => by
      have := hφ (ψ n)
      rwa [← Real.dist_eq]
    have hℓ_ne : ℓ ≠ f x₀ := by
      intro hEq
      have hsub_lim : Tendsto (fun n => |f (x n) - f x₀|) atTop (𝓝 |ℓ - f x₀|) :=
        (hfx_lim.sub tendsto_const_nhds).abs
      rw [hEq, sub_self, abs_zero] at hsub_lim
      rw [Metric.tendsto_nhds] at hsub_lim
      obtain ⟨n, hn⟩ := (hsub_lim ε hε).exists
      have h1 : |f (x n) - f x₀| < ε := by simpa [Real.dist_eq] using hn
      linarith [hdist_ge n]
    have handle_opp : ∀ (y : X) (hy : f y ≠ 0)
        (hfreq_opp : ∃ᶠ n in atTop, f (x n) * f y < 0)
        (hlim_opp : ℓ = 0 ∨ ℓ * f y < 0), False := by
      intro y hy hfreq_opp hlim_opp
      obtain ⟨η, hη_mono, hη⟩ := Filter.extraction_of_frequently_atTop hfreq_opp
      let x' := fun k => x (η k)
      have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx_lim.comp hη_mono.tendsto_atTop
      have hfx'_lim : Tendsto (fun k => f (x' k)) atTop (𝓝 ℓ) :=
        hfx_lim.comp hη_mono.tendsto_atTop
      let θ : ℕ → ℝ := fun k => (-f y) / (f (x' k) - f y)
      have hden_ne : ∀ k, f (x' k) - f y ≠ 0 := by
        intro k heq
        have hmul := hη k
        rw [sub_eq_zero.mp heq] at hmul
        have hsq : 0 < f y * f y := mul_self_pos.mpr hy
        linarith
      have hθ_bounds : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1 := by
        intro k
        have hmul := hη k
        rcases lt_or_gt_of_ne hy with hy_neg' | hy_pos'
        · have hfx_pos : 0 < f (x' k) := by
            by_contra hle
            have : 0 ≤ f (x' k) * f y := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hle) hy_neg'.le
            linarith
          have hden_pos : 0 < f (x' k) - f y := by linarith
          exact ⟨div_nonneg (by linarith) hden_pos.le,
            (div_le_one hden_pos).mpr (by linarith)⟩
        · have hfx_neg : f (x' k) < 0 := by
            by_contra hge
            have : 0 ≤ f (x' k) * f y := mul_nonneg (le_of_not_gt hge) hy_pos'.le
            linarith
          have hrewrite : θ k = f y / (f y - f (x' k)) := by
            dsimp [θ]
            rw [← neg_div_neg_eq]
            ring_nf
          have hden_pos : 0 < f y - f (x' k) := by linarith
          rw [hrewrite]
          exact ⟨div_nonneg hy_pos'.le hden_pos.le,
            (div_le_one hden_pos).mpr (by linarith)⟩
      let θ₀ : ℝ := (-f y) / (ℓ - f y)
      have hden₀_ne : ℓ - f y ≠ 0 := by
        rcases hlim_opp with rfl | hmul
        · simpa [neg_ne_zero] using hy
        · intro heq
          rw [sub_eq_zero.mp heq] at hmul
          have hsq : 0 < f y * f y := mul_self_pos.mpr hy
          linarith
      have hθ₀_bounds : 0 ≤ θ₀ ∧ θ₀ ≤ 1 := by
        rcases hlim_opp with rfl | hmul
        · simp [θ₀, hy]
        · rcases lt_or_gt_of_ne hy with hy_neg' | hy_pos'
          · have hℓ_pos : 0 < ℓ := by
              by_contra hle
              have : 0 ≤ ℓ * f y := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hle) hy_neg'.le
              linarith
            have hden_pos : 0 < ℓ - f y := by linarith
            exact ⟨div_nonneg (by linarith) hden_pos.le,
              (div_le_one hden_pos).mpr (by linarith)⟩
          · have hℓ_neg : ℓ < 0 := by
              by_contra hge
              have : 0 ≤ ℓ * f y := mul_nonneg (le_of_not_gt hge) hy_pos'.le
              linarith
            have hrewrite : θ₀ = f y / (f y - ℓ) := by
              dsimp [θ₀]
              rw [← neg_div_neg_eq]
              ring_nf
            have hden_pos : 0 < f y - ℓ := by linarith
            rw [hrewrite]
            exact ⟨div_nonneg hy_pos'.le hden_pos.le,
              (div_le_one hden_pos).mpr (by linarith)⟩
      have hθ_lim : Tendsto θ atTop (𝓝 θ₀) :=
        tendsto_const_nhds.div (hfx'_lim.sub tendsto_const_nhds) hden₀_ne
      let μ := fun k => convexDirac (θ k) (hθ_bounds k).1 (hθ_bounds k).2 (x' k) y
      let μ₀ := convexDirac θ₀ hθ₀_bounds.1 hθ₀_bounds.2 x₀ y
      have hμ_mem : ∀ k, μ k ∈ {ν : ProbabilityMeasure X | ∫ z, f z ∂(ν : Measure X) = 0} := by
        intro k
        change ∫ z, f z ∂(convexDirac (θ k) (hθ_bounds k).1 (hθ_bounds k).2 (x' k) y :
            Measure X) = 0
        rw [integral_convexDirac (θ k) (hθ_bounds k).1 (hθ_bounds k).2 (x' k) y f hf B hB]
        dsimp [θ]
        field_simp [hden_ne k]
        ring
      have hμ_lim : Tendsto μ atTop (𝓝 μ₀) :=
        tendsto_convexDirac θ hθ_bounds θ₀ hθ₀_bounds.1 hθ₀_bounds.2 hθ_lim x' x₀ hx'_lim y
      have hμ₀_mem : μ₀ ∈ {ν : ProbabilityMeasure X | ∫ z, f z ∂(ν : Measure X) = 0} :=
        hClosed.mem_of_tendsto hμ_lim (Eventually.of_forall hμ_mem)
      change ∫ z, f z ∂(convexDirac θ₀ hθ₀_bounds.1 hθ₀_bounds.2 x₀ y : Measure X) = 0 at hμ₀_mem
      rw [integral_convexDirac θ₀ hθ₀_bounds.1 hθ₀_bounds.2 x₀ y f hf B hB] at hμ₀_mem
      have hℓ_eq : θ₀ * ℓ + (1 - θ₀) * f y = 0 := by
        dsimp [θ₀]
        field_simp [hden₀_ne]
        ring
      have hθ₀_ne : θ₀ ≠ 0 := by
        dsimp [θ₀]
        exact div_ne_zero (neg_ne_zero.mpr hy) hden₀_ne
      have hdiff_zero : θ₀ * (f x₀ - ℓ) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff_zero with h1 | h2
      · exact hθ₀_ne h1
      · exact hℓ_ne (sub_eq_zero.mp h2).symm
    by_cases hℓ0 : ℓ = 0
    · have htri : (∃ᶠ n in atTop, f (x n) = 0) ∨ (∃ᶠ n in atTop, 0 < f (x n)) ∨
          (∃ᶠ n in atTop, f (x n) < 0) := by
        by_contra hnone
        rw [not_or, not_or] at hnone
        obtain ⟨h1, h2, h3⟩ := hnone
        rw [Filter.not_frequently] at h1 h2 h3
        obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and h3)).exists
        rcases lt_trichotomy (f (x n)) 0 with h | h | h
        · exact hn3 h
        · exact hn1 h
        · exact hn2 h
      rcases htri with hzero | hpos | hneg
      · obtain ⟨η, hη_mono, hη⟩ := Filter.extraction_of_frequently_atTop hzero
        let x' := fun k => x (η k)
        have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx_lim.comp hη_mono.tendsto_atTop
        let μ := fun k => convexDirac 1 zero_le_one le_rfl (x' k) x₀
        let μ₀ := convexDirac 1 zero_le_one le_rfl x₀ x₀
        have hμ_mem : ∀ k, μ k ∈ {ν : ProbabilityMeasure X | ∫ z, f z ∂(ν : Measure X) = 0} := by
          intro k
          change ∫ z, f z ∂(convexDirac 1 zero_le_one le_rfl (x' k) x₀ : Measure X) = 0
          rw [integral_convexDirac 1 zero_le_one le_rfl (x' k) x₀ f hf B hB]
          simp [x', hη k]
        have hμ_lim : Tendsto μ atTop (𝓝 μ₀) :=
          tendsto_convexDirac (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 1 zero_le_one le_rfl
            tendsto_const_nhds x' x₀ hx'_lim x₀
        have hμ₀_mem : μ₀ ∈ {ν : ProbabilityMeasure X | ∫ z, f z ∂(ν : Measure X) = 0} :=
          hClosed.mem_of_tendsto hμ_lim (Eventually.of_forall hμ_mem)
        change ∫ z, f z ∂(convexDirac 1 zero_le_one le_rfl x₀ x₀ : Measure X) = 0 at hμ₀_mem
        rw [integral_convexDirac 1 zero_le_one le_rfl x₀ x₀ f hf B hB] at hμ₀_mem
        have hfx₀ : f x₀ = 0 := by linarith
        exact hℓ_ne (hℓ0.trans hfx₀.symm)
      · exact handle_opp y_neg hy_neg.ne
          (hpos.mono fun n hn => mul_neg_of_pos_of_neg hn hy_neg) (Or.inl hℓ0)
      · exact handle_opp y_pos hy_pos.ne'
          (hneg.mono fun n hn => mul_neg_of_neg_of_pos hn hy_pos) (Or.inl hℓ0)
    · rcases lt_or_gt_of_ne hℓ0 with hℓ_neg | hℓ_pos
      · have hev : ∀ᶠ n in atTop, f (x n) < 0 := hfx_lim (Iio_mem_nhds hℓ_neg)
        exact handle_opp y_pos hy_pos.ne'
          (hev.frequently.mono fun n hn => mul_neg_of_neg_of_pos hn hy_pos)
          (Or.inr (mul_neg_of_neg_of_pos hℓ_neg hy_pos))
      · have hev : ∀ᶠ n in atTop, 0 < f (x n) := hfx_lim (Ioi_mem_nhds hℓ_pos)
        exact handle_opp y_neg hy_neg.ne
          (hev.frequently.mono fun n hn => mul_neg_of_pos_of_neg hn hy_neg)
          (Or.inr (mul_neg_of_pos_of_neg hℓ_pos hy_neg))

end OMA.P_mo_304896

/-- Solution to `OMA.S_mo_304896.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hf ⟨B, hB⟩
  exact ⟨OMA.P_mo_304896.forward_dir f hf B hB, OMA.P_mo_304896.backward_dir f hf B hB⟩
