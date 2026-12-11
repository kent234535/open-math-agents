import OMAStatements.S_mo_464399

open Set Filter Real Complex Metric MeasureTheory InnerProductSpace
open scoped ENNReal Topology
open OMA.S_mo_464399

namespace RadialUpcrossing

private noncomputable def q : ℝ := 1 / 100

private noncomputable def polynomial (z : ℂ) : ℂ :=
  (q ^ 16 : ℝ) * z - (q ^ 9 : ℝ) * z ^ 2 -
    (q ^ 4 : ℝ) * z ^ 3 - (q : ℝ) * z ^ 4

private noncomputable def base (z : ℂ) : ℝ := 1 + (polynomial z).re

private noncomputable def margin : ℝ := q ^ 24 / 100
private noncomputable def slope : ℝ := margin * q ^ 8
private noncomputable def cutoff : ℝ := Real.exp (-3 / slope)

/-- The cutoff creates an initial zero segment. On the unit circle the logarithmic
term vanishes, and the positive part leaves the boundary data of `base` intact. -/
private noncomputable def exampleF (z : ℂ) : ℝ :=
  max 0 (base z + slope * Real.log (max cutoff ‖z‖))

private theorem q_pos : 0 < q := by norm_num [q]
private theorem margin_pos : 0 < margin := div_pos (pow_pos q_pos _) (by norm_num)
private theorem slope_pos : 0 < slope := mul_pos margin_pos (pow_pos q_pos _)
private theorem cutoff_pos : 0 < cutoff := Real.exp_pos _
private theorem cutoff_lt_one : cutoff < 1 := by
  unfold cutoff
  exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) slope_pos)

private theorem base_harmonic (z : ℂ) : HarmonicAt base z := by
  unfold base
  apply (harmonicAt_const (1 : ℝ)).add
  apply AnalyticAt.harmonicAt_re
  unfold polynomial
  fun_prop

private theorem example_continuous : Continuous exampleF := by
  have hb : Continuous base := by unfold base polynomial; fun_prop
  exact continuous_const.max (hb.add (continuous_const.mul
    ((continuous_const.max continuous_norm).log fun z =>
      (cutoff_pos.trans_le (le_max_left cutoff ‖z‖)).ne')))

private theorem cutoff_log : slope * Real.log cutoff = -3 := by
  rw [cutoff, Real.log_exp]
  field_simp [slope_pos.ne']

private theorem circle_mono_from_support {z : ℂ} {r : ℝ} (hr : 0 < r)
    {g : ℂ → ℝ} (hg : HarmonicOnNhd g (closedBall z r))
    (hpoint : g z = exampleF z) (hbound : ∀ w ∈ sphere z r, g w ≤ exampleF w) :
    exampleF z ≤ circleAverage exampleF z r := by
  have hh : HarmonicOnNhd g (closedBall z |r|) := by simpa [abs_of_pos hr] using hg
  rw [← hpoint, ← hh.circleAverage_eq]
  refine circleAverage_mono
    ((hh.continuousOn.mono sphere_subset_closedBall).circleIntegrable')
    example_continuous.continuousOn.circleIntegrable' ?_
  simpa [abs_of_pos hr] using hbound

private theorem example_subharmonic : ContinuousSubharmonic exampleF := by
  refine ⟨example_continuous, fun z => ?_⟩
  by_cases hz : exampleF z = 0
  · refine ⟨1, zero_lt_one, fun r _ _ => ?_⟩
    rw [hz]
    exact circleAverage_nonneg_of_nonneg (fun w _ => le_max_left _ _)
  have hv : exampleF z = base z + slope * Real.log (max cutoff ‖z‖) := by
    unfold exampleF at hz ⊢
    exact max_eq_right (lt_of_not_ge (fun h => hz (max_eq_left h))).le
  by_cases hzc : ‖z‖ ≤ cutoff
  · let g : ℂ → ℝ := fun w => base w + slope * Real.log cutoff
    refine ⟨1, zero_lt_one, fun r hr _ => circle_mono_from_support hr
      (g := g) (fun w _ => (base_harmonic w).add (harmonicAt_const _)) ?_ ?_⟩
    · simpa [g, max_eq_left hzc] using hv.symm
    · intro w _
      apply le_trans _ (le_max_right 0 _)
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log cutoff_pos (le_max_left _ _)) slope_pos.le) _
  · have zn : 0 < ‖z‖ := cutoff_pos.trans (lt_of_not_ge hzc)
    let g : ℂ → ℝ := fun w => base w + slope * Real.log ‖w‖
    have hn {w : ℂ} (hw : w ∈ closedBall z (‖z‖ / 2)) : w ≠ 0 := by
      rintro rfl
      simp [mem_closedBall, dist_zero_left] at hw
      linarith
    refine ⟨‖z‖ / 2, by positivity, fun r hr hrad => ?_⟩
    apply circle_mono_from_support hr (g := g)
    · intro w hw
      have wn := hn (closedBall_subset_closedBall hrad.le hw)
      have ha : AnalyticAt ℂ (fun x : ℂ => x) w := by fun_prop
      exact (base_harmonic w).add ((ha.harmonicAt_log_norm wn).const_smul (c := slope))
    · simpa [g, max_eq_right (le_of_not_ge hzc)] using hv.symm
    · intro w hw
      have wn := hn (closedBall_subset_closedBall hrad.le (sphere_subset_closedBall hw))
      apply le_trans _ (le_max_right 0 _)
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (norm_pos_iff.mpr wn) (le_max_right _ _)) slope_pos.le) _

private theorem base_formula (r : ℝ) (z : ℂ) :
    base ((r : ℂ) * z) =
      1 + q ^ 16 * r * z.re - q ^ 9 * r ^ 2 * (z ^ 2).re -
        q ^ 4 * r ^ 3 * (z ^ 3).re - q * r ^ 4 * (z ^ 4).re := by
  simp [base, polynomial, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_pow, ← Complex.ofReal_pow]
  ring

private theorem re_power_bounds {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    -1 ≤ (z ^ n).re ∧ (z ^ n).re ≤ 1 := by
  have h := Complex.abs_re_le_norm (z ^ n)
  rw [norm_pow, hz, one_pow] at h
  exact abs_le.mp h

private theorem directional_cover {z : ℂ} (hz : ‖z‖ = 1) :
    1 / 10 ≤ z.re ∨ 1 / 10 ≤ -(z ^ 2).re ∨
      1 / 10 ≤ -(z ^ 3).re ∨ 1 / 10 ≤ -(z ^ 4).re := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm.trans (by rw [hz]; norm_num)
  have h2 : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
    simp [pow_succ, Complex.mul_re]; nlinarith
  have h3 : (z ^ 3).re = z.re * (4 * z.re ^ 2 - 3) := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination -3 * z.re * hn
  have h4 : (z ^ 4).re = 8 * (z.re ^ 2) ^ 2 - 8 * z.re ^ 2 + 1 := by
    have hs := Complex.sq_norm (z ^ 2)
    rw [norm_pow, hz, one_pow, one_pow, Complex.normSq_apply] at hs
    have hi : (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = 1 := by
      simpa only [pow_two] using hs.symm
    calc
      (z ^ 4).re = (z ^ 2).re ^ 2 - (z ^ 2).im ^ 2 := by
        rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring, Complex.mul_re]
        ring
      _ = 8 * (z.re ^ 2) ^ 2 - 8 * z.re ^ 2 + 1 := by
        rw [h2] at hi ⊢
        nlinarith
  by_cases h₁ : 1 / 10 ≤ z.re
  · exact Or.inl h₁
  right
  by_cases h₂ : -(2 / 3 : ℝ) ≤ z.re
  · left
    rw [h2]
    have hs := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr
      (show z.re ≤ (2 / 3 : ℝ) by linarith))
    nlinarith
  right
  by_cases h₃ : z.re ≤ -(9 / 10 : ℝ)
  · left
    rw [h3]
    have hs : (81 / 100 : ℝ) ≤ z.re ^ 2 := by
      nlinarith [sq_nonneg (z.re + 9 / 10)]
    have hm := mul_nonneg (show 0 ≤ -z.re - 9 / 10 by linarith)
      (show 0 ≤ 4 * z.re ^ 2 - 3 by linarith)
    nlinarith
  · right
    rw [h4]
    have hlow : (4 / 9 : ℝ) ≤ z.re ^ 2 := by
      nlinarith [sq_nonneg (z.re + 2 / 3)]
    have hhigh : z.re ^ 2 ≤ (81 / 100 : ℝ) := by
      have hm := mul_nonneg (show 0 ≤ z.re + 9 / 10 by linarith)
        (show 0 ≤ 9 / 10 - z.re by linarith)
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hhigh)]

/-- At radius `q^(2*(5-j))`, the exponent of `q` in the `k`-th mode exceeds that
of the `j`-th mode by `(k-j)^2`. The four signs cover all unit directions. -/
private theorem find_radius {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, q ^ 8 ≤ r ∧ r < 1 ∧ 1 + 2 * margin ≤ base ((r : ℂ) * z) := by
  have h1 := re_power_bounds hz 1
  have h2 := re_power_bounds hz 2
  have h3 := re_power_bounds hz 3
  have h4 := re_power_bounds hz 4
  rw [pow_one] at h1
  rcases directional_cover hz with h | h | h | h
  · refine ⟨q ^ 8, le_rfl, by norm_num [q], ?_⟩
    rw [base_formula]
    norm_num [q, margin] at *
    linarith [h2.2, h3.2, h4.2]
  · refine ⟨q ^ 6, by norm_num [q], by norm_num [q], ?_⟩
    rw [base_formula]
    norm_num [q, margin] at *
    linarith [h1.1, h3.2, h4.2]
  · refine ⟨q ^ 4, by norm_num [q], by norm_num [q], ?_⟩
    rw [base_formula]
    norm_num [q, margin] at *
    linarith [h1.1, h2.2, h4.2]
  · refine ⟨q ^ 2, by norm_num [q], by norm_num [q], ?_⟩
    rw [base_formula]
    norm_num [q, margin] at *
    linarith [h1.1, h2.2, h3.2]

private theorem scaled_log_lower {r b : ℝ} (hb : 0 < b) (hr : b ≤ r) :
    -(slope / b) ≤ slope * Real.log (max cutoff r) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at h
  have hl : -b⁻¹ ≤ Real.log b := by linarith
  have hm := mul_le_mul_of_nonneg_left
    (hl.trans (Real.log_le_log hb (hr.trans (le_max_right cutoff r)))) slope_pos.le
  simpa [div_eq_mul_inv] using hm

private theorem log_cost {r : ℝ} (hr : q ^ 8 ≤ r) :
    -margin ≤ slope * Real.log (max cutoff r) := by
  have he : slope / q ^ 8 = margin := by
    unfold slope
    field_simp [q_pos.ne']
  simpa only [he] using scaled_log_lower (pow_pos q_pos 8) hr

private theorem radial_formula (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radial exampleF θ r =
      max 0 (base ((r : ℂ) * circleMap 0 1 θ) + slope * Real.log (max cutoff r)) := by
  have h : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap]
  unfold radial exampleF
  rw [norm_circleMap_zero, abs_of_nonneg hr, h]

private theorem average_boundary : circleAverage exampleF 0 1 = 1 := by
  have eq_on : EqOn exampleF base (sphere 0 |(1 : ℝ)|) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
    have h1 := re_power_bounds hn 1
    have h2 := re_power_bounds hn 2
    have h3 := re_power_bounds hn 3
    have h4 := re_power_bounds hn 4
    have he : base z = base (((1 : ℝ) : ℂ) * z) := by simp
    have hbase : 0 ≤ base z := by
      rw [he, base_formula]
      norm_num [q]
      rw [pow_one] at h1
      linarith [h1.1, h2.2, h3.2, h4.2]
    simp [exampleF, hn, max_eq_right cutoff_lt_one.le, max_eq_right hbase]
  rw [circleAverage_congr_sphere eq_on,
    (show HarmonicOnNhd base (closedBall 0 |(1 : ℝ)|) from
      fun z _ => base_harmonic z).circleAverage_eq]
  simp [base, polynomial]

private noncomputable def envelope (b : ℝ) : ℝ :=
  q ^ 16 * b + q ^ 9 * b ^ 2 + q ^ 4 * b ^ 3 + q * b ^ 4

private theorem base_envelope {r b : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (hr : 0 ≤ r) (hb : r ≤ b) :
    1 - envelope b ≤ base ((r : ℂ) * z) ∧ base ((r : ℂ) * z) ≤ 1 + envelope b := by
  have term (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
      -(a * b ^ k) ≤ a * r ^ k * (z ^ k).re ∧
        a * r ^ k * (z ^ k).re ≤ a * b ^ k := by
    have h := re_power_bounds hz k
    have h₁ := mul_le_mul_of_nonneg_left h.1 (mul_nonneg ha (pow_nonneg hr k))
    have h₂ := mul_le_mul_of_nonneg_left h.2 (mul_nonneg ha (pow_nonneg hr k))
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hb k) ha
    simp only [mul_neg, mul_one] at h₁ h₂
    exact ⟨by linarith, h₂.trans h₃⟩
  have h₁ := term (q ^ 16) (pow_nonneg q_pos.le _) 1
  have h₂ := term (q ^ 9) (pow_nonneg q_pos.le _) 2
  have h₃ := term (q ^ 4) (pow_nonneg q_pos.le _) 3
  have h₄ := term q q_pos.le 4
  simp only [pow_one] at h₁
  rw [base_formula]
  unfold envelope
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

private theorem zero_near_origin (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hcut : r ≤ cutoff) :
    radial exampleF θ r = 0 := by
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  have hbase := (base_envelope hz hr (hcut.trans cutoff_lt_one.le)).2
  have he : envelope 1 < 2 := by norm_num [envelope, q]
  rw [radial_formula θ hr, max_eq_left hcut, cutoff_log]
  exact max_eq_left (by linarith)

private theorem crossing_every_direction (θ : ℝ) :
    HasUpcrossings (radial exampleF θ) (1 + margin) 1 := by
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  obtain ⟨r, hr, hr1, hb⟩ := find_radius hz
  have hr0 : 0 < r := (pow_pos q_pos 8).trans_le hr
  let s := min cutoff (q ^ 8 / 2)
  have hs0 : 0 < s := lt_min cutoff_pos (half_pos (pow_pos q_pos 8))
  have hsr : s < r :=
    (min_le_right cutoff (q ^ 8 / 2)).trans_lt ((half_lt_self (pow_pos q_pos 8)).trans_le hr)
  have hzero := zero_near_origin θ hs0.le (min_le_left cutoff (q ^ 8 / 2))
  have high : 1 + margin ≤ radial exampleF θ r := by
    rw [radial_formula θ hr0.le]
    exact le_trans (by linarith [log_cost hr]) (le_max_right _ _)
  refine ⟨fun i => if i = 0 then s else r, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hi0 : i = 0 := by simp at hi hj; omega
    have hj1 : j = 1 := by simp at hj; omega
    subst i; subst j
    simpa using hsr
  · intro i _
    change (if i = 0 then s else r) ∈ Ico 0 1
    split
    · exact ⟨hs0.le, hsr.trans hr1⟩
    · exact ⟨hr0.le, hr1⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using And.intro hzero high

private theorem small_radius_below_level (θ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hrb : r ≤ q ^ 10) : radial exampleF θ r < 1 + margin := by
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  have hbase := (base_envelope hz hr hrb).2
  have he : envelope (q ^ 10) < margin := by norm_num [envelope, margin, q]
  have hi : max cutoff r ≤ 1 := max_le cutoff_lt_one.le
    (hrb.trans (by norm_num [q]))
  have hlog := mul_nonpos_of_nonneg_of_nonpos slope_pos.le
    (Real.log_nonpos (cutoff_pos.trans_le (le_max_left cutoff r)).le hi)
  rw [radial_formula θ hr]
  exact max_lt (by linarith [margin_pos]) (by linarith)

private theorem large_radius_positive (θ : ℝ) {r : ℝ}
    (hr : q ^ 10 ≤ r) (hrb : r ≤ 1) : 0 < radial exampleF θ r := by
  have hz : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  have hr0 := (pow_pos q_pos 10).le.trans hr
  have hbase := (base_envelope hz hr0 hrb).1
  have hlog := scaled_log_lower (pow_pos q_pos 10) hr
  have he : 0 < 1 - envelope 1 - slope / q ^ 10 := by
    norm_num [envelope, slope, margin, q]
  rw [radial_formula θ hr0]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

private theorem count_eq_one (θ : ℝ) : count (radial exampleF θ) (1 + margin) = 1 := by
  apply le_antisymm
  · unfold count
    apply iSup_le
    intro n
    apply iSup_le
    rintro ⟨u, hu, hb, hc⟩
    have hn : n ≤ 1 := by
      by_contra! h
      have h1 := hb 1 (by omega)
      have h2 := hb 2 (by omega)
      have hhigh := (hc 0 (by omega)).2
      have hzero := (hc 1 (by omega)).1
      have hlt : q ^ 10 < u 1 := lt_of_not_ge fun hr =>
        (not_lt_of_ge hhigh) (small_radius_below_level θ h1.1 hr)
      have hord := hu (a := 1) (b := 2) (by simp; omega) (by simp; omega) (by norm_num)
      exact (large_radius_positive θ (hlt.trans hord).le h2.2.le).ne' hzero
    exact_mod_cast hn
  · exact le_iSup_of_le 1 (le_iSup_of_le (crossing_every_direction θ) (by simp))

private theorem counterexample :
    ENNReal.ofReal (2 * π * circleAverage exampleF 0 1) <
      ENNReal.ofReal (1 + margin) *
        (∫⁻ θ, count (radial exampleF θ) (1 + margin) ∂angularMeasure) := by
  have hm : angularMeasure univ = ENNReal.ofReal (2 * π) := by
    simp [angularMeasure]
  rw [average_boundary, mul_one]
  simp_rw [count_eq_one, lintegral_const, hm, one_mul]
  rw [← ENNReal.ofReal_mul (show 0 ≤ 1 + margin by linarith [margin_pos])]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg Real.two_pi_pos.le).mpr
    (lt_mul_of_one_lt_left Real.two_pi_pos (by linarith [margin_pos]))

private theorem crossings_le_variation {g : ℝ → ℝ} {level : ℝ} (hlevel : 0 < level) :
    ENNReal.ofReal level * count g level ≤ eVariationOn g (Icc 0 1) := by
  classical
  unfold count
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  intro n hn
  rcases hn with ⟨u, hu, hb, hv⟩
  by_cases hn : n = 0
  · simp [hn]
  have bnd : ∀ i ∈ Iic (2 * n - 1), u i ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    have hh := hb i (by simp only [mem_Iic] at hi; omega)
    exact ⟨hh.1, hh.2.le⟩
  have hm : MonotoneOn u (Iic (2 * n - 1)) := hu.monotoneOn.mono (by
    intro i hi
    simp only [mem_Iic, mem_Iio] at *
    omega)
  let e : ℕ ↪ ℕ := ⟨fun i => 2 * i, by intro i j hij; change 2 * i = 2 * j at hij; omega⟩
  have hs : (Finset.range n).map e ⊆ Finset.range (2 * n - 1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simp only [Finset.mem_range] at hi ⊢
    change 2 * i < 2 * n - 1
    omega
  calc
    ENNReal.ofReal level * (n : ℝ≥0∞) =
        ∑ _i ∈ Finset.range n, ENNReal.ofReal level := by simp [mul_comm]
    _ ≤ ∑ i ∈ Finset.range n, edist (g (u (2 * i + 1))) (g (u (2 * i))) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hzero, hhigh⟩ := hv i (Finset.mem_range.mp hi)
      rw [hzero, edist_dist, Real.dist_eq, sub_zero, abs_of_pos (hlevel.trans_le hhigh)]
      exact ENNReal.ofReal_le_ofReal hhigh
    _ = ∑ j ∈ (Finset.range n).map e, edist (g (u (j + 1))) (g (u j)) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ j ∈ Finset.range (2 * n - 1), edist (g (u (j + 1))) (g (u j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => bot_le
    _ ≤ eVariationOn g (Icc 0 1) := eVariationOn.sum_le_of_monotoneOn_Iic hm bnd

theorem variation_bound (f : ℂ → ℝ) (level : ℝ) (hlevel : 0 < level) :
    ENNReal.ofReal level * (∫⁻ θ, count (radial f θ) level ∂angularMeasure) ≤
      ∫⁻ θ, eVariationOn (radial f θ) (Icc 0 1) ∂angularMeasure := by
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal level * count (radial f θ) level ∂angularMeasure :=
      lintegral_const_mul_le _ _
    _ ≤ _ := lintegral_mono fun θ => crossings_le_variation hlevel

end RadialUpcrossing

theorem OMA.solution : type_of% @OMA.S_mo_464399.main :=
  ⟨⟨_, _, RadialUpcrossing.example_subharmonic, fun _ => le_max_left _ _,
      by linarith [RadialUpcrossing.margin_pos], RadialUpcrossing.count_eq_one,
      RadialUpcrossing.counterexample⟩,
    RadialUpcrossing.variation_bound⟩
