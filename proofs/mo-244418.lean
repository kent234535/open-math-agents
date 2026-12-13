import OMAStatements.S_mo_244418
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OMA.S_mo_244418

private lemma my_hasDerivAt_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hfun : (fun t : ℝ => t ^ (k + 1)) = fun t => t ^ k * t := by
      ext t; exact pow_succ t k
    rw [hfun]
    have hm := ih.mul (hasDerivAt_id x)
    have hval : (k : ℝ) * x ^ (k - 1) * x + x ^ k * 1 = ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) := by
      rw [Nat.add_sub_cancel]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring
    exact hm.congr_deriv hval

private lemma continuousOn_inv_Icc {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ioi 0))
    (hA_pos : ∀ r : ℝ, 0 < r → 0 < A r)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ => (A s)⁻¹) (Set.Icc a b) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun s hs => lt_of_lt_of_le ha hs.1
  exact (hA_cont.mono hsub).inv₀ fun s hs => ne_of_gt (hA_pos s (hsub hs))

private lemma intervalIntegrable_inv {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ioi 0))
    (hA_pos : ∀ r : ℝ, 0 < r → 0 < A r)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => (A s)⁻¹) MeasureTheory.volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by
    intro s hs
    exact lt_of_lt_of_le (lt_min ha hb) hs.1
  exact ((hA_cont.mono hsub).inv₀ fun s hs => ne_of_gt (hA_pos s (hsub hs))).intervalIntegrable

private lemma integral_inv_pos {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ioi 0))
    (hA_pos : ∀ r : ℝ, 0 < r → 0 < A r)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ s in a..b, (A s)⁻¹ := by
  have hc := continuousOn_inv_Icc hA_cont hA_pos (b := b) ha
  exact intervalIntegral.integral_pos hab hc
    (fun s hs => le_of_lt (inv_pos.mpr (hA_pos s (lt_trans ha hs.1))))
    ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab), inv_pos.mpr (hA_pos a ha)⟩

private lemma hasDerivAt_integral_inv_left {A : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Ioi 0))
    (hA_pos : ∀ r : ℝ, 0 < r → 0 < A r)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasDerivAt (fun t : ℝ => ∫ s in t..R, (A s)⁻¹) (-(A r)⁻¹) r := by
  have hint : IntervalIntegrable (fun s : ℝ => (A s)⁻¹) MeasureTheory.volume R r :=
    intervalIntegrable_inv hA_cont hA_pos hR hr
  have hAinv_Ioi : ContinuousOn (fun s : ℝ => (A s)⁻¹) (Set.Ioi 0) :=
    hA_cont.inv₀ fun s hs => ne_of_gt (hA_pos s hs)
  have hcontAt : ContinuousAt (fun s : ℝ => (A s)⁻¹) r :=
    hAinv_Ioi.continuousAt (Ioi_mem_nhds hr)
  have hsm := hAinv_Ioi.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioi r hr
  have hd := intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt
  have hfun : (fun t : ℝ => ∫ s in t..R, (A s)⁻¹) = fun t : ℝ => -(∫ s in R..t, (A s)⁻¹) := by
    ext t
    exact intervalIntegral.integral_symm R t
  rw [hfun]
  exact hd.neg

private lemma part1_dirichlet_principle (A : ℝ → ℝ)
    (hA_cont : ContinuousOn A (Set.Ioi 0))
    (hA_pos : ∀ r : ℝ, 0 < r → 0 < A r)
    (R₀ R : ℝ) (hR₀ : 0 < R₀) (hR : R₀ < R) :
    let I : ℝ := ∫ s in R₀..R, (A s)⁻¹
    let f : ℝ → ℝ := fun r => (∫ s in r..R, (A s)⁻¹) / I
    let f' : ℝ → ℝ := fun r => -((A r)⁻¹ / I)
    0 < I ∧
    f R₀ = 1 ∧
    f R = 0 ∧
    (∀ r ∈ Set.Icc R₀ R, 0 ≤ f r ∧ f r ≤ 1) ∧
    (∀ r ∈ Set.Icc R₀ R, HasDerivAt f (f' r) r ∧ A r * f' r = -I⁻¹) ∧
    (∫ r in R₀..R, (f' r) ^ 2 * A r) = I⁻¹ ∧
    (∀ (φ φ' : ℝ → ℝ), ContinuousOn φ' (Set.Icc R₀ R) →
      (∀ r ∈ Set.Icc R₀ R, HasDerivAt φ (φ' r) r) →
      φ R₀ = 1 → φ R = 0 →
      (∫ r in R₀..R, (φ' r) ^ 2 * A r) =
        I⁻¹ + ∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r ∧
      I⁻¹ ≤ ∫ r in R₀..R, (φ' r) ^ 2 * A r) := by
  intro I f f'
  have hRpos : 0 < R := lt_trans hR₀ hR
  have hIpos : 0 < I := integral_inv_pos hA_cont hA_pos hR₀ hR
  have hIne : I ≠ 0 := ne_of_gt hIpos
  have hfR₀ : f R₀ = 1 := div_self hIne
  have hfR : f R = 0 := by simp [f]
  have hf_bounds : ∀ r ∈ Set.Icc R₀ R, 0 ≤ f r ∧ f r ≤ 1 := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
    have hnonneg1 : 0 ≤ ∫ s in r..R, (A s)⁻¹ :=
      intervalIntegral.integral_nonneg hr.2 fun s hs =>
        inv_nonneg.mpr (le_of_lt (hA_pos s (lt_of_lt_of_le hrpos hs.1)))
    have hnonneg2 : 0 ≤ ∫ s in R₀..r, (A s)⁻¹ :=
      intervalIntegral.integral_nonneg hr.1 fun s hs =>
        inv_nonneg.mpr (le_of_lt (hA_pos s (lt_of_lt_of_le hR₀ hs.1)))
    have hsplit : (∫ s in R₀..r, (A s)⁻¹) + (∫ s in r..R, (A s)⁻¹) = I :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv hA_cont hA_pos hR₀ hrpos)
        (intervalIntegrable_inv hA_cont hA_pos hrpos hRpos)
    refine ⟨div_nonneg hnonneg1 (le_of_lt hIpos), ?_⟩
    exact div_le_one_of_le₀ (by linarith) (le_of_lt hIpos)
  have hf_deriv : ∀ r ∈ Set.Icc R₀ R, HasDerivAt f (f' r) r ∧ A r * f' r = -I⁻¹ := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
    have hd := (hasDerivAt_integral_inv_left hA_cont hA_pos hrpos hRpos).div_const I
    have hval : -(A r)⁻¹ / I = f' r := by simp only [f']; ring
    refine ⟨hval ▸ hd, ?_⟩
    have hAne : A r ≠ 0 := ne_of_gt (hA_pos r hrpos)
    simp only [f']
    field_simp [hAne, hIne]
  have hf_energy : (∫ r in R₀..R, (f' r) ^ 2 * A r) = I⁻¹ := by
    have hcongr : ∀ r ∈ Set.uIcc R₀ R, (f' r) ^ 2 * A r = (A r)⁻¹ / I ^ 2 := by
      intro r hr
      rw [Set.uIcc_of_le (le_of_lt hR)] at hr
      have hAne : A r ≠ 0 := ne_of_gt (hA_pos r (lt_of_lt_of_le hR₀ hr.1))
      simp only [f']
      field_simp [hAne, hIne]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
    change I / I ^ 2 = I⁻¹
    field_simp [hIne]
  refine ⟨hIpos, hfR₀, hfR, hf_bounds, hf_deriv, hf_energy, ?_⟩
  intro φ φ' hφ'_cont hφ_deriv hφR₀ hφR
  have hsubIcc : Set.Icc R₀ R ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le hR₀ hr.1
  have hA_Icc : ContinuousOn A (Set.Icc R₀ R) := hA_cont.mono hsubIcc
  have hf'_cont : ContinuousOn f' (Set.Icc R₀ R) :=
    ((continuousOn_inv_Icc hA_cont hA_pos hR₀).div_const I).neg
  have h_int_f' : IntervalIntegrable (fun r => (f' r) ^ 2 * A r) MeasureTheory.volume R₀ R :=
    ((hf'_cont.pow 2).mul hA_Icc).intervalIntegrable_of_Icc (le_of_lt hR)
  have h_int_diff : IntervalIntegrable (fun r => (φ' r - f' r) ^ 2 * A r) MeasureTheory.volume R₀ R :=
    (((hφ'_cont.sub hf'_cont).pow 2).mul hA_Icc).intervalIntegrable_of_Icc (le_of_lt hR)
  have h_int_cross : IntervalIntegrable (fun r => (-2 * I⁻¹) * (φ' r - f' r)) MeasureTheory.volume R₀ R :=
    (continuousOn_const.mul (hφ'_cont.sub hf'_cont)).intervalIntegrable_of_Icc (le_of_lt hR)
  have h_cross_zero : (∫ r in R₀..R, (-2 * I⁻¹) * (φ' r - f' r)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hftc : (∫ r in R₀..R, (φ' r - f' r)) = (φ R - f R) - (φ R₀ - f R₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => by
          rw [Set.uIcc_of_le (le_of_lt hR)] at hr
          exact (hφ_deriv r hr).sub (hf_deriv r hr).1)
        ((hφ'_cont.sub hf'_cont).intervalIntegrable_of_Icc (le_of_lt hR))
    rw [hftc, hφR, hfR, hφR₀, hfR₀]
    ring
  have hdecomp_pt : ∀ r ∈ Set.uIcc R₀ R,
      (φ' r) ^ 2 * A r =
        ((f' r) ^ 2 * A r + (φ' r - f' r) ^ 2 * A r) + (-2 * I⁻¹) * (φ' r - f' r) := by
    intro r hr
    rw [Set.uIcc_of_le (le_of_lt hR)] at hr
    have hAf := (hf_deriv r hr).2
    have h1 : (φ' r) ^ 2 * A r =
        (f' r) ^ 2 * A r + (φ' r - f' r) ^ 2 * A r + 2 * (φ' r - f' r) * (A r * f' r) := by
      ring
    rw [h1, hAf]
    ring
  have heq : (∫ r in R₀..R, (φ' r) ^ 2 * A r) =
      I⁻¹ + ∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r := by
    rw [intervalIntegral.integral_congr hdecomp_pt,
      intervalIntegral.integral_add (h_int_f'.add h_int_diff) h_int_cross,
      intervalIntegral.integral_add h_int_f' h_int_diff,
      hf_energy, h_cross_zero, add_zero]
  have hnonneg : 0 ≤ ∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r :=
    intervalIntegral.integral_nonneg (le_of_lt hR) fun r hr =>
      mul_nonneg (sq_nonneg _) (le_of_lt (hA_pos r (lt_of_lt_of_le hR₀ hr.1)))
  exact ⟨heq, by linarith⟩

-- Smooth C¹ cubic bump h : ℝ → ℝ with h(t) = 0 for t ≤ 0, h(t) = 1 for t ≥ 1, |h'(t)| ≤ 3/2
private noncomputable def cubicBump (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private noncomputable def cubicBumpDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 6 * t * (1 - t) else 0

private lemma cubicBump_bounds (t : ℝ) : 0 ≤ cubicBump t ∧ cubicBump t ≤ 1 := by
  unfold cubicBump
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · have h0' : 0 < t := lt_of_not_ge h0
    have hlo : 0 ≤ 3 * t ^ 2 - 2 * t ^ 3 := by
      have : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg t) (by linarith)
    have hhi : 3 * t ^ 2 - 2 * t ^ 3 ≤ 1 := by
      have : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
      nlinarith [sq_nonneg (1 - t)]
    exact ⟨hlo, hhi⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma cubicBumpDeriv_sq_le (t : ℝ) : (cubicBumpDeriv t) ^ 2 ≤ 9 / 4 := by
  unfold cubicBumpDeriv
  split_ifs with h0 h1
  · norm_num
  · have h0' : 0 < t := lt_of_not_ge h0
    have hnonneg : 0 ≤ 6 * t * (1 - t) := by nlinarith
    have hle : 6 * t * (1 - t) ≤ 3 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith
  · norm_num

private lemma continuous_cubicBumpDeriv : Continuous cubicBumpDeriv := by
  have hc1 : Continuous (fun t : ℝ => if t ≤ 1 then 6 * t * (1 - t) else 0) := by
    refine Continuous.if_le ?_ continuous_const continuous_id continuous_const ?_
    · exact (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    · intro x hx; rw [hx]; ring
  have hc0 : Continuous (fun t : ℝ => if t ≤ 0 then (0 : ℝ) else if t ≤ 1 then 6 * t * (1 - t) else 0) := by
    refine Continuous.if_le continuous_const hc1 continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    simp
  exact hc0

private lemma hasDerivAt_cubicBump (t : ℝ) : HasDerivAt cubicBump (cubicBumpDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : cubicBump =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      have hsle : s ≤ 0 := le_of_lt hs
      simp [cubicBump, hsle]
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hval : cubicBumpDeriv t = 0 := by simp [cubicBumpDeriv, le_of_lt ht0]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt cubicBump 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun s hs => ?_) (by simp [cubicBump])
      have hsle : s ≤ 0 := hs
      simp [cubicBump, hsle]
    have hpoly : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) 0 0 := by
      have h1 := (my_hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
      have h2 := (my_hasDerivAt_pow 3 (0 : ℝ)).const_mul 2
      exact (h1.sub h2).congr_deriv (by norm_num)
    have hright : HasDerivWithinAt cubicBump 0 (Set.Ici 0) 0 := by
      have hev : cubicBump =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
        have hmem : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
          Ico_mem_nhdsGE zero_lt_one
        filter_upwards [hmem] with s hs
        by_cases hs0 : s ≤ 0
        · have hs_eq : s = 0 := le_antisymm hs0 hs.1
          subst hs_eq; simp [cubicBump]
        · simp [cubicBump, hs0, le_of_lt hs.2]
      exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [cubicBump])
    have hval : cubicBumpDeriv 0 = 0 := by simp [cubicBumpDeriv]
    rw [hval]
    have hu := hleft.union hright
    rw [Set.Iic_union_Ici] at hu
    exact hasDerivWithinAt_univ.mp hu
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : cubicBump =ᶠ[nhds t] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        have hnot : ¬ s ≤ 0 := not_le.mpr hs.1
        simp [cubicBump, hnot, le_of_lt hs.2]
      have h1 := (my_hasDerivAt_pow 2 t).const_mul 3
      have h2 := (my_hasDerivAt_pow 3 t).const_mul 2
      have hv : 3 * ((2 : ℝ) * t ^ (2 - 1)) - 2 * ((3 : ℝ) * t ^ (3 - 1)) = cubicBumpDeriv t := by
        have hnot : ¬ t ≤ 0 := not_le.mpr ht0
        simp [cubicBumpDeriv, hnot, le_of_lt ht1]
        ring
      exact (hv ▸ h1.sub h2).congr_of_eventuallyEq hev
    · have hpoly : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) 0 1 := by
        have h1 := (my_hasDerivAt_pow 2 (1 : ℝ)).const_mul 3
        have h2 := (my_hasDerivAt_pow 3 (1 : ℝ)).const_mul 2
        exact (h1.sub h2).congr_deriv (by norm_num)
      have hleft : HasDerivWithinAt cubicBump 0 (Set.Iic 1) 1 := by
        have hev : cubicBump =ᶠ[nhdsWithin 1 (Set.Iic 1)] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
          have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iic 1) :=
            Ioc_mem_nhdsLE zero_lt_one
          filter_upwards [hmem] with s hs
          have hnot : ¬ s ≤ 0 := not_le.mpr hs.1
          simp [cubicBump, hnot, hs.2]
        exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [cubicBump])
      have hright : HasDerivWithinAt cubicBump 0 (Set.Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr (fun s hs => ?_) (by simp [cubicBump]; norm_num)
        by_cases hs1 : s ≤ 1
        · have hseq : s = 1 := le_antisymm hs1 hs
          subst hseq; simp [cubicBump]; norm_num
        · have hnot0 : ¬ s ≤ 0 := not_le.mpr (lt_trans zero_lt_one (lt_of_not_ge hs1))
          simp [cubicBump, hnot0, hs1]
      have hval : cubicBumpDeriv 1 = 0 := by simp [cubicBumpDeriv]
      rw [hval]
      have hu := hleft.union hright
      rw [Set.Iic_union_Ici] at hu
      exact hasDerivWithinAt_univ.mp hu
    · have hev : cubicBump =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hnot0 : ¬ s ≤ 0 := not_le.mpr (lt_trans zero_lt_one hs)
        have hnot1 : ¬ s ≤ 1 := not_le.mpr hs
        simp [cubicBump, hnot0, hnot1]
      have hd : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
      have hval : cubicBumpDeriv t = 0 := by
        have hnot0 : ¬ t ≤ 0 := by linarith
        have hnot1 : ¬ t ≤ 1 := not_le.mpr ht1
        simp [cubicBumpDeriv, hnot0, hnot1]
      rw [hval]
      exact hd.congr_of_eventuallyEq hev

private lemma part2_parabolicity_equiv (A : ℝ → ℝ)
    (hA_cont : ContinuousOn A (Set.Ioi 0))
    (hA_pos : ∀ r : ℝ, 0 < r → 0 < A r) :
    let cutoffDef : Prop :=
      ∀ R₀ : ℝ, 0 < R₀ → ∀ ε : ℝ, 0 < ε →
        ∃ R : ℝ, R₀ < R ∧
          ∃ (δ : ℝ), 0 < δ ∧
          ∃ (φ φ' : ℝ → ℝ),
            Continuous φ' ∧
            (∀ r : ℝ, HasDerivAt φ (φ' r) r) ∧
            (∀ r : ℝ, 0 ≤ φ r ∧ φ r ≤ 1) ∧
            (∀ r : ℝ, r ≤ R₀ + δ → φ r = 1) ∧
            (∀ r : ℝ, R ≤ r → φ r = 0) ∧
            (∫ r in R₀..R, (φ' r) ^ 2 * A r) < ε
    let harmonicDef : Prop :=
      ∀ R₀ : ℝ, 0 < R₀ → ∀ r : ℝ, R₀ ≤ r →
        Filter.Tendsto
          (fun R : ℝ => (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹))
          Filter.atTop (nhds 1)
    let integralDiv : Prop :=
      ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (A s)⁻¹
    (cutoffDef ↔ harmonicDef) ∧ (harmonicDef ↔ integralDiv) := by
  intro cutoffDef harmonicDef integralDiv
  -- Step A: cutoffDef → integralDiv
  have h_cut_to_div : cutoffDef → integralDiv := by
    intro hcut R₀ hR₀ M
    have hMpos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
    obtain ⟨R, hR, δ, hδ, φ, φ', hφ'_cont, hφ_deriv, _, hφ_one, hφ_zero, hE⟩ :=
      hcut R₀ hR₀ (max M 0 + 1)⁻¹ (inv_pos.mpr hMpos)
    have hp1 := part1_dirichlet_principle A hA_cont hA_pos R₀ R hR₀ hR
    have hIpos : 0 < ∫ s in R₀..R, (A s)⁻¹ := hp1.1
    have hle : (∫ s in R₀..R, (A s)⁻¹)⁻¹ ≤ ∫ r in R₀..R, (φ' r) ^ 2 * A r :=
      (hp1.2.2.2.2.2.2 φ φ' hφ'_cont.continuousOn (fun r _ => hφ_deriv r)
        (hφ_one R₀ (by linarith)) (hφ_zero R le_rfl)).2
    have hlt_inv : (∫ s in R₀..R, (A s)⁻¹)⁻¹ < (max M 0 + 1)⁻¹ := lt_of_le_of_lt hle hE
    have hgt : max M 0 + 1 < ∫ s in R₀..R, (A s)⁻¹ :=
      (inv_lt_inv₀ hIpos hMpos).mp hlt_inv
    exact ⟨R, hR, lt_of_le_of_lt (by linarith [le_max_left M 0]) hgt⟩
  -- Step B: integralDiv → cutoffDef
  have h_div_to_cut : integralDiv → cutoffDef := by
    intro hdiv R₀ hR₀ ε hε
    let R₁ : ℝ := R₀ + 1
    have hR₁ : 0 < R₁ := by linarith
    obtain ⟨R, hR₁R, hIbig⟩ := hdiv R₁ hR₁ (9 / (4 * ε))
    have hR₀R : R₀ < R := by linarith
    have hRpos : 0 < R := by linarith
    let I₁ : ℝ := ∫ s in R₁..R, (A s)⁻¹
    have hI₁pos : 0 < I₁ := integral_inv_pos hA_cont hA_pos hR₁ hR₁R
    have hI₁ne : I₁ ≠ 0 := ne_of_gt hI₁pos
    let f₁ : ℝ → ℝ := fun r => (∫ s in r..R, (A s)⁻¹) / I₁
    let f₁' : ℝ → ℝ := fun r => -((A r)⁻¹ / I₁)
    let φ : ℝ → ℝ := fun r =>
      if r ≤ R₁ then 1 else if r ≤ R then cubicBump (f₁ r) else 0
    let φ' : ℝ → ℝ := fun r =>
      if r ≤ R₁ then 0 else if r ≤ R then cubicBumpDeriv (f₁ r) * f₁' r else 0
    have hp1 := part1_dirichlet_principle A hA_cont hA_pos R₁ R hR₁ hR₁R
    have hf₁R₁ : f₁ R₁ = 1 := hp1.2.1
    have hf₁R : f₁ R = 0 := hp1.2.2.1
    have hf₁_deriv : ∀ r ∈ Set.Icc R₁ R, HasDerivAt f₁ (f₁' r) r := fun r hr => (hp1.2.2.2.2.1 r hr).1
    have hf₁_cont : ContinuousOn f₁ (Set.Icc R₁ R) := fun r hr => (hf₁_deriv r hr).continuousAt.continuousWithinAt
    have hf₁'_cont : ContinuousOn f₁' (Set.Icc R₁ R) :=
      ((continuousOn_inv_Icc hA_cont hA_pos hR₁).div_const I₁).neg
    have hφ'_cont : Continuous φ' := by
      have hmid_cont : ContinuousOn (fun r => cubicBumpDeriv (f₁ r) * f₁' r) (Set.Icc R₁ R) :=
        (continuous_cubicBumpDeriv.comp_continuousOn hf₁_cont).mul hf₁'_cont
      -- Check continuity at every point r
      rw [continuous_iff_continuousAt]
      intro r
      rcases lt_trichotomy r R₁ with hr1 | rfl | hr1
      · have hev : φ' =ᶠ[nhds r] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hr1] with s hs
          have hsle : s ≤ R₁ := le_of_lt hs
          simp [φ', hsle]
        exact continuousAt_const.congr hev.symm
      · have hleft : ContinuousWithinAt φ' (Set.Iic R₁) R₁ := by
          refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs => ?_) (by simp [φ'])
          have hsle : s ≤ R₁ := hs
          simp [φ', hsle]
        have hright : ContinuousWithinAt φ' (Set.Ici R₁) R₁ := by
          have hev : φ' =ᶠ[nhdsWithin R₁ (Set.Ici R₁)] fun s => cubicBumpDeriv (f₁ s) * f₁' s := by
            filter_upwards [Ico_mem_nhdsGE hR₁R] with s hs
            by_cases hs1 : s ≤ R₁
            · have hseq : s = R₁ := le_antisymm hs1 hs.1
              subst hseq
              simp [φ', hf₁R₁, cubicBumpDeriv]
            · simp [φ', hs1, le_of_lt hs.2]
          have hmem : Set.Icc R₁ R ∈ nhdsWithin R₁ (Set.Ici R₁) := Icc_mem_nhdsGE hR₁R
          have hc_ici : ContinuousWithinAt (fun s => cubicBumpDeriv (f₁ s) * f₁' s) (Set.Ici R₁) R₁ :=
            (hmid_cont R₁ (Set.left_mem_Icc.mpr (le_of_lt hR₁R))).mono_of_mem_nhdsWithin hmem
          have hv : φ' R₁ = cubicBumpDeriv (f₁ R₁) * f₁' R₁ := by
            simp [φ', hf₁R₁, cubicBumpDeriv]
          exact hc_ici.congr_of_eventuallyEq hev hv
        have hu := hleft.union hright
        rw [Set.Iic_union_Ici] at hu
        exact hu.continuousAt Filter.univ_mem
      · rcases lt_trichotomy r R with hrR | hr_eq | hrR
        · have hev : φ' =ᶠ[nhds r] fun s => cubicBumpDeriv (f₁ s) * f₁' s := by
            filter_upwards [Ioo_mem_nhds hr1 hrR] with s hs
            have hnot1 : ¬ s ≤ R₁ := not_le.mpr hs.1
            simp [φ', hnot1, le_of_lt hs.2]
          have hmem : Set.Icc R₁ R ∈ nhds r := Icc_mem_nhds hr1 hrR
          exact (hmid_cont.continuousAt hmem).congr hev.symm
        · rw [hr_eq]
          have hleft : ContinuousWithinAt φ' (Set.Iic R) R := by
            have hev : φ' =ᶠ[nhdsWithin R (Set.Iic R)] fun s => cubicBumpDeriv (f₁ s) * f₁' s := by
              filter_upwards [Ioc_mem_nhdsLE hR₁R] with s hs
              have hnot1 : ¬ s ≤ R₁ := not_le.mpr hs.1
              simp [φ', hnot1, hs.2]
            have hmem : Set.Icc R₁ R ∈ nhdsWithin R (Set.Iic R) := Icc_mem_nhdsLE hR₁R
            have hc_iic : ContinuousWithinAt (fun s => cubicBumpDeriv (f₁ s) * f₁' s) (Set.Iic R) R :=
              (hmid_cont R (Set.right_mem_Icc.mpr (le_of_lt hR₁R))).mono_of_mem_nhdsWithin hmem
            have hv : φ' R = cubicBumpDeriv (f₁ R) * f₁' R := by
              have hnot1 : ¬ R ≤ R₁ := not_le.mpr hR₁R
              simp [φ', f₁, hnot1, cubicBumpDeriv]
            exact hc_iic.congr_of_eventuallyEq hev hv
          have hright : ContinuousWithinAt φ' (Set.Ici R) R := by
            refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs => ?_) (by
              have hnot1 : ¬ R ≤ R₁ := not_le.mpr hR₁R
              simp [φ', f₁, hnot1, cubicBumpDeriv])
            by_cases hsR : s ≤ R
            · have hseq : s = R := le_antisymm hsR hs
              rw [hseq]
              simp [φ', f₁, cubicBumpDeriv]
            · have hnot1 : ¬ s ≤ R₁ := not_le.mpr (lt_trans hR₁R (lt_of_not_ge hsR))
              simp [φ', hnot1, hsR]
          have hu := hleft.union hright
          rw [Set.Iic_union_Ici] at hu
          exact hu.continuousAt Filter.univ_mem
        · have hev : φ' =ᶠ[nhds r] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hrR] with s hs
            have hnot1 : ¬ s ≤ R₁ := not_le.mpr (lt_trans hR₁R hs)
            have hnotR : ¬ s ≤ R := not_le.mpr hs
            simp [φ', hnot1, hnotR]
          exact continuousAt_const.congr hev.symm
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := by
      intro r
      rcases lt_trichotomy r R₁ with hr1 | rfl | hr1
      · have hev : φ =ᶠ[nhds r] fun _ => (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds hr1] with s hs
          have hsle : s ≤ R₁ := le_of_lt hs
          simp [φ, hsle]
        have hval : φ' r = 0 := by simp [φ', le_of_lt hr1]
        rw [hval]
        exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt φ 0 (Set.Iic R₁) R₁ := by
          refine (hasDerivWithinAt_const R₁ (Set.Iic R₁) (1 : ℝ)).congr (fun s hs => ?_) (by simp [φ])
          have hsle : s ≤ R₁ := hs
          simp [φ, hsle]
        have hcomp : HasDerivAt (fun s => cubicBump (f₁ s)) 0 R₁ := by
          have hd := (hasDerivAt_cubicBump (f₁ R₁)).comp R₁ (hf₁_deriv R₁ (Set.left_mem_Icc.mpr (le_of_lt hR₁R)))
          have hv : cubicBumpDeriv (f₁ R₁) * f₁' R₁ = 0 := by simp [hf₁R₁, cubicBumpDeriv]
          exact hv ▸ hd
        have hright : HasDerivWithinAt φ 0 (Set.Ici R₁) R₁ := by
          have hev : φ =ᶠ[nhdsWithin R₁ (Set.Ici R₁)] fun s => cubicBump (f₁ s) := by
            filter_upwards [Ico_mem_nhdsGE hR₁R] with s hs
            by_cases hs1 : s ≤ R₁
            · have hseq : s = R₁ := le_antisymm hs1 hs.1
              subst hseq
              simp [φ, hf₁R₁, cubicBump]; norm_num
            · simp [φ, hs1, le_of_lt hs.2]
          exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [φ, hf₁R₁, cubicBump]; norm_num)
        have hval : φ' R₁ = 0 := by simp [φ']
        rw [hval]
        have hu := hleft.union hright
        rw [Set.Iic_union_Ici] at hu
        exact hasDerivWithinAt_univ.mp hu
      · rcases lt_trichotomy r R with hrR | hr_eq | hrR
        · have hev : φ =ᶠ[nhds r] fun s => cubicBump (f₁ s) := by
            filter_upwards [Ioo_mem_nhds hr1 hrR] with s hs
            have hnot1 : ¬ s ≤ R₁ := not_le.mpr hs.1
            simp [φ, hnot1, le_of_lt hs.2]
          have hd := (hasDerivAt_cubicBump (f₁ r)).comp r (hf₁_deriv r ⟨le_of_lt hr1, le_of_lt hrR⟩)
          have hval : φ' r = cubicBumpDeriv (f₁ r) * f₁' r := by
            have hnot1 : ¬ r ≤ R₁ := not_le.mpr hr1
            simp [φ', hnot1, le_of_lt hrR]
          rw [hval]
          exact hd.congr_of_eventuallyEq hev
        · rw [hr_eq]
          have hcomp : HasDerivAt (fun s => cubicBump (f₁ s)) 0 R := by
            have hd := (hasDerivAt_cubicBump (f₁ R)).comp R (hf₁_deriv R (Set.right_mem_Icc.mpr (le_of_lt hR₁R)))
            have hv : cubicBumpDeriv (f₁ R) * f₁' R = 0 := by simp [f₁, cubicBumpDeriv]
            exact hv ▸ hd
          have hleft : HasDerivWithinAt φ 0 (Set.Iic R) R := by
            have hev : φ =ᶠ[nhdsWithin R (Set.Iic R)] fun s => cubicBump (f₁ s) := by
              filter_upwards [Ioc_mem_nhdsLE hR₁R] with s hs
              have hnot1 : ¬ s ≤ R₁ := not_le.mpr hs.1
              simp [φ, hnot1, hs.2]
            have hnot1 : ¬ R ≤ R₁ := not_le.mpr hR₁R
            exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [φ, f₁, hnot1, cubicBump])
          have hright : HasDerivWithinAt φ 0 (Set.Ici R) R := by
            have hnot1 : ¬ R ≤ R₁ := not_le.mpr hR₁R
            refine (hasDerivWithinAt_const R (Set.Ici R) (0 : ℝ)).congr (fun s hs => ?_) (by simp [φ, f₁, hnot1, cubicBump])
            by_cases hsR : s ≤ R
            · have hseq : s = R := le_antisymm hsR hs
              subst hseq
              simp [φ, f₁, hnot1, cubicBump]
            · have hnot1s : ¬ s ≤ R₁ := not_le.mpr (lt_trans hR₁R (lt_of_not_ge hsR))
              simp [φ, hnot1s, hsR]
          have hval : φ' R = 0 := by
            have hnot1 : ¬ R ≤ R₁ := not_le.mpr hR₁R
            simp [φ', f₁, hnot1, cubicBumpDeriv]
          rw [hval]
          have hu := hleft.union hright
          rw [Set.Iic_union_Ici] at hu
          exact hasDerivWithinAt_univ.mp hu
        · have hev : φ =ᶠ[nhds r] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hrR] with s hs
            have hnot1 : ¬ s ≤ R₁ := not_le.mpr (lt_trans hR₁R hs)
            have hnotR : ¬ s ≤ R := not_le.mpr hs
            simp [φ, hnot1, hnotR]
          have hval : φ' r = 0 := by
            have hnot1 : ¬ r ≤ R₁ := by linarith
            have hnotR : ¬ r ≤ R := not_le.mpr hrR
            simp [φ', hnot1, hnotR]
          rw [hval]
          exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    have hφ_bounds : ∀ r : ℝ, 0 ≤ φ r ∧ φ r ≤ 1 := by
      intro r
      simp only [φ]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact cubicBump_bounds (f₁ r)
      · exact ⟨le_rfl, zero_le_one⟩
    have hφ_one : ∀ r : ℝ, r ≤ R₀ + 1 → φ r = 1 := by
      intro r hr
      simp [φ, R₁, hr]
    have hφ_zero : ∀ r : ℝ, R ≤ r → φ r = 0 := by
      intro r hr
      by_cases hrR : r ≤ R
      · have hseq : r = R := le_antisymm hrR hr
        subst hseq
        simp [φ, hf₁R, cubicBump]
        exact hR₁R
      · have hnot1 : ¬ r ≤ R₁ := by linarith
        simp [φ, hnot1, hrR]
    -- Energy estimate
    have hA_Icc_full : ContinuousOn A (Set.Icc R₀ R) :=
      hA_cont.mono fun s hs => lt_of_lt_of_le hR₀ hs.1
    have hA_Icc_1 : ContinuousOn A (Set.Icc R₀ R₁) :=
      hA_cont.mono fun s hs => lt_of_lt_of_le hR₀ hs.1
    have hA_Icc_2 : ContinuousOn A (Set.Icc R₁ R) :=
      hA_cont.mono fun s hs => lt_of_lt_of_le hR₁ hs.1
    have h_int1 : IntervalIntegrable (fun r => (φ' r) ^ 2 * A r) MeasureTheory.volume R₀ R₁ :=
      ((hφ'_cont.continuousOn.pow 2).mul hA_Icc_1).intervalIntegrable_of_Icc (by linarith)
    have h_int2 : IntervalIntegrable (fun r => (φ' r) ^ 2 * A r) MeasureTheory.volume R₁ R :=
      ((hφ'_cont.continuousOn.pow 2).mul hA_Icc_2).intervalIntegrable_of_Icc (le_of_lt hR₁R)
    have h_zero_part : (∫ r in R₀..R₁, (φ' r) ^ 2 * A r) = 0 := by
      have hcongr : ∀ r ∈ Set.uIcc R₀ R₁, (φ' r) ^ 2 * A r = 0 := by
        intro r hr
        rw [Set.uIcc_of_le (by linarith : R₀ ≤ R₁)] at hr
        simp [φ', hr.2]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    have h_int_f1 : IntervalIntegrable (fun r => (9 / 4 : ℝ) * ((f₁' r) ^ 2 * A r)) MeasureTheory.volume R₁ R :=
      (continuousOn_const.mul ((hf₁'_cont.pow 2).mul hA_Icc_2)).intervalIntegrable_of_Icc (le_of_lt hR₁R)
    have h_le_part : (∫ r in R₁..R, (φ' r) ^ 2 * A r) ≤ ∫ r in R₁..R, (9 / 4 : ℝ) * ((f₁' r) ^ 2 * A r) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hR₁R) h_int2 h_int_f1 fun r hr => ?_
      have hApos_r : 0 ≤ A r := le_of_lt (hA_pos r (lt_of_lt_of_le hR₁ hr.1))
      by_cases hr1 : r ≤ R₁
      · simp only [φ', hr1, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
        positivity
      · simp only [φ', hr1, hr.2, ↓reduceIte]
        have hsq : (cubicBumpDeriv (f₁ r)) ^ 2 ≤ 9 / 4 := cubicBumpDeriv_sq_le (f₁ r)
        have hnonneg : 0 ≤ (f₁' r) ^ 2 * A r := mul_nonneg (sq_nonneg _) hApos_r
        calc (cubicBumpDeriv (f₁ r) * f₁' r) ^ 2 * A r
            = (cubicBumpDeriv (f₁ r)) ^ 2 * ((f₁' r) ^ 2 * A r) := by ring
          _ ≤ (9 / 4 : ℝ) * ((f₁' r) ^ 2 * A r) := mul_le_mul_of_nonneg_right hsq hnonneg
    have h_energy_lt : (∫ r in R₀..R, (φ' r) ^ 2 * A r) < ε := by
      rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, h_zero_part, zero_add]
      calc (∫ r in R₁..R, (φ' r) ^ 2 * A r)
          ≤ ∫ r in R₁..R, (9 / 4 : ℝ) * ((f₁' r) ^ 2 * A r) := h_le_part
        _ = (9 / 4 : ℝ) * ∫ r in R₁..R, (f₁' r) ^ 2 * A r := intervalIntegral.integral_const_mul _ _
        _ = (9 / 4 : ℝ) * I₁⁻¹ := by rw [hp1.2.2.2.2.2.1]
        _ < ε := by
          rw [mul_inv_lt_iff₀ hI₁pos]
          have hmul : 9 / (4 * ε) * (4 * ε) < I₁ * (4 * ε) :=
            mul_lt_mul_of_pos_right hIbig (by positivity)
          have h4ε : (4 * ε : ℝ) ≠ 0 := by positivity
          field_simp [h4ε] at hmul
          linarith
    exact ⟨R, hR₀R, 1, zero_lt_one, φ, φ', hφ'_cont, hφ_deriv, hφ_bounds, hφ_one, hφ_zero, h_energy_lt⟩
  -- Step C: integralDiv → harmonicDef
  have h_div_to_harm : integralDiv → harmonicDef := by
    intro hdiv R₀ hR₀ r hr
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr
    let c : ℝ := ∫ s in R₀..r, (A s)⁻¹
    have hc_nonneg : 0 ≤ c :=
      intervalIntegral.integral_nonneg hr fun s hs =>
        inv_nonneg.mpr (le_of_lt (hA_pos s (lt_of_lt_of_le hR₀ hs.1)))
    obtain ⟨R₁, hR₁gt, hI₁big⟩ := hdiv R₀ hR₀ (c / ε)
    refine ⟨max r R₁, fun R hR => ?_⟩
    have hrR : r ≤ R := le_trans (le_max_left r R₁) hR
    have hR₁R : R₁ ≤ R := le_trans (le_max_right r R₁) hR
    have hRpos : 0 < R := lt_of_lt_of_le hrpos hrR
    have hR₁pos : 0 < R₁ := lt_trans hR₀ hR₁gt
    have hI_mono : (∫ s in R₀..R₁, (A s)⁻¹) ≤ ∫ s in R₀..R, (A s)⁻¹ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv hA_cont hA_pos hR₀ hR₁pos)
        (intervalIntegrable_inv hA_cont hA_pos hR₁pos hRpos)
      have hnn : 0 ≤ ∫ s in R₁..R, (A s)⁻¹ :=
        intervalIntegral.integral_nonneg hR₁R fun s hs =>
          inv_nonneg.mpr (le_of_lt (hA_pos s (lt_of_lt_of_le hR₁pos hs.1)))
      linarith
    have hI_big : c / ε < ∫ s in R₀..R, (A s)⁻¹ := lt_of_lt_of_le hI₁big hI_mono
    have hI_pos : 0 < ∫ s in R₀..R, (A s)⁻¹ := lt_of_le_of_lt (div_nonneg hc_nonneg (le_of_lt hε)) hI_big
    have hsplit_r : c + (∫ s in r..R, (A s)⁻¹) = ∫ s in R₀..R, (A s)⁻¹ :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv hA_cont hA_pos hR₀ hrpos)
        (intervalIntegrable_inv hA_cont hA_pos hrpos hRpos)
    have hdiff : (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹) - 1 =
        -(c / ∫ s in R₀..R, (A s)⁻¹) := by
      have hIne : (∫ s in R₀..R, (A s)⁻¹) ≠ 0 := ne_of_gt hI_pos
      have hsub : (∫ s in r..R, (A s)⁻¹) = (∫ s in R₀..R, (A s)⁻¹) - c := by linarith
      rw [hsub, sub_div, div_self hIne]
      ring
    rw [Real.dist_eq, hdiff, abs_neg, abs_of_nonneg (div_nonneg hc_nonneg (le_of_lt hI_pos))]
    rw [div_lt_iff₀ hI_pos]
    have hmul := (div_lt_iff₀ hε).mp hI_big
    linarith
  -- Step D: harmonicDef → integralDiv
  have h_harm_to_div : harmonicDef → integralDiv := by
    intro hharm R₀ hR₀ M
    let r : ℝ := R₀ + 1
    have hr_gt : R₀ < r := by linarith
    have hrpos : 0 < r := by linarith
    let c : ℝ := ∫ s in R₀..r, (A s)⁻¹
    have hc_pos : 0 < c := integral_inv_pos hA_cont hA_pos hR₀ hr_gt
    have hMpos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
    have hε : 0 < c / (max M 0 + 1) := div_pos hc_pos hMpos
    have ht := Metric.tendsto_atTop.mp (hharm R₀ hR₀ r (le_of_lt hr_gt)) (c / (max M 0 + 1)) hε
    obtain ⟨N, hN⟩ := ht
    let R : ℝ := max (r + 1) N
    have hRN : N ≤ R := le_max_right _ _
    have hrR : r < R := lt_of_lt_of_le (by linarith) (le_max_left (r + 1) N)
    have hR₀R : R₀ < R := lt_trans hr_gt hrR
    have hRpos : 0 < R := lt_trans hR₀ hR₀R
    have hclose := hN R hRN
    have hI_pos : 0 < ∫ s in R₀..R, (A s)⁻¹ := integral_inv_pos hA_cont hA_pos hR₀ hR₀R
    have hsplit_r : c + (∫ s in r..R, (A s)⁻¹) = ∫ s in R₀..R, (A s)⁻¹ :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv hA_cont hA_pos hR₀ hrpos)
        (intervalIntegrable_inv hA_cont hA_pos hrpos hRpos)
    have hdiff : (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹) - 1 =
        -(c / ∫ s in R₀..R, (A s)⁻¹) := by
      have hIne : (∫ s in R₀..R, (A s)⁻¹) ≠ 0 := ne_of_gt hI_pos
      have hsub : (∫ s in r..R, (A s)⁻¹) = (∫ s in R₀..R, (A s)⁻¹) - c := by linarith
      rw [hsub, sub_div, div_self hIne]
      ring
    rw [Real.dist_eq, hdiff, abs_neg, abs_of_pos (div_pos hc_pos hI_pos)] at hclose
    have hgt : max M 0 + 1 < ∫ s in R₀..R, (A s)⁻¹ := by
      rw [div_lt_div_iff₀ hI_pos hMpos] at hclose
      nlinarith
    exact ⟨R, hR₀R, lt_of_le_of_lt (by linarith [le_max_left M 0]) hgt⟩
  exact ⟨⟨fun h => h_div_to_harm (h_cut_to_div h), fun h => h_div_to_cut (h_harm_to_div h)⟩,
    ⟨h_harm_to_div, h_div_to_harm⟩⟩

private lemma integral_inv_mul_dyadic (c R₀ : ℝ) (hc : 0 < c) (hR₀ : 0 < R₀) (k : ℕ) :
    (k : ℝ) / (2 * c) ≤ ∫ s in R₀..((2 : ℝ) ^ k * R₀), (c * s)⁻¹ := by
  have hcont : ContinuousOn (fun s : ℝ => c * s) (Set.Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hpos : ∀ s : ℝ, 0 < s → 0 < c * s := fun s hs => mul_pos hc hs
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ha : 0 < (2 : ℝ) ^ k * R₀ := by positivity
    have hb : 0 < (2 : ℝ) ^ (k + 1) * R₀ := by positivity
    have hle : (2 : ℝ) ^ k * R₀ ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
      have : (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) := by ring
      linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv hcont hpos hR₀ ha)
      (intervalIntegrable_inv hcont hpos ha hb)
    rw [← hsplit]
    have hstep : (1 : ℝ) / (2 * c) ≤ ∫ s in ((2 : ℝ) ^ k * R₀)..((2 : ℝ) ^ (k + 1) * R₀), (c * s)⁻¹ := by
      have h_int_const : IntervalIntegrable (fun _ : ℝ => (c * ((2 : ℝ) ^ (k + 1) * R₀))⁻¹)
          MeasureTheory.volume ((2 : ℝ) ^ k * R₀) ((2 : ℝ) ^ (k + 1) * R₀) :=
        intervalIntegrable_const
      have h_int_inv := intervalIntegrable_inv hcont hpos ha hb
      have hmono := intervalIntegral.integral_mono_on hle h_int_const h_int_inv fun s hs => by
        have hcs : 0 < c * s := mul_pos hc (lt_of_lt_of_le ha hs.1)
        exact inv_anti₀ hcs (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hc))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : ((2 : ℝ) ^ (k + 1) * R₀ - (2 : ℝ) ^ k * R₀) *
          (c * ((2 : ℝ) ^ (k + 1) * R₀))⁻¹ = 1 / (2 * c) := by
        have hne_c : c ≠ 0 := ne_of_gt hc
        have hne_2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hne_R0 : R₀ ≠ 0 := ne_of_gt hR₀
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        rw [hpow]
        field_simp [hne_c, hne_2k, hne_R0]
        ring
      linarith
    have hcast : ((k + 1 : ℕ) : ℝ) / (2 * c) = (k : ℝ) / (2 * c) + 1 / (2 * c) := by
      push_cast; ring
    linarith

private lemma integral_inv_pow_eval (n : ℕ) (hn : 3 ≤ n) (c a b : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, (c * s ^ (n - 1))⁻¹) =
      (c * ((n - 2 : ℕ) : ℝ))⁻¹ * ((a ^ (n - 2))⁻¹ - (b ^ (n - 2))⁻¹) := by
  let k : ℕ := n - 2
  have hk1 : 1 ≤ k := by omega
  have hnk : n - 1 = k + 1 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hcne : c ≠ 0 := ne_of_gt hc
  let F : ℝ → ℝ := fun s => -((c * (k : ℝ))⁻¹ * (s ^ k)⁻¹)
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F (c * s ^ (n - 1))⁻¹ s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hspos : 0 < s := lt_of_lt_of_le ha hs.1
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hpow_ne : s ^ k ≠ 0 := pow_ne_zero k hsne
    have hd1 : HasDerivAt (fun t : ℝ => (t ^ k)⁻¹) (-((k : ℝ) * s ^ (k - 1)) / (s ^ k) ^ 2) s :=
      (my_hasDerivAt_pow k s).inv hpow_ne
    have hd2 := (hd1.const_mul (c * (k : ℝ))⁻¹).neg
    have hval : -((c * (k : ℝ))⁻¹ * (-((k : ℝ) * s ^ (k - 1)) / (s ^ k) ^ 2)) =
        (c * s ^ (n - 1))⁻¹ := by
      have hpow_split : s ^ k = s * s ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      have hsm1 : s ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hsne
      rw [hnk, pow_succ, hpow_split]
      field_simp [hcne, hkne, hsne, hsm1]
      rw [← pow_add]; congr 1; omega
    exact hval ▸ hd2
  have hcont : ContinuousOn (fun s : ℝ => c * s ^ (n - 1)) (Set.Ioi 0) :=
    (continuous_const.mul (continuous_pow (n - 1))).continuousOn
  have hpos : ∀ s : ℝ, 0 < s → 0 < c * s ^ (n - 1) := fun s hs =>
    mul_pos hc (pow_pos hs (n - 1))
  have hint := intervalIntegrable_inv hcont hpos ha (lt_of_lt_of_le ha hab)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

private lemma part3_euclidean_dichotomy :
    (∀ c : ℝ, 0 < c →
        ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (c * s)⁻¹) ∧
     (∀ (n : ℕ), 3 ≤ n → ∀ c : ℝ, 0 < c →
        (¬ ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (c * s ^ (n - 1))⁻¹) ∧
        (∀ R₀ r : ℝ, 0 < R₀ → R₀ < r →
          Filter.Tendsto
            (fun R : ℝ =>
              (∫ s in r..R, (c * s ^ (n - 1))⁻¹) / (∫ s in R₀..R, (c * s ^ (n - 1))⁻¹))
            Filter.atTop (nhds ((R₀ / r) ^ (n - 2))) ∧
          (R₀ / r) ^ (n - 2) < 1)) := by
  refine ⟨?_, ?_⟩
  · intro c hc R₀ hR₀ M
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * c * max M 0 + 1)
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := by nlinarith [le_max_right M 0]
      exact_mod_cast le_of_lt this
    refine ⟨(2 : ℝ) ^ k * R₀, ?_, ?_⟩
    · have h2k : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ one_lt_two (by omega)
      nlinarith
    · have hdy := integral_inv_mul_dyadic c R₀ hc hR₀ k
      have hgt : M < (k : ℝ) / (2 * c) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
        nlinarith [le_max_left M 0]
      exact lt_of_lt_of_le hgt hdy
  · intro n hn c hc
    have hk1 : 1 ≤ n - 2 := by omega
    have hkpos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hk1
    refine ⟨?_, ?_⟩
    · intro hall
      obtain ⟨R, hR, hbig⟩ := hall 1 zero_lt_one (c * ((n - 2 : ℕ) : ℝ))⁻¹
      rw [integral_inv_pow_eval n hn c 1 R hc zero_lt_one (le_of_lt hR)] at hbig
      have hRinv : 0 < (R ^ (n - 2))⁻¹ := inv_pos.mpr (pow_pos (lt_trans zero_lt_one hR) (n - 2))
      have hck : 0 < (c * ((n - 2 : ℕ) : ℝ))⁻¹ := inv_pos.mpr (mul_pos hc hkpos)
      simp only [one_pow, inv_one] at hbig
      nlinarith
    · intro R₀ r hR₀ hr
      have hrpos : 0 < r := lt_trans hR₀ hr
      have hratio_lt : (R₀ / r) ^ (n - 2) < 1 :=
        pow_lt_one₀ (div_nonneg (le_of_lt hR₀) (le_of_lt hrpos))
          ((div_lt_one hrpos).mpr hr) (by omega)
      refine ⟨?_, hratio_lt⟩
      have hpow_atTop : Filter.Tendsto (fun R : ℝ => R ^ (n - 2)) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by omega)
      have hinv_zero : Filter.Tendsto (fun R : ℝ => (R ^ (n - 2))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hpow_atTop
      have hnum : Filter.Tendsto (fun R : ℝ => (r ^ (n - 2))⁻¹ - (R ^ (n - 2))⁻¹)
          Filter.atTop (nhds ((r ^ (n - 2))⁻¹ - 0)) :=
        tendsto_const_nhds.sub hinv_zero
      have hden : Filter.Tendsto (fun R : ℝ => (R₀ ^ (n - 2))⁻¹ - (R ^ (n - 2))⁻¹)
          Filter.atTop (nhds ((R₀ ^ (n - 2))⁻¹ - 0)) :=
        tendsto_const_nhds.sub hinv_zero
      have hden_ne : (R₀ ^ (n - 2))⁻¹ - 0 ≠ 0 := by
        rw [sub_zero]
        exact inv_ne_zero (pow_ne_zero (n - 2) (ne_of_gt hR₀))
      have hquot := hnum.div hden hden_ne
      have hlim_eq : ((r ^ (n - 2))⁻¹ - 0) / ((R₀ ^ (n - 2))⁻¹ - 0) = (R₀ / r) ^ (n - 2) := by
        rw [sub_zero, sub_zero, div_pow]
        field_simp [pow_ne_zero (n - 2) (ne_of_gt hR₀), pow_ne_zero (n - 2) (ne_of_gt hrpos)]
      rw [hlim_eq] at hquot
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop r] with R hR
      have hR₀R : R₀ ≤ R := le_trans (le_of_lt hr) hR
      rw [integral_inv_pow_eval n hn c r R hc hrpos hR,
          integral_inv_pow_eval n hn c R₀ R hc hR₀ hR₀R]
      have hck : (c * ((n - 2 : ℕ) : ℝ))⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr (mul_pos hc hkpos))
      exact (mul_div_mul_left _ _ hck).symm

end OMA.S_mo_244418

theorem OMA.solution : type_of% @OMA.S_mo_244418.main :=
  ⟨OMA.S_mo_244418.part1_dirichlet_principle,
   OMA.S_mo_244418.part2_parabolicity_equiv,
   OMA.S_mo_244418.part3_euclidean_dichotomy⟩
