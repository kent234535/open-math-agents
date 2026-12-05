import OMAStatements.S_mo_80373

/-!
# Smoothness of vector fields with smooth flow (Proof)

We prove both parts of `OMA.S_mo_80373.main`.
For Part 1, differentiating `phi(t, x)` at `t = 0` yields `X(x) = D(uncurry phi)(0, x)(1, 0)`,
which inherits `C^k` regularity from the `C^(k+1)` regularity of `uncurry phi` on the open
set `(-eps, eps) x R^n`.
For Part 2, for each `k : Nat`, we take `X(s) = 2 + s^k * |s| / (1 + s^(2*k+2))`, which
is `C^k` everywhere, bounded in `[3/2, 5/2]`, and not `C^(k+1)`. Integrating `1 / X` from `0`
yields a `C^(k+1)` bijection `h : R -> R` whose inverse is also `C^(k+1)` by bootstrapping
from `h_inv' = X o h_inv`, giving the global `C^(k+1)` flow `phi(t, x) = h_inv (h x + t)`.
-/

namespace OMA.P_mo_80373

open MeasureTheory

private lemma part1 (n k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (X : (Fin n → ℝ) → (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h0 : ∀ x, φ 0 x = x)
    (hderiv : ∀ t ∈ Set.Ioo (-ε) ε, ∀ x, HasDerivAt (fun s => φ s x) (X (φ t x)) t)
    (hcd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
      (Set.Ioo (-ε) ε ×ˢ Set.univ)) :
    ContDiff ℝ (k : WithTop ℕ∞) X := by
  let U : Set (ℝ × (Fin n → ℝ)) := Set.Ioo (-ε) ε ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hk_ne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by positivity
  have hX_eq : X = fun y => fderiv ℝ (Function.uncurry φ) ((0 : ℝ), y) ((1 : ℝ), (0 : Fin n → ℝ)) := by
    funext x
    have hxU : ((0 : ℝ), x) ∈ U := ⟨h0_mem, Set.mem_univ x⟩
    have hcd_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) (0, x) :=
      hcd.contDiffAt (hU.mem_nhds hxU)
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (0, x) :=
      hcd_at.differentiableAt hk_ne
    have hpath : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Fin n → ℝ)) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
    have hd1 : HasDerivAt (fun s => φ s x)
        (fderiv ℝ (Function.uncurry φ) (0, x) ((1 : ℝ), (0 : Fin n → ℝ))) 0 := by
      simpa [Function.comp_def, Function.uncurry] using hdiff.hasFDerivAt.comp_hasDerivAt 0 hpath
    have hd2 : HasDerivAt (fun s => φ s x) (X x) 0 := by
      simpa [h0 x] using hderiv 0 h0_mem x
    exact hd2.unique hd1
  rw [hX_eq, contDiff_iff_contDiffAt]
  intro x
  have hxU : ((0 : ℝ), x) ∈ U := ⟨h0_mem, Set.mem_univ x⟩
  have hcd_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) (0, x) :=
    hcd.contDiffAt (hU.mem_nhds hxU)
  have hfderiv : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ (Function.uncurry φ)) (0, x) := by
    refine hcd_at.fderiv_right ?_
    norm_cast
  have hpair : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y : Fin n → ℝ => ((0 : ℝ), y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun y : Fin n → ℝ => fderiv ℝ (Function.uncurry φ) ((0 : ℝ), y)) x :=
    hfderiv.comp x hpair
  exact hcomp.clm_apply contDiffAt_const

private def g (k : ℕ) (s : ℝ) : ℝ := s ^ k * |s|

private lemma g_zero_eq (k : ℕ) : g k 0 = 0 := by
  simp [g]

private lemma g_nonneg (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : g k s = s ^ (k + 1) := by
  rw [g, abs_of_nonneg hs, ← pow_succ]

private lemma g_nonpos (k : ℕ) {s : ℝ} (hs : s ≤ 0) : g k s = -(s ^ (k + 1)) := by
  rw [g, abs_of_nonpos hs, mul_neg, ← pow_succ]

private lemma continuous_g (k : ℕ) : Continuous (g k) :=
  (continuous_pow k).mul continuous_abs

private lemma hasDerivAt_g_succ (k : ℕ) (s : ℝ) :
    HasDerivAt (g (k + 1)) ((k + 2 : ℝ) * g k s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : g (k + 1) =ᶠ[nhds s] fun y => -(y ^ (k + 2)) := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      exact g_nonpos (k + 1) hy.le
    have hd : HasDerivAt (fun y : ℝ => -(y ^ (k + 2)))
        (-(((k + 2 : ℕ) : ℝ) * s ^ (k + 1))) s :=
      (hasDerivAt_pow (k + 2) s).neg
    have hval : -(((k + 2 : ℕ) : ℝ) * s ^ (k + 1)) = (k + 2 : ℝ) * g k s := by
      rw [g_nonpos k hs.le]
      push_cast
      ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  · rw [g_zero_eq, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (g k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Filter.Tendsto (g k) (nhds (0 : ℝ)) (nhds (g k 0)) :=
        (continuous_g k).continuousAt.tendsto
      rw [g_zero_eq k] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, g_zero_eq, sub_zero, smul_eq_mul, g, g, pow_succ']
    field_simp [ht0]
  · have hev : g (k + 1) =ᶠ[nhds s] fun y => y ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact g_nonneg (k + 1) hy.le
    have hd : HasDerivAt (fun y : ℝ => y ^ (k + 2)) (((k + 2 : ℕ) : ℝ) * s ^ (k + 1)) s :=
      hasDerivAt_pow (k + 2) s
    have hval : (((k + 2 : ℕ) : ℝ) * s ^ (k + 1)) = (k + 2 : ℝ) * g k s := by
      rw [g_nonneg k hs.le]
      push_cast
      ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev

private lemma deriv_g_succ (k : ℕ) :
    deriv (g (k + 1)) = fun s => (k + 2 : ℝ) * g k s := by
  funext s
  exact (hasDerivAt_g_succ k s).deriv

private lemma contDiff_g (k : ℕ) : ContDiff ℝ (k : WithTop ℕ∞) (g k) := by
  induction k with
  | zero =>
    simpa [contDiff_zero] using continuous_g 0
  | succ k ih =>
    have hdiff : Differentiable ℝ (g (k + 1)) := fun s => (hasDerivAt_g_succ k s).differentiableAt
    have hder : ContDiff ℝ (k : WithTop ℕ∞) (deriv (g (k + 1))) := by
      rw [deriv_g_succ k]
      exact contDiff_const.mul ih
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast]
    exact contDiff_succ_iff_deriv.mpr ⟨hdiff, fun h => by simp at h, hder⟩

private lemma not_contDiff_succ_g (k : ℕ) :
    ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (g k) := by
  induction k with
  | zero =>
    intro h
    have hdiff : DifferentiableAt ℝ abs (0 : ℝ) := by
      have hg0 : g 0 = abs := by funext s; simp [g]
      rw [← hg0]
      exact (h.differentiable (by positivity)) 0
    exact not_differentiableAt_abs_zero hdiff
  | succ k ih =>
    intro h
    have hcast : ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) + 1 := by
      norm_cast
    rw [hcast] at h
    have hder : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv (g (k + 1))) :=
      (contDiff_succ_iff_deriv.mp h).2.2
    rw [deriv_g_succ k] at hder
    have hc : (k + 2 : ℝ) ≠ 0 := by positivity
    have hgk : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (g k) := by
      have heq : g k = fun s => (k + 2 : ℝ)⁻¹ * ((k + 2 : ℝ) * g k s) := by
        funext s
        field_simp [hc]
      rw [heq]
      exact contDiff_const.mul hder
    exact ih hgk

private def denom (k : ℕ) (s : ℝ) : ℝ := 1 + s ^ (2 * k + 2)

private lemma one_le_denom (k : ℕ) (s : ℝ) : 1 ≤ denom k s := by
  have hsq : 0 ≤ s ^ (2 * k + 2) := by
    have hpow : s ^ (2 * k + 2) = (s ^ (k + 1)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow]
    exact sq_nonneg _
  linarith [show denom k s = 1 + s ^ (2 * k + 2) from rfl]

private lemma denom_ne_zero (k : ℕ) (s : ℝ) : denom k s ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_denom k s))

private lemma abs_g_div_denom_le (k : ℕ) (s : ℝ) :
    |g k s / denom k s| ≤ 1 / 2 := by
  have hd_pos : 0 < denom k s := lt_of_lt_of_le zero_lt_one (one_le_denom k s)
  rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  have hnum : |g k s| = |s| ^ (k + 1) := by
    rw [g, abs_mul, abs_pow, abs_abs, ← pow_succ]
  have hden_eq : s ^ (2 * k + 2) = (|s| ^ (k + 1)) ^ 2 := by
    have heq : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [heq, mul_comm 2 (k + 1), pow_mul]
    rw [← sq_abs (s ^ (k + 1)), abs_pow]
  have hsq : 0 ≤ (1 - |s| ^ (k + 1)) ^ 2 := sq_nonneg _
  rw [hnum, denom, hden_eq]
  linarith

private noncomputable def Xfun (k : ℕ) (s : ℝ) : ℝ := 2 + g k s / denom k s

private lemma Xfun_bounds (k : ℕ) (s : ℝ) :
    (3 / 2 : ℝ) ≤ Xfun k s ∧ Xfun k s ≤ 5 / 2 := by
  have h := abs_le.mp (abs_g_div_denom_le k s)
  constructor <;> linarith [show Xfun k s = 2 + g k s / denom k s from rfl]

private lemma Xfun_pos (k : ℕ) (s : ℝ) : 0 < Xfun k s :=
  lt_of_lt_of_le (by norm_num) (Xfun_bounds k s).1

private lemma Xfun_ne_zero (k : ℕ) (s : ℝ) : Xfun k s ≠ 0 :=
  ne_of_gt (Xfun_pos k s)

private lemma contDiff_denom (k : ℕ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (denom k) := by
  unfold denom
  exact contDiff_const.add (contDiff_id.pow (2 * k + 2))

private lemma contDiff_Xfun (k : ℕ) : ContDiff ℝ (k : WithTop ℕ∞) (Xfun k) := by
  unfold Xfun
  refine contDiff_const.add ((contDiff_g k).div ?_ (denom_ne_zero k))
  exact (contDiff_denom k).of_le le_top

private lemma not_contDiff_succ_Xfun (k : ℕ) :
    ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Xfun k) := by
  intro hX
  have hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (g k) := by
    have heq : g k = fun s => (Xfun k s - 2) * denom k s := by
      funext s
      have hd := denom_ne_zero k s
      unfold Xfun
      field_simp [hd]
      ring
    rw [heq]
    exact (hX.sub contDiff_const).mul ((contDiff_denom k).of_le le_top)
  exact not_contDiff_succ_g k hg

private lemma contDiff_inv_Xfun (k : ℕ) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun s => (Xfun k s)⁻¹) :=
  (contDiff_Xfun k).inv (Xfun_ne_zero k)

private noncomputable def hfun (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (Xfun k t)⁻¹

private lemma hasDerivAt_hfun (k : ℕ) (x : ℝ) :
    HasDerivAt (hfun k) (Xfun k x)⁻¹ x := by
  have hcont : Continuous (fun t => (Xfun k t)⁻¹) := (contDiff_inv_Xfun k).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    hcont.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private lemma contDiff_hfun (k : ℕ) :
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hfun k) := by
  have hdiff : Differentiable ℝ (hfun k) := fun x => (hasDerivAt_hfun k x).differentiableAt
  have hder : ContDiff ℝ (k : WithTop ℕ∞) (deriv (hfun k)) := by
    have heq : deriv (hfun k) = fun x => (Xfun k x)⁻¹ := by
      funext x
      exact (hasDerivAt_hfun k x).deriv
    rw [heq]
    exact contDiff_inv_Xfun k
  have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast]
  exact contDiff_succ_iff_deriv.mpr ⟨hdiff, fun h => by simp at h, hder⟩

private lemma hfun_sub_lower (k : ℕ) {y x : ℝ} (hyx : y ≤ x) :
    (2 / 5 : ℝ) * (x - y) ≤ hfun k x - hfun k y := by
  have hcont : Continuous (fun t => (Xfun k t)⁻¹) := (contDiff_inv_Xfun k).continuous
  have hsub : hfun k x - hfun k y = ∫ t in y..x, (Xfun k t)⁻¹ := by
    unfold hfun
    exact intervalIntegral.integral_interval_sub_left (μ := volume)
      (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable 0 y)
  rw [hsub]
  have hle : ∀ t ∈ Set.Icc y x, (2 / 5 : ℝ) ≤ (Xfun k t)⁻¹ := by
    intro t _
    have ht := Xfun_bounds k t
    have hinv : (5 / 2 : ℝ)⁻¹ ≤ (Xfun k t)⁻¹ := inv_anti₀ (Xfun_pos k t) ht.2
    linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) hyx
    (continuous_const.intervalIntegrable y x) (hcont.intervalIntegrable y x) hle
  have hconst : (∫ _ in y..x, (2 / 5 : ℝ)) = (x - y) * (2 / 5 : ℝ) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private lemma hfun_strictMono (k : ℕ) : StrictMono (hfun k) := by
  intro y x hyx
  have h := hfun_sub_lower k hyx.le
  linarith

private lemma hfun_surjective (k : ℕ) : Function.Surjective (hfun k) := by
  intro u
  have hcont : Continuous (hfun k) := (contDiff_hfun k).continuous
  let M : ℝ := (5 / 2) * |u| + 1
  have hM0 : 0 ≤ M := by positivity
  have hupper : u ≤ hfun k M := by
    have h1 := hfun_sub_lower k hM0
    have h0 : hfun k 0 = 0 := by simp [hfun]
    rw [h0] at h1
    dsimp only [M] at h1
    linarith [le_abs_self u]
  have hlower : hfun k (-M) ≤ u := by
    have h1 := hfun_sub_lower k (neg_nonpos.mpr hM0)
    have h0 : hfun k 0 = 0 := by simp [hfun]
    rw [h0] at h1
    dsimp only [M] at h1
    linarith [neg_abs_le u]
  have hmM : -M ≤ M := by linarith
  have hiv := intermediate_value_Icc hmM hcont.continuousOn
  exact let ⟨x, _, hx⟩ := hiv ⟨hlower, hupper⟩; ⟨x, hx⟩

private lemma part2 (k : ℕ) :
    ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ → ℝ),
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry φ) ∧
      ContDiff ℝ (k : WithTop ℕ∞) X ∧
      ¬ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) X := by
  let e : ℝ ≃ ℝ := Equiv.ofBijective (hfun k) ⟨(hfun_strictMono k).injective, hfun_surjective k⟩
  have he_apply : ∀ x, e x = hfun k x := fun _ => rfl
  have h_inv_left : ∀ x, e.symm (hfun k x) = x := fun x => e.symm_apply_apply x
  have h_inv_right : ∀ u, hfun k (e.symm u) = u := fun u => e.apply_symm_apply u
  have h_inv_cont : Continuous e.symm := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨(2 / 5) * ε, by positivity, ?_⟩
    intro v hv
    rw [Real.dist_eq] at hv ⊢
    set x := e.symm v
    set y := e.symm u
    have hxy_dist : |x - y| ≤ (5 / 2) * |v - u| := by
      rcases le_total y x with hyx | hxy
      · have h1 := hfun_sub_lower k hyx
        rw [h_inv_right v, h_inv_right u] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        linarith [le_abs_self (v - u)]
      · have h1 := hfun_sub_lower k hxy
        rw [h_inv_right v, h_inv_right u] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith [neg_abs_le (v - u)]
    linarith
  have h_inv_hasDerivAt : ∀ u, HasDerivAt e.symm (Xfun k (e.symm u)) u := by
    intro u
    have hd_h : HasDerivAt (hfun k) (Xfun k (e.symm u))⁻¹ (e.symm (hfun k (e.symm u))) := by
      rw [h_inv_left]
      exact hasDerivAt_hfun k (e.symm u)
    have hne : (Xfun k (e.symm u))⁻¹ ≠ 0 := inv_ne_zero (Xfun_ne_zero k (e.symm u))
    have heq : ∀ᶠ y in nhds (hfun k (e.symm u)), hfun k (e.symm y) = y :=
      Filter.Eventually.of_forall h_inv_right
    have hcat : ContinuousAt e.symm (hfun k (e.symm u)) := h_inv_cont.continuousAt
    have hd_inv := hd_h.of_local_left_inverse hcat hne heq
    rw [h_inv_right u, inv_inv] at hd_inv
    exact hd_inv
  have h_inv_contDiff_le : ∀ m : ℕ, m ≤ k + 1 → ContDiff ℝ (m : WithTop ℕ∞) e.symm := by
    intro m hm
    induction m with
    | zero =>
      simpa [contDiff_zero] using h_inv_cont
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le_succ hm
      have ih' : ContDiff ℝ (m : WithTop ℕ∞) e.symm := ih (Nat.le_succ_of_le hm_le)
      have hdiff : Differentiable ℝ e.symm := fun u => (h_inv_hasDerivAt u).differentiableAt
      have hder : ContDiff ℝ (m : WithTop ℕ∞) (deriv e.symm) := by
        have heq : deriv e.symm = fun u => Xfun k (e.symm u) := by
          funext u
          exact (h_inv_hasDerivAt u).deriv
        rw [heq]
        have hm_cast : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hm_le
        exact ((contDiff_Xfun k).of_le hm_cast).comp ih'
      have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
      rw [hcast]
      exact contDiff_succ_iff_deriv.mpr ⟨hdiff, fun h => by simp at h, hder⟩
  have h_inv_contDiff : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) e.symm :=
    h_inv_contDiff_le (k + 1) le_rfl
  let φ : ℝ → ℝ → ℝ := fun t x => e.symm (hfun k x + t)
  refine ⟨Xfun k, φ, ?_, ?_, ?_, ?_, contDiff_Xfun k, not_contDiff_succ_Xfun k⟩
  · intro x
    simp [φ, h_inv_left]
  · intro s t x
    simp [φ, h_inv_right, add_assoc, add_comm]
  · intro t x
    have h1 : HasDerivAt (fun s => hfun k x + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (hfun k x)
    have h2 : HasDerivAt e.symm (Xfun k (e.symm (hfun k x + t))) (hfun k x + t) :=
      h_inv_hasDerivAt (hfun k x + t)
    have hc : HasDerivAt (fun s => e.symm (hfun k x + s))
        (Xfun k (e.symm (hfun k x + t)) * 1) t := h2.comp t h1
    simpa [φ, mul_one] using hc
  · have huncurry : Function.uncurry φ = fun p : ℝ × ℝ => e.symm (hfun k p.2 + p.1) := by
      funext p
      rfl
    rw [huncurry]
    have hcd_h : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ => hfun k p.2 + p.1) :=
      ((contDiff_hfun k).comp contDiff_snd).add contDiff_fst
    exact h_inv_contDiff.comp hcd_h

end OMA.P_mo_80373

theorem OMA.solution : type_of% @OMA.S_mo_80373.main :=
  ⟨OMA.P_mo_80373.part1, OMA.P_mo_80373.part2⟩
