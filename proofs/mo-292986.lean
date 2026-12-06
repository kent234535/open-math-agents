import OMAStatements.S_mo_292986
import Mathlib

/-!
# Disproof of `OMA.S_mo_292986.main`

We prove `¬ (type_of% @OMA.S_mo_292986.main)`: no real analytic tangent vector field `X` on the unit
sphere `S² ⊂ ℝ³` satisfying either `∇_X X = 0` or `∇_X (J X) = 0` can possess a limit cycle.

In fact, either covariant-derivative condition forces `∇_X X = 0` everywhere on `S²`. If `X` had
a nonconstant periodic integral curve `γ`, then `X (γ t₀) ≠ 0` at some time `t₀`. Selecting a
nearby point `y₀ ∈ S²` outside the plane spanned by `γ t₀` and `X (γ t₀)` where `X y₀ ≠ 0`,
local Picard-Lindelöf existence produces an integral curve through `y₀` on `S²`. Both curves are
locally great circles parametrized at constant speed, and real-analytic continuation extends both
tangent identities `X (η τ) = η' τ` to all `τ ∈ ℝ`. The second great circle must intersect the
equator `z^⊥` orthogonal to both `γ t₀` and `X (γ t₀)` at some point `p`, where `X p` is
simultaneously orthogonal to `z` (from the first circle) and not orthogonal to `z` (from the
second circle), a contradiction.
-/

namespace OMA.Proof_mo_292986

open OMA.S_mo_292986 Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

private lemma inner_self_eq_one_of_mem_sphere {x : Ambient} (hx : x ∈ roundSphere) :
    ⟪x, x⟫ = 1 := by
  rw [roundSphere, mem_sphere_zero_iff_norm] at hx
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

private lemma inner_sphereJ_self_left (x v : Ambient) : ⟪x, sphereJ x v⟫ = 0 := by
  simp only [sphereJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma sphereJ_self (x : Ambient) : sphereJ x x = 0 := by
  ext i
  fin_cases i <;> simp [sphereJ, crossProduct] <;> ring

private lemma lagrange_identity (a b : Ambient) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 = ⟪a, b⟫ ^ 2 + ‖sphereJ a b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sphereJ, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma bac_cab_identity (a b c : Ambient) :
    sphereJ (sphereJ a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a := by
  ext i
  fin_cases i <;>
    simp [sphereJ, crossProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] <;>
    ring

private lemma hasDerivAt_inner_real {f g : ℝ → Ambient} {f' g' : Ambient} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => ⟪f s, g s⟫) (⟪f t, g'⟫ + ⟪f', g t⟫) t :=
  HasDerivAt.inner ℝ hf hg

private noncomputable def crossRightCLM (x : Ambient) : Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => sphereJ x v
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [sphereJ, crossProduct] <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [sphereJ, crossProduct] }

private noncomputable def crossBilinearCLM : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := crossRightCLM
      map_add' := fun x y => by
        ext v i; fin_cases i <;> simp [crossRightCLM, sphereJ, crossProduct]
      map_smul' := fun c x => by
        ext v i; fin_cases i <;> simp [crossRightCLM, sphereJ, crossProduct] }

private lemma covariant_of_covariant_J {X : Ambient → Ambient}
    (hAn : AnalyticOnNhd ℝ X roundSphere)
    (hJ : ∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt (fun y => sphereJ y (X y)) x (X x) 0) :
    ∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0 := by
  intro x hx
  have hDiff : DifferentiableAt ℝ X x := (hAn x hx).differentiableAt
  set D : Ambient →L[ℝ] Ambient := fderiv ℝ X x
  have hFD : HasFDerivAt X D x := hDiff.hasFDerivAt
  have hFD_J : HasFDerivAt (fun y => crossBilinearCLM y (X y))
      ((crossBilinearCLM x).comp D + crossBilinearCLM.flip (X x)) x :=
    (crossBilinearCLM.hasFDerivAt).clm_apply hFD
  change HasFDerivAt (fun y => sphereJ y (X y)) _ x at hFD_J
  rcases hJ x hx with ⟨DJ, hDJ, hDJ_eq⟩
  have hEq : DJ = (crossBilinearCLM x).comp D + crossBilinearCLM.flip (X x) :=
    hDJ.unique hFD_J
  have hDJ_val : DJ (X x) = sphereJ x (D (X x)) := by
    rw [hEq]
    simp [crossBilinearCLM, crossRightCLM, sphereJ_self]
  have hZeroJ : sphereJ x (D (X x)) = 0 := by
    have hinner : ⟪x, DJ (X x)⟫ = 0 := by
      rw [hDJ_val]
      exact inner_sphereJ_self_left x (D (X x))
    rw [hinner, zero_smul, sub_zero] at hDJ_eq
    rw [← hDJ_val, hDJ_eq]
  refine ⟨D, hFD, ?_⟩
  set w : Ambient := D (X x) - ⟪x, D (X x)⟫ • x
  have hnormx : ‖x‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hx
  have hxw : ⟪x, w⟫ = 0 := by
    simp [w, inner_sub_right, inner_smul_right]
    rw [hnormx]
    ring
  have hJxw : sphereJ x w = 0 := by
    have : sphereJ x w = sphereJ x (D (X x)) - ⟪x, D (X x)⟫ • sphereJ x x := by
      ext i; fin_cases i <;> simp [w, sphereJ, crossProduct] <;> ring
    rw [this, hZeroJ, sphereJ_self, smul_zero, sub_zero]
  have hlag := lagrange_identity x w
  rw [hnormx, hxw, hJxw] at hlag
  simp only [one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    norm_zero, add_zero, sq_eq_zero_iff, norm_eq_zero] at hlag
  exact hlag

private noncomputable def greatCircle (p v : Ambient) (τ : ℝ) : Ambient :=
  Real.cos (‖v‖ * τ) • p + (Real.sin (‖v‖ * τ) / ‖v‖) • v

private noncomputable def greatCircleDeriv (p v : Ambient) (τ : ℝ) : Ambient :=
  (-(‖v‖ * Real.sin (‖v‖ * τ))) • p + Real.cos (‖v‖ * τ) • v

private lemma mem_sphere_greatCircle {p v : Ambient} (hp : p ∈ roundSphere)
    (hpv : ⟪p, v⟫ = 0) (hv : v ≠ 0) (τ : ℝ) : greatCircle p v τ ∈ roundSphere := by
  rw [roundSphere, mem_sphere_zero_iff_norm] at hp ⊢
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsq : ‖greatCircle p v τ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, greatCircle]
    have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
    have hvp : ⟪v, p⟫ = 0 := by rw [real_inner_comm, hpv]
    have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hpp, hpv, hvp, hvv, mul_zero, add_zero, zero_add, mul_one]
    calc Real.cos (‖v‖ * τ) * Real.cos (‖v‖ * τ) +
          Real.sin (‖v‖ * τ) / ‖v‖ * (Real.sin (‖v‖ * τ) / ‖v‖ * ‖v‖ ^ 2)
        = Real.cos (‖v‖ * τ) ^ 2 + Real.sin (‖v‖ * τ) ^ 2 := by
          field_simp [hv0]
      _ = 1 := Real.cos_sq_add_sin_sq (‖v‖ * τ)
  nlinarith [norm_nonneg (greatCircle p v τ)]

private lemma hasDerivAt_greatCircle (p v : Ambient) (hv : v ≠ 0) (τ : ℝ) :
    HasDerivAt (greatCircle p v) (greatCircleDeriv p v τ) τ := by
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hlin : HasDerivAt (fun t => ‖v‖ * t) ‖v‖ τ := by
    simpa using (hasDerivAt_id' τ).const_mul ‖v‖
  have h1 : HasDerivAt (fun t => Real.cos (‖v‖ * t)) (-(‖v‖ * Real.sin (‖v‖ * τ))) τ :=
    ((Real.hasDerivAt_cos (‖v‖ * τ)).comp τ hlin).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => Real.sin (‖v‖ * t) / ‖v‖) (Real.cos (‖v‖ * τ)) τ :=
    (((Real.hasDerivAt_sin (‖v‖ * τ)).comp τ hlin).div_const ‖v‖).congr_deriv (by field_simp [hv0])
  exact (h1.smul_const p).add (h2.smul_const v)

private lemma hasDerivAt_greatCircleDeriv (p v : Ambient) (hv : v ≠ 0) (τ : ℝ) :
    HasDerivAt (greatCircleDeriv p v) (-(‖v‖ ^ 2) • greatCircle p v τ) τ := by
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hlin : HasDerivAt (fun t => ‖v‖ * t) ‖v‖ τ := by
    simpa using (hasDerivAt_id' τ).const_mul ‖v‖
  have h1 : HasDerivAt (fun t => -(‖v‖ * Real.sin (‖v‖ * t)))
      (-(‖v‖ ^ 2 * Real.cos (‖v‖ * τ))) τ :=
    ((((Real.hasDerivAt_sin (‖v‖ * τ)).comp τ hlin).const_mul ‖v‖).neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => Real.cos (‖v‖ * t)) (-(‖v‖ * Real.sin (‖v‖ * τ))) τ :=
    ((Real.hasDerivAt_cos (‖v‖ * τ)).comp τ hlin).congr_deriv (by ring)
  refine ((h1.smul_const p).add (h2.smul_const v)).congr_deriv ?_
  ext i
  simp only [greatCircle, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hv0]
  ring

private lemma const_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) : f t = f t₀ := by
  rcases le_total t₀ t with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hcont : ContinuousOn f (Icc t₀ t) := fun s hs =>
        (hf s ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Ioo t₀ t, HasDerivAt f 0 s := fun s hs =>
        hf s ⟨lt_trans ht₀.1 hs.1, lt_trans hs.2 ht.2⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hdiff
      have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hne] at hc
      linarith
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hcont : ContinuousOn f (Icc t t₀) := fun s hs =>
        (hf s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Ioo t t₀, HasDerivAt f 0 s := fun s hs =>
        hf s ⟨lt_trans ht.1 hs.1, lt_trans hs.2 ht₀.2⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hdiff
      have hne : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hne] at hc
      linarith

private lemma curve_eq_greatCircle {X : Ambient → Ambient}
    (hX : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    (hD : ∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0)
    {α : ℝ → Ambient} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hS : ∀ t ∈ Ioo a b, α t ∈ roundSphere)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt α (X (α t)) t)
    (hc : X (α t₀) ≠ 0) :
    ∀ t ∈ Ioo a b, α t = greatCircle (α t₀) (X (α t₀)) (t - t₀) := by
  set p := α t₀
  set v := X p
  set c := ‖v‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hc
  have hβ_deriv : ∀ t ∈ Ioo a b, ∃ k : ℝ, HasDerivAt (fun s => X (α s)) (k • α t) t := by
    intro t ht
    rcases hD (α t) (hS t ht) with ⟨D, hFD, hDeq⟩
    have hcomp : HasDerivAt (fun s => X (α s)) (D (X (α t))) t :=
      hFD.comp_hasDerivAt t (hderiv t ht)
    refine ⟨⟪α t, D (X (α t))⟫, ?_⟩
    have hD_val : D (X (α t)) = ⟪α t, D (X (α t))⟫ • α t := sub_eq_zero.mp hDeq
    rwa [← hD_val]
  have hnorm_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun s => ‖X (α s)‖ ^ 2) 0 t := by
    intro t ht
    rcases hβ_deriv t ht with ⟨k, hk⟩
    have h := hasDerivAt_inner_real hk hk
    simp_rw [real_inner_self_eq_norm_sq] at h
    convert h using 1
    have hperp : ⟪α t, X (α t)⟫ = 0 := hX (α t) (hS t ht)
    have hperp' : ⟪X (α t), α t⟫ = 0 := by rw [real_inner_comm, hperp]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hperp, hperp']
    ring
  have hnorm_eq : ∀ t ∈ Ioo a b, ‖X (α t)‖ ^ 2 = c ^ 2 := fun t ht =>
    const_of_hasDerivAt_zero_Ioo ht₀ ht hnorm_deriv
  have hk_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun s => X (α s)) (-(c ^ 2) • α t) t := by
    intro t ht
    rcases hβ_deriv t ht with ⟨k, hk⟩
    have hinner_d : HasDerivAt (fun s => ⟪α s, X (α s)⟫) (‖X (α t)‖ ^ 2 + k) t := by
      have hd := hasDerivAt_inner_real (hderiv t ht) hk
      have hx_self : ⟪α t, α t⟫ = 1 := inner_self_eq_one_of_mem_sphere (hS t ht)
      convert hd using 1
      rw [real_inner_self_eq_norm_sq, inner_smul_right, hx_self, mul_one, add_comm]
    have hzero : HasDerivAt (fun s => ⟪α s, X (α s)⟫) 0 t := by
      have hev : (fun s => ⟪α s, X (α s)⟫) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hX (α s) (hS s hs)
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have hsum0 : ‖X (α t)‖ ^ 2 + k = 0 := hinner_d.unique hzero
    have hk_eq : k = -(c ^ 2) := by linarith [hnorm_eq t ht]
    rwa [← hk_eq]
  let ξ : ℝ → Ambient := fun t => α t - greatCircle p v (t - t₀)
  let ζ : ℝ → Ambient := fun t => X (α t) - greatCircleDeriv p v (t - t₀)
  let E : ℝ → ℝ := fun t => c ^ 2 * ‖ξ t‖ ^ 2 + ‖ζ t‖ ^ 2
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := by
    intro t ht
    have hsub : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    have hξ : HasDerivAt ξ (ζ t) t := by
      have hgc0 := (hasDerivAt_greatCircle p v hc (t - t₀)).scomp t hsub
      have hgc : HasDerivAt (fun s => greatCircle p v (s - t₀)) (greatCircleDeriv p v (t - t₀)) t :=
        hgc0.congr_deriv (by simp)
      exact (hderiv t ht).sub hgc
    have hζ : HasDerivAt ζ (-(c ^ 2) • ξ t) t := by
      have hgcd0 := (hasDerivAt_greatCircleDeriv p v hc (t - t₀)).scomp t hsub
      have hgcd : HasDerivAt (fun s => greatCircleDeriv p v (s - t₀))
          (-(c ^ 2) • greatCircle p v (t - t₀)) t :=
        hgcd0.congr_deriv (by simp [neg_smul, c])
      refine ((hk_deriv t ht).sub hgcd).congr_deriv ?_
      change -(c ^ 2) • α t - -(c ^ 2) • greatCircle p v (t - t₀) =
        -(c ^ 2) • (α t - greatCircle p v (t - t₀))
      rw [smul_sub]
    have h1 := (hasDerivAt_inner_real hξ hξ).const_mul (c ^ 2)
    have h2 := hasDerivAt_inner_real hζ hζ
    simp_rw [real_inner_self_eq_norm_sq] at h1 h2
    refine (h1.add h2).congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm (ζ t) (ξ t)]
    ring
  intro t ht
  have hEt : E t = E t₀ := const_of_hasDerivAt_zero_Ioo ht₀ ht hE_deriv
  have hE0 : E t₀ = 0 := by
    simp [E, ξ, ζ, greatCircle, greatCircleDeriv, p, v]
  have hle : c ^ 2 * ‖ξ t‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ‖ζ t‖ ^ 2 := sq_nonneg _
    linarith [hEt, hE0]
  have hnonneg : 0 ≤ c ^ 2 * ‖ξ t‖ ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg _)
  have hzero : c ^ 2 * ‖ξ t‖ ^ 2 = 0 := le_antisymm hle hnonneg
  rcases mul_eq_zero.mp hzero with hc0 | hξ0
  · linarith [sq_pos_of_pos hc_pos]
  · have hξ_eq : ξ t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hξ0)
    exact sub_eq_zero.mp hξ_eq

private lemma analytic_greatCircle (p v : Ambient) :
    AnalyticOnNhd ℝ (greatCircle p v) univ := by
  intro τ _
  have hlin : AnalyticAt ℝ (fun t => ‖v‖ * t) τ :=
    analyticAt_const.mul analyticAt_id
  have h1 : AnalyticAt ℝ (fun t => Real.cos (‖v‖ * t)) τ :=
    Real.analyticAt_cos.comp hlin
  have h2 : AnalyticAt ℝ (fun t => ‖v‖⁻¹ * Real.sin (‖v‖ * t)) τ :=
    analyticAt_const.mul (Real.analyticAt_sin.comp hlin)
  have h2' : AnalyticAt ℝ (fun t => Real.sin (‖v‖ * t) / ‖v‖) τ := by
    convert h2 using 1
    ext t; rw [div_eq_inv_mul]
  exact (h1.smul analyticAt_const).add (h2'.smul analyticAt_const)

private lemma analytic_greatCircleDeriv (p v : Ambient) :
    AnalyticOnNhd ℝ (greatCircleDeriv p v) univ := by
  intro τ _
  have hlin : AnalyticAt ℝ (fun t => ‖v‖ * t) τ :=
    analyticAt_const.mul analyticAt_id
  have h1 : AnalyticAt ℝ (fun t => -(‖v‖ * Real.sin (‖v‖ * t))) τ :=
    (analyticAt_const.mul (Real.analyticAt_sin.comp hlin)).neg
  have h2 : AnalyticAt ℝ (fun t => Real.cos (‖v‖ * t)) τ :=
    Real.analyticAt_cos.comp hlin
  exact (h1.smul analyticAt_const).add (h2.smul analyticAt_const)

private lemma tangent_greatCircle_global {X : Ambient → Ambient}
    (hAn : AnalyticOnNhd ℝ X roundSphere) {p v : Ambient}
    (hp : p ∈ roundSphere) (hpv : ⟪p, v⟫ = 0) (hv : v ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hloc : ∀ τ ∈ Ioo (-r) r, X (greatCircle p v τ) = greatCircleDeriv p v τ) :
    ∀ τ : ℝ, X (greatCircle p v τ) = greatCircleDeriv p v τ := by
  have hL : AnalyticOnNhd ℝ (fun τ => X (greatCircle p v τ)) univ := fun τ _ =>
    (hAn (greatCircle p v τ) (mem_sphere_greatCircle hp hpv hv τ)).comp
      (analytic_greatCircle p v τ (mem_univ τ))
  have hR : AnalyticOnNhd ℝ (greatCircleDeriv p v) univ := analytic_greatCircleDeriv p v
  have hev : (fun τ => X (greatCircle p v τ)) =ᶠ[𝓝 0] greatCircleDeriv p v := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r) r by constructor <;> linarith)] with τ hτ
    exact hloc τ hτ
  intro τ
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ (mem_univ 0) hev (mem_univ τ)

private lemma span_ortho_decomp {e₁ e₂ q : Ambient}
    (he₁ : e₁ ∈ roundSphere) (he₂ : e₂ ∈ roundSphere) (h12 : ⟪e₁, e₂⟫ = 0)
    (hqz : ⟪sphereJ e₁ e₂, q⟫ = 0) :
    q = ⟪q, e₁⟫ • e₁ + ⟪q, e₂⟫ • e₂ ∧
      ⟪q, e₁⟫ ^ 2 + ⟪q, e₂⟫ ^ 2 = ‖q‖ ^ 2 := by
  set e₃ := sphereJ e₁ e₂
  have h11 : ⟪e₁, e₁⟫ = 1 := inner_self_eq_one_of_mem_sphere he₁
  have h22 : ⟪e₂, e₂⟫ = 1 := inner_self_eq_one_of_mem_sphere he₂
  have h13 : ⟪e₁, e₃⟫ = 0 := inner_sphereJ_self_left e₁ e₂
  have h23 : ⟪e₂, e₃⟫ = 0 := by
    simp only [e₃, sphereJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, crossProduct, Fin.sum_univ_three]
    ring
  have h33 : ⟪e₃, e₃⟫ = 1 := by
    have hlag := lagrange_identity e₁ e₂
    have hn1 : ‖e₁‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using he₁
    have hn2 : ‖e₂‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using he₂
    rw [hn1, hn2, h12] at hlag
    rw [real_inner_self_eq_norm_sq]
    linarith
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm, h13]
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm, h23]
  let r : Ambient := q - (⟪q, e₁⟫ • e₁ + ⟪q, e₂⟫ • e₂)
  have hr1 : ⟪e₁, r⟫ = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h11, h12,
      real_inner_comm e₁ q]
    ring
  have hr2 : ⟪e₂, r⟫ = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h22, h21,
      real_inner_comm e₂ q]
    ring
  have hr3 : ⟪e₃, r⟫ = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, hqz, h31, h32]
    ring
  have hJ3r : sphereJ e₃ r = 0 := by
    simp [e₃, bac_cab_identity, hr1, hr2]
  have hlag := lagrange_identity e₃ r
  have h3_sq : ‖e₃‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h33
  rw [h3_sq, hr3, hJ3r] at hlag
  have hr0 : r = 0 := by simpa using hlag
  have hqeq : q = ⟪q, e₁⟫ • e₁ + ⟪q, e₂⟫ • e₂ := sub_eq_zero.mp hr0
  refine ⟨hqeq, ?_⟩
  conv_rhs => rw [hqeq]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, h11, h22, h12, h21]
  ring

private lemma exists_local_integralCurve {X : Ambient → Ambient}
    (hAn : AnalyticOnNhd ℝ X roundSphere)
    (hTan : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    {y₀ : Ambient} (hy₀ : y₀ ∈ roundSphere) :
    ∃ a > 0, ∃ δ : ℝ → Ambient, δ 0 = y₀ ∧
      (∀ t ∈ Ioo (-a) a, δ t ∈ roundSphere) ∧
      (∀ t ∈ Ioo (-a) a, HasDerivAt δ (X (δ t)) t) := by
  have hy₀_norm : ‖y₀‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hy₀
  have hCD_y₀ : ContDiffAt ℝ (1 : ℕ∞) X y₀ := (hAn y₀ hy₀).contDiffAt
  obtain ⟨u, hu_nhds, hCD_u⟩ := hCD_y₀.contDiffOn (m := (1 : ℕ∞)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hCD_X : ContDiffOn ℝ 1 X (ball y₀ r) := hCD_u.mono hr_sub
  let s : ℝ := min (1 / 4) (r / 4)
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  let s' : ℝ := min (1 / 3) (r / 3)
  have hs'_pos : 0 < s' := lt_min (by norm_num) (by positivity)
  have hss' : s < s' := by
    simp only [s, s']
    exact min_lt_min (by norm_num) (by linarith)
  have hclosed_sub : closedBall y₀ s ⊆ ball y₀ s' := fun x hx =>
    lt_of_le_of_lt hx hss'
  let normFun : Ambient → Ambient := fun x => (Real.sqrt (‖x‖ ^ 2))⁻¹ • x
  let Y : Ambient → Ambient := fun x =>
    X (normFun x) - ⟪normFun x, X (normFun x)⟫ • normFun x
  have hball_norm : ∀ x ∈ ball y₀ s', 2 / 3 ≤ ‖x‖ := by
    intro x hx
    have hx1 : ‖x - y₀‖ < 1 / 3 := lt_of_lt_of_le hx (min_le_left (1 / 3) (r / 3))
    have htri : ‖y₀‖ - ‖x‖ ≤ ‖y₀ - x‖ := norm_sub_norm_le y₀ x
    rw [norm_sub_rev, hy₀_norm] at htri
    linarith
  have hnormFun_eq : ∀ x : Ambient, x ≠ 0 → normFun x = ‖x‖⁻¹ • x := by
    intro x _
    simp [normFun]
  have hmaps : MapsTo normFun (ball y₀ s') (ball y₀ r) := by
    intro x hx
    have hx_norm : 2 / 3 ≤ ‖x‖ := hball_norm x hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    rw [mem_ball, dist_eq_norm, hnormFun_eq x hx_ne]
    have hdiff_norm : ‖x‖⁻¹ • x - y₀ = ‖x‖⁻¹ • (x - y₀) + (‖x‖⁻¹ - 1) • y₀ := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hdiff_norm]
    have hinv_le : ‖x‖⁻¹ ≤ 3 / 2 := by
      calc ‖x‖⁻¹ = ‖x‖⁻¹ * 1 := (mul_one _).symm
        _ ≤ ‖x‖⁻¹ * ((3 / 2 : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hx_pos.le)
        _ = 3 / 2 := by
          rw [← mul_assoc, mul_comm ‖x‖⁻¹ (3 / 2), mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
    have h1 : ‖‖x‖⁻¹ • (x - y₀)‖ ≤ 3 / 2 * ‖x - y₀‖ := by
      rw [norm_smul, norm_inv, norm_norm]
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
    have h2 : ‖(‖x‖⁻¹ - 1) • y₀‖ ≤ 3 / 2 * ‖x - y₀‖ := by
      rw [norm_smul, hy₀_norm, mul_one, Real.norm_eq_abs]
      have hinv_eq : ‖x‖⁻¹ - 1 = (1 - ‖x‖) / ‖x‖ := by field_simp [hx_pos.ne']
      rw [hinv_eq, abs_div, abs_of_pos hx_pos]
      have habs : |1 - ‖x‖| ≤ ‖x - y₀‖ := by
        rw [← hy₀_norm, abs_sub_comm]
        exact abs_norm_sub_norm_le x y₀
      calc |1 - ‖x‖| / ‖x‖ = |1 - ‖x‖| * ‖x‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖x - y₀‖ * (3 / 2) := mul_le_mul habs hinv_le (inv_nonneg.mpr hx_pos.le) (norm_nonneg _)
        _ = 3 / 2 * ‖x - y₀‖ := mul_comm _ _
    have hx_dist : ‖x - y₀‖ < s' := by simpa [dist_eq_norm] using hx
    have hlt_r3 : ‖x - y₀‖ < r / 3 :=
      lt_of_lt_of_le hx_dist (min_le_right (1 / 3) (r / 3))
    calc ‖‖x‖⁻¹ • (x - y₀) + (‖x‖⁻¹ - 1) • y₀‖
        ≤ ‖‖x‖⁻¹ • (x - y₀)‖ + ‖(‖x‖⁻¹ - 1) • y₀‖ := norm_add_le _ _
      _ ≤ 3 / 2 * ‖x - y₀‖ + 3 / 2 * ‖x - y₀‖ := add_le_add h1 h2
      _ = 3 * ‖x - y₀‖ := by ring
      _ < r := by linarith
  have hCD_normFun : ContDiffOn ℝ 1 normFun (ball y₀ s') := by
    intro x hx
    have hx_norm : 2 / 3 ≤ ‖x‖ := hball_norm x hx
    have hsq_pos : 0 < ‖x‖ ^ 2 := by nlinarith
    have hsq : ContDiffAt ℝ 1 (fun z : Ambient => ‖z‖ ^ 2) x :=
      ((contDiff_norm_sq ℝ).contDiffAt).of_le le_top
    have hsqrt : ContDiffAt ℝ 1 (fun z : Ambient => Real.sqrt (‖z‖ ^ 2)) x :=
      (Real.contDiffAt_sqrt hsq_pos.ne').comp x hsq
    have hinv : ContDiffAt ℝ 1 (fun z : Ambient => (Real.sqrt (‖z‖ ^ 2))⁻¹) x :=
      hsqrt.inv (Real.sqrt_pos.mpr hsq_pos).ne'
    exact (hinv.smul contDiffAt_id).contDiffWithinAt
  have hCD_Xcomp : ContDiffOn ℝ 1 (fun x => X (normFun x)) (ball y₀ s') :=
    hCD_X.comp hCD_normFun hmaps
  have hCD_Y : ContDiffOn ℝ 1 Y (ball y₀ s') :=
    hCD_Xcomp.sub ((hCD_normFun.inner ℝ hCD_Xcomp).smul hCD_normFun)
  have hCD_Y_cb : ContDiffOn ℝ 1 Y (closedBall y₀ s) := hCD_Y.mono hclosed_sub
  obtain ⟨K, hK⟩ := hCD_Y_cb.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall y₀ s) (isCompact_closedBall y₀ s)
  obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ s).bddAbove_image hCD_Y_cb.continuousOn.norm
  let L : ℝ := max 1 M
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let tMax : ℝ := min 1 (s / L)
  have htMax_pos : 0 < tMax := lt_min zero_lt_one (div_pos hs_pos hL_pos)
  have htMax_bound : L * tMax ≤ s := by
    calc L * tMax ≤ L * (s / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = s := mul_div_cancel₀ s hL_pos.ne'
  let tMin : ℝ := -tMax
  have ht0_mem : (0 : ℝ) ∈ Icc tMin tMax := ⟨neg_nonpos.mpr htMax_pos.le, htMax_pos.le⟩
  have hpic : IsPicardLindelof (fun _ x => Y x) ⟨0, ht0_mem⟩ y₀ ⟨s, hs_pos.le⟩ 0
      ⟨L, hL_pos.le⟩ K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _
      exact hK
    · intro x _
      exact continuousOn_const
    · intro _ _ x hx
      calc ‖Y x‖ ≤ M := hM ⟨x, hx, rfl⟩
        _ ≤ L := le_max_right _ _
    · change L * max (tMax - 0) (0 - tMin) ≤ s - 0
      simp only [sub_zero, zero_sub, tMin, neg_neg, max_self]
      exact htMax_bound
  obtain ⟨δ, hδ0, hδ_deriv⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hδ_cont : ContinuousAt δ 0 :=
    (hδ_deriv 0 ht0_mem).continuousWithinAt.continuousAt
      (Icc_mem_nhds (neg_lt_zero.mpr htMax_pos) htMax_pos)
  have hball_mem : δ ⁻¹' ball y₀ s ∈ 𝓝 (0 : ℝ) :=
    hδ_cont.preimage_mem_nhds (by simpa [hδ0] using ball_mem_nhds y₀ hs_pos)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hball_mem
  let a : ℝ := min tMax r₁
  have ha_pos : 0 < a := lt_min htMax_pos hr₁_pos
  have ha_sub : Ioo (-a) a ⊆ Ioo tMin tMax := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
     lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hδ_in_ball : ∀ t ∈ Ioo (-a) a, δ t ∈ ball y₀ s := by
    intro t ht
    apply hr₁_sub
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
           lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hδ_hasDeriv_Y : ∀ t ∈ Ioo (-a) a, HasDerivAt δ (Y (δ t)) t := by
    intro t ht
    have ht_Ioo := ha_sub ht
    exact (hδ_deriv t (Ioo_subset_Icc_self ht_Ioo)).hasDerivAt
      (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
  have hnorm_δ_deriv : ∀ t ∈ Ioo (-a) a, HasDerivAt (fun τ => ‖δ τ‖ ^ 2) 0 t := by
    intro t ht
    have hd := hasDerivAt_inner_real (hδ_hasDeriv_Y t ht) (hδ_hasDeriv_Y t ht)
    simp_rw [real_inner_self_eq_norm_sq] at hd
    convert hd using 1
    have hδt_s' : δ t ∈ ball y₀ s' := hclosed_sub (ball_subset_closedBall (hδ_in_ball t ht))
    have hnorm_ge : 2 / 3 ≤ ‖δ t‖ := hball_norm (δ t) hδt_s'
    have hne : δ t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    set u : Ambient := normFun (δ t)
    have hu_eq : u = ‖δ t‖⁻¹ • δ t := hnormFun_eq (δ t) hne
    have hu_self : ⟪u, u⟫ = 1 := by
      rw [hu_eq, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_pow]
    have hperp : ⟪δ t, Y (δ t)⟫ = 0 := by
      have hδ_eq : δ t = ‖δ t‖ • u := by
        rw [hu_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
      have hY_def : Y (δ t) = X u - ⟪u, X u⟫ • u := rfl
      rw [hY_def]
      nth_rw 1 [hδ_eq]
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_right, inner_smul_right,
        hu_self]
      ring
    have hperp' : ⟪Y (δ t), δ t⟫ = 0 := by rw [real_inner_comm, hperp]
    rw [hperp, hperp', add_zero]
  have hδ_S : ∀ t ∈ Ioo (-a) a, δ t ∈ roundSphere := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha_pos, ha_pos⟩
    have heq := const_of_hasDerivAt_zero_Ioo h0_mem ht hnorm_δ_deriv
    rw [hδ0, hy₀_norm, one_pow] at heq
    rw [roundSphere, mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (δ t)]
  refine ⟨a, ha_pos, δ, hδ0, hδ_S, ?_⟩
  intro t ht
  have hS_t := hδ_S t ht
  have hnorm1 : ‖δ t‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hS_t
  have hne : δ t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnormFun1 : normFun (δ t) = δ t := by
    rw [hnormFun_eq (δ t) hne, hnorm1, inv_one, one_smul]
  have hY_eq : Y (δ t) = X (δ t) := by
    simp only [Y, hnormFun1, hTan (δ t) hS_t, zero_smul, sub_zero]
  simpa [hY_eq] using hδ_hasDeriv_Y t ht

private lemma disproof_proof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, ⟨hAn, hTan⟩, ⟨γ, T, U, ⟨hT_pos, hper, ⟨s, t, hst⟩, hγ_sub, hγ_int⟩, hU_open, hγU, h_iso⟩, hCov⟩
  have hD : ∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0 := by
    rcases hCov with hD1 | hD2
    · exact hD1
    · exact covariant_of_covariant_J hAn hD2
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (X (γ τ)) τ := hγ_int
  have hex_nz : ∃ t₀ : ℝ, X (γ t₀) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hc : ∀ τ : ℝ, deriv γ τ = 0 := fun τ => (hγ_deriv τ).deriv.trans (hzero τ)
    exact hst (is_const_of_deriv_eq_zero (fun τ => (hγ_deriv τ).differentiableAt) hc s t)
  obtain ⟨t₀, hX_nz⟩ := hex_nz
  set x₀ : Ambient := γ t₀
  have hx₀ : x₀ ∈ roundSphere := hγ_sub ⟨t₀, rfl⟩
  set v₁ : Ambient := X x₀
  set c₁ : ℝ := ‖v₁‖
  have hc₁_pos : 0 < c₁ := norm_pos_iff.mpr hX_nz
  have hx₀v₁ : ⟪x₀, v₁⟫ = 0 := hTan x₀ hx₀
  set u₁ : Ambient := c₁⁻¹ • v₁
  have hu₁ : u₁ ∈ roundSphere := by
    rw [roundSphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hc₁_pos.ne'
  have hx₀u₁ : ⟪x₀, u₁⟫ = 0 := by simp [u₁, inner_smul_right, hx₀v₁]
  set z : Ambient := sphereJ x₀ u₁
  have hz : z ∈ roundSphere := by
    have hlag := lagrange_identity x₀ u₁
    have hn1 : ‖x₀‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hx₀
    have hn2 : ‖u₁‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hu₁
    rw [hn1, hn2, hx₀u₁] at hlag
    rw [roundSphere, mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg z]
  have hx₀z : ⟪x₀, z⟫ = 0 := inner_sphereJ_self_left x₀ u₁
  have hu₁z : ⟪u₁, z⟫ = 0 := by
    simp only [z, sphereJ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, crossProduct, Fin.sum_univ_three]
    ring
  have hv₁z : ⟪v₁, z⟫ = 0 := by
    have : v₁ = c₁ • u₁ := by simp [u₁, smul_smul, hc₁_pos.ne']
    rw [this, inner_smul_left, hu₁z, mul_zero]
  have hcontX : ContinuousAt X x₀ := (hAn x₀ hx₀).continuousAt
  have hev_nz : ∀ᶠ y in 𝓝 x₀, X y ≠ 0 := hcontX.eventually_ne hX_nz
  obtain ⟨δ₀, hδ₀_pos, hball_nz⟩ := Metric.eventually_nhds_iff_ball.mp hev_nz
  have htend : Tendsto (fun ε : ℝ => Real.cos ε • x₀ + Real.sin ε • z) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Continuous (fun ε : ℝ => Real.cos ε • x₀ + Real.sin ε • z) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have h0 := hc.tendsto 0
    simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (Real.pi / 2) :=
    Ioo_mem_nhdsGT (by positivity)
  have hev_ball : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Real.cos ε • x₀ + Real.sin ε • z) ∈ ball x₀ δ₀ :=
    htend.eventually (ball_mem_nhds x₀ hδ₀_pos)
  obtain ⟨ε, hε_Ioo, hy₀_ball⟩ := (hev_Ioo.and hev_ball).exists
  set y₀ : Ambient := Real.cos ε • x₀ + Real.sin ε • z
  have hy₀ : y₀ ∈ roundSphere := by
    rw [roundSphere, mem_sphere_zero_iff_norm]
    have hsq : ‖y₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 := inner_self_eq_one_of_mem_sphere hx₀
      have h2 := inner_self_eq_one_of_mem_sphere hz
      have h3 : ⟪z, x₀⟫ = 0 := by rw [real_inner_comm, hx₀z]
      simp only [y₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, h1, h2, hx₀z, h3]
      nlinarith [Real.sin_sq_add_cos_sq ε]
    nlinarith [norm_nonneg y₀]
  have hy₀_nz : X y₀ ≠ 0 := hball_nz y₀ hy₀_ball
  have hy₀z : ⟪y₀, z⟫ = Real.sin ε := by
    have hzn : ‖z‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hz
    simp [y₀, inner_add_left, inner_smul_left, hx₀z, hzn]
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε_Ioo.1 (by linarith [hε_Ioo.2, Real.pi_pos])
  obtain ⟨a, ha_pos, δ, hδ0, hδ_S, hδ_deriv⟩ := exists_local_integralCurve hAn hTan hy₀
  have hγ_gc : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), γ t = greatCircle x₀ v₁ (t - t₀) :=
    curve_eq_greatCircle hTan hD (show t₀ ∈ Ioo (t₀ - 1) (t₀ + 1) by constructor <;> linarith)
      (fun t _ => hγ_sub ⟨t, rfl⟩) (fun t _ => hγ_deriv t) hX_nz
  have hγ_loc : ∀ τ ∈ Ioo (-1 : ℝ) 1, X (greatCircle x₀ v₁ τ) = greatCircleDeriv x₀ v₁ τ := by
    intro τ hτ
    have ht_mem : t₀ + τ ∈ Ioo (t₀ - 1) (t₀ + 1) := by constructor <;> linarith [hτ.1, hτ.2]
    have hadd : HasDerivAt (fun s => t₀ + s) 1 τ := (hasDerivAt_id' τ).const_add t₀
    have h1 : HasDerivAt (fun s => γ (t₀ + s)) (X (γ (t₀ + τ))) τ :=
      ((hγ_deriv (t₀ + τ)).scomp τ hadd).congr_deriv (by simp)
    have heq : (fun s => γ (t₀ + s)) =ᶠ[𝓝 τ] greatCircle x₀ v₁ := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
      have hsm : t₀ + s ∈ Ioo (t₀ - 1) (t₀ + 1) := by constructor <;> linarith [hs.1, hs.2]
      simpa [add_sub_cancel_left] using hγ_gc (t₀ + s) hsm
    have h2 : HasDerivAt (fun s => γ (t₀ + s)) (greatCircleDeriv x₀ v₁ τ) τ :=
      (hasDerivAt_greatCircle x₀ v₁ hX_nz τ).congr_of_eventuallyEq heq
    have hgc_eq : γ (t₀ + τ) = greatCircle x₀ v₁ τ := by
      simpa [add_sub_cancel_left] using hγ_gc (t₀ + τ) ht_mem
    rw [← hgc_eq]
    exact h1.unique h2
  have hC1 : ∀ τ : ℝ, X (greatCircle x₀ v₁ τ) = greatCircleDeriv x₀ v₁ τ :=
    tangent_greatCircle_global hAn hx₀ hx₀v₁ hX_nz one_pos hγ_loc
  set v₂ : Ambient := X y₀
  set c₂ : ℝ := ‖v₂‖
  have hc₂_pos : 0 < c₂ := norm_pos_iff.mpr hy₀_nz
  have hy₀v₂ : ⟪y₀, v₂⟫ = 0 := hTan y₀ hy₀
  have hδ_gc : ∀ t ∈ Ioo (-a) a, δ t = greatCircle y₀ v₂ t := by
    have h := curve_eq_greatCircle hTan hD (show (0 : ℝ) ∈ Ioo (-a) a by constructor <;> linarith)
      hδ_S hδ_deriv (by simpa [hδ0] using hy₀_nz)
    intro t ht
    simpa [hδ0, sub_zero] using h t ht
  have hδ_loc : ∀ τ ∈ Ioo (-a) a, X (greatCircle y₀ v₂ τ) = greatCircleDeriv y₀ v₂ τ := by
    intro τ hτ
    have h1 : HasDerivAt δ (X (δ τ)) τ := hδ_deriv τ hτ
    have heq : δ =ᶠ[𝓝 τ] greatCircle y₀ v₂ := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
      exact hδ_gc s hs
    have h2 : HasDerivAt δ (greatCircleDeriv y₀ v₂ τ) τ :=
      (hasDerivAt_greatCircle y₀ v₂ hy₀_nz τ).congr_of_eventuallyEq heq
    rw [← hδ_gc τ hτ]
    exact h1.unique h2
  have hC2 : ∀ τ : ℝ, X (greatCircle y₀ v₂ τ) = greatCircleDeriv y₀ v₂ τ :=
    tangent_greatCircle_global hAn hy₀ hy₀v₂ hy₀_nz ha_pos hδ_loc
  let g : ℝ → ℝ := fun τ => ⟪greatCircle y₀ v₂ τ, z⟫
  have hg_cont : ContinuousOn g (Icc 0 (Real.pi / c₂)) :=
    ((analytic_greatCircle y₀ v₂).continuousOn.mono (subset_univ _)).inner continuousOn_const
  have hg0 : g 0 = Real.sin ε := by
    simp [g, greatCircle, hy₀z]
  have hgpi : g (Real.pi / c₂) = -Real.sin ε := by
    have : c₂ * (Real.pi / c₂) = Real.pi := mul_div_cancel₀ Real.pi hc₂_pos.ne'
    simp [g, greatCircle, c₂, this, hy₀z]
  have h0_mem : (0 : ℝ) ∈ Icc (g (Real.pi / c₂)) (g 0) := by
    rw [hg0, hgpi]; constructor <;> linarith
  have hpi_ge : 0 ≤ Real.pi / c₂ := div_nonneg Real.pi_pos.le hc₂_pos.le
  obtain ⟨τ₂, _, hτ₂⟩ := intermediate_value_Icc' hpi_ge hg_cont h0_mem
  set p : Ambient := greatCircle y₀ v₂ τ₂
  have hp : p ∈ roundSphere := mem_sphere_greatCircle hy₀ hy₀v₂ hy₀_nz τ₂
  have hpz : ⟪z, p⟫ = 0 := by rw [real_inner_comm]; exact hτ₂
  obtain ⟨hp_decomp, hp_sq⟩ := span_ortho_decomp hx₀ hu₁ hx₀u₁ hpz
  have hnormp : ‖p‖ = 1 := by simpa [roundSphere, mem_sphere_zero_iff_norm] using hp
  rw [hnormp, one_pow] at hp_sq
  let wℂ : ℂ := ⟨⟪p, x₀⟫, ⟪p, u₁⟫⟩
  have hwℂ_sq : ‖wℂ‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [wℂ, sq] using hp_sq
  have hwℂ_norm : ‖wℂ‖ = 1 := by nlinarith [norm_nonneg wℂ]
  have hwℂ_ne : wℂ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwℂ_norm; norm_num at hwℂ_norm
  set τ₁ : ℝ := Complex.arg wℂ / c₁
  have hc₁τ₁ : c₁ * τ₁ = Complex.arg wℂ := mul_div_cancel₀ _ hc₁_pos.ne'
  have hcos : Real.cos (c₁ * τ₁) = ⟪p, x₀⟫ := by
    rw [hc₁τ₁, Complex.cos_arg hwℂ_ne, hwℂ_norm, div_one]
  have hsin : Real.sin (c₁ * τ₁) = ⟪p, u₁⟫ := by
    rw [hc₁τ₁, Complex.sin_arg, hwℂ_norm, div_one]
  have hp_eq1 : greatCircle x₀ v₁ τ₁ = p := by
    have hv₁_eq : (Real.sin (c₁ * τ₁) / c₁) • v₁ = Real.sin (c₁ * τ₁) • u₁ := by
      simp only [u₁, smul_smul, div_eq_mul_inv]
    change Real.cos (c₁ * τ₁) • x₀ + (Real.sin (c₁ * τ₁) / c₁) • v₁ = p
    rw [hv₁_eq, hcos, hsin, ← hp_decomp]
  have hXp_perp : ⟪X p, z⟫ = 0 := by
    rw [← hp_eq1, hC1 τ₁]
    simp [greatCircleDeriv, inner_add_left, inner_smul_left, hx₀z, hv₁z]
  have hXp_nz : ⟪X p, z⟫ ≠ 0 := by
    have h2 : X p = greatCircleDeriv y₀ v₂ τ₂ := hC2 τ₂
    set u₂ : Ambient := c₂⁻¹ • v₂
    have hv₂_eq : v₂ = c₂ • u₂ := by
      simp only [u₂, smul_smul, mul_inv_cancel₀ hc₂_pos.ne', one_smul]
    have hcos2_sin2 : Real.cos (c₂ * τ₂) * ⟪y₀, z⟫ + Real.sin (c₂ * τ₂) * ⟪u₂, z⟫ = 0 := by
      have hp_eq : p = Real.cos (c₂ * τ₂) • y₀ + Real.sin (c₂ * τ₂) • u₂ := by
        change Real.cos (c₂ * τ₂) • y₀ + (Real.sin (c₂ * τ₂) / c₂) • v₂ = _
        rw [hv₂_eq, smul_smul, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hc₂_pos.ne', mul_one]
      have hgτ₂ : ⟪p, z⟫ = 0 := hτ₂
      rw [hp_eq, inner_add_left, inner_smul_left, inner_smul_left,
        starRingEnd_apply, star_trivial] at hgτ₂
      exact hgτ₂
    have hderiv_z : ⟪X p, z⟫ =
        c₂ * (-Real.sin (c₂ * τ₂) * ⟪y₀, z⟫ + Real.cos (c₂ * τ₂) * ⟪u₂, z⟫) := by
      rw [h2]
      dsimp only [greatCircleDeriv]
      change ⟪(-(c₂ * Real.sin (c₂ * τ₂))) • y₀ + Real.cos (c₂ * τ₂) • v₂, z⟫ = _
      rw [hv₂_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
      ring
    intro h0
    rw [h0] at hderiv_z
    have hneg : -Real.sin (c₂ * τ₂) * ⟪y₀, z⟫ + Real.cos (c₂ * τ₂) * ⟪u₂, z⟫ = 0 := by
      rcases mul_eq_zero.mp hderiv_z.symm with hc | hh
      · linarith
      · exact hh
    have hsumsq : ⟪y₀, z⟫ ^ 2 + ⟪u₂, z⟫ ^ 2 = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (c₂ * τ₂)
      calc ⟪y₀, z⟫ ^ 2 + ⟪u₂, z⟫ ^ 2
          = (⟪y₀, z⟫ ^ 2 + ⟪u₂, z⟫ ^ 2) *
              (Real.sin (c₂ * τ₂) ^ 2 + Real.cos (c₂ * τ₂) ^ 2) := by rw [hsc, mul_one]
        _ = (Real.cos (c₂ * τ₂) * ⟪y₀, z⟫ + Real.sin (c₂ * τ₂) * ⟪u₂, z⟫) ^ 2 +
              (-Real.sin (c₂ * τ₂) * ⟪y₀, z⟫ + Real.cos (c₂ * τ₂) * ⟪u₂, z⟫) ^ 2 := by ring
        _ = 0 := by rw [hcos2_sin2, hneg]; ring
    nlinarith [sq_pos_of_pos hsin_pos, sq_nonneg ⟪u₂, z⟫, hy₀z]
  exact hXp_nz hXp_perp

end OMA.Proof_mo_292986

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) :=
  OMA.Proof_mo_292986.disproof_proof
