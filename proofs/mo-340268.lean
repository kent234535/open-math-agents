import OMAStatements.S_mo_340268
import Mathlib

noncomputable section

namespace OMA.P_mo_340268

open scoped BigOperators Topology
open MeasureTheory Metric Set Filter

section IsotopyToNullhomotopy

private def fFun (m : ℕ) (x : OMA.S_mo_340268.B m) : OMA.S_mo_340268.C m :=
  ⟨(x.1, Real.sqrt (1 - OMA.S_mo_340268.q m x.1)), by
    have hx : 0 ≤ 1 - OMA.S_mo_340268.q m x.1 := sub_nonneg.mpr x.2
    rw [Real.sq_sqrt hx]
    ring⟩

private def gFun (m : ℕ) (x : OMA.S_mo_340268.B m) : OMA.S_mo_340268.C m :=
  ⟨(x.1, -Real.sqrt (1 - OMA.S_mo_340268.q m x.1)), by
    have hx : 0 ≤ 1 - OMA.S_mo_340268.q m x.1 := sub_nonneg.mpr x.2
    rw [neg_sq, Real.sq_sqrt hx]
    ring⟩

private lemma continuous_q (m : ℕ) : Continuous (OMA.S_mo_340268.q m) := by
  unfold OMA.S_mo_340268.q
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_apply i).pow 2

private lemma continuous_fFun (m : ℕ) : Continuous (fFun m) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_subtype_val.prodMk ?_
  exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_q m).comp continuous_subtype_val))

private lemma continuous_gFun (m : ℕ) : Continuous (gFun m) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_subtype_val.prodMk ?_
  exact (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_q m).comp continuous_subtype_val))).neg

private lemma injective_fFun (m : ℕ) : Function.Injective (fFun m) := by
  intro x y h
  ext1
  have h1 := congrArg (fun z : OMA.S_mo_340268.C m => z.1.1) h
  simpa [fFun] using h1

private lemma injective_gFun (m : ℕ) : Function.Injective (gFun m) := by
  intro x y h
  ext1
  have h1 := congrArg (fun z : OMA.S_mo_340268.C m => z.1.1) h
  simpa [gFun] using h1

private lemma q_nonneg (m : ℕ) (x : Fin (m + 1) → ℝ) : 0 ≤ OMA.S_mo_340268.q m x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma toB_proof (m : ℕ) (p : OMA.S_mo_340268.C m) : OMA.S_mo_340268.q m p.1.1 ≤ 1 := by
  have hp := p.2
  linarith [sq_nonneg p.1.2]

private def toB (m : ℕ) (p : OMA.S_mo_340268.C m) : OMA.S_mo_340268.B m :=
  ⟨p.1.1, toB_proof m p⟩

private lemma continuous_toB (m : ℕ) : Continuous (toB m) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

private lemma fFun_toB_of_nonneg (m : ℕ) (p : OMA.S_mo_340268.C m) (hp : 0 ≤ p.1.2) :
    fFun m (toB m p) = p := by
  ext1
  refine Prod.ext rfl ?_
  dsimp [fFun, toB]
  have hq : 1 - OMA.S_mo_340268.q m p.1.1 = p.1.2 ^ 2 := by
    have h := p.2
    linarith
  rw [hq, Real.sqrt_sq hp]

private def stereo (m : ℕ) (p : OMA.S_mo_340268.C m) : Fin (m + 1) → ℝ :=
  (1 / (1 - p.1.2)) • p.1.1

private lemma continuous_stereo_on (m : ℕ) :
    ContinuousOn (stereo m) {p : OMA.S_mo_340268.C m | p.1.2 < 1} := by
  have hc1 : Continuous (fun p : OMA.S_mo_340268.C m => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hc2 : Continuous (fun p : OMA.S_mo_340268.C m => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hden : ContinuousOn (fun p : OMA.S_mo_340268.C m => (1 : ℝ) / (1 - p.1.2))
      {p : OMA.S_mo_340268.C m | p.1.2 < 1} :=
    continuousOn_const.div (continuous_const.sub hc2).continuousOn fun p hp =>
      sub_ne_zero.mpr (ne_of_gt hp)
  exact hden.smul hc1.continuousOn

private def stereoInv (m : ℕ) (y : Fin (m + 1) → ℝ) : OMA.S_mo_340268.C m :=
  ⟨((2 / (OMA.S_mo_340268.q m y + 1)) • y, (OMA.S_mo_340268.q m y - 1) / (OMA.S_mo_340268.q m y + 1)), by
    have hq0 : 0 ≤ OMA.S_mo_340268.q m y := q_nonneg m y
    have hden : OMA.S_mo_340268.q m y + 1 ≠ 0 := by linarith
    have hq_smul : OMA.S_mo_340268.q m ((2 / (OMA.S_mo_340268.q m y + 1)) • y) =
        (2 / (OMA.S_mo_340268.q m y + 1)) ^ 2 * OMA.S_mo_340268.q m y := by
      simp only [OMA.S_mo_340268.q, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hq_smul]
    field_simp
    ring⟩

private lemma continuous_stereoInv (m : ℕ) : Continuous (stereoInv m) := by
  refine Continuous.subtype_mk ?_ _
  have hq : Continuous (OMA.S_mo_340268.q m) := continuous_q m
  have hne : ∀ y : Fin (m + 1) → ℝ, OMA.S_mo_340268.q m y + 1 ≠ 0 := fun y => by
    linarith [q_nonneg m y]
  have h1 : Continuous (fun y : Fin (m + 1) → ℝ => (2 : ℝ) / (OMA.S_mo_340268.q m y + 1)) :=
    continuous_const.div (hq.add continuous_const) hne
  have h2 : Continuous (fun y : Fin (m + 1) → ℝ => (OMA.S_mo_340268.q m y - 1) / (OMA.S_mo_340268.q m y + 1)) :=
    (hq.sub continuous_const).div (hq.add continuous_const) hne
  exact (h1.smul continuous_id).prodMk h2

private lemma stereoInv_stereo (m : ℕ) (p : OMA.S_mo_340268.C m) (hp : p.1.2 < 1) :
    stereoInv m (stereo m p) = p := by
  ext1
  have h1z : 1 - p.1.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  have hq : OMA.S_mo_340268.q m (stereo m p) = (1 + p.1.2) / (1 - p.1.2) := by
    have hp2 : OMA.S_mo_340268.q m p.1.1 = (1 - p.1.2) * (1 + p.1.2) := by
      have h := p.2
      linarith
    simp only [stereo, OMA.S_mo_340268.q, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change (1 / (1 - p.1.2)) ^ 2 * OMA.S_mo_340268.q m p.1.1 = (1 + p.1.2) / (1 - p.1.2)
    rw [hp2]
    field_simp
  have hden : OMA.S_mo_340268.q m (stereo m p) + 1 ≠ 0 := by
    linarith [q_nonneg m (stereo m p)]
  refine Prod.ext ?_ ?_
  · ext i
    dsimp [stereoInv, stereo]
    change 2 / (OMA.S_mo_340268.q m (stereo m p) + 1) * (1 / (1 - p.1.2) * p.1.1 i) = p.1.1 i
    rw [hq]
    field_simp
    ring
  · dsimp [stereoInv]
    rw [hq]
    field_simp
    ring

private lemma continuous_glue_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s₁ s₂ : Set α} (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂) (_hcov : s₁ ∪ s₂ = Set.univ)
    {φ₁ φ₂ : α → β} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (heq : ∀ a ∈ s₁ ∩ s₂, φ₁ a = φ₂ a) (p : α → Prop) [DecidablePred p]
    (hp₁ : ∀ a, p a → a ∈ s₁) (hp₂ : ∀ a, ¬ p a → a ∈ s₂) :
    Continuous (fun a => if p a then φ₁ a else φ₂ a) := by
  rw [continuous_iff_isClosed]
  intro F hF
  have hpre : (fun a => if p a then φ₁ a else φ₂ a) ⁻¹' F =
      (s₁ ∩ φ₁ ⁻¹' F) ∪ (s₂ ∩ φ₂ ⁻¹' F) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro ha
      by_cases hpa : p a
      · rw [if_pos hpa] at ha
        exact Or.inl ⟨hp₁ a hpa, ha⟩
      · rw [if_neg hpa] at ha
        exact Or.inr ⟨hp₂ a hpa, ha⟩
    · rintro (⟨ha1, haF⟩ | ⟨ha2, haF⟩)
      · by_cases hpa : p a
        · simpa [hpa] using haF
        · have : a ∈ s₁ ∩ s₂ := ⟨ha1, hp₂ a hpa⟩
          rw [if_neg hpa, ← heq a this]
          exact haF
      · by_cases hpa : p a
        · have : a ∈ s₁ ∩ s₂ := ⟨hp₁ a hpa, ha2⟩
          rw [if_pos hpa, heq a this]
          exact haF
        · simpa [hpa] using haF
  rw [hpre]
  exact (hs₁.inter (hF.preimage hφ₁)).union (hs₂.inter (hF.preimage hφ₂))

private def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), by constructor <;> simp⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma nullhomotopy_of_isotopy (m : ℕ) (H : ℝ → OMA.S_mo_340268.B m → OMA.S_mo_340268.C m)
    (hHc : Continuous (Function.uncurry H))
    (hH0 : ∀ x, H 0 x = fFun m x)
    (hHr : Set.range (H 1) = Set.range (gFun m))
    (hHb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, OMA.S_mo_340268.q m x.val = 1 → H t x = fFun m x) :
    ∃ (J : unitInterval × OMA.S_mo_340268.C m → OMA.S_mo_340268.C m) (c₀ : OMA.S_mo_340268.C m),
      Continuous J ∧ (∀ p, J (0, p) = p) ∧ (∀ p, J (1, p) = c₀) := by
  let K : unitInterval × OMA.S_mo_340268.C m → OMA.S_mo_340268.C m :=
    fun u => if 0 ≤ u.2.1.2 then H u.1.1 (toB m u.2) else u.2
  have hKc : Continuous K := by
    refine continuous_glue_closed (s₁ := {u : unitInterval × OMA.S_mo_340268.C m | 0 ≤ u.2.1.2})
      (s₂ := {u : unitInterval × OMA.S_mo_340268.C m | u.2.1.2 ≤ 0}) ?_ ?_ ?_ ?_ ?_ ?_
      (fun u => 0 ≤ u.2.1.2) (fun _ h => h) (fun _ h => le_of_not_ge h)
    · exact isClosed_le continuous_const (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    · exact isClosed_le (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    · ext u; simp [le_total]
    · exact hHc.comp ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_toB m).comp continuous_snd))
    · exact continuous_snd
    · intro u ⟨h1, h2⟩
      have hz : u.2.1.2 = 0 := le_antisymm h2 h1
      have hq : OMA.S_mo_340268.q m (toB m u.2).val = 1 := by
        have h := u.2.2
        dsimp [toB]
        rw [hz] at h
        linarith
      rw [hHb u.1.1 u.1.2 (toB m u.2) hq, fFun_toB_of_nonneg m u.2 h1]
  have hK0 : ∀ p, K (0, p) = p := by
    intro p
    dsimp [K]
    split_ifs with hp
    · rw [hH0, fFun_toB_of_nonneg m p hp]
    · rfl
  have hK1_le : ∀ p, (K (1, p)).1.2 ≤ 0 := by
    intro p
    dsimp [K]
    split_ifs with hp
    · have hmem : H 1 (toB m p) ∈ Set.range (gFun m) := by
        rw [← hHr]
        exact ⟨toB m p, rfl⟩
      rcases hmem with ⟨y, hy⟩
      rw [← hy]
      dsimp [gFun]
      linarith [Real.sqrt_nonneg (1 - OMA.S_mo_340268.q m y.1)]
    · linarith
  have h_st_cont : Continuous (fun p : OMA.S_mo_340268.C m => stereo m (K (1, p))) := by
    have hK1_cont : Continuous (fun p : OMA.S_mo_340268.C m => K (1, p)) :=
      hKc.comp (continuous_const.prodMk continuous_id)
    have hsub : Set.MapsTo (fun p => K (1, p)) Set.univ {p : OMA.S_mo_340268.C m | p.1.2 < 1} := by
      intro p _
      show (K (1, p)).1.2 < 1
      linarith [hK1_le p]
    exact continuousOn_univ.mp ((continuous_stereo_on m).comp hK1_cont.continuousOn hsub)
  let φ₁ : unitInterval × OMA.S_mo_340268.C m → OMA.S_mo_340268.C m :=
    fun u => K (clampUnit (2 * (u.1 : ℝ)), u.2)
  let φ₂ : unitInterval × OMA.S_mo_340268.C m → OMA.S_mo_340268.C m :=
    fun u => stereoInv m ((2 - 2 * (u.1 : ℝ)) • stereo m (K (1, u.2)))
  have hφ₁ : Continuous φ₁ :=
    hKc.comp ((continuous_clampUnit.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  have hφ₂ : Continuous φ₂ :=
    (continuous_stereoInv m).comp ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul (h_st_cont.comp continuous_snd))
  let J : unitInterval × OMA.S_mo_340268.C m → OMA.S_mo_340268.C m :=
    fun u => if (u.1 : ℝ) ≤ 1 / 2 then φ₁ u else φ₂ u
  refine ⟨J, stereoInv m 0, ?_, ?_, ?_⟩
  · refine continuous_glue_closed (s₁ := {u : unitInterval × OMA.S_mo_340268.C m | (u.1 : ℝ) ≤ 1 / 2})
      (s₂ := {u : unitInterval × OMA.S_mo_340268.C m | 1 / 2 ≤ (u.1 : ℝ)}) ?_ ?_ ?_ hφ₁ hφ₂ ?_
      (fun u => (u.1 : ℝ) ≤ 1 / 2) (fun _ h => h) (fun _ h => le_of_not_ge h)
    · exact isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    · ext u; simp [le_total]
    · intro u ⟨h1, h2⟩
      have hu : (u.1 : ℝ) = 1 / 2 := le_antisymm h1 h2
      dsimp [φ₁, φ₂]
      have hc : clampUnit (2 * (u.1 : ℝ)) = 1 := by
        ext1
        dsimp [clampUnit]
        rw [hu]
        norm_num
      rw [hc]
      have h2u : 2 - 2 * (u.1 : ℝ) = 1 := by linarith
      rw [h2u, one_smul, stereoInv_stereo]
      linarith [hK1_le u.2]
  · intro p
    dsimp [J, φ₁]
    rw [if_pos (by norm_num)]
    have hc : clampUnit (2 * (0 : ℝ)) = 0 := by
      ext1; dsimp [clampUnit]; norm_num
    change K (clampUnit (2 * (0 : ℝ)), p) = p
    rw [hc, hK0]
  · intro p
    dsimp [J, φ₂]
    rw [if_neg (by norm_num)]
    norm_num

end IsotopyToNullhomotopy

section SphereTransfer

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 2))

private def toE (m : ℕ) (p : (Fin (m + 1) → ℝ) × ℝ) : E m :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (Fin.snoc p.1 p.2)

private def fromE (m : ℕ) (v : E m) : (Fin (m + 1) → ℝ) × ℝ :=
  (Fin.init (EuclideanSpace.equiv (Fin (m + 2)) ℝ v),
    EuclideanSpace.equiv (Fin (m + 2)) ℝ v (Fin.last (m + 1)))

private lemma continuous_toE (m : ℕ) : Continuous (toE m) := by
  refine (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ ?_ i
  · simpa [Fin.snoc_last] using continuous_snd
  · intro j
    have hcont : Continuous (fun p : (Fin (m + 1) → ℝ) × ℝ => p.1 j) :=
      (continuous_apply j).comp continuous_fst
    simpa [Fin.snoc_castSucc] using hcont

private lemma continuous_fromE (m : ℕ) : Continuous (fromE m) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j => ?_
    show Continuous (fun v : E m => (EuclideanSpace.equiv (Fin (m + 2)) ℝ v) j.castSucc)
    exact (continuous_apply j.castSucc).comp ((EuclideanSpace.equiv (Fin (m + 2)) ℝ).continuous)
  · exact (continuous_apply (Fin.last (m + 1))).comp ((EuclideanSpace.equiv (Fin (m + 2)) ℝ).continuous)

private lemma fromE_toE (m : ℕ) (p : (Fin (m + 1) → ℝ) × ℝ) : fromE m (toE m p) = p := by
  dsimp [fromE, toE]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · ext j
    simp [Fin.init, Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

private lemma toE_fromE (m : ℕ) (v : E m) : toE m (fromE m v) = v := by
  dsimp [toE, fromE]
  apply (EuclideanSpace.equiv (Fin (m + 2)) ℝ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_castSucc, Fin.init]

private lemma norm_sq_toE (m : ℕ) (p : (Fin (m + 1) → ℝ) × ℝ) :
    ‖toE m p‖ ^ 2 = OMA.S_mo_340268.q m p.1 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, toE, EuclideanSpace.equiv]
  change ∑ i : Fin (m + 2), Fin.snoc p.1 p.2 i ^ 2 = OMA.S_mo_340268.q m p.1 + p.2 ^ 2
  rw [Fin.sum_univ_castSucc]
  simp [OMA.S_mo_340268.q, Fin.snoc_castSucc, Fin.snoc_last]

private def sphereEquivC (m : ℕ) : OMA.S_mo_340268.C m ≃ₜ Metric.sphere (0 : E m) 1 where
  toFun p := ⟨toE m p.1, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖toE m p.1‖ ^ 2 = 1 := by rw [norm_sq_toE, p.2]
    nlinarith [norm_nonneg (toE m p.1)]⟩
  invFun v := ⟨fromE m v.1, by
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq : ‖toE m (fromE m v.1)‖ ^ 2 = 1 := by rw [toE_fromE, hv, one_pow]
    rwa [norm_sq_toE] at hsq⟩
  left_inv p := by ext1; exact fromE_toE m p.1
  right_inv v := by ext1; exact toE_fromE m v.1
  continuous_toFun := Continuous.subtype_mk ((continuous_toE m).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk ((continuous_fromE m).comp continuous_subtype_val) _

end SphereTransfer

section MilnorNoNullhomotopy

open Classical

private def retractionOfNull {m : ℕ}
    (H₀ : unitInterval × Metric.sphere (0 : E m) 1 → Metric.sphere (0 : E m) 1)
    (c₀ : Metric.sphere (0 : E m) 1)
    (x : Metric.closedBall (0 : E m) 1) : E m :=
  if hx : x.1 = 0 then c₀.1 else
    (H₀ (⟨1 - ‖x.1‖, by
        have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        exact ⟨sub_nonneg.mpr hx1, by linarith [norm_nonneg x.1]⟩⟩,
      ⟨(‖x.1‖⁻¹) • x.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩)).1

private lemma retractionOfNull_norm {m : ℕ}
    (H₀ : unitInterval × Metric.sphere (0 : E m) 1 → Metric.sphere (0 : E m) 1)
    (c₀ : Metric.sphere (0 : E m) 1) (x : Metric.closedBall (0 : E m) 1) :
    ‖retractionOfNull H₀ c₀ x‖ = 1 := by
  dsimp [retractionOfNull]
  split_ifs with hx
  · exact mem_sphere_zero_iff_norm.mp c₀.2
  · exact mem_sphere_zero_iff_norm.mp (H₀ _).2

private lemma retractionOfNull_sphere {m : ℕ}
    (H₀ : unitInterval × Metric.sphere (0 : E m) 1 → Metric.sphere (0 : E m) 1)
    (c₀ : Metric.sphere (0 : E m) 1) (hH0 : ∀ u, H₀ (0, u) = u)
    (x : Metric.closedBall (0 : E m) 1) (hx1 : ‖x.1‖ = 1) :
    retractionOfNull H₀ c₀ x = x.1 := by
  have hx0 : x.1 ≠ 0 := by intro h; rw [h, norm_zero] at hx1; norm_num at hx1
  dsimp [retractionOfNull]
  rw [dif_neg hx0]
  have h0 : (⟨1 - ‖x.1‖, by
      have h' : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      exact ⟨sub_nonneg.mpr h', by linarith [norm_nonneg x.1]⟩⟩ : unitInterval) = 0 := by
    ext1; simp [hx1]
  have hu : (⟨(‖x.1‖⁻¹) • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩ : Metric.sphere (0 : E m) 1) =
      ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩ := by
    ext1; simp [hx1]
  rw [h0, hu, hH0]

private lemma continuous_retractionOfNull {m : ℕ}
    (H₀ : unitInterval × Metric.sphere (0 : E m) 1 → Metric.sphere (0 : E m) 1)
    (c₀ : Metric.sphere (0 : E m) 1)
    (hHc : Continuous H₀) (hH1 : ∀ u, H₀ (1, u) = c₀) :
    Continuous (retractionOfNull H₀ c₀) := by
  let S := Metric.sphere (0 : E m) 1
  let Ball := Metric.closedBall (0 : E m) 1
  have hS_compact : IsCompact (Set.univ : Set S) := isCompact_univ
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hU : (Subtype.val ⁻¹' Metric.ball c₀.1 ε : Set S) ∈ 𝓝 c₀ :=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds c₀.1 hε)
    have hcover : ∀ u : S, ∃ (δu : ℝ) (Vu : Set S),
        0 < δu ∧ IsOpen Vu ∧ u ∈ Vu ∧
        ∀ (t : unitInterval) (v : S), 1 - δu < (t : ℝ) → v ∈ Vu →
          dist (H₀ (t, v)).1 c₀.1 < ε := by
      intro u
      have hHu : H₀ ⁻¹' (Subtype.val ⁻¹' Metric.ball c₀.1 ε) ∈ 𝓝 ((1 : unitInterval), u) := by
        refine hHc.continuousAt.preimage_mem_nhds ?_
        simpa [hH1 u] using hU
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hHu
      rcases hHu with ⟨A, hA, B, hB, hAB⟩
      rcases Metric.mem_nhds_iff.mp hA with ⟨δu, hδu, hAδ⟩
      refine ⟨δu, interior B, hδu, isOpen_interior, mem_interior_iff_mem_nhds.mpr hB, ?_⟩
      intro t v ht hv
      have htA : t ∈ A := by
        refine hAδ ?_
        change |t.1 - 1| < δu
        have ht1 : t.1 ≤ 1 := t.2.2
        rw [abs_of_nonpos (sub_nonpos.mpr ht1)]
        linarith
      exact hAB ⟨htA, interior_subset hv⟩
    choose δu Vu hδu_pos hVu_open hVu_mem hVu_prop using hcover
    rcases hS_compact.elim_finite_subcover Vu hVu_open (fun u _ => Set.mem_iUnion.mpr ⟨u, hVu_mem u⟩) with
      ⟨T, hTcov⟩
    have hTne : T.Nonempty := by
      have hc0 : c₀ ∈ ⋃ u ∈ T, Vu u := hTcov (Set.mem_univ c₀)
      rcases Set.mem_iUnion.mp hc0 with ⟨u, hu⟩
      rcases Set.mem_iUnion.mp hu with ⟨huT, _⟩
      exact ⟨u, huT⟩
    let δ := T.inf' hTne δu
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hTne).mpr fun u _ => hδu_pos u
    have hRx : retractionOfNull H₀ c₀ x = c₀.1 := dif_pos hx
    refine ⟨δ, hδ_pos, ?_⟩
    intro y hy
    have hy_norm : ‖y.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
    rw [hRx]
    by_cases hy0 : y.1 = 0
    · have hRy : retractionOfNull H₀ c₀ y = c₀.1 := dif_pos hy0
      rw [hRy, dist_self]
      exact hε
    · have hRy : retractionOfNull H₀ c₀ y = (H₀ (⟨1 - ‖y.1‖, by
          have hy1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
          exact ⟨sub_nonneg.mpr hy1, by linarith [norm_nonneg y.1]⟩⟩,
        ⟨(‖y.1‖⁻¹) • y.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩)).1 := dif_neg hy0
      rw [hRy]
      let v₀ : S := ⟨(‖y.1‖⁻¹) • y.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
      have hv0_mem : v₀ ∈ ⋃ u ∈ T, Vu u := hTcov (Set.mem_univ v₀)
      rcases Set.mem_iUnion.mp hv0_mem with ⟨u, hu⟩
      rcases Set.mem_iUnion.mp hu with ⟨huT, hv₀⟩
      have hδu_le : δ ≤ δu u := Finset.inf'_le δu huT
      refine hVu_prop u _ v₀ ?_ hv₀
      change 1 - δu u < 1 - ‖y.1‖
      linarith
  · let u_val : Ball → E m := fun y => if y.1 = 0 then c₀.1 else (‖y.1‖⁻¹) • y.1
    have hu_mem : ∀ y : Ball, u_val y ∈ S := by
      intro y
      rw [mem_sphere_zero_iff_norm]
      dsimp [u_val]
      split_ifs with hy
      · exact mem_sphere_zero_iff_norm.mp c₀.2
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    let u_map : Ball → S := fun y => ⟨u_val y, hu_mem y⟩
    let n_map : Ball → unitInterval := fun y => clampUnit (1 - ‖y.1‖)
    have hn_cont : Continuous n_map :=
      continuous_clampUnit.comp (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
    have hu_val_cont : ContinuousAt u_val x := by
      have hbase : ContinuousAt (fun y : Ball => (‖y.1‖⁻¹) • y.1) x :=
        ((continuous_norm.comp continuous_subtype_val).continuousAt.inv₀
          (norm_ne_zero_iff.mpr hx)).smul continuous_subtype_val.continuousAt
      refine hbase.congr ?_
      have hnhds : {y : Ball | y.1 ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage continuous_subtype_val).mem_nhds hx
      filter_upwards [hnhds] with y hy
      exact (if_neg hy).symm
    have hu_map_cont : ContinuousAt u_map x := by
      rw [ContinuousAt, tendsto_subtype_rng]
      exact hu_val_cont
    have hfull : ContinuousAt (fun y : Ball => (H₀ (n_map y, u_map y)).1) x :=
      continuous_subtype_val.continuousAt.comp
        (hHc.continuousAt.comp (hn_cont.continuousAt.prodMk hu_map_cont))
    refine hfull.congr ?_
    have hnhds : {y : Ball | y.1 ≠ 0} ∈ 𝓝 x :=
      (isOpen_ne.preimage continuous_subtype_val).mem_nhds hx
    filter_upwards [hnhds] with y hy
    have hn_eq : n_map y = ⟨1 - ‖y.1‖, by
        have hy1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
        exact ⟨sub_nonneg.mpr hy1, by linarith [norm_nonneg y.1]⟩⟩ := by
      ext1
      have hy1 : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
      have hy0 : 0 ≤ ‖y.1‖ := norm_nonneg y.1
      dsimp [n_map, clampUnit]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hu_eq : u_map y = ⟨(‖y.1‖⁻¹) • y.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ := by
      ext1; dsimp [u_map, u_val]; rw [if_neg hy]
    change (H₀ (n_map y, u_map y)).1 = retractionOfNull H₀ c₀ y
    dsimp [retractionOfNull]
    rw [dif_neg hy, hn_eq, hu_eq]

private def smoothSubalg (m : ℕ) : Subalgebra ℝ C(Metric.closedBall (0 : E m) 1, ℝ) :=
  { carrier := {φ : C(Metric.closedBall (0 : E m) 1, ℝ) |
      ∃ ψ : E m → ℝ, ContDiff ℝ ⊤ ψ ∧ ∀ x : Metric.closedBall (0 : E m) 1, φ x = ψ x.1}
    mul_mem' := by
      rintro φ₁ φ₂ ⟨ψ₁, h₁, he₁⟩ ⟨ψ₂, h₂, he₂⟩
      exact ⟨fun z => ψ₁ z * ψ₂ z, h₁.mul h₂, fun x => by simp [he₁ x, he₂ x]⟩
    add_mem' := by
      rintro φ₁ φ₂ ⟨ψ₁, h₁, he₁⟩ ⟨ψ₂, h₂, he₂⟩
      exact ⟨fun z => ψ₁ z + ψ₂ z, h₁.add h₂, fun x => by simp [he₁ x, he₂ x]⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩ }

private lemma exists_smooth_no_fixed_point {m : ℕ}
    (R₀ : Metric.closedBall (0 : E m) 1 → E m)
    (hR₀_norm : ∀ x, ‖R₀ x‖ = 1)
    (hR₀_sphere : ∀ x, ‖x.1‖ = 1 → R₀ x = x.1)
    (hR₀_cont : Continuous R₀) :
    ∃ g : E m → E m, ContDiff ℝ ⊤ g ∧
      (∀ z ∈ Metric.closedBall (0 : E m) 1, ‖g z‖ ≤ 1) ∧
      (∀ z ∈ Metric.closedBall (0 : E m) 1, g z ≠ z) := by
  let Ball := Metric.closedBall (0 : E m) 1
  let f₀ : Ball → E m := fun x => -R₀ x
  have hf₀_ne : ∀ x : Ball, f₀ x ≠ x.1 := by
    intro x hfx
    by_cases hx1 : ‖x.1‖ = 1
    · have hR : R₀ x = x.1 := hR₀_sphere x hx1
      have hneg : -x.1 = x.1 := by simpa [f₀, hR] using hfx
      have hx0 : x.1 = 0 := by
        have h2 : (2 : ℝ) • x.1 = 0 := by
          calc (2 : ℝ) • x.1 = x.1 + x.1 := two_smul ℝ x.1
            _ = -x.1 + x.1 := by rw [hneg]
            _ = 0 := neg_add_cancel x.1
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hx0, norm_zero] at hx1
      norm_num at hx1
    · have hnorm : ‖f₀ x‖ = 1 := by simp [f₀, hR₀_norm x]
      rw [hfx] at hnorm
      exact hx1 hnorm
  have hdist_cont : Continuous (fun x : Ball => ‖f₀ x - x.1‖) :=
    continuous_norm.comp ((hR₀_cont.neg).sub continuous_subtype_val)
  rcases (isCompact_univ : IsCompact (Set.univ : Set Ball)).exists_isMinOn
      Set.univ_nonempty hdist_cont.continuousOn with ⟨x_min, _, hx_min⟩
  let δ_min := ‖f₀ x_min - x_min.1‖
  have hδ_min_pos : 0 < δ_min := norm_pos_iff.mpr (sub_ne_zero.mpr (hf₀_ne x_min))
  let ε := min (δ_min / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hsep : (smoothSubalg m).SeparatesPoints := by
    intro x y hxy
    have hv : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
    let ψ : E m → ℝ := fun z => inner ℝ (x.1 - y.1) z
    let φ : C(Ball, ℝ) := ⟨fun z => inner ℝ (x.1 - y.1) z.1,
      ((innerSL ℝ (x.1 - y.1)).continuous).comp continuous_subtype_val⟩
    have hφ_mem : φ ∈ smoothSubalg m :=
      ⟨ψ, (innerSL ℝ (x.1 - y.1)).contDiff, fun _ => rfl⟩
    refine ⟨⇑φ, ⟨φ, hφ_mem, rfl⟩, ?_⟩
    · intro hpe
      have hdiff : φ x - φ y = 0 := sub_eq_zero.mpr hpe
      change inner ℝ (x.1 - y.1) x.1 - inner ℝ (x.1 - y.1) y.1 = 0 at hdiff
      have hnorm : inner ℝ (x.1 - y.1) x.1 - inner ℝ (x.1 - y.1) y.1 = ‖x.1 - y.1‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hnorm] at hdiff
      exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have hclosure : (smoothSubalg m).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (smoothSubalg m) hsep
  let d := m + 2
  let b : OrthonormalBasis (Fin d) ℝ (E m) := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoord : ∀ i : Fin d, ∃ ψ : E m → ℝ, ContDiff ℝ ⊤ ψ ∧
      ∀ x : Ball, |inner ℝ (b i) (f₀ x) - ψ x.1| < ε / (d + 1 : ℝ) := by
    intro i
    let φ : C(Ball, ℝ) := ⟨fun x => inner ℝ (b i) (f₀ x),
      (innerSL ℝ (b i)).continuous.comp hR₀_cont.neg⟩
    have hmem : φ ∈ ((smoothSubalg m).topologicalClosure : Set C(Ball, ℝ)) := by
      rw [hclosure]; trivial
    rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    rcases hmem (ε / (d + 1 : ℝ)) (div_pos hε_pos (by positivity)) with ⟨φ', ⟨ψ, hψ_cd, hψ_eq⟩, hdist⟩
    refine ⟨ψ, hψ_cd, fun x => ?_⟩
    have hpt : dist (φ x) (φ' x) ≤ dist φ φ' :=
      (ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist φ φ')).mp le_rfl x
    have hpt' : dist (φ x) (φ' x) < ε / (d + 1 : ℝ) := lt_of_le_of_lt hpt hdist
    change dist (inner ℝ (b i) (f₀ x)) (φ' x) < ε / (d + 1 : ℝ) at hpt'
    rw [hψ_eq x, Real.dist_eq] at hpt'
    exact hpt'
  choose ψ hψ_cd hψ_close using hcoord
  let P : E m → E m := fun z => ∑ i : Fin d, ψ i z • b i
  have hP_cd : ContDiff ℝ ⊤ P :=
    ContDiff.sum fun i _ => (hψ_cd i).smul contDiff_const
  have hP_close : ∀ x : Ball, ‖P x.1 - f₀ x‖ < ε := by
    intro x
    have hsum : f₀ x = ∑ i : Fin d, inner ℝ (b i) (f₀ x) • b i := (b.sum_repr' (f₀ x)).symm
    conv_lhs => rw [hsum]
    rw [show P x.1 - ∑ i : Fin d, inner ℝ (b i) (f₀ x) • b i =
        ∑ i : Fin d, (ψ i x.1 - inner ℝ (b i) (f₀ x)) • b i by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul]]
    calc ‖∑ i : Fin d, (ψ i x.1 - inner ℝ (b i) (f₀ x)) • b i‖
        ≤ ∑ i : Fin d, ‖(ψ i x.1 - inner ℝ (b i) (f₀ x)) • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |ψ i x.1 - inner ℝ (b i) (f₀ x)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
      _ < ∑ _i : Fin d, (ε / (d + 1 : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        rw [abs_sub_comm]
        exact hψ_close i x
      _ = (d : ℝ) * (ε / (d + 1 : ℝ)) := by simp
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  let g : E m → E m := fun z => ((1 + ε)⁻¹) • P z
  refine ⟨g, (contDiff_const : ContDiff ℝ ⊤ (fun _ : E m => (1 + ε)⁻¹)).smul hP_cd, ?_, ?_⟩
  · intro z hz
    have hzP : ‖P z‖ ≤ ‖f₀ ⟨z, hz⟩‖ + ‖P z - f₀ ⟨z, hz⟩‖ := by
      have : P z = f₀ ⟨z, hz⟩ + (P z - f₀ ⟨z, hz⟩) := by abel
      calc ‖P z‖ = ‖f₀ ⟨z, hz⟩ + (P z - f₀ ⟨z, hz⟩)‖ := by rw [← this]
        _ ≤ _ := norm_add_le _ _
    have hf1 : ‖f₀ ⟨z, hz⟩‖ = 1 := by simp [f₀, hR₀_norm ⟨z, hz⟩]
    have hP1 : ‖P z‖ < 1 + ε := by linarith [hP_close ⟨z, hz⟩]
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    rw [inv_mul_le_one₀ (by linarith)]
    exact le_of_lt hP1
  · intro z hz hgz
    have h1 : ‖g z - f₀ ⟨z, hz⟩‖ < 2 * ε := by
      have hrewrite : g z - f₀ ⟨z, hz⟩ =
          ((1 + ε)⁻¹) • (P z - f₀ ⟨z, hz⟩) + ((1 + ε)⁻¹ - 1) • f₀ ⟨z, hz⟩ := by
        dsimp [g]
        rw [smul_sub, sub_smul, one_smul]
        abel
      have hf1 : ‖f₀ ⟨z, hz⟩‖ = 1 := by simp [f₀, hR₀_norm ⟨z, hz⟩]
      have hc1 : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
      have hc2 : |(1 + ε)⁻¹ - 1| = ε / (1 + ε) := by
        have : (1 + ε)⁻¹ - 1 = -(ε / (1 + ε)) := by field_simp; ring
        rw [this, abs_neg, abs_of_nonneg (div_nonneg (le_of_lt hε_pos) (by linarith))]
      calc ‖g z - f₀ ⟨z, hz⟩‖
          ≤ ‖((1 + ε)⁻¹) • (P z - f₀ ⟨z, hz⟩)‖ + ‖((1 + ε)⁻¹ - 1) • f₀ ⟨z, hz⟩‖ := by
            rw [hrewrite]; exact norm_add_le _ _
        _ = (1 + ε)⁻¹ * ‖P z - f₀ ⟨z, hz⟩‖ + (ε / (1 + ε)) := by
            rw [norm_smul, Real.norm_of_nonneg hc1, norm_smul, Real.norm_eq_abs, hc2, hf1, mul_one]
        _ < (1 + ε)⁻¹ * ε + (ε / (1 + ε)) := by
            have hinv_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
            linarith [mul_lt_mul_of_pos_left (hP_close ⟨z, hz⟩) hinv_pos]
        _ = 2 * (ε / (1 + ε)) := by ring
        _ ≤ 2 * ε := by
            gcongr
            exact div_le_self (le_of_lt hε_pos) (by linarith)
    have h2 : δ_min ≤ ‖f₀ ⟨z, hz⟩ - z‖ := hx_min (Set.mem_univ (⟨z, hz⟩ : Ball))
    have h3 : ‖f₀ ⟨z, hz⟩ - z‖ = ‖f₀ ⟨z, hz⟩ - g z‖ := by rw [hgz]
    have h4 : ‖f₀ ⟨z, hz⟩ - g z‖ = ‖g z - f₀ ⟨z, hz⟩‖ := norm_sub_rev _ _
    have hε3 : 2 * ε < δ_min := by
      have : ε ≤ δ_min / 3 := min_le_left _ _
      linarith
    linarith

private lemma no_smooth_retraction {m : ℕ}
    (r : E m → E m) (U : Set (E m)) (hU_open : IsOpen U)
    (hBall_sub_U : Metric.closedBall (0 : E m) 1 ⊆ U)
    (hr_cd : ContDiffOn ℝ ⊤ r U)
    (hr_norm_sq : ∀ z ∈ U, inner ℝ (r z) (r z) = 1)
    (hr_sphere : ∀ z : E m, ‖z‖ = 1 → r z = z) : False := by
  let Ball := Metric.closedBall (0 : E m) 1
  have hBall_compact : IsCompact Ball := isCompact_closedBall 0 1
  have hBall_nonempty : Ball.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hr_norm : ∀ z ∈ U, ‖r z‖ = 1 := by
    intro z hz
    have := hr_norm_sq z hz
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (r z)]
  let w : E m → E m := fun z => r z - z
  have hw_cd : ContDiffOn ℝ ⊤ w U := hr_cd.sub contDiffOn_id
  have hw_diff : ∀ z ∈ Ball, DifferentiableAt ℝ w z :=
    fun z hz => (hw_cd.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds (hBall_sub_U hz))
  have hw_fderiv_cont : ContinuousOn (fderiv ℝ w) Ball := by
    have hUcont : ContinuousOn (fderivWithin ℝ w U) U := hw_cd.continuousOn_fderivWithin hU_open.uniqueDiffOn le_top
    have hBeq : Set.EqOn (fderiv ℝ w) (fderivWithin ℝ w U) Ball := by
      intro z hz
      exact (fderivWithin_of_isOpen hU_open (hBall_sub_U hz)).symm
    exact (hUcont.mono hBall_sub_U).congr hBeq
  have hnn_cont : ContinuousOn (fun z => ‖fderiv ℝ w z‖₊) Ball :=
    continuous_nnnorm.comp_continuousOn hw_fderiv_cont
  rcases hBall_compact.exists_isMaxOn hBall_nonempty hnn_cont with ⟨z_max, _, hz_max⟩
  let L : NNReal := max 1 ‖fderiv ℝ w z_max‖₊
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (1 : NNReal) ≤ L := le_max_left _ _
    exact_mod_cast lt_of_lt_of_le zero_lt_one this
  have hLip_Ball : LipschitzOnWith L w Ball := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le hw_diff (fun z hz => ?_) (convex_closedBall 0 1)
    exact (hz_max hz).trans (le_max_right _ _)
  let wExt : E m → E m := fun z => if z ∈ Ball then w z else 0
  have hwExt_Lip : LipschitzWith L wExt := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    by_cases hx : x ∈ Ball <;> by_cases hy : y ∈ Ball
    · simpa [wExt, hx, hy] using hLip_Ball.dist_le_mul x hx y hy
    · have hnorm_x : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hnorm_y : 1 < ‖y‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hy)
      let γ : ℝ → E m := fun τ => (1 - τ) • x + τ • y
      have hγ_cont : Continuous (fun τ => ‖γ τ‖) :=
        continuous_norm.comp (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
      have h1_mem : (1 : ℝ) ∈ Icc ‖γ 0‖ ‖γ 1‖ := by
        have h0 : ‖γ 0‖ = ‖x‖ := by simp [γ]
        have h1' : ‖γ 1‖ = ‖y‖ := by simp [γ]
        rw [h0, h1']
        exact ⟨hnorm_x, le_of_lt hnorm_y⟩
      rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hγ_cont.continuousOn h1_mem with
        ⟨τ, hτ, hτ_norm⟩
      let z := γ τ
      have hz_sphere : ‖z‖ = 1 := hτ_norm
      have hz_Ball : z ∈ Ball := mem_closedBall_zero_iff.mpr (le_of_eq hz_sphere)
      have hwz : w z = 0 := by simp [w, hr_sphere z hz_sphere]
      have hdist_xz : dist x z ≤ dist x y := by
        have hdiff : x - z = -(τ • (y - x)) := by dsimp [z, γ]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hτ.1, dist_comm, dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
      calc dist (wExt x) (wExt y) = dist (w x) (w z) := by simp [wExt, hx, hy, hwz]
        _ ≤ (L : ℝ) * dist x z := hLip_Ball.dist_le_mul x hx z hz_Ball
        _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist_xz (NNReal.coe_nonneg L)
    · have hnorm_y : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      have hnorm_x : 1 < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
      let γ : ℝ → E m := fun τ => (1 - τ) • y + τ • x
      have hγ_cont : Continuous (fun τ => ‖γ τ‖) :=
        continuous_norm.comp (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
      have h1_mem : (1 : ℝ) ∈ Icc ‖γ 0‖ ‖γ 1‖ := by
        have h0 : ‖γ 0‖ = ‖y‖ := by simp [γ]
        have h1' : ‖γ 1‖ = ‖x‖ := by simp [γ]
        rw [h0, h1']
        exact ⟨hnorm_y, le_of_lt hnorm_x⟩
      rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hγ_cont.continuousOn h1_mem with
        ⟨τ, hτ, hτ_norm⟩
      let z := γ τ
      have hz_sphere : ‖z‖ = 1 := hτ_norm
      have hz_Ball : z ∈ Ball := mem_closedBall_zero_iff.mpr (le_of_eq hz_sphere)
      have hwz : w z = 0 := by simp [w, hr_sphere z hz_sphere]
      have hdist_zy : dist z y ≤ dist x y := by
        have hdiff : z - y = τ • (x - y) := by dsimp [z, γ]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hτ.1, dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
      calc dist (wExt x) (wExt y) = dist (w z) (w y) := by simp [wExt, hx, hy, hwz]
        _ ≤ (L : ℝ) * dist z y := hLip_Ball.dist_le_mul z hz_Ball y hy
        _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist_zy (NNReal.coe_nonneg L)
    · simp only [wExt, if_neg hx, if_neg hy, dist_self]
      positivity

  let d := m + 2
  let b : OrthonormalBasis (Fin d) ℝ (E m) := EuclideanSpace.basisFun (Fin d) ℝ
  let B := b.toBasis
  have hdet_clm_cont : Continuous (fun p : E m →L[ℝ] E m => p.det) := by
    have heq : (fun p : E m →L[ℝ] E m => p.det) =
        fun p => (LinearMap.toMatrix B B p.toLinearMap).det := by
      ext p
      exact (LinearMap.det_toMatrix B p.toLinearMap).symm
    rw [heq]
    have hentry : ∀ i j : Fin d, Continuous (fun p : E m →L[ℝ] E m =>
        (LinearMap.toMatrix B B p.toLinearMap) i j) := by
      intro i j
      have hcoord_lin : Continuous (fun v : E m => B.equivFun v i) :=
        (continuous_apply i).comp (B.equivFun.toLinearMap.continuous_of_finiteDimensional)
      have happ_cont : Continuous (fun p : E m →L[ℝ] E m => p (B j)) :=
        continuous_id.clm_apply continuous_const
      simp_rw [LinearMap.toMatrix_apply]
      exact hcoord_lin.comp happ_cont
    have heq2 : (fun p : E m →L[ℝ] E m => (LinearMap.toMatrix B B p.toLinearMap).det) =
        fun p => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin d, (LinearMap.toMatrix B B p.toLinearMap) (σ i) i := by
      ext p
      exact Matrix.det_apply' _
    rw [heq2]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun i _ => hentry (σ i) i
  have ht1_exists : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧
      ∀ x ∈ Ball, ∀ t ∈ Icc (0 : ℝ) t₁, 0 < (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x).det := by
    have hopen_pre : ∀ x : Ball, ∃ (δx : ℝ) (Vx : Set Ball),
        0 < δx ∧ IsOpen Vx ∧ x ∈ Vx ∧
        ∀ (y : Ball) (t : ℝ), y ∈ Vx → |t| < δx →
          0 < (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w y.1).det := by
      intro x
      have hcont_at : ContinuousAt (fun p : Ball × ℝ =>
          (ContinuousLinearMap.id ℝ (E m) + p.2 • fderiv ℝ w p.1.1).det) (x, 0) := by
        have hcomp : Continuous (fun p : Ball × ℝ =>
            (ContinuousLinearMap.id ℝ (E m) + p.2 • fderiv ℝ w p.1.1).det) := by
          refine hdet_clm_cont.comp ?_
          refine continuous_const.add ?_
          refine continuous_snd.smul ?_
          exact continuousOn_iff_continuous_domRestrict.mp hw_fderiv_cont |>.comp continuous_fst
        exact hcomp.continuousAt
      have h0_pos : (0 : ℝ) < (ContinuousLinearMap.id ℝ (E m) + (0 : ℝ) • fderiv ℝ w x.1).det := by
        simp [ContinuousLinearMap.det]
      have hnhds : (fun p : Ball × ℝ => (ContinuousLinearMap.id ℝ (E m) + p.2 • fderiv ℝ w p.1.1).det) ⁻¹' Ioi 0 ∈ 𝓝 (x, (0 : ℝ)) :=
        hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds h0_pos)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      rcases hnhds with ⟨A, hA, C, hC, hAC⟩
      rcases Metric.mem_nhds_iff.mp hC with ⟨δx, hδx, hCδ⟩
      refine ⟨δx, interior A, hδx, isOpen_interior, mem_interior_iff_mem_nhds.mpr hA, ?_⟩
      intro y t hy ht
      have ht_C : t ∈ C := hCδ (by simpa [Real.dist_eq] using (ht : |t| < δx))
      exact @hAC (y, t) ⟨interior_subset hy, ht_C⟩
    choose δx Vx hδx_pos hVx_open hVx_mem hVx_prop using hopen_pre
    rcases (isCompact_univ : IsCompact (Set.univ : Set Ball)).elim_finite_subcover Vx hVx_open
        (fun x _ => Set.mem_iUnion.mpr ⟨x, hVx_mem x⟩) with ⟨T, hTcov⟩
    have hTne : T.Nonempty := by
      have hc0 : (⟨0, mem_closedBall_self zero_le_one⟩ : Ball) ∈ ⋃ x ∈ T, Vx x :=
        hTcov (Set.mem_univ _)
      rcases Set.mem_iUnion.mp hc0 with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hxT, _⟩
      exact ⟨x, hxT⟩
    let δ := T.inf' hTne δx
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hTne).mpr fun x _ => hδx_pos x
    refine ⟨min (δ / 2) 1, lt_min (half_pos hδ_pos) zero_lt_one, min_le_right _ _, ?_⟩
    intro x hx t ht
    have hxm : (⟨x, hx⟩ : Ball) ∈ ⋃ y ∈ T, Vx y := hTcov (Set.mem_univ _)
    rcases Set.mem_iUnion.mp hxm with ⟨y, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hyT, hxy⟩
    have hδ_le : δ ≤ δx y := Finset.inf'_le δx hyT
    have ht_abs : |t| < δx y := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (δ / 2) 1]
    exact hVx_prop y ⟨x, hx⟩ t hxy ht_abs
  rcases ht1_exists with ⟨t₁, ht₁_pos, ht₁_le, hdet_pos⟩
  let t₀ := min t₁ (1 / (2 * (L : ℝ) + 2))
  have ht₀_pos : 0 < t₀ := lt_min ht₁_pos (by positivity)
  have ht₀_lt1 : t₀ < 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left 1 ‖fderiv ℝ w z_max‖₊
    have : 1 / (2 * (L : ℝ) + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact (min_le_right _ _).trans_lt this

  let ball0 := Metric.ball (0 : E m) 1
  have hball0_sub : ball0 ⊆ Ball := Metric.ball_subset_closedBall
  let M : E m → Matrix (Fin d) (Fin d) ℝ :=
    fun x => LinearMap.toMatrix B B (fderiv ℝ w x).toLinearMap
  let cTerm (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)) (x : E m) : ℝ :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i ∈ S, M x (σ i) i) *
      ∏ i ∈ Finset.univ \ S, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i
  have hcTerm_cont : ∀ σ S, ContinuousOn (cTerm σ S) Ball := by
    intro σ S
    refine (continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)).mul continuousOn_const
    have hcoord : Continuous (fun v : E m => B.equivFun v (σ i)) :=
      (continuous_apply (σ i)).comp (B.equivFun.toLinearMap.continuous_of_finiteDimensional)
    have happ : ContinuousOn (fun x => fderiv ℝ w x (B i)) Ball :=
      hw_fderiv_cont.clm_apply continuousOn_const
    have heq : (fun x => M x (σ i) i) = fun x => B.equivFun (fderiv ℝ w x (B i)) (σ i) := by
      ext x
      simp [M, LinearMap.toMatrix_apply]
    rw [heq]
    exact hcoord.comp_continuousOn happ
  have hcTerm_int : ∀ σ S, IntegrableOn (cTerm σ S) ball0 volume :=
    fun σ S => ((hcTerm_cont σ S).integrableOn_compact hBall_compact).mono_set hball0_sub
  let Q : Polynomial ℝ :=
    ∑ σ : Equiv.Perm (Fin d), ∑ S ∈ Finset.univ.powerset,
      Polynomial.monomial S.card (∫ x in ball0, cTerm σ S x ∂volume)
  have hQ_eval : ∀ t : ℝ,
      Q.eval t = ∫ x in ball0, (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x).det ∂volume := by
    intro t
    have hdet_eq : ∀ x : E m,
        (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x).det =
          ∑ σ : Equiv.Perm (Fin d), ∑ S ∈ Finset.univ.powerset, t ^ S.card * cTerm σ S x := by
      intro x
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B]
      have hmat : LinearMap.toMatrix B B (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x).toLinearMap =
          (1 : Matrix (Fin d) (Fin d) ℝ) + t • M x := by
        ext i j
        simp [M, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      rw [hmat, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod : ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) + t • M x) (σ i) i =
          ∑ S ∈ Finset.univ.powerset, (∏ i ∈ S, t * M x (σ i) i) *
            ∏ i ∈ Finset.univ \ S, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_comm] using
          Finset.prod_add (fun i => t * M x (σ i) i) (fun i => (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i)
            Finset.univ
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      dsimp [cTerm]
      ring
    have hint : ∀ x ∈ ball0,
        (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x).det =
          ∑ σ : Equiv.Perm (Fin d), ∑ S ∈ Finset.univ.powerset, t ^ S.card * cTerm σ S x :=
      fun x _ => hdet_eq x
    rw [setIntegral_congr_fun measurableSet_ball hint]
    rw [integral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin d)))
      (fun σ _ => integrable_finsetSum Finset.univ.powerset fun S _ => (hcTerm_int σ S).const_mul (t ^ S.card))]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum Finset.univ.powerset (fun S _ => (hcTerm_int σ S).const_mul (t ^ S.card))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul, mul_comm]

  have hQ_const : ∀ t ∈ Icc (0 : ℝ) t₀, Q.eval t = volume.real ball0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [hQ_eval 0]
      simp [ContinuousLinearMap.det, Measure.real]
    · let h_t : E m → E m := fun z => z + t • w z
      have hh_inj : Set.InjOn h_t ball0 := by
        intro x hx y hy hxy
        have hxB : x ∈ Ball := hball0_sub hx
        have hyB : y ∈ Ball := hball0_sub hy
        have hdiff : x - y = -(t • (w x - w y)) := by
          have h0 : (x + t • w x) - (y + t • w y) = 0 := sub_eq_zero.mpr hxy
          have h1 : x - y = (x + t • w x) - (y + t • w y) - (t • w x - t • w y) := by abel
          rw [h0, zero_sub, ← smul_sub] at h1
          exact h1
        have hdist : dist x y ≤ (1 / 2 : ℝ) * dist x y := by
          have htL : t * (L : ℝ) ≤ 1 / 2 := by
            have : t ≤ 1 / (2 * (L : ℝ) + 2) := ht.2.trans (min_le_right _ _)
            calc t * (L : ℝ) ≤ (1 / (2 * (L : ℝ) + 2)) * (L : ℝ) := mul_le_mul_of_nonneg_right this (NNReal.coe_nonneg L)
              _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
          conv_lhs => rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖w x - w y‖ = t * dist (w x) (w y) := by rw [dist_eq_norm]
            _ ≤ t * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hLip_Ball.dist_le_mul x hxB y hyB) ht.1
            _ = (t * (L : ℝ)) * dist x y := by ring
            _ ≤ (1 / 2 : ℝ) * dist x y := mul_le_mul_of_nonneg_right htL dist_nonneg
        by_contra hne
        have hpos : 0 < dist x y := dist_pos.mpr hne
        linarith
      have hh_img : h_t '' ball0 = ball0 := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
          have hxB : x ∈ Ball := hball0_sub hx
          have hr1 : ‖r x‖ = 1 := hr_norm x (hBall_sub_U hxB)
          have hrewrite : h_t x = (1 - t) • x + t • r x := by
            dsimp [h_t, w]
            rw [smul_sub, sub_smul, one_smul]
            abel
          have h1t_pos : 0 < 1 - t := by linarith [ht.2.trans_lt ht₀_lt1]
          rw [mem_ball_zero_iff, hrewrite]
          calc ‖(1 - t) • x + t • r x‖
              ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
            _ = (1 - t) * ‖x‖ + t * ‖r x‖ := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt h1t_pos), norm_smul, Real.norm_of_nonneg ht.1]
            _ < (1 - t) * 1 + t * 1 := by
                rw [hr1]
                linarith [mul_lt_mul_of_pos_left hx_lt h1t_pos]
            _ = 1 := by ring
        · intro hy
          let T : E m → E m := fun z => y - t • wExt z
          have htL : (t * (L : ℝ)) ≤ 1 / 2 := by
            have : t ≤ 1 / (2 * (L : ℝ) + 2) := ht.2.trans (min_le_right _ _)
            calc t * (L : ℝ) ≤ (1 / (2 * (L : ℝ) + 2)) * (L : ℝ) := mul_le_mul_of_nonneg_right this (NNReal.coe_nonneg L)
              _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
          have hT_contr : ContractingWith (1 / 2 : NNReal) T := by
            refine ⟨by norm_num, ?_⟩
            rw [lipschitzWith_iff_dist_le_mul]
            intro z₁ z₂
            have : T z₁ - T z₂ = -(t • (wExt z₁ - wExt z₂)) := by dsimp [T]; rw [smul_sub]; abel
            rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
            calc t * ‖wExt z₁ - wExt z₂‖ = t * dist (wExt z₁) (wExt z₂) := by rw [dist_eq_norm]
              _ ≤ t * ((L : ℝ) * dist z₁ z₂) := mul_le_mul_of_nonneg_left (hwExt_Lip.dist_le_mul z₁ z₂) ht.1
              _ = (t * (L : ℝ)) * dist z₁ z₂ := by ring
              _ ≤ ((1 / 2 : NNReal) : ℝ) * dist z₁ z₂ := by
                have hhalf : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
                rw [hhalf]
                exact mul_le_mul_of_nonneg_right htL dist_nonneg
          rcases hT_contr.exists_fixedPoint 0 (edist_ne_top _ _) with ⟨z, hz_fix, _⟩
          have hz_eq : z = y - t • wExt z := hz_fix.symm
          have hz_Ball : z ∈ Ball := by
            by_contra hz_nBall
            have h0 : wExt z = 0 := if_neg hz_nBall
            rw [h0, smul_zero, sub_zero] at hz_eq
            rw [hz_eq] at hz_nBall
            exact hz_nBall (hball0_sub hy)
          have hz_nSphere : ‖z‖ ≠ 1 := by
            intro hz1
            have hwz : w z = 0 := by simp [w, hr_sphere z hz1]
            have hwExtz : wExt z = w z := if_pos hz_Ball
            rw [hwExtz, hwz, smul_zero, sub_zero] at hz_eq
            have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
            linarith [hz_eq ▸ hy1]
          have hz_ball0 : z ∈ ball0 :=
            mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz_Ball) hz_nSphere)
          refine ⟨z, hz_ball0, ?_⟩
          have hwExtz : wExt z = w z := if_pos hz_Ball
          dsimp [h_t]
          conv_lhs => lhs; rw [hz_eq, hwExtz]
          abel
      have hh_fderiv : ∀ x ∈ ball0,
          HasFDerivWithinAt h_t (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x) ball0 x := by
        intro x hx
        have hdiff_w : HasFDerivAt w (fderiv ℝ w x) x := (hw_diff x (hball0_sub hx)).hasFDerivAt
        have hdiff_h : HasFDerivAt h_t (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x) x :=
          (hasFDerivAt_id x).add (hdiff_w.const_smul t)
        exact hdiff_h.hasFDerivWithinAt
      have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
        volume measurableSet_ball hh_fderiv hh_inj (fun _ => (1 : ℝ))
      rw [hh_img] at hcov
      simp only [smul_eq_mul, mul_one] at hcov
      have hvol : ∫ _x in ball0, (1 : ℝ) ∂volume = volume.real ball0 := by
        simp [Measure.real]
      rw [hvol] at hcov
      rw [hQ_eval t, hcov]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      have hpos : 0 < (ContinuousLinearMap.id ℝ (E m) + t • fderiv ℝ w x).det :=
        hdet_pos x (hball0_sub hx) t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      exact (abs_of_pos hpos).symm

  have hQ_eq : Q = Polynomial.C (volume.real ball0) := by
    refine Polynomial.eq_of_infinite_eval_eq Q (Polynomial.C (volume.real ball0)) ?_
    have hinf : (Icc (0 : ℝ) t₀).Infinite := Set.Icc_infinite ht₀_pos
    refine hinf.mono ?_
    intro t ht
    simpa using hQ_const t ht

  have hQ1_pos : 0 < Q.eval 1 := by
    rw [hQ_eq, Polynomial.eval_C]
    have hpos : 0 < volume ball0 := IsOpen.measure_pos volume isOpen_ball (Metric.nonempty_ball.mpr zero_lt_one)
    have htop : volume ball0 < ⊤ := lt_of_le_of_lt (measure_mono hball0_sub) hBall_compact.measure_lt_top
    exact ENNReal.toReal_pos hpos.ne' htop.ne
  have hQ1_zero : Q.eval 1 = 0 := by
    rw [hQ_eval 1]
    have hdet0 : ∀ x ∈ ball0, (ContinuousLinearMap.id ℝ (E m) + (1 : ℝ) • fderiv ℝ w x).det = 0 := by
      intro x hx
      have hxU : x ∈ U := hBall_sub_U (hball0_sub hx)
      have hdiff_r : HasFDerivAt r (fderiv ℝ r x) x :=
        ((hr_cd.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hxU)).hasFDerivAt
      have hdiff_w : HasFDerivAt w (fderiv ℝ r x - ContinuousLinearMap.id ℝ (E m)) x :=
        hdiff_r.sub (hasFDerivAt_id x)
      have hfw : fderiv ℝ w x = fderiv ℝ r x - ContinuousLinearMap.id ℝ (E m) := hdiff_w.fderiv
      rw [one_smul, hfw, add_sub_cancel]
      have hortho : ∀ u : E m, inner ℝ (r x) (fderiv ℝ r x u) = 0 := by
        have hnorm_const : Set.EqOn (fun z => inner ℝ (r z) (r z)) (fun _ => (1 : ℝ)) U :=
          fun z hz => hr_norm_sq z hz
        have hdiff_sq : HasFDerivAt (fun z => inner ℝ (r z) (r z))
            (2 • (innerSL ℝ (r x)).comp (fderiv ℝ r x)) x := by
          have h := hdiff_r.inner ℝ hdiff_r
          refine h.congr_fderiv ?_
          ext u
          simp [two_smul, real_inner_comm]
        have hzero_deriv : HasFDerivAt (fun z => inner ℝ (r z) (r z)) (0 : E m →L[ℝ] ℝ) x := by
          have hc : HasFDerivAt (fun _ : E m => (1 : ℝ)) (0 : E m →L[ℝ] ℝ) x :=
            hasFDerivAt_const (1 : ℝ) x
          exact hc.congr_of_eventuallyEq
            (Filter.Eventually.mono (hU_open.mem_nhds hxU) fun z hz => hnorm_const hz)
        have hfd_eq := hdiff_sq.unique hzero_deriv
        intro u
        have hu := congrArg (fun (L : E m →L[ℝ] ℝ) => L u) hfd_eq
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, zero_apply, nsmul_eq_mul] at hu
        norm_num at hu
        exact hu
      have hnot_surj : ¬ Function.Surjective (fderiv ℝ r x).toLinearMap := by
        intro hsurj
        rcases hsurj (r x) with ⟨u, hu⟩
        have hu' : (fderiv ℝ r x) u = r x := hu
        have h0 : inner ℝ (r x) (r x) = 0 := by
          calc inner ℝ (r x) (r x) = inner ℝ (r x) (fderiv ℝ r x u) := by rw [hu']
            _ = 0 := hortho u
        rw [hr_norm_sq x hxU] at h0
        norm_num at h0
      have hnot_inj : ¬ Function.Injective (fderiv ℝ r x).toLinearMap := by
        rwa [LinearMap.injective_iff_surjective]
      have hker : (fderiv ℝ r x).toLinearMap.ker ≠ ⊥ := by
        rwa [← LinearMap.ker_eq_bot] at hnot_inj
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot).mpr hker
    rw [setIntegral_congr_fun measurableSet_ball (fun x hx => hdet0 x hx)]
    simp
  linarith

private lemma no_nullhomotopy_sphere (m : ℕ)
    (H₀ : unitInterval × Metric.sphere (0 : E m) 1 → Metric.sphere (0 : E m) 1)
    (c₀ : Metric.sphere (0 : E m) 1)
    (hHc : Continuous H₀)
    (hH0 : ∀ u, H₀ (0, u) = u)
    (hH1 : ∀ u, H₀ (1, u) = c₀) : False := by
  let Ball := Metric.closedBall (0 : E m) 1
  let R₀ := retractionOfNull H₀ c₀
  have hR₀_norm : ∀ x, ‖R₀ x‖ = 1 := retractionOfNull_norm H₀ c₀
  have hR₀_sphere : ∀ x, ‖x.1‖ = 1 → R₀ x = x.1 := retractionOfNull_sphere H₀ c₀ hH0
  have hR₀_cont : Continuous R₀ := continuous_retractionOfNull H₀ c₀ hHc hH1
  rcases exists_smooth_no_fixed_point R₀ hR₀_norm hR₀_sphere hR₀_cont with ⟨g, hg_cd, hg_ball, hg_ne⟩
  let v : E m → E m := fun z => z - g z
  let a : E m → ℝ := fun z => inner ℝ (v z) (v z)
  let bFun : E m → ℝ := fun z => inner ℝ z (v z)
  let cFun : E m → ℝ := fun z => 1 - inner ℝ z z
  let D : E m → ℝ := fun z => bFun z ^ 2 + a z * cFun z
  let sFun : E m → ℝ := fun z => (-bFun z + Real.sqrt (D z)) / a z
  let r : E m → E m := fun z => z + sFun z • v z

  have hv_cd : ContDiff ℝ ⊤ v := contDiff_id.sub hg_cd
  have ha_cd : ContDiff ℝ ⊤ a := hv_cd.inner ℝ hv_cd
  have hb_cd : ContDiff ℝ ⊤ bFun := contDiff_id.inner ℝ hv_cd
  have hc_cd : ContDiff ℝ ⊤ cFun := contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  have hD_cd : ContDiff ℝ ⊤ D := (hb_cd.pow 2).add (ha_cd.mul hc_cd)

  let U : Set (E m) := {z : E m | 0 < a z ∧ 0 < D z}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ha_cd.continuous).inter (isOpen_lt continuous_const hD_cd.continuous)
  have hbFun_sphere_pos : ∀ z : E m, ‖z‖ = 1 → 0 < bFun z := by
    intro z hz1
    have hzB : z ∈ Ball := mem_closedBall_zero_iff.mpr (le_of_eq hz1)
    have hne : z - g z ≠ 0 := sub_ne_zero.mpr (hg_ne z hzB).symm
    have hzg1 : ‖g z‖ ≤ 1 := hg_ball z hzB
    have hcs : inner ℝ z (g z) ≤ 1 := by
      calc inner ℝ z (g z) ≤ ‖z‖ * ‖g z‖ := real_inner_le_norm z (g z)
        _ ≤ 1 * 1 := mul_le_mul (le_of_eq hz1) hzg1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hne1 : inner ℝ z (g z) ≠ 1 := by
      intro heq
      have hsq : ‖z - g z‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z (g z) + ‖g z‖ ^ 2 := norm_sub_sq_real z (g z)
      have hgz_sq : ‖g z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (g z)]
      have hle : ‖z - g z‖ ^ 2 ≤ 0 := by nlinarith
      exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
    have hb_eq : bFun z = 1 - inner ℝ z (g z) := by
      dsimp [bFun, v]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hz1, one_pow]
    rw [hb_eq]
    exact sub_pos.mpr (lt_of_le_of_ne hcs hne1)
  have hBall_sub_U : Ball ⊆ U := by
    intro z hz
    have hne : v z ≠ 0 := sub_ne_zero.mpr (hg_ne z hz).symm
    have ha_pos : 0 < a z := by
      dsimp [a]
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    refine ⟨ha_pos, ?_⟩
    by_cases hz1 : ‖z‖ = 1
    · have hc0 : cFun z = 0 := by
        dsimp [cFun]; rw [real_inner_self_eq_norm_sq, hz1]; norm_num
      dsimp [D]
      rw [hc0, mul_zero, add_zero]
      exact sq_pos_of_pos (hbFun_sphere_pos z hz1)
    · have hz_lt : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) hz1
      have hc_pos : 0 < cFun z := by
        dsimp [cFun]
        rw [real_inner_self_eq_norm_sq]
        nlinarith [norm_nonneg z]
      dsimp [D]
      positivity
  have hs_cd : ContDiffOn ℝ ⊤ sFun U := by
    refine ContDiffOn.div ?_ ha_cd.contDiffOn (fun z hz => ne_of_gt hz.1)
    refine hb_cd.contDiffOn.neg.add ?_
    exact hD_cd.contDiffOn.sqrt (fun z hz => ne_of_gt hz.2)
  have hr_cd : ContDiffOn ℝ ⊤ r U :=
    contDiffOn_id.add (hs_cd.smul hv_cd.contDiffOn)
  have hr_norm_sq : ∀ z ∈ U, inner ℝ (r z) (r z) = 1 := by
    intro z hz
    have ha0 : a z ≠ 0 := ne_of_gt hz.1
    have hD0 : 0 ≤ D z := le_of_lt hz.2
    have h1 : inner ℝ z z = 1 - cFun z := by dsimp [cFun]; ring
    have h2 : inner ℝ (r z) (r z) = inner ℝ z z + 2 * sFun z * bFun z + sFun z ^ 2 * a z := by
      dsimp [r, bFun, a]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_comm z (v z)]
      ring
    rw [h2, h1]
    dsimp [sFun]
    have hsqrt : Real.sqrt (D z) ^ 2 = D z := Real.sq_sqrt hD0
    have hD_def : D z = bFun z ^ 2 + a z * cFun z := rfl
    field_simp
    nlinarith [hsqrt, hD_def]
  have hr_sphere : ∀ z : E m, ‖z‖ = 1 → r z = z := by
    intro z hz1
    have hb_pos : 0 < bFun z := hbFun_sphere_pos z hz1
    have hc0 : cFun z = 0 := by
      dsimp [cFun]; rw [real_inner_self_eq_norm_sq, hz1]; norm_num
    have hD_eq : D z = bFun z ^ 2 := by dsimp [D]; rw [hc0]; ring
    have hs0 : sFun z = 0 := by
      dsimp [sFun]
      rw [hD_eq, Real.sqrt_sq (le_of_lt hb_pos)]
      simp
    dsimp [r]
    rw [hs0, zero_smul, add_zero]
  exact no_smooth_retraction r U hU_open hBall_sub_U hr_cd hr_norm_sq hr_sphere

end MilnorNoNullhomotopy

end OMA.P_mo_340268

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  refine ⟨OMA.P_mo_340268.fFun m, OMA.P_mo_340268.gFun m,
    OMA.P_mo_340268.continuous_fFun m, OMA.P_mo_340268.injective_fFun m,
    OMA.P_mo_340268.continuous_gFun m, OMA.P_mo_340268.injective_gFun m, ?_, ?_⟩
  · intro x hx
    ext1
    dsimp [OMA.P_mo_340268.fFun, OMA.P_mo_340268.gFun]
    rw [hx, sub_self, Real.sqrt_zero, neg_zero]
  · rintro ⟨H, hHc, _, hH0, hHr, hHb⟩
    rcases OMA.P_mo_340268.nullhomotopy_of_isotopy m H hHc hH0 hHr hHb with ⟨J, c₀, hJc, hJ0, hJ1⟩
    let e := OMA.P_mo_340268.sphereEquivC m
    let H₀ : unitInterval × Metric.sphere (0 : OMA.P_mo_340268.E m) 1 →
        Metric.sphere (0 : OMA.P_mo_340268.E m) 1 :=
      fun u => e (J (u.1, e.symm u.2))
    have hH₀c : Continuous H₀ :=
      e.continuous.comp (hJc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    have hH₀0 : ∀ u, H₀ (0, u) = u := fun u => by simp [H₀, hJ0]
    have hH₀1 : ∀ u, H₀ (1, u) = e c₀ := fun u => by simp [H₀, hJ1]
    exact OMA.P_mo_340268.no_nullhomotopy_sphere m H₀ (e c₀) hH₀c hH₀0 hH₀1
