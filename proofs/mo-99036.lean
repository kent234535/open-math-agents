import OMAStatements.S_mo_99036

/-!
# Disproof of MathOverflow 99036

We refute both disjuncts of `OMA.S_mo_99036.main` on `[θ₁, θ₂] = [π / 6, π / 3]` with `l = 1`
using a single explicit admissible curve `r(θ)` that transitions smoothly via
`Real.smoothTransition` on `[π / 6, π / 6 + 1 / 100]` from the line `r₀(θ) = 1 / sin θ`
to the constant circular arc `r(θ) = 2 / √3`:
1. On `[π / 6, π / 3]`, `2 / √3 ≤ r(θ) ≤ 1 / sin θ`, so `r` is smooth, positive, meets the
   barrier at both endpoints (`r(π / 6) = 2`, `r(π / 3) = 2 / √3`), and satisfies `r(θ) sin θ ≤ 1`.
2. On `(π / 6 + 1 / 100, π / 3)`, `r` is locally constant with `deriv r θ = 0`, so `J` has
   integrand `1 / sin² θ` (exceeding `r₀`'s integrand `1 / sin θ` by `> 1 / 6`), and `J'` has
   integrand `(2 / √3) / sin² θ` (exceeding `r₀`'s `1 / sin² θ` by `> 4 / 21`), easily beating
   the `≤ 0.04` contribution on `[π / 6, π / 6 + 1 / 100]`.
-/

namespace OMA.S_mo_99036_proof

open Real MeasureTheory
open OMA.S_mo_99036

private noncomputable def tBump (θ : ℝ) : ℝ :=
  Real.smoothTransition ((θ - π / 6) / (1 / 100))

private noncomputable def rCounter (θ : ℝ) : ℝ :=
  (1 - tBump θ) * (1 / sin θ) + tBump θ * (2 / √3)

private lemma sin_bounds {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 6) (π / 3)) :
    1 / 2 ≤ sin θ ∧ sin θ ≤ √3 / 2 := by
  have hpi : 0 < π := pi_pos
  have hmono := strictMonoOn_sin.monotoneOn
  have h1 : π / 6 ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have h2 : θ ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h3 : π / 3 ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  constructor
  · rw [← sin_pi_div_six]
    exact hmono h1 h2 hθ.1
  · rw [← sin_pi_div_three]
    exact hmono h2 h3 hθ.2

private lemma sin_pos_icc {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 6) (π / 3)) : 0 < sin θ := by
  linarith [(sin_bounds hθ).1]

private lemma rCounter_contDiffOn_open :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rCounter (Set.Ioo 0 π) := by
  have hcont_t : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) tBump := by
    unfold tBump
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hcont_sin : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun θ => 1 / sin θ) (Set.Ioo 0 π) :=
    contDiffOn_const.div contDiff_sin.contDiffOn fun θ hθ =>
      (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  exact (contDiffOn_const.sub hcont_t.contDiffOn).mul hcont_sin |>.add
    (hcont_t.contDiffOn.mul contDiffOn_const)

private lemma rCounter_admissible : Admissible (π / 6) (π / 3) 1 rCounter := by
  have hsub : Set.Icc (π / 6) (π / 3) ⊆ Set.Ioo 0 π := by
    intro θ hθ
    have hpi : 0 < π := pi_pos
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcont_r : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rCounter (Set.Icc (π / 6) (π / 3)) :=
    rCounter_contDiffOn_open.mono hsub
  refine ⟨hcont_r, fun θ hθ => ?_, ?_, ?_, fun θ hθ => ?_⟩
  · have ht0 : 0 ≤ tBump θ := Real.smoothTransition.nonneg _
    have ht1 : tBump θ ≤ 1 := Real.smoothTransition.le_one _
    have hsin_pos : 0 < sin θ := sin_pos_icc hθ
    have hsin_le : sin θ ≤ √3 / 2 := (sin_bounds hθ).2
    have hle_inv : 2 / √3 ≤ 1 / sin θ := by
      rw [div_le_div_iff₀ (by positivity) hsin_pos]
      nlinarith
    have hr_ge : 2 / √3 ≤ rCounter θ := by
      unfold rCounter
      nlinarith
    have hsqrt : 0 < 2 / √3 := by positivity
    linarith
  · have ht0 : tBump (π / 6) = 0 := by
      unfold tBump
      apply Real.smoothTransition.zero_of_nonpos
      norm_num
    simp [rCounter, ht0, sin_pi_div_six]
  · have ht1 : tBump (π / 3) = 1 := by
      unfold tBump
      apply Real.smoothTransition.one_of_one_le
      have hpi : 3 < π := pi_gt_three
      linarith
    simp [rCounter, ht1, sin_pi_div_three]
  · have ht0 : 0 ≤ tBump θ := Real.smoothTransition.nonneg _
    have ht1 : tBump θ ≤ 1 := Real.smoothTransition.le_one _
    have hsin_pos : 0 < sin θ := sin_pos_icc hθ
    have hsin_le : sin θ ≤ √3 / 2 := (sin_bounds hθ).2
    have hle_inv : 2 / √3 ≤ 1 / sin θ := by
      rw [div_le_div_iff₀ (by positivity) hsin_pos]
      nlinarith
    have hr_le : rCounter θ ≤ 1 / sin θ := by
      unfold rCounter
      nlinarith
    calc rCounter θ * sin θ ≤ (1 / sin θ) * sin θ :=
          mul_le_mul_of_nonneg_right hr_le hsin_pos.le
      _ = 1 := one_div_mul_cancel hsin_pos.ne'

private lemma rCounter_eq_const_on {θ : ℝ} (hθ : π / 6 + 1 / 100 < θ) :
    rCounter θ = 2 / √3 := by
  have ht : tBump θ = 1 := by
    unfold tBump
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp [rCounter, ht]

private lemma rCounter_deriv_zero {θ : ℝ} (hθ : π / 6 + 1 / 100 < θ) :
    deriv rCounter θ = 0 := by
  have hev : rCounter =ᶠ[nhds θ] fun _ => 2 / √3 := by
    filter_upwards [eventually_gt_nhds hθ] with y hy
    exact rCounter_eq_const_on hy
  rw [hev.deriv_eq, deriv_const]

private lemma line_deriv (θ : ℝ) (hsin : sin θ ≠ 0) :
    deriv (fun x => 1 / sin x) θ = -cos θ / sin θ ^ 2 := by
  have hd : HasDerivAt (fun x => 1 / sin x) (-cos θ / sin θ ^ 2) θ := by
    have h1 := (hasDerivAt_const θ 1).div (hasDerivAt_sin θ) hsin
    refine h1.congr_deriv ?_
    ring
  exact hd.deriv

private lemma J_line_integrand {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 6) (π / 3)) :
    1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2)) = 1 / sin θ := by
  have hsin_pos : 0 < sin θ := sin_pos_icc hθ
  rw [line_deriv θ hsin_pos.ne']
  have hquot : (-cos θ / sin θ ^ 2 / (1 / sin θ)) ^ 2 = cos θ ^ 2 / sin θ ^ 2 := by
    field_simp [hsin_pos.ne']
  rw [hquot]
  have hid : 1 + cos θ ^ 2 / sin θ ^ 2 = (1 / sin θ) ^ 2 := by
    field_simp [hsin_pos.ne']
    nlinarith [sin_sq_add_cos_sq θ]
  rw [hid, sqrt_sq (by positivity)]
  field_simp [hsin_pos.ne']

private lemma J'_line_integrand {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 6) (π / 3)) :
    (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
      ((1 / sin θ) ^ 2 / sin θ ^ 2) = 1 / sin θ ^ 2 := by
  have hsin_pos : 0 < sin θ := sin_pos_icc hθ
  rw [line_deriv θ hsin_pos.ne']
  have hid : (1 / sin θ) ^ 2 + (-cos θ / sin θ ^ 2) ^ 2 = (1 / sin θ ^ 2) ^ 2 := by
    field_simp [hsin_pos.ne']
    nlinarith [sin_sq_add_cos_sq θ]
  rw [hid, sqrt_sq (by positivity)]
  field_simp [hsin_pos.ne']

private lemma rCounter_deriv_continuousOn :
    ContinuousOn (deriv rCounter) (Set.Icc (π / 6) (π / 3)) := by
  have hsub : Set.Icc (π / 6) (π / 3) ⊆ Set.Ioo 0 π := fun θ hθ =>
    ⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos, hθ.2]⟩
  have hdiff1 : ContDiffOn ℝ 1 rCounter (Set.Ioo 0 π) :=
    rCounter_contDiffOn_open.of_le (by simp)
  have hfderiv : ContinuousOn (fderivWithin ℝ rCounter (Set.Ioo 0 π)) (Set.Ioo 0 π) :=
    hdiff1.continuousOn_fderivWithin isOpen_Ioo.uniqueDiffOn le_rfl
  have hderiv_open : ContinuousOn (fun θ => fderiv ℝ rCounter θ 1) (Set.Ioo 0 π) := by
    have hcon : ContinuousOn (fderiv ℝ rCounter) (Set.Ioo 0 π) :=
      hfderiv.congr fun θ hθ => (fderivWithin_of_isOpen isOpen_Ioo hθ).symm
    exact hcon.clm_apply continuousOn_const
  have hcongr : ContinuousOn (deriv rCounter) (Set.Ioo 0 π) := by
    refine hderiv_open.congr fun θ _ => ?_
    rfl
  exact hcongr.mono hsub

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by
  have hpi3 : 3 < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  have ha : π / 6 < π / 6 + 1 / 100 := by norm_num
  have hb : π / 6 + 1 / 100 < π / 3 := by linarith
  have h12 : π / 6 < π / 3 := by linarith
  have hsqrt3_lt : √3 < 7 / 4 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3_gt : 3 / 2 < √3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hadm := rCounter_admissible
  have hr_cont : ContinuousOn rCounter (Set.Icc (π / 6) (π / 3)) := hadm.1.continuousOn
  have hdr_cont : ContinuousOn (deriv rCounter) (Set.Icc (π / 6) (π / 3)) :=
    rCounter_deriv_continuousOn
  have hsin_cont : ContinuousOn sin (Set.Icc (π / 6) (π / 3)) := continuous_sin.continuousOn
  have hJ_r_cont : ContinuousOn
      (fun θ => 1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2)))
      (Set.Icc (π / 6) (π / 3)) := by
    refine continuousOn_const.div ?_ fun θ hθ => ?_
    · refine (hsin_cont.pow 2).mul (ContinuousOn.sqrt (continuousOn_const.add ?_))
      exact (hdr_cont.div hr_cont fun x hx => (hadm.2.1 x hx).ne').pow 2
    · have hsin_pos : 0 < sin θ := sin_pos_icc hθ
      have hsq : 0 < √(1 + (deriv rCounter θ / rCounter θ) ^ 2) := by positivity
      exact mul_ne_zero (pow_ne_zero 2 hsin_pos.ne') hsq.ne'
  have hJ'_r_cont : ContinuousOn
      (fun θ => (1 / √(rCounter θ ^ 2 + deriv rCounter θ ^ 2)) * (rCounter θ ^ 2 / sin θ ^ 2))
      (Set.Icc (π / 6) (π / 3)) := by
    refine (continuousOn_const.div (ContinuousOn.sqrt ((hr_cont.pow 2).add (hdr_cont.pow 2)))
      fun θ hθ => ?_).mul ((hr_cont.pow 2).div (hsin_cont.pow 2)
      fun θ hθ => pow_ne_zero 2 (sin_pos_icc hθ).ne')
    have hrpos : 0 < rCounter θ := hadm.2.1 θ hθ
    exact ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hrpos) (sq_nonneg _)))
  have hinv_sin_cont : ContinuousOn (fun θ => 1 / sin θ) (Set.Icc (π / 6) (π / 3)) :=
    continuousOn_const.div hsin_cont fun θ hθ => (sin_pos_icc hθ).ne'
  have hinv_sin2_cont : ContinuousOn (fun θ => 1 / sin θ ^ 2) (Set.Icc (π / 6) (π / 3)) :=
    continuousOn_const.div (hsin_cont.pow 2) fun θ hθ => pow_ne_zero 2 (sin_pos_icc hθ).ne'
  have hJ_line_cont : ContinuousOn
      (fun θ => 1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2)))
      (Set.Icc (π / 6) (π / 3)) :=
    hinv_sin_cont.congr fun θ hθ => J_line_integrand hθ
  have hJ'_line_cont : ContinuousOn
      (fun θ => (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
        ((1 / sin θ) ^ 2 / sin θ ^ 2))
      (Set.Icc (π / 6) (π / 3)) :=
    hinv_sin2_cont.congr fun θ hθ => J'_line_integrand hθ
  have hsub1 : Set.Icc (π / 6) (π / 6 + 1 / 100) ⊆ Set.Icc (π / 6) (π / 3) :=
    Set.Icc_subset_Icc_right hb.le
  have hsub2 : Set.Icc (π / 6 + 1 / 100) (π / 3) ⊆ Set.Icc (π / 6) (π / 3) :=
    Set.Icc_subset_Icc_left ha.le
  intro hmain
  rcases hmain with hJ | hJ'
  · have hle := hJ (π / 6) (π / 3) 1 (by linarith) h12 (by linarith) rCounter hadm
    have hJr_split : J (π / 6) (π / 3) rCounter =
        (∫ θ in (π / 6)..(π / 6 + 1 / 100),
          1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2))) +
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2))) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hJ_r_cont.mono hsub1).intervalIntegrable_of_Icc ha.le)
        ((hJ_r_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)).symm
    have hJl_split : J (π / 6) (π / 3) (fun θ => 1 / sin θ) =
        (∫ θ in (π / 6)..(π / 6 + 1 / 100),
          1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) +
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hJ_line_cont.mono hsub1).intervalIntegrable_of_Icc ha.le)
        ((hJ_line_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)).symm
    have hleft_r : 0 ≤ ∫ θ in (π / 6)..(π / 6 + 1 / 100),
        1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2)) :=
      intervalIntegral.integral_nonneg ha.le fun _ _ => by positivity
    have hleft_l : ∫ θ in (π / 6)..(π / 6 + 1 / 100),
        1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2)) ≤
        2 * (1 / 100) := by
      calc ∫ θ in (π / 6)..(π / 6 + 1 / 100),
            1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))
          = ∫ θ in (π / 6)..(π / 6 + 1 / 100), 1 / sin θ :=
              intervalIntegral.integral_congr fun θ hθ =>
                J_line_integrand (hsub1 (Set.uIcc_of_le ha.le ▸ hθ))
        _ ≤ ∫ _ in (π / 6)..(π / 6 + 1 / 100), (2 : ℝ) := by
              refine intervalIntegral.integral_mono_on ha.le
                ((hinv_sin_cont.mono hsub1).intervalIntegrable_of_Icc ha.le)
                intervalIntegrable_const fun θ hθ => ?_
              have hsin := (sin_bounds (hsub1 hθ)).1
              rw [div_le_iff₀ (by linarith)]
              linarith
        _ = 2 * (1 / 100) := by simp; ring
    have hright_diff : (1 / 6 : ℝ) * (π / 3 - (π / 6 + 1 / 100)) ≤
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2))) -
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) := by
      have hsub_int : (∫ θ in (π / 6 + 1 / 100)..(π / 3),
            1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2))) -
          (∫ θ in (π / 6 + 1 / 100)..(π / 3),
            1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) =
          ∫ θ in (π / 6 + 1 / 100)..(π / 3), (1 / sin θ ^ 2 - 1 / sin θ) := by
        rw [← intervalIntegral.integral_sub
          ((hJ_r_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)
          ((hJ_line_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
        rw [Set.uIoc_of_le hb.le] at hθ
        have hθ_icc : θ ∈ Set.Icc (π / 6) (π / 3) := hsub2 ⟨hθ.1.le, hθ.2⟩
        have hsin_pos : 0 < sin θ := sin_pos_icc hθ_icc
        have hr_c := rCounter_eq_const_on hθ.1
        have hdr_0 := rCounter_deriv_zero hθ.1
        rw [J_line_integrand hθ_icc, hr_c, hdr_0]
        simp
      rw [hsub_int]
      calc (1 / 6 : ℝ) * (π / 3 - (π / 6 + 1 / 100))
          = ∫ _ in (π / 6 + 1 / 100)..(π / 3), (1 / 6 : ℝ) := by simp; ring
        _ ≤ ∫ θ in (π / 6 + 1 / 100)..(π / 3), (1 / sin θ ^ 2 - 1 / sin θ) := by
              refine intervalIntegral.integral_mono_on hb.le intervalIntegrable_const
                (((hinv_sin2_cont.sub hinv_sin_cont).mono hsub2).intervalIntegrable_of_Icc hb.le)
                fun θ hθ => ?_
              have hθ_icc := hsub2 hθ
              have hsin_pos : 0 < sin θ := sin_pos_icc hθ_icc
              have hsin_le : sin θ ≤ √3 / 2 := (sin_bounds hθ_icc).2
              have hsin2_le : sin θ ^ 2 ≤ 3 / 4 := by
                have hs : sin θ ^ 2 ≤ (√3 / 2) ^ 2 :=
                  pow_le_pow_left₀ hsin_pos.le hsin_le 2
                have hsq : (√3 / 2) ^ 2 = 3 / 4 := by
                  rw [div_pow, sq_sqrt (by norm_num)]
                  norm_num
                linarith
              have heq : 1 / sin θ ^ 2 - 1 / sin θ = (1 - sin θ) / sin θ ^ 2 := by
                field_simp [hsin_pos.ne']
              rw [heq, le_div_iff₀ (sq_pos_of_pos hsin_pos)]
              nlinarith
    have hgt : J (π / 6) (π / 3) (fun θ => 1 / sin θ) < J (π / 6) (π / 3) rCounter := by
      change (∫ θ in (π / 6)..(π / 3),
          1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) <
        (∫ θ in (π / 6)..(π / 3),
          1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2)))
      have h1 : J (π / 6) (π / 3) rCounter =
          (∫ θ in (π / 6)..(π / 6 + 1 / 100),
            1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2))) +
          (∫ θ in (π / 6 + 1 / 100)..(π / 3),
            1 / (sin θ ^ 2 * √(1 + (deriv rCounter θ / rCounter θ) ^ 2))) := hJr_split
      have h2 : J (π / 6) (π / 3) (fun θ => 1 / sin θ) =
          (∫ θ in (π / 6)..(π / 6 + 1 / 100),
            1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) +
          (∫ θ in (π / 6 + 1 / 100)..(π / 3),
            1 / (sin θ ^ 2 * √(1 + (deriv (fun x => 1 / sin x) θ / (1 / sin θ)) ^ 2))) := hJl_split
      unfold J at h1 h2
      linarith
    linarith
  · have hle := hJ' (π / 6) (π / 3) 1 (by linarith) h12 (by linarith) rCounter hadm
    have hJr'_split : J' (π / 6) (π / 3) rCounter =
        (∫ θ in (π / 6)..(π / 6 + 1 / 100),
          (1 / √(rCounter θ ^ 2 + deriv rCounter θ ^ 2)) * (rCounter θ ^ 2 / sin θ ^ 2)) +
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          (1 / √(rCounter θ ^ 2 + deriv rCounter θ ^ 2)) * (rCounter θ ^ 2 / sin θ ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hJ'_r_cont.mono hsub1).intervalIntegrable_of_Icc ha.le)
        ((hJ'_r_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)).symm
    have hJl'_split : J' (π / 6) (π / 3) (fun θ => 1 / sin θ) =
        (∫ θ in (π / 6)..(π / 6 + 1 / 100),
          (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
            ((1 / sin θ) ^ 2 / sin θ ^ 2)) +
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
            ((1 / sin θ) ^ 2 / sin θ ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hJ'_line_cont.mono hsub1).intervalIntegrable_of_Icc ha.le)
        ((hJ'_line_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)).symm
    have hleft_r' : 0 ≤ ∫ θ in (π / 6)..(π / 6 + 1 / 100),
        (1 / √(rCounter θ ^ 2 + deriv rCounter θ ^ 2)) * (rCounter θ ^ 2 / sin θ ^ 2) :=
      intervalIntegral.integral_nonneg ha.le fun _ _ => by positivity
    have hleft_l' : ∫ θ in (π / 6)..(π / 6 + 1 / 100),
        (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
          ((1 / sin θ) ^ 2 / sin θ ^ 2) ≤ 4 * (1 / 100) := by
      calc ∫ θ in (π / 6)..(π / 6 + 1 / 100),
            (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
              ((1 / sin θ) ^ 2 / sin θ ^ 2)
          = ∫ θ in (π / 6)..(π / 6 + 1 / 100), 1 / sin θ ^ 2 :=
              intervalIntegral.integral_congr fun θ hθ =>
                J'_line_integrand (hsub1 (Set.uIcc_of_le ha.le ▸ hθ))
        _ ≤ ∫ _ in (π / 6)..(π / 6 + 1 / 100), (4 : ℝ) := by
              refine intervalIntegral.integral_mono_on ha.le
                ((hinv_sin2_cont.mono hsub1).intervalIntegrable_of_Icc ha.le)
                intervalIntegrable_const fun θ hθ => ?_
              have hsin := (sin_bounds (hsub1 hθ)).1
              have hsin2 : 1 / 4 ≤ sin θ ^ 2 := by nlinarith
              rw [div_le_iff₀ (by positivity)]
              linarith
        _ = 4 * (1 / 100) := by simp; ring
    have hright_diff' : (4 / 21 : ℝ) * (π / 3 - (π / 6 + 1 / 100)) ≤
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          (1 / √(rCounter θ ^ 2 + deriv rCounter θ ^ 2)) * (rCounter θ ^ 2 / sin θ ^ 2)) -
        (∫ θ in (π / 6 + 1 / 100)..(π / 3),
          (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
            ((1 / sin θ) ^ 2 / sin θ ^ 2)) := by
      have hsub_int : (∫ θ in (π / 6 + 1 / 100)..(π / 3),
            (1 / √(rCounter θ ^ 2 + deriv rCounter θ ^ 2)) * (rCounter θ ^ 2 / sin θ ^ 2)) -
          (∫ θ in (π / 6 + 1 / 100)..(π / 3),
            (1 / √((1 / sin θ) ^ 2 + deriv (fun x => 1 / sin x) θ ^ 2)) *
              ((1 / sin θ) ^ 2 / sin θ ^ 2)) =
          ∫ θ in (π / 6 + 1 / 100)..(π / 3), ((2 / √3 - 1) / sin θ ^ 2) := by
        rw [← intervalIntegral.integral_sub
          ((hJ'_r_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)
          ((hJ'_line_cont.mono hsub2).intervalIntegrable_of_Icc hb.le)]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
        rw [Set.uIoc_of_le hb.le] at hθ
        have hθ_icc : θ ∈ Set.Icc (π / 6) (π / 3) := hsub2 ⟨hθ.1.le, hθ.2⟩
        have hsin_pos : 0 < sin θ := sin_pos_icc hθ_icc
        have hr_c := rCounter_eq_const_on hθ.1
        have hdr_0 := rCounter_deriv_zero hθ.1
        rw [J'_line_integrand hθ_icc, hr_c, hdr_0]
        have hpos_c : 0 < 2 / √3 := by positivity
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [sqrt_sq hpos_c.le]
        field_simp [hsin_pos.ne']
      rw [hsub_int]
      calc (4 / 21 : ℝ) * (π / 3 - (π / 6 + 1 / 100))
          = ∫ _ in (π / 6 + 1 / 100)..(π / 3), (4 / 21 : ℝ) := by simp; ring
        _ ≤ ∫ θ in (π / 6 + 1 / 100)..(π / 3), ((2 / √3 - 1) / sin θ ^ 2) := by
              refine intervalIntegral.integral_mono_on hb.le intervalIntegrable_const
                (((continuousOn_const.div (hsin_cont.pow 2)
                  fun θ hθ => pow_ne_zero 2 (sin_pos_icc hθ).ne').mono hsub2).intervalIntegrable_of_Icc
                  hb.le) fun θ hθ => ?_
              have hθ_icc := hsub2 hθ
              have hsin_pos : 0 < sin θ := sin_pos_icc hθ_icc
              have hsin_le : sin θ ≤ √3 / 2 := (sin_bounds hθ_icc).2
              have hsin2_le : sin θ ^ 2 ≤ 3 / 4 := by
                have hs : sin θ ^ 2 ≤ (√3 / 2) ^ 2 :=
                  pow_le_pow_left₀ hsin_pos.le hsin_le 2
                have hsq : (√3 / 2) ^ 2 = 3 / 4 := by
                  rw [div_pow, sq_sqrt (by norm_num)]
                  norm_num
                linarith
              have h2sqrt : 1 / 7 ≤ 2 / √3 - 1 := by
                have hsqrt_pos : 0 < √3 := by positivity
                rw [le_sub_iff_add_le]
                have h87 : (8 : ℝ) / 7 ≤ 2 / √3 := by
                  rw [div_le_div_iff₀ (by norm_num) hsqrt_pos]
                  linarith
                linarith
              rw [le_div_iff₀ (sq_pos_of_pos hsin_pos)]
              nlinarith
    have hgt' : J' (π / 6) (π / 3) (fun θ => 1 / sin θ) < J' (π / 6) (π / 3) rCounter := by
      unfold J' at hJr'_split hJl'_split ⊢
      linarith
    linarith

end OMA.S_mo_99036_proof

open OMA.S_mo_99036_proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := main_disproof
