import OMAStatements.S_mo_470309
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Duality of Homogeneous Triebel–Lizorkin Spaces (mo-470309)

We prove all four parts of `OMA.S_mo_470309.main` from first principles:
1. Exact mixed-norm `L^p(μ; ℓ^q_s(ℤ))` duality against `L^{p'}(μ; ℓ^{q'}_{-s}(ℤ))`:
   sharp Hölder upper bound via `ENNReal.lintegral_mul_le_Lp_mul_Lq` (on `Measure.count` and `μ`),
   explicit sign-aligned unit-norm dual witness attaining equality, and supremum characterization.
2. Uniqueness of the dual smoothness exponent `σ = -s` by scaling single-band indicator tests
   across `j₀ ∈ ℤ`.
3. Overlapping-band Littlewood–Paley pairing bound with constant `2^{-s} + 1 + 2^s` via frequency
   shift equivariance of `tlNorm`.
4. Two-sided energy equivalence `1 / 2 ≤ ∑_j ψ_j^2 ≤ 1` for nonnegative dyadic partitions of
   unity with adjacent-only overlap.
-/

namespace OMA.P_mo_470309

open OMA.S_mo_470309 MeasureTheory

section Helpers

/-! ### 1. Conjugate Exponent Arithmetic and Measurability -/

private lemma holderConjugate_of_inv_add {p p' : ℝ} (hp : 1 < p) (h : 1 / p + 1 / p' = 1) :
    p.HolderConjugate p' :=
  Real.holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using h⟩

private lemma conj_sub_one_mul {p p' : ℝ} (hp : 1 < p) (h : 1 / p + 1 / p' = 1) :
    (p - 1) * p' = p := by
  have hp0 : p ≠ 0 := by linarith
  have hp'0 : p' ≠ 0 := by
    intro h0
    rw [h0, div_zero, add_zero] at h
    have : p = 1 := by field_simp [hp0] at h; linarith
    linarith
  field_simp [hp0, hp'0] at h
  linarith

private lemma conj_mixed_exp {p q q' : ℝ} (hq : 1 < q) (h : 1 / q + 1 / q' = 1) :
    q + (p - q) * q' = (p - 1) * q' := by
  have h1 := conj_sub_one_mul hq h
  linarith

private lemma conj_one_sub_mul {p p' : ℝ} (hp : 1 < p) (h : 1 / p + 1 / p' = 1) :
    (1 - p) * p' = -p := by
  have h1 := conj_sub_one_mul hp h
  linarith

private lemma measurable_tlPointwiseNorm {α : Type*} [MeasurableSpace α] (s q : ℝ)
    {F : ℤ → α → ℝ} (hF : ∀ j, Measurable (F j)) :
    Measurable (tlPointwiseNorm s q F) := by
  unfold tlPointwiseNorm
  refine (Measurable.tsum (fun j => ?_)).pow_const (1 / q)
  exact (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (hF j).norm)).pow_const q

/-! ### 2. Part (1a): Sharp Mixed-Norm Hölder Upper Bound -/

private lemma tsum_mul_le_tlPointwiseNorm {α : Type*} (s : ℝ) {q q' : ℝ}
    (hq : q.HolderConjugate q') (F G : ℤ → α → ℝ) (x : α) :
    (∑' j : ℤ, ENNReal.ofReal |F j x * G j x|) ≤
      tlPointwiseNorm s q F x * tlPointwiseNorm (-s) q' G x := by
  let f : ℤ → ENNReal := fun j => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|)
  let g : ℤ → ENNReal := fun j => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (-s)) * |G j x|)
  have hfg : ∀ j : ℤ, ENNReal.ofReal |F j x * G j x| = (f * g) j := by
    intro j
    simp only [f, g, Pi.mul_apply]
    have hnn1 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) * |F j x| := by positivity
    rw [← ENNReal.ofReal_mul hnn1]
    congr 1
    have hpow : (2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ ((j : ℝ) * (-s)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have h0 : (j : ℝ) * s + (j : ℝ) * (-s) = 0 := by ring
      rw [h0, Real.rpow_zero]
    rw [abs_mul]
    calc |F j x| * |G j x|
        = ((2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ ((j : ℝ) * (-s))) * (|F j x| * |G j x|) := by
            rw [hpow, one_mul]
      _ = (2 : ℝ) ^ ((j : ℝ) * s) * |F j x| * ((2 : ℝ) ^ ((j : ℝ) * (-s)) * |G j x|) := by ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hq
    (Measurable.of_discrete.aemeasurable : AEMeasurable f Measure.count)
    (Measurable.of_discrete.aemeasurable : AEMeasurable g Measure.count)
  simp_rw [lintegral_count] at hhold
  rw [tsum_congr hfg]
  exact hhold

private lemma lpDiagPairing_le_tlNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    {F G : ℤ → α → ℝ} (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) :
    lpDiagPairing μ F G ≤ tlNorm μ s p q F * tlNorm μ (-s) p' q' G := by
  unfold lpDiagPairing tlNorm
  calc ∫⁻ x, (∑' j : ℤ, ENNReal.ofReal |F j x * G j x|) ∂μ
      ≤ ∫⁻ x, (tlPointwiseNorm s q F * tlPointwiseNorm (-s) q' G) x ∂μ :=
        lintegral_mono (fun x => tsum_mul_le_tlPointwiseNorm s hq F G x)
    _ ≤ (∫⁻ x, (tlPointwiseNorm s q F x) ^ p ∂μ) ^ (1 / p) *
          (∫⁻ x, (tlPointwiseNorm (-s) q' G x) ^ p' ∂μ) ^ (1 / p') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
          (measurable_tlPointwiseNorm s q hF).aemeasurable
          (measurable_tlPointwiseNorm (-s) q' hG).aemeasurable

/-! ### 3. Part (1b–1c): Exact Dual Witness Attainment and Supremum Identity -/

private lemma rpow_mul_self_sub_one {a q : ℝ} (ha : 0 ≤ a) (hq : 1 < q) :
    a * a ^ (q - 1) = a ^ q := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_mul, Real.zero_rpow (by linarith : q ≠ 0)]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    calc a * a ^ (q - 1)
        = a ^ (1 : ℝ) * a ^ (q - 1) := by rw [Real.rpow_one]
      _ = a ^ (1 + (q - 1)) := (Real.rpow_add hapos 1 (q - 1)).symm
      _ = a ^ q := by congr 1; ring

private lemma ofReal_rpow_eq_rpow_ofReal {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    ENNReal.ofReal (a ^ r) = (ENNReal.ofReal a) ^ r := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha hr.le]

private lemma tlNorm_dual_attained {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : ℝ) {p p' q q' : ℝ}
    (hp : 1 < p) (hp' : 1 < p') (hpp' : 1 / p + 1 / p' = 1)
    (hq : 1 < q) (hq' : 1 < q') (hqq' : 1 / q + 1 / q' = 1)
    {F : ℤ → α → ℝ} (hF : ∀ j, Measurable (F j))
    (hpos : 0 < tlNorm μ s p q F) (htop : tlNorm μ s p q F ≠ ⊤) :
    ∃ G : ℤ → α → ℝ,
      (∀ j, Measurable (G j)) ∧
      (∀ j x, 0 ≤ F j x * G j x) ∧
      tlNorm μ (-s) p' q' G = 1 ∧
      lpDiagPairing μ F G = tlNorm μ s p q F := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp'0 : (0 : ℝ) < p' := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hq'0 : (0 : ℝ) < q' := by linarith
  set S : α → ENNReal := tlPointwiseNorm s q F
  have hSm : Measurable S := measurable_tlPointwiseNorm s q hF
  set N : ℝ := (tlNorm μ s p q F).toReal
  have hNpos : 0 < N := ENNReal.toReal_pos hpos.ne' htop
  have hNof : ENNReal.ofReal N = tlNorm μ s p q F := ENNReal.ofReal_toReal htop
  have hint_eq : ∫⁻ x, S x ^ p ∂μ = ENNReal.ofReal (N ^ p) := by
    have h1 : (tlNorm μ s p q F) ^ p = ∫⁻ x, S x ^ p ∂μ := by
      unfold tlNorm
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [← h1, ← hNof, ENNReal.ofReal_rpow_of_pos hNpos]
  have hint_ne_top : ∫⁻ x, S x ^ p ∂μ ≠ ⊤ := by
    rw [hint_eq]
    exact ENNReal.ofReal_ne_top
  have hae_fin : ∀ᵐ x ∂μ, S x ≠ ⊤ := by
    rw [ae_iff]
    by_contra hne0
    have hmeas : MeasurableSet {x | ¬S x ≠ ⊤} := (hSm (measurableSet_singleton ⊤)).compl.compl
    have htop_le : ∫⁻ _x in {x | ¬S x ≠ ⊤}, (⊤ : ENNReal) ∂μ ≤ ∫⁻ x, S x ^ p ∂μ := by
      refine le_trans (setLIntegral_mono' hmeas (fun x hx => ?_)) (setLIntegral_le_lintegral _ _)
      have hx' : S x = ⊤ := not_not.mp hx
      rw [hx', ENNReal.top_rpow_of_pos hp0]
    rw [setLIntegral_const, ENNReal.top_mul hne0] at htop_le
    exact hint_ne_top (top_le_iff.mp htop_le)
  set Sr : α → ℝ := fun x => (S x).toReal
  have hSrm : Measurable Sr := ENNReal.measurable_toReal.comp hSm
  let G : ℤ → α → ℝ := fun j x =>
    if Sr x = 0 then 0
    else
      (2 : ℝ) ^ ((j : ℝ) * s) *
        (if 0 ≤ F j x then (1 : ℝ) else -1) *
        ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) *
        (Sr x) ^ (p - q) *
        N ^ (1 - p)
  have hGm : ∀ j, Measurable (G j) := by
    intro j
    refine Measurable.ite (hSrm (measurableSet_singleton 0)) measurable_const ?_
    have hsign : Measurable (fun x => if 0 ≤ F j x then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_le measurable_const (hF j)) measurable_const measurable_const
    have hterm : Measurable (fun x => ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1)) :=
      (measurable_const.mul (hF j).norm).pow_const (q - 1)
    exact ((((measurable_const.mul hsign).mul hterm).mul (hSrm.pow_const (p - q))).mul
      measurable_const)
  have halign : ∀ j x, 0 ≤ F j x * G j x := by
    intro j x
    simp only [G]
    split_ifs with h0 h1
    · rw [mul_zero]
    · have h2 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) := by positivity
      have h3 : 0 ≤ ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) := by positivity
      have h4 : 0 ≤ (Sr x) ^ (p - q) := Real.rpow_nonneg ENNReal.toReal_nonneg _
      have h5 : 0 ≤ N ^ (1 - p) := Real.rpow_nonneg hNpos.le _
      have hprod : F j x * ((2 : ℝ) ^ ((j : ℝ) * s) * 1 *
          ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) * (Sr x) ^ (p - q) * N ^ (1 - p)) =
          F j x * ((2 : ℝ) ^ ((j : ℝ) * s) * ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) *
          (Sr x) ^ (p - q) * N ^ (1 - p)) := by ring
      rw [hprod]
      exact mul_nonneg h1 (by positivity)
    · have hneg : 0 ≤ -F j x := by linarith
      have h2 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) := by positivity
      have h3 : 0 ≤ ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) := by positivity
      have h4 : 0 ≤ (Sr x) ^ (p - q) := Real.rpow_nonneg ENNReal.toReal_nonneg _
      have h5 : 0 ≤ N ^ (1 - p) := Real.rpow_nonneg hNpos.le _
      have hprod : F j x * ((2 : ℝ) ^ ((j : ℝ) * s) * (-1) *
          ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) * (Sr x) ^ (p - q) * N ^ (1 - p)) =
          (-F j x) * ((2 : ℝ) ^ ((j : ℝ) * s) * ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) *
          (Sr x) ^ (p - q) * N ^ (1 - p)) := by ring
      rw [hprod]
      exact mul_nonneg hneg (by positivity)
  have hS_pow_q : ∀ x, (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q) = S x ^ q := by
    intro x
    simp only [S, tlPointwiseNorm]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hGnorm_ae : ∀ᵐ x ∂μ, (tlPointwiseNorm (-s) q' G x) ^ p' =
      S x ^ p * ENNReal.ofReal (N ^ (-p)) := by
    filter_upwards [hae_fin] with x hxfin
    by_cases hx0 : S x = 0
    · have hSr0 : Sr x = 0 := by simp [Sr, hx0]
      have hG0 : ∀ j, G j x = 0 := fun j => by simp [G, hSr0]
      simp only [tlPointwiseNorm, hG0, abs_zero, mul_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hq'0, tsum_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq'0),
        ENNReal.zero_rpow_of_pos hp'0, hx0, ENNReal.zero_rpow_of_pos hp0, zero_mul]
    · have hSr_pos : 0 < Sr x := ENNReal.toReal_pos hx0 hxfin
      have hSr_of : ENNReal.ofReal (Sr x) = S x := ENNReal.ofReal_toReal hxfin
      have hterm : ∀ j : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (-s)) * |G j x|) ^ q' =
            ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q *
              ENNReal.ofReal ((Sr x) ^ ((p - q) * q') * N ^ ((1 - p) * q')) := by
        intro j
        have hGabs : (2 : ℝ) ^ ((j : ℝ) * (-s)) * |G j x| =
            ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) * (Sr x) ^ (p - q) * N ^ (1 - p) := by
          simp only [G, if_neg hSr_pos.ne']
          have hsign_abs : |(if 0 ≤ F j x then (1 : ℝ) else -1)| = 1 := by
            split_ifs <;> norm_num
          have hpow1 : (2 : ℝ) ^ ((j : ℝ) * (-s)) * (2 : ℝ) ^ ((j : ℝ) * s) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have : (j : ℝ) * (-s) + (j : ℝ) * s = 0 := by ring
            rw [this, Real.rpow_zero]
          have h2pos : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) := by positivity
          have ha_nn : 0 ≤ ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) := by positivity
          have hsr_nn : 0 ≤ (Sr x) ^ (p - q) := Real.rpow_nonneg hSr_pos.le _
          have hN_nn : 0 ≤ N ^ (1 - p) := Real.rpow_nonneg hNpos.le _
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h2pos, hsign_abs, mul_one,
            abs_of_nonneg ha_nn, abs_of_nonneg hsr_nn, abs_of_nonneg hN_nn]
          calc (2 : ℝ) ^ ((j : ℝ) * (-s)) *
                ((2 : ℝ) ^ ((j : ℝ) * s) * ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) *
                  Sr x ^ (p - q) * N ^ (1 - p))
              = ((2 : ℝ) ^ ((j : ℝ) * (-s)) * (2 : ℝ) ^ ((j : ℝ) * s)) *
                  (((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) * Sr x ^ (p - q) * N ^ (1 - p)) := by ring
            _ = ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) * Sr x ^ (p - q) * N ^ (1 - p) := by
                  rw [hpow1, one_mul]
        rw [hGabs, ← ofReal_rpow_eq_rpow_ofReal (by positivity) hq'0]
        have ha_nn : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) * |F j x| := by positivity
        have hsr_nn : 0 ≤ (Sr x) ^ (p - q) := Real.rpow_nonneg hSr_pos.le _
        have hN_nn : 0 ≤ N ^ (1 - p) := Real.rpow_nonneg hNpos.le _
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg ha_nn _) hsr_nn) hN_nn,
          Real.mul_rpow (Real.rpow_nonneg ha_nn _) hsr_nn,
          ← Real.rpow_mul ha_nn, ← Real.rpow_mul hSr_pos.le, ← Real.rpow_mul hNpos.le,
          conj_sub_one_mul hq hqq', mul_assoc,
          ENNReal.ofReal_mul (Real.rpow_nonneg ha_nn _),
          ofReal_rpow_eq_rpow_ofReal ha_nn hq0]
      have hexp : (Sr x ^ ((p - 1) * q') * N ^ ((1 - p) * q')) ^ ((1 / q') * p') =
          Sr x ^ p * N ^ (-p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hSr_pos.le _) (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hSr_pos.le, ← Real.rpow_mul hNpos.le]
        have h1 : (p - 1) * q' * ((1 / q') * p') = p := by
          have := conj_sub_one_mul hp hpp'
          field_simp [hq'0.ne']
          linarith
        have h2 : (1 - p) * q' * ((1 / q') * p') = -p := by
          have := conj_one_sub_mul hp hpp'
          field_simp [hq'0.ne']
          linarith
        rw [h1, h2]
      unfold tlPointwiseNorm
      rw [tsum_congr hterm, ENNReal.tsum_mul_right, hS_pow_q x, ← hSr_of]
      calc ((ENNReal.ofReal (Sr x) ^ q *
              ENNReal.ofReal (Sr x ^ ((p - q) * q') * N ^ ((1 - p) * q'))) ^ (1 / q')) ^ p'
          = (ENNReal.ofReal (Sr x ^ q) *
              ENNReal.ofReal (Sr x ^ ((p - q) * q') * N ^ ((1 - p) * q'))) ^ ((1 / q') * p') := by
              rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hSr_pos]
        _ = ENNReal.ofReal (Sr x ^ q * (Sr x ^ ((p - q) * q') * N ^ ((1 - p) * q'))) ^
              ((1 / q') * p') := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (Sr x ^ ((p - 1) * q') * N ^ ((1 - p) * q')) ^ ((1 / q') * p') := by
              rw [← mul_assoc, ← Real.rpow_add hSr_pos, conj_mixed_exp hq hqq']
        _ = ENNReal.ofReal ((Sr x ^ ((p - 1) * q') * N ^ ((1 - p) * q')) ^ ((1 / q') * p')) := by
              rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
        _ = ENNReal.ofReal (Sr x ^ p * N ^ (-p)) := by rw [hexp]
        _ = ENNReal.ofReal (Sr x) ^ p * ENNReal.ofReal (N ^ (-p)) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hSr_pos]
  have hGnorm : tlNorm μ (-s) p' q' G = 1 := by
    unfold tlNorm
    rw [lintegral_congr_ae hGnorm_ae, lintegral_mul_const _ (hSm.pow_const p), hint_eq,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hNpos, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one, ENNReal.one_rpow]
  have hpair_ae : ∀ᵐ x ∂μ, (∑' j : ℤ, ENNReal.ofReal |F j x * G j x|) =
      S x ^ p * ENNReal.ofReal (N ^ (1 - p)) := by
    filter_upwards [hae_fin] with x hxfin
    by_cases hx0 : S x = 0
    · have hSr0 : Sr x = 0 := by simp [Sr, hx0]
      have hG0 : ∀ j, G j x = 0 := fun j => by simp [G, hSr0]
      simp only [hG0, mul_zero, abs_zero, ENNReal.ofReal_zero, tsum_zero,
        hx0, ENNReal.zero_rpow_of_pos hp0, zero_mul]
    · have hSr_pos : 0 < Sr x := ENNReal.toReal_pos hx0 hxfin
      have hSr_of : ENNReal.ofReal (Sr x) = S x := ENNReal.ofReal_toReal hxfin
      have hterm : ∀ j : ℤ,
          ENNReal.ofReal |F j x * G j x| =
            ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q *
              ENNReal.ofReal ((Sr x) ^ (p - q) * N ^ (1 - p)) := by
        intro j
        have ha_nn : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) * |F j x| := by positivity
        have h2pos : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) := by positivity
        have hsr_nn : 0 ≤ (Sr x) ^ (p - q) := Real.rpow_nonneg hSr_pos.le _
        have hN_nn : 0 ≤ N ^ (1 - p) := Real.rpow_nonneg hNpos.le _
        have habs_eq : |F j x * G j x| =
            ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q * ((Sr x) ^ (p - q) * N ^ (1 - p)) := by
          simp only [G, if_neg hSr_pos.ne']
          have hsign_abs : |(if 0 ≤ F j x then (1 : ℝ) else -1)| = 1 := by
            split_ifs <;> norm_num
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h2pos, hsign_abs,
            mul_one, abs_of_nonneg (Real.rpow_nonneg ha_nn _), abs_of_nonneg hsr_nn,
            abs_of_nonneg hN_nn]
          calc |F j x| * ((2 : ℝ) ^ ((j : ℝ) * s) *
                  ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1) * Sr x ^ (p - q) * N ^ (1 - p))
              = ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x| *
                  ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ (q - 1)) * (Sr x ^ (p - q) * N ^ (1 - p)) := by ring
            _ = ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q * (Sr x ^ (p - q) * N ^ (1 - p)) := by
                  rw [rpow_mul_self_sub_one ha_nn hq]
        rw [habs_eq, ENNReal.ofReal_mul (Real.rpow_nonneg ha_nn _),
          ofReal_rpow_eq_rpow_ofReal ha_nn hq0]
      rw [tsum_congr hterm, ENNReal.tsum_mul_right, hS_pow_q x, ← hSr_of]
      calc ENNReal.ofReal (Sr x) ^ q * ENNReal.ofReal (Sr x ^ (p - q) * N ^ (1 - p))
          = ENNReal.ofReal (Sr x ^ q) * ENNReal.ofReal (Sr x ^ (p - q) * N ^ (1 - p)) := by
              rw [ENNReal.ofReal_rpow_of_pos hSr_pos]
        _ = ENNReal.ofReal (Sr x ^ q * (Sr x ^ (p - q) * N ^ (1 - p))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (Sr x ^ p * N ^ (1 - p)) := by
              rw [← mul_assoc, ← Real.rpow_add hSr_pos, add_sub_cancel]
        _ = ENNReal.ofReal (Sr x) ^ p * ENNReal.ofReal (N ^ (1 - p)) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hSr_pos]
  have hpair : lpDiagPairing μ F G = tlNorm μ s p q F := by
    unfold lpDiagPairing
    rw [lintegral_congr_ae hpair_ae, lintegral_mul_const _ (hSm.pow_const p), hint_eq,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hNpos]
    have h1 : p + (1 - p) = 1 := by ring
    rw [h1, Real.rpow_one, hNof]
  exact ⟨G, hGm, halign, hGnorm, hpair⟩

private lemma tlNorm_eq_iSup {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : ℝ) {p p' q q' : ℝ}
    (hp : 1 < p) (hp' : 1 < p') (hpp' : 1 / p + 1 / p' = 1)
    (hq : 1 < q) (hq' : 1 < q') (hqq' : 1 / q + 1 / q' = 1)
    {F : ℤ → α → ℝ} (hF : ∀ j, Measurable (F j)) (htop : tlNorm μ s p q F ≠ ⊤) :
    tlNorm μ s p q F =
      ⨆ (G : ℤ → α → ℝ)
        (_ : (∀ j, Measurable (G j)) ∧ tlNorm μ (-s) p' q' G ≤ 1),
        lpDiagPairing μ F G := by
  have hpc := holderConjugate_of_inv_add hp hpp'
  have hqc := holderConjugate_of_inv_add hq hqq'
  apply le_antisymm
  · by_cases h0 : tlNorm μ s p q F = 0
    · rw [h0]; exact bot_le
    · rcases tlNorm_dual_attained μ s hp hp' hpp' hq hq' hqq' hF (pos_iff_ne_zero.mpr h0) htop with
        ⟨G, hGm, _, hGnorm, hGpair⟩
      exact le_iSup₂_of_le G ⟨hGm, hGnorm.le⟩ hGpair.ge
  · refine iSup₂_le (fun G hG => ?_)
    calc lpDiagPairing μ F G
        ≤ tlNorm μ s p q F * tlNorm μ (-s) p' q' G :=
          lpDiagPairing_le_tlNorm μ s hpc hqc hF hG.1
      _ ≤ tlNorm μ s p q F * 1 := mul_le_mul' le_rfl hG.2
      _ = tlNorm μ s p q F := mul_one _

/-! ### 4. Part (2): Uniqueness of the Dual Smoothness Exponent `σ = -s` -/

private lemma dual_smoothness_unique {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (hEpos : 0 < μ E) (hEtop : μ E ≠ ⊤)
    (s σ : ℝ) {p p' q q' : ℝ}
    (hp : 1 < p) (hp' : 1 < p') (hpp' : 1 / p + 1 / p' = 1)
    (hq : 1 < q) (hq' : 1 < q')
    {C : ENNReal} (hCtop : C ≠ ⊤)
    (hbound : ∀ (F G : ℤ → α → ℝ), (∀ j, Measurable (F j)) → (∀ j, Measurable (G j)) →
      lpDiagPairing μ F G ≤ C * tlNorm μ s p q F * tlNorm μ σ p' q' G) :
    σ = -s := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp'0 : (0 : ℝ) < p' := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hq'0 : (0 : ℝ) < q' := by linarith
  have hsingle : ∀ (j₀ : ℤ), (1 : ENNReal) ≤ C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ))) := by
    intro j₀
    let F : ℤ → α → ℝ := fun j x => if j = j₀ then Set.indicator E (fun _ => (1 : ℝ)) x else 0
    have hFm : ∀ j, Measurable (F j) := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        have hEq : F j = Set.indicator E (fun _ => (1 : ℝ)) := by ext x; simp [F]
        rw [hEq]; exact measurable_const.indicator hE
      · have hEq : F j = fun _ => (0 : ℝ) := by ext x; simp [F, hj]
        rw [hEq]; exact measurable_const
    have htl : ∀ (r u v : ℝ), 0 < u → 0 < v →
        tlNorm μ r u v F = ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * r)) * (μ E) ^ (1 / u) := by
      intro r u v hu hv
      have hpw : ∀ x, tlPointwiseNorm r v F x =
          Set.indicator E (fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * r))) x := by
        intro x
        unfold tlPointwiseNorm
        rw [tsum_eq_single j₀]
        · rw [← ENNReal.rpow_mul, mul_one_div_cancel hv.ne', ENNReal.rpow_one]
          by_cases hx : x ∈ E
          · simp [F, hx]
          · simp [F, hx]
        · intro j hj
          simp [F, hj, ENNReal.zero_rpow_of_pos hv]
      have hpw_u : ∀ x, (tlPointwiseNorm r v F x) ^ u =
          Set.indicator E (fun _ => ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * r)) ^ u) x := by
        intro x
        rw [hpw x]
        by_cases hx : x ∈ E
        · simp [hx]
        · simp [hx, ENNReal.zero_rpow_of_pos hu]
      unfold tlNorm
      simp_rw [hpw_u]
      rw [lintegral_indicator hE, setLIntegral_const,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hu.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hu.ne', ENNReal.rpow_one]
    have hpair : lpDiagPairing μ F F = μ E := by
      unfold lpDiagPairing
      have hpw : ∀ x, (∑' j : ℤ, ENNReal.ofReal |F j x * F j x|) =
          Set.indicator E (fun _ => (1 : ENNReal)) x := by
        intro x
        rw [tsum_eq_single j₀]
        · by_cases hx : x ∈ E
          · simp [F, hx]
          · simp [F, hx]
        · intro j hj; simp [F, hj]
      simp_rw [hpw]
      rw [lintegral_indicator hE, setLIntegral_const, one_mul]
    have h1 := hbound F F hFm hFm
    rw [hpair, htl s p q hp0 hq0, htl σ p' q' hp'0 hq'0] at h1
    have hpow_E : (μ E) ^ (1 / p) * (μ E) ^ (1 / p') = μ E := by
      rw [← ENNReal.rpow_add _ _ hEpos.ne' hEtop, hpp', ENNReal.rpow_one]
    have hpow_2 : ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * s)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * σ)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; ring
    have h2 : C * (ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * s)) * μ E ^ (1 / p)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * σ)) * μ E ^ (1 / p')) =
        (C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ)))) * μ E := by
      calc C * (ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * s)) * μ E ^ (1 / p)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * σ)) * μ E ^ (1 / p'))
          = C * (ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * s)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * σ))) *
              (μ E ^ (1 / p) * μ E ^ (1 / p')) := by ring
        _ = (C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ)))) * μ E := by
              rw [hpow_2, hpow_E]
    rw [h2] at h1
    have h3 : (1 : ENNReal) * μ E ≤ (C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ)))) * μ E := by
      rwa [one_mul]
    calc (1 : ENNReal)
        = (1 : ENNReal) * μ E / μ E := (ENNReal.mul_div_cancel_right hEpos.ne' hEtop).symm
      _ ≤ (C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ)))) * μ E / μ E :=
            ENNReal.div_le_div_right h3 (μ E)
      _ = C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ))) :=
            ENNReal.mul_div_cancel_right hEpos.ne' hEtop
  by_contra hne
  have hsum_ne : s + σ ≠ 0 := by intro h; exact hne (by linarith)
  have hCr_pos : 0 < C.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := C)]
  have hC_le : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hCtop]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_exists_neg : ∃ j₀ : ℤ, (2 : ℝ) ^ ((j₀ : ℝ) * (s + σ)) < 1 / (C.toReal + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((Real.log (C.toReal + 1) + 1) / (|s + σ| * Real.log 2))
    have habs_pos : 0 < |s + σ| := abs_pos.mpr hsum_ne
    have hmul_pos : 0 < |s + σ| * Real.log 2 := mul_pos habs_pos hlog_pos
    have hn_gt : Real.log (C.toReal + 1) < (n : ℝ) * (|s + σ| * Real.log 2) := by
      have h1 := (div_lt_iff₀ hmul_pos).mp hn
      linarith
    have hexp : C.toReal + 1 < (2 : ℝ) ^ ((n : ℝ) * |s + σ|) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc C.toReal + 1 = Real.exp (Real.log (C.toReal + 1)) := (Real.exp_log hCr_pos).symm
        _ < Real.exp (Real.log 2 * ((n : ℝ) * |s + σ|)) := Real.exp_lt_exp.mpr (by linarith)
    by_cases hpos : 0 < s + σ
    · refine ⟨-(n : ℤ), ?_⟩
      rw [abs_of_pos hpos] at hexp
      have heq : ((-(n : ℤ) : ℤ) : ℝ) * (s + σ) = -((n : ℝ) * (s + σ)) := by push_cast; ring
      rw [heq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div]
      exact one_div_lt_one_div_of_lt hCr_pos hexp
    · have hneg : s + σ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsum_ne
      refine ⟨(n : ℤ), ?_⟩
      rw [abs_of_neg hneg] at hexp
      have heq : ((n : ℤ) : ℝ) * (s + σ) = -((n : ℝ) * -(s + σ)) := by push_cast; ring
      rw [heq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div]
      exact one_div_lt_one_div_of_lt hCr_pos hexp
  rcases h_exists_neg with ⟨j₀, hj₀⟩
  have hle := hsingle j₀
  have hlt : C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ))) < 1 := by
    calc C * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ)))
        ≤ ENNReal.ofReal (C.toReal + 1) * ENNReal.ofReal ((2 : ℝ) ^ ((j₀ : ℝ) * (s + σ))) :=
          mul_le_mul' hC_le le_rfl
      _ = ENNReal.ofReal ((C.toReal + 1) * (2 : ℝ) ^ ((j₀ : ℝ) * (s + σ))) := by
          rw [ENNReal.ofReal_mul hCr_pos.le]
      _ < ENNReal.ofReal 1 := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
          have := mul_lt_mul_of_pos_left hj₀ hCr_pos
          rwa [mul_one_div_cancel hCr_pos.ne'] at this
      _ = 1 := ENNReal.ofReal_one
  exact not_lt_of_ge hle hlt

/-! ### 5. Part (3): Overlapping-Band Littlewood–Paley Pairing Bound -/

private lemma tlNorm_shift {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (δ : ℤ) (G : ℤ → α → ℝ) :
    tlNorm μ (-s) p q (fun j x => G (j + δ) x) =
      ENNReal.ofReal ((2 : ℝ) ^ ((δ : ℝ) * s)) * tlNorm μ (-s) p q G := by
  have hpw : ∀ x, tlPointwiseNorm (-s) q (fun j x => G (j + δ) x) x =
      ENNReal.ofReal ((2 : ℝ) ^ ((δ : ℝ) * s)) * tlPointwiseNorm (-s) q G x := by
    intro x
    unfold tlPointwiseNorm
    have hreidx : (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (-s)) * |G (j + δ) x|) ^ q) =
        ENNReal.ofReal ((2 : ℝ) ^ ((δ : ℝ) * s)) ^ q *
          (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (-s)) * |G k x|) ^ q) := by
      rw [← ENNReal.tsum_mul_left]
      calc (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (-s)) * |G (j + δ) x|) ^ q)
          = ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((δ : ℝ) * s)) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ (((j + δ : ℤ) : ℝ) * (-s)) * |G (j + δ) x|) ^ q := by
            refine tsum_congr (fun j => ?_)
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            push_cast; ring
        _ = ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((δ : ℝ) * s)) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (-s)) * |G k x|) ^ q :=
            (Equiv.addRight δ).tsum_eq (fun k =>
              ENNReal.ofReal ((2 : ℝ) ^ ((δ : ℝ) * s)) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (-s)) * |G k x|) ^ q)
    rw [hreidx, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  unfold tlNorm
  simp_rw [hpw, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma lpOverlapPairing_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : ℝ) {p p' q q' : ℝ}
    (hp : 1 < p) (hp' : 1 < p') (hpp' : 1 / p + 1 / p' = 1)
    (hq : 1 < q) (hq' : 1 < q') (hqq' : 1 / q + 1 / q' = 1)
    {F G : ℤ → α → ℝ} (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) :
    lpOverlapPairing μ F G ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
        tlNorm μ s p q F * tlNorm μ (-s) p' q' G := by
  have hpc := holderConjugate_of_inv_add hp hpp'
  have hqc := holderConjugate_of_inv_add hq hqq'
  have hp'0 : (0 : ℝ) < p' := by linarith
  have hq'0 : (0 : ℝ) < q' := by linarith
  let Gm : ℤ → α → ℝ := fun j x => G (j + (-1)) x
  let Gp : ℤ → α → ℝ := fun j x => G (j + 1) x
  have hGmm : ∀ j, Measurable (Gm j) := fun j => hG (j + (-1))
  have hGpm : ∀ j, Measurable (Gp j) := fun j => hG (j + 1)
  have hsplit : lpOverlapPairing μ F G =
      lpDiagPairing μ F Gm + lpDiagPairing μ F G + lpDiagPairing μ F Gp := by
    unfold lpOverlapPairing lpDiagPairing
    have hpt : ∀ x, (∑' j : ℤ,
        (ENNReal.ofReal |F j x * G (j - 1) x| +
         ENNReal.ofReal |F j x * G j x| +
         ENNReal.ofReal |F j x * G (j + 1) x|)) =
        (∑' j : ℤ, ENNReal.ofReal |F j x * Gm j x|) +
        (∑' j : ℤ, ENNReal.ofReal |F j x * G j x|) +
        (∑' j : ℤ, ENNReal.ofReal |F j x * Gp j x|) := by
      intro x
      simp only [Gm, Gp, ← sub_eq_add_neg]
      rw [ENNReal.tsum_add, ENNReal.tsum_add]
    simp_rw [hpt]
    have hm1 : Measurable (fun x => ∑' j : ℤ, ENNReal.ofReal |F j x * Gm j x|) :=
      Measurable.tsum (fun j => ENNReal.measurable_ofReal.comp ((hF j).mul (hGmm j)).norm)
    have hm2 : Measurable (fun x => ∑' j : ℤ, ENNReal.ofReal |F j x * G j x|) :=
      Measurable.tsum (fun j => ENNReal.measurable_ofReal.comp ((hF j).mul (hG j)).norm)
    have hm12 : Measurable (fun x =>
        (∑' j : ℤ, ENNReal.ofReal |F j x * Gm j x|) +
        (∑' j : ℤ, ENNReal.ofReal |F j x * G j x|)) := hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1]
  rw [hsplit]
  have h1 := lpDiagPairing_le_tlNorm μ s hpc hqc hF hGmm
  have h2 := lpDiagPairing_le_tlNorm μ s hpc hqc hF hG
  have h3 := lpDiagPairing_le_tlNorm μ s hpc hqc hF hGpm
  rw [tlNorm_shift μ s hp'0 hq'0 (-1) G] at h1
  rw [tlNorm_shift μ s hp'0 hq'0 1 G] at h3
  have hc_m : ((-1 : ℤ) : ℝ) * s = -s := by norm_num
  have hc_p : ((1 : ℤ) : ℝ) * s = s := by norm_num
  rw [hc_m] at h1
  rw [hc_p] at h3
  calc lpDiagPairing μ F Gm + lpDiagPairing μ F G + lpDiagPairing μ F Gp
      ≤ tlNorm μ s p q F * (ENNReal.ofReal ((2 : ℝ) ^ (-s)) * tlNorm μ (-s) p' q' G) +
        tlNorm μ s p q F * tlNorm μ (-s) p' q' G +
        tlNorm μ s p q F * (ENNReal.ofReal ((2 : ℝ) ^ s) * tlNorm μ (-s) p' q' G) :=
          add_le_add (add_le_add h1 h2) h3
    _ = (ENNReal.ofReal ((2 : ℝ) ^ (-s)) + 1 + ENNReal.ofReal ((2 : ℝ) ^ s)) *
          tlNorm μ s p q F * tlNorm μ (-s) p' q' G := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
          tlNorm μ s p q F * tlNorm μ (-s) p' q' G := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### 6. Part (4): Dyadic Partition of Unity Energy Equivalence -/

private lemma dyadic_pou_energy_equiv {ψ : ℤ → ℝ}
    (hnn : ∀ j, 0 ≤ ψ j)
    (hoverlap : ∀ j k : ℤ, 1 < |j - k| → ψ j * ψ k = 0)
    (hsum : HasSum ψ 1) :
    HasSum (fun j => ψ j ^ 2) (∑' j : ℤ, ψ j ^ 2) ∧
      (1 : ℝ) / 2 ≤ (∑' j : ℤ, ψ j ^ 2) ∧ (∑' j : ℤ, ψ j ^ 2) ≤ 1 := by
  have hex : ∃ j₀ : ℤ, ψ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : HasSum ψ 0 := by
      have hψ0 : ψ = fun _ : ℤ => (0 : ℝ) := funext hall
      rw [hψ0]
      exact hasSum_zero
    have h10 : (1 : ℝ) = 0 := hsum.unique h0
    norm_num at h10
  rcases hex with ⟨j₀, hj₀⟩
  have houtside : ∀ k : ℤ, k ≠ j₀ - 1 → k ≠ j₀ → k ≠ j₀ + 1 → ψ k = 0 := by
    intro k h1 h2 h3
    have hgt : 1 < |j₀ - k| := by
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have : 2 ≤ j₀ - k := by omega
        rw [abs_of_pos (by omega)]; omega
      · have : 2 ≤ k - j₀ := by omega
        rw [abs_of_neg (by omega)]; omega
    exact (mul_eq_zero.mp (hoverlap j₀ k hgt)).resolve_left hj₀
  have hpair_zero : ψ (j₀ - 1) = 0 ∨ ψ (j₀ + 1) = 0 := by
    have hgt : 1 < |(j₀ - 1) - (j₀ + 1)| := by
      have : (j₀ - 1) - (j₀ + 1) = -2 := by ring
      rw [this]; norm_num
    exact mul_eq_zero.mp (hoverlap (j₀ - 1) (j₀ + 1) hgt)
  have htwo : ∃ a b : ℤ, a ≠ b ∧ ∀ k : ℤ, k ∉ ({a, b} : Finset ℤ) → ψ k = 0 := by
    rcases hpair_zero with hm | hp
    · refine ⟨j₀, j₀ + 1, by omega, fun k hk => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hkm : k = j₀ - 1
      · rw [hkm, hm]
      · exact houtside k hkm hk.1 hk.2
    · refine ⟨j₀ - 1, j₀, by omega, fun k hk => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hkp : k = j₀ + 1
      · rw [hkp, hp]
      · exact houtside k hk.1 hk.2 hkp
  rcases htwo with ⟨a, b, hab, hsupp⟩
  have hsum_fin : HasSum ψ (∑ k ∈ ({a, b} : Finset ℤ), ψ k) :=
    hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hsupp
  have hab_sum : ψ a + ψ b = 1 := by
    have h1 := hsum_fin.unique hsum
    rwa [Finset.sum_pair hab] at h1
  have hsupp2 : ∀ k : ℤ, k ∉ ({a, b} : Finset ℤ) → ψ k ^ 2 = 0 := by
    intro k hk; rw [hsupp k hk]; norm_num
  have hsum2 : HasSum (fun j => ψ j ^ 2) (ψ a ^ 2 + ψ b ^ 2) := by
    have h : HasSum (fun j => ψ j ^ 2) (∑ k ∈ ({a, b} : Finset ℤ), ψ k ^ 2) :=
      hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hsupp2
    rwa [Finset.sum_pair hab] at h
  have htsum2 : (∑' j : ℤ, ψ j ^ 2) = ψ a ^ 2 + ψ b ^ 2 := hsum2.tsum_eq
  refine ⟨by rwa [htsum2], ?_, ?_⟩
  · rw [htsum2]
    nlinarith [sq_nonneg (ψ a - ψ b)]
  · rw [htsum2]
    nlinarith [hnn a, hnn b]

end Helpers

end OMA.P_mo_470309

open OMA.S_mo_470309 OMA.P_mo_470309 in
theorem OMA.solution : type_of% @OMA.S_mo_470309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Exact mixed-norm duality characterization
    intro α _ μ s p p' q q' hp hp' hpp' hq hq' hqq'
    refine ⟨?_, ?_, ?_⟩
    · intro F G hF hG
      exact lpDiagPairing_le_tlNorm μ s
        (holderConjugate_of_inv_add hp hpp') (holderConjugate_of_inv_add hq hqq') hF hG
    · intro F hF hpos htop
      exact tlNorm_dual_attained μ s hp hp' hpp' hq hq' hqq' hF hpos htop
    · intro F hF htop
      exact tlNorm_eq_iSup μ s hp hp' hpp' hq hq' hqq' hF htop
  · -- Part (2): Uniqueness of the dual smoothness exponent `σ = -s`
    intro α _ μ E hE hEpos hEtop s σ p p' q q' hp hp' hpp' hq hq' _hqq' ⟨C, hCtop, hbound⟩
    exact dual_smoothness_unique μ hE hEpos hEtop s σ hp hp' hpp' hq hq' hCtop hbound
  · -- Part (3): Overlapping-band Littlewood–Paley pairing bound
    intro α _ μ s p p' q q' hp hp' hpp' hq hq' hqq' F G hF hG
    exact lpOverlapPairing_bound μ s hp hp' hpp' hq hq' hqq' hF hG
  · -- Part (4): Dyadic partition of unity energy equivalence
    intro ψ hnn hoverlap hsum
    exact dyadic_pou_energy_equiv hnn hoverlap hsum
