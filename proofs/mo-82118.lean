import OMAStatements.S_mo_82118

/-!
# Proof of mo-82118 (Binomial averages with an exact tail bound)

For any `n`, `p ∈ [0, 1]`, and `r, γ > 0`:
1. The expectation with respect to `(PMF.binomial p hp n).toMeasure` over the finite space
   `Fin (n + 1)` equals the finite weighted sum `∑ m, weight n p hp m * response second r γ m`.
2. Every value `response second r γ m` satisfies `|response second r γ m| ≤ 1`, because
   `w = m / (m + 1) ∈ [0, 1]` and `z = exp(-((2^(((m+1)/m)*r) - 1)/γ)) ∈ [0, 1]` for `m ≥ 1`.
   Splitting `Finset.univ` into `A` and `Aᶜ` then bounds the truncation error by `∑ m ∈ Aᶜ, weight n p hp m`.
-/

namespace OMA.P_mo_82118

open MeasureTheory
open scoped NNReal

private theorem abs_response_le_one
    (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    |OMA.S_mo_82118.response second r γ m| ≤ 1 := by
  by_cases hm : m = 0
  · subst hm
    simp [OMA.S_mo_82118.response]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    set z : ℝ := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)
    set w : ℝ := (m : ℝ) / ((m : ℝ) + 1)
    have hw0 : 0 ≤ w := div_nonneg hm_pos.le hm1_pos.le
    have hw1 : w ≤ 1 := (div_le_one hm1_pos).mpr (by linarith)
    have hexp_nonneg : 0 ≤ ((m : ℝ) + 1) / m * r :=
      mul_nonneg (div_nonneg hm1_pos.le hm_pos.le) hr.le
    have hpow_ge : 1 ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
      Real.one_le_rpow (by norm_num) hexp_nonneg
    have harg_nonpos : -((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hγ.le
      linarith
    have hz0 : 0 ≤ z := Real.exp_nonneg _
    have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr harg_nonpos
    have hresp : OMA.S_mo_82118.response second r γ m =
        if second then w * (z ^ (m - 1) - z ^ m) else w * z := by
      simp [OMA.S_mo_82118.response, hm, z, w]
    rw [hresp]
    cases second
    · dsimp
      have hmul0 : 0 ≤ w * z := mul_nonneg hw0 hz0
      have hmul1 : w * z ≤ 1 := by
        calc
          w * z ≤ 1 * 1 := mul_le_mul hw1 hz1 hz0 zero_le_one
          _ = 1 := one_mul 1
      rw [abs_of_nonneg hmul0]
      exact hmul1
    · dsimp
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
      have hzm_le : z ^ m ≤ z ^ (m - 1) := by
        calc
          z ^ m = z ^ (m - 1 + 1) := by rw [hm_eq]
          _ = z ^ (m - 1) * z := pow_succ z (m - 1)
          _ ≤ z ^ (m - 1) * 1 := mul_le_mul_of_nonneg_left hz1 (pow_nonneg hz0 _)
          _ = z ^ (m - 1) := mul_one _
      have hz_diff0 : 0 ≤ z ^ (m - 1) - z ^ m := sub_nonneg.mpr hzm_le
      have hz_diff1 : z ^ (m - 1) - z ^ m ≤ 1 := by
        have hp1 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0 hz1
        have hp0 : 0 ≤ z ^ m := pow_nonneg hz0 _
        linarith
      have hmul0 : 0 ≤ w * (z ^ (m - 1) - z ^ m) := mul_nonneg hw0 hz_diff0
      have hmul1 : w * (z ^ (m - 1) - z ^ m) ≤ 1 := by
        calc
          w * (z ^ (m - 1) - z ^ m) ≤ 1 * 1 := mul_le_mul hw1 hz_diff1 hz_diff0 zero_le_one
          _ = 1 := one_mul 1
      rw [abs_of_nonneg hmul0]
      exact hmul1

theorem main_proof : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  have hE_gen : ∀ q : PMF (Fin (n + 1)),
      (∫ m, OMA.S_mo_82118.response second r γ m ∂q.toMeasure) =
        ∑ m : Fin (n + 1), (q m).toReal * OMA.S_mo_82118.response second r γ m := by
    intro q
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [smul_eq_mul, Measure.real_def]
    rw [PMF.toMeasure_apply_singleton q m (measurableSet_singleton m)]
  dsimp only
  rw [hE_gen]
  change (∑ m : Fin (n + 1),
      OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m) =
    (∑ m : Fin (n + 1),
      OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m) ∧
    |(∑ m : Fin (n + 1),
      OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m) -
      ∑ m ∈ A, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m| ≤
      ∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m
  refine ⟨rfl, ?_⟩
  have hsplit := Finset.sum_add_sum_compl A
    (fun m : Fin (n + 1) =>
      OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m)
  have hsub :
      (∑ m : Fin (n + 1),
          OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m) -
        (∑ m ∈ A,
          OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m) =
        ∑ m ∈ Aᶜ,
          OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m := by
    linarith
  rw [hsub]
  calc
    |∑ m ∈ Aᶜ,
        OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m|
        ≤ ∑ m ∈ Aᶜ,
            |OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          have hw0 : 0 ≤ OMA.S_mo_82118.weight n p hp m := ENNReal.toReal_nonneg
          rw [abs_mul, abs_of_nonneg hw0]
          calc
            OMA.S_mo_82118.weight n p hp m * |OMA.S_mo_82118.response second r γ m|
                ≤ OMA.S_mo_82118.weight n p hp m * 1 :=
                  mul_le_mul_of_nonneg_left (abs_response_le_one second r γ hr hγ m) hw0
            _ = OMA.S_mo_82118.weight n p hp m := mul_one _

end OMA.P_mo_82118

theorem OMA.solution : type_of% @OMA.S_mo_82118.main :=
  OMA.P_mo_82118.main_proof
