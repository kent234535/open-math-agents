import OMAStatements.S_mo_239682

/-!
# Proof of OMA.S_mo_239682.main

We factor `r ^ s` out of `∑ j ∈ Finset.range n, r ^ (s + j)`, apply the finite geometric sum
identity `(∑ j, r ^ j) * (r - 1) = r ^ n - 1`, and bound `‖r ^ n - 1‖ ≤ ‖r‖ ^ n + 1 = 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hr1_pos : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eq : (∑ j ∈ Finset.range n, r ^ (s + j)) = r ^ s * ∑ j ∈ Finset.range n, r ^ j := by
    simp_rw [pow_add, ← Finset.mul_sum]
  have hnorm_geom : ‖∑ j ∈ Finset.range n, r ^ j‖ * ‖r - 1‖ = ‖r ^ n - 1‖ := by
    rw [← norm_mul, geom_sum_mul r n]
  have hrn1_le : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖r‖ ^ n + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hr, one_pow]; norm_num
  have hsum_norm : ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ ≤ 2 / ‖r - 1‖ := by
    rw [hsum_eq, norm_mul, norm_pow, hr, one_pow, one_mul, le_div_iff₀ hr1_pos, hnorm_geom]
    exact hrn1_le
  rw [norm_div, Complex.norm_natCast]
  calc ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ / (n : ℝ)
      ≤ (2 / ‖r - 1‖) / (n : ℝ) := div_le_div_of_nonneg_right hsum_norm hn_pos.le
    _ = 2 / ((n : ℝ) * ‖r - 1‖) := by rw [div_div, mul_comm]
