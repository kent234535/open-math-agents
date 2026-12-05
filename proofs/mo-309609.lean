import OMAStatements.S_mo_309609

namespace OMA.P_mo_309609

open scoped BigOperators

private noncomputable def sqrtCoeff {k : Type} [Field k] (w : PowerSeries k) : ℕ → k
  | 0 => 1
  | n + 1 =>
      (PowerSeries.coeff (n + 1) w -
        ∑ j ∈ Finset.range n,
          if _ : j < n then sqrtCoeff w (j + 1) * sqrtCoeff w (n - j) else 0) / 2
termination_by n => n
decreasing_by all_goals omega

private lemma sqrtCoeff_zero {k : Type} [Field k] (w : PowerSeries k) :
    sqrtCoeff w 0 = 1 := by
  simp [sqrtCoeff]

private lemma sqrtCoeff_succ {k : Type} [Field k] (w : PowerSeries k) (n : ℕ) :
    sqrtCoeff w (n + 1) =
      (PowerSeries.coeff (n + 1) w -
        ∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j)) / 2 := by
  conv_lhs => unfold sqrtCoeff
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dif_pos (Finset.mem_range.mp hj)]

private lemma mk_sqrtCoeff_sq {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (w : PowerSeries k)
    (hw0 : PowerSeries.constantCoeff w = 1) :
    (PowerSeries.mk (sqrtCoeff w)) ^ 2 = w := by
  let v := PowerSeries.mk (sqrtCoeff w)
  change v ^ 2 = w
  rw [sq]
  ext m
  rw [PowerSeries.coeff_mul]
  cases m with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_mk, sqrtCoeff_zero,
      mul_one, PowerSeries.coeff_zero_eq_constantCoeff, hw0]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i v * PowerSeries.coeff j v)]
    simp only [v, PowerSeries.coeff_mk]
    rw [Finset.sum_range_succ, Nat.sub_self, sqrtCoeff_zero, mul_one,
      Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero, sqrtCoeff_zero, one_mul]
    have hmid :
        (∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n + 1 - (j + 1))) =
          ∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hmid, sqrtCoeff_succ]
    have hsum :
        (∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j)) +
            (PowerSeries.coeff (n + 1) w -
              ∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j)) / 2 +
          (PowerSeries.coeff (n + 1) w -
            ∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j)) / 2 =
          (∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j)) +
            ((PowerSeries.coeff (n + 1) w -
              ∑ j ∈ Finset.range n, sqrtCoeff w (j + 1) * sqrtCoeff w (n - j)) / 2 * 2) := by
      rw [mul_two, add_assoc]
    rw [hsum, div_mul_cancel₀ _ h2, add_sub_cancel]

/-- In characteristic not `2`, solves `v ^ 2 = u / u(0)` term-by-term by strong recursion
on `ℕ` using `v₀ = 1` and `v_{n+1} = ((u/u(0))_{n+1} - ∑_{1 ≤ j ≤ n} v_j v_{n+1-j}) / 2`. -/
theorem solution_main : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu0
  let c := PowerSeries.constantCoeff u
  let w := PowerSeries.C c⁻¹ * u
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    simp only [w, map_mul, PowerSeries.constantCoeff_C]
    exact inv_mul_cancel₀ hu0
  refine ⟨PowerSeries.mk (sqrtCoeff w), ?_, ?_⟩
  · exact sqrtCoeff_zero w
  · rw [mk_sqrtCoeff_sq h2 w hw0]
    simp only [w, c, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu0, map_one, one_mul]

end OMA.P_mo_309609

theorem OMA.solution : type_of% @OMA.S_mo_309609.main :=
  OMA.P_mo_309609.solution_main
