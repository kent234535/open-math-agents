import OMAStatements.S_mo_261287
import Mathlib

/-!
# Proof for MathOverflow 261287

Source: https://mathoverflow.net/questions/261287

Given a sequence `m : ℕ → ℝ` satisfying a finite linear recurrence of length `d` whose
characteristic polynomial annihilates `roots : Fin d → ℝ` and whose initial values match the
weighted power sums `∑ i, weights i * roots i ^ j` (`weights i ≥ 0`), strong induction shows
`m k = ∑ i, weights i * roots i ^ k` for all `k : ℕ`. Taking `μ` to be the finite atomic
measure `∑ i, ENNReal.ofReal (weights i) • Measure.dirac (roots i)` resolves the Hamburger
moment problem for `m`.
-/

open MeasureTheory

namespace OMA.P_mo_261287

private theorem mo_261287_proof : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c roots weights _ hw hchar hrec hinit
  have hm : ∀ n : ℕ, m n = ∑ i : Fin d, weights i * roots i ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < d
      · exact hinit ⟨n, hn⟩
      · have hge : d ≤ n := Nat.le_of_not_lt hn
        let k := n - d
        have hnk : n = k + d := (Nat.sub_add_cancel hge).symm
        rw [hnk, hrec k]
        have hsub : ∀ j : Fin d, m (k + (j : ℕ)) =
            ∑ i : Fin d, weights i * roots i ^ (k + (j : ℕ)) := fun j =>
          ih (k + (j : ℕ)) (hnk ▸ Nat.add_lt_add_left j.isLt k)
        simp_rw [hsub, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (∑ j : Fin d, c j * (weights i * roots i ^ (k + (j : ℕ))))
            = weights i * roots i ^ k * ∑ j : Fin d, c j * roots i ^ (j : ℕ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_add]
              ring
          _ = weights i * roots i ^ k * roots i ^ d := by rw [← hchar i]
          _ = weights i * roots i ^ (k + d) := by rw [pow_add]; ring
  let μ : Measure ℝ := ∑ i : Fin d, ENNReal.ofReal (weights i) • Measure.dirac (roots i)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top
  refine ⟨μ, hfin, fun k => ?_⟩
  have hint_term : ∀ i : Fin d,
      Integrable (fun x : ℝ => x ^ k) (ENNReal.ofReal (weights i) • Measure.dirac (roots i)) :=
    fun i =>
      (integrable_dirac' (continuous_pow k).stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr fun i _ => hint_term i, ?_⟩
  rw [integral_finsetSum_measure (fun i _ => hint_term i)]
  simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw _)]
  exact (hm k).symm

end OMA.P_mo_261287

open OMA.P_mo_261287

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := mo_261287_proof
