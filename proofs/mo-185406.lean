import OMAStatements.S_mo_185406
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_mo_185406 Real intervalIntegral

private theorem ibp (f : ℝ → ℝ) (h : ContDiff ℝ 2 f) (n : ℕ) :
    (n : ℝ)^2 * coeff f n = deriv f π * (-1)^n - deriv f 0 - coeff (deriv (deriv f)) n := by
  have h' : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from h).deriv'
  have h'' : ContDiff ℝ 0 (deriv (deriv f)) :=
    (show ContDiff ℝ (0+1) (deriv f) from h').deriv'
  have hx (x : ℝ) : HasDerivAt (fun t : ℝ => n*t) (n : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
  have hs := integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    (u := f) (v := fun x => sin (n*x)) (u' := deriv f) (v' := fun x => cos (n*x) * n)
    (fun x _ => (h.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hx x).sin) (h'.continuous.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hc := integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    (u := deriv f) (v := fun x => cos (n*x)) (u' := deriv (deriv f))
    (v' := fun x => -sin (n*x) * n)
    (fun x _ => (h'.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hx x).cos) (h''.continuous.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [← mul_assoc, integral_mul_const, sin_nat_mul_pi, mul_zero, sin_zero, sub_zero,
    zero_sub] at hs
  simp only [← mul_assoc, integral_mul_const, mul_neg, integral_neg, cos_nat_mul_pi,
    mul_zero, cos_zero, mul_one] at hc
  unfold coeff
  linear_combination (n : ℝ) * hs + hc

theorem OMA.solution : type_of% @OMA.S_mo_185406.main := by
  rintro ⟨g,hg,he⟩
  let d := deriv (deriv g)
  have hg' : ContDiff ℝ 1 (deriv g) := (show ContDiff ℝ (1+1) g from hg).deriv'
  have hd : Continuous d := (show ContDiff ℝ (0+1) (deriv g) from hg').deriv'.continuous
  let B := ∫ x in (0 : ℝ)..π, |d x|
  obtain ⟨k,hk⟩ := exists_nat_gt (deriv g π + deriv g 0 + B)
  let n := 2*k + 1
  have hodd : (-1 : ℝ)^n = -1 := by simp [n, pow_succ, pow_mul]
  have ex : (n : ℝ)^2 * coeff (fun x => x) n = -2 := by
    have e := ibp (fun x => x) contDiff_id n
    rw [hodd] at e
    norm_num [deriv_id'', deriv_const', coeff] at e ⊢
    exact e
  have eg := ibp g hg n
  rw [he n (by unfold n; omega), hodd] at eg
  have bd : coeff d n ≤ B := by
    apply integral_mono_on pi_pos.le
      ((hd.mul (show Continuous (fun x : ℝ => cos (n*x)) by fun_prop)).intervalIntegrable _ _)
      (hd.abs.intervalIntegrable _ _)
    intro x _
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
  change coeff (deriv (deriv g)) n ≤ B at bd
  have hn : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by unfold n; omega)
  have kn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have eq : 2 * (n : ℝ) = deriv g π + deriv g 0 + coeff (deriv (deriv g)) n := by
    linear_combination (n : ℝ) * ex - eg
  linarith
