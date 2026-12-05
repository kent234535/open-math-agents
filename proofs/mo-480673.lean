import OMAStatements.S_mo_480673
import Mathlib

/-!
Proof of `OMA.S_mo_480673.main`:
Expanding `‖∑_{n=0}^N exp(2πi 2^n x)‖^2 = (S * conj S).re` gives
`∑_{m=0}^N ∑_{n=0}^N cos(2π(2^m - 2^n)x)`.
Integrating termwise over `[0, 1]`, diagonal terms `m = n` integrate to `1`,
while off-diagonal terms `m ≠ n` have nonzero integer frequency `2^m - 2^n` and
integrate to `0`, leaving total `N + 1`.
-/

namespace OMA.Proof_mo_480673

open Real

private theorem norm_sq_sum_exp (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range (N + 1),
      Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 =
    ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
      Real.cos (2 * π * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x)) := by
  let e : ℕ → ℂ := fun n => Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))
  let S : ℂ := ∑ n ∈ Finset.range (N + 1), e n
  have hnorm : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_eq_norm_sq S).symm
  have hS : S * starRingEnd ℂ S =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), e m * starRingEnd ℂ (e n) := by
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [hnorm, hS, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hconj : starRingEnd ℂ (e n) =
      Complex.exp (-(2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))) := by
    dsimp [e]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmul : e m * starRingEnd ℂ (e n) =
      Complex.exp ((((2 * π * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x) : ℝ) : ℂ)) * Complex.I) := by
    rw [hconj]
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I_re]

private theorem integral_cos_freq (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * π * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x)) =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [if_neg hmn]
    let c : ℝ := 2 * π * ((2 : ℝ) ^ m - (2 : ℝ) ^ n)
    have hpow_ne : (2 : ℝ) ^ m ≠ (2 : ℝ) ^ n := by
      intro heq
      exact hmn ((strictMono_nat_of_lt_succ (fun k => by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])).injective heq)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (sub_ne_zero.mpr hpow_ne)
    let F : ℝ → ℝ := fun x => Real.sin (c * x) / c
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * x) * c) x :=
        (Real.hasDerivAt_sin (c * x)).comp x h1
      simpa [F, hc, mul_div_cancel_right₀] using h2.div_const c
    have hint : IntervalIntegrable (fun x => Real.cos (c * x)) MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hftc : ∫ x in (0 : ℝ)..1, Real.cos (c * x) = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hring : ∀ x : ℝ, 2 * π * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x) = c * x := fun x => by
      dsimp [c]; ring
    simp_rw [hring, hftc]
    have hsin1 : Real.sin (c * 1) = 0 := by
      let k : ℤ := 2 * ((2 : ℤ) ^ m - (2 : ℤ) ^ n)
      have hck : c * 1 = (k : ℝ) * π := by
        dsimp [c, k]
        push_cast
        ring
      rw [hck]
      exact Real.sin_int_mul_pi k
    rw [mul_one] at hsin1
    simp [F, hsin1]

end OMA.Proof_mo_480673

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  have hint_fn : ∀ x : ℝ,
      ‖∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        Real.cos (2 * Real.pi * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x)) :=
    OMA.Proof_mo_480673.norm_sq_sum_exp N
  simp_rw [hint_fn]
  rw [intervalIntegral.integral_finsetSum]
  · have hswap :
        (∑ m ∈ Finset.range (N + 1),
          ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1),
            Real.cos (2 * Real.pi * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x))) =
        ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      exact intervalIntegral.integral_finsetSum fun n _ =>
        Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hswap]
    simp_rw [OMA.Proof_mo_480673.integral_cos_freq]
    have hinner : ∀ m ∈ Finset.range (N + 1),
        (∑ n ∈ Finset.range (N + 1), if m = n then (1 : ℝ) else 0) = 1 := by
      intro m hm
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hne; exact if_neg hne.symm
      · intro hnot; exact absurd hm hnot
    rw [Finset.sum_congr rfl hinner]
    simp
  · intro m _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
