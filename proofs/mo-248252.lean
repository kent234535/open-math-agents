import OMAStatements.S_mo_248252

/-!
# Proof of OMA.S_mo_248252.main

For any finite subset `S ⊆ (0, 1)`, let
`P(X) = (1 - X) * ∏ s ∈ S, (1 - s⁻¹ X)`.
Then `P(0) = 1`, `P'(0) = -(1 + ∑ s ∈ S, s⁻¹) ≠ 0`, and `P(s) = 0` for every `s ∈ S`.
Setting `a n = -P.coeff (n + 1)`, `b 0 = 1` (`b (n + 1) = 0`), `f x = (1 - P.eval x) / x`,
and `g x = x⁻¹` yields finite-support series matching on `S` with `a 0 ≠ 0` and `b 0 ≠ 0`.
-/

namespace OMA.P_mo_248252

open scoped BigOperators
open Polynomial Set

private noncomputable def prodPoly (S : Finset ℝ) : Polynomial ℝ :=
  ∏ s ∈ S, (1 - C s⁻¹ * X)

private lemma coeff_X_mul_zero' (p : Polynomial ℝ) : (X * p).coeff 0 = 0 := by
  simp

private lemma coeff_X_mul_one' (p : Polynomial ℝ) : (X * p).coeff 1 = p.coeff 0 := by
  simp

private lemma prodPoly_coeff_zero (S : Finset ℝ) : (prodPoly S).coeff 0 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodPoly, Polynomial.coeff_one]
  | @insert s T hs ih =>
    have hmul :
        prodPoly (insert s T) = prodPoly T - C s⁻¹ * (X * prodPoly T) := by
      simp only [prodPoly, Finset.prod_insert hs, sub_mul, one_mul, mul_assoc]
    rw [hmul, coeff_sub, coeff_C_mul, coeff_X_mul_zero', mul_zero, sub_zero, ih]

private lemma prodPoly_coeff_one (S : Finset ℝ) :
    (prodPoly S).coeff 1 = - ∑ s ∈ S, s⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodPoly, Polynomial.coeff_one]
  | @insert s T hs ih =>
    have hmul :
        prodPoly (insert s T) = prodPoly T - C s⁻¹ * (X * prodPoly T) := by
      simp only [prodPoly, Finset.prod_insert hs, sub_mul, one_mul, mul_assoc]
    rw [hmul, coeff_sub, coeff_C_mul, coeff_X_mul_one', prodPoly_coeff_zero, ih,
      Finset.sum_insert hs]
    ring

private lemma prodPoly_eval_mem {S : Finset ℝ} {s : ℝ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    (prodPoly S).eval s = 0 := by
  classical
  rw [prodPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero hs ?_
  simp [hs0]

private lemma sum_neg_coeff_succ (P : Polynomial ℝ) (h0 : P.coeff 0 = 1) (x : ℝ)
    (hx : x ≠ 0) :
    ∑ n ∈ Finset.range (P.natDegree + 1), -(P.coeff (n + 1)) * x ^ n =
      (1 - P.eval x) / x := by
  refine (eq_div_iff hx).mpr ?_
  have hmul :
      (∑ n ∈ Finset.range (P.natDegree + 1), -(P.coeff (n + 1)) * x ^ n) * x =
        - ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff (n + 1) * x ^ (n + 1) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    ring
  have hshift :
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff (n + 1) * x ^ (n + 1) +
          P.coeff 0 * x ^ 0 =
        ∑ m ∈ Finset.range (P.natDegree + 2), P.coeff m * x ^ m :=
    (Finset.sum_range_succ' (fun m => P.coeff m * x ^ m) (P.natDegree + 1)).symm
  have heval :
      ∑ m ∈ Finset.range (P.natDegree + 2), P.coeff m * x ^ m = P.eval x := by
    rw [Finset.sum_range_succ, Polynomial.eval_eq_sum_range]
    simp
  rw [hmul]
  linarith [hshift, heval, h0]

end OMA.P_mo_248252

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro S hS
  classical
  let Q : Polynomial ℝ := OMA.P_mo_248252.prodPoly S
  let P : Polynomial ℝ := (1 - Polynomial.X) * Q
  have hQ0 : Q.coeff 0 = 1 := OMA.P_mo_248252.prodPoly_coeff_zero S
  have hQ1 : Q.coeff 1 = - ∑ s ∈ S, s⁻¹ := OMA.P_mo_248252.prodPoly_coeff_one S
  have hP_eq : P = Q - Polynomial.X * Q := by
    simp only [P, sub_mul, one_mul]
  have hP0 : P.coeff 0 = 1 := by
    rw [hP_eq, Polynomial.coeff_sub, OMA.P_mo_248252.coeff_X_mul_zero', sub_zero, hQ0]
  have hP1 : P.coeff 1 = -(1 + ∑ s ∈ S, s⁻¹) := by
    rw [hP_eq, Polynomial.coeff_sub, OMA.P_mo_248252.coeff_X_mul_one', hQ0, hQ1]
    ring
  let a : ℕ → ℝ := fun n => -(P.coeff (n + 1))
  let b : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  let f : ℝ → ℝ := fun x => (1 - P.eval x) / x
  let g : ℝ → ℝ := fun x => x⁻¹
  refine ⟨f, g, a, b, ?_, ?_, ?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ s ∈ S, s⁻¹ := by
      refine Finset.sum_nonneg ?_
      intro s hs
      have hspos : (0 : ℝ) < s := (hS hs).1
      exact inv_nonneg.mpr hspos.le
    have ha0 : a 0 = 1 + ∑ s ∈ S, s⁻¹ := by
      simp only [a, zero_add, hP1, neg_neg]
    linarith
  · simp [b]
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hxne : x ≠ 0 := hx0.ne'
    constructor
    · have hzero : ∀ n ∉ Finset.range (P.natDegree + 1), a n * x ^ (n : ℝ) = 0 := by
        intro n hn
        rw [Finset.mem_range, not_lt] at hn
        have hlt : P.natDegree < n + 1 := by omega
        simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      have hfin :
          ∑ n ∈ Finset.range (P.natDegree + 1), a n * x ^ (n : ℝ) = f x := by
        calc
          ∑ n ∈ Finset.range (P.natDegree + 1), a n * x ^ (n : ℝ)
              = ∑ n ∈ Finset.range (P.natDegree + 1), -(P.coeff (n + 1)) * x ^ n := by
                refine Finset.sum_congr rfl ?_
                intro n _
                rw [Real.rpow_natCast]
          _ = f x := OMA.P_mo_248252.sum_neg_coeff_succ P hP0 x hxne
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero hzero
    · have hsingle :
          (fun n : ℕ => b n * x ^ ((n : ℝ) - 1)) = Pi.single 0 (g x) := by
        funext n
        cases n with
        | zero =>
          simp [b, g, Real.rpow_neg_one]
        | succ m =>
          simp [b]
      rw [hsingle]
      exact hasSum_single 0 (fun n hn => by simp [hn])
  · intro x hx
    have hxne : x ≠ 0 := (hS hx).1.ne'
    have hQeval : Q.eval x = 0 := OMA.P_mo_248252.prodPoly_eval_mem hx hxne
    have hPeval : P.eval x = 0 := by
      simp [P, hQeval]
    simp [f, g, hPeval, one_div]
