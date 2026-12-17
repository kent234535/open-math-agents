import OMAStatements.S_mo_285121
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Proof of MathOverflow 285121: `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)`

We prove all parts of the formal statement:
1. General `a > 0` convergence of `₄F₃(a, a, a, a; a + 1, a + 1, 2a; 1)` and
   `₃F₂(a, a, a; a + 1, 2a; 1)` via an elementary monotonicity bound on
   `(n + K) * (a)_n^2 / ((2a)_n n!)`, together with the exact termwise Gamma representation of `₄F₃`.
2. For every integer `m ≥ 1`, an algebraic partial-fraction decomposition of the rational term
   using polynomial degree bounds and `m` distinct roots of the quotient polynomial, followed by
   telescoping summation to express `₄F₃(m, m, m, m; m + 1, m + 1, 2m; 1)` in terms of `Γ`, `ψ'`,
   `ψ''`, harmonic numbers, and explicit rational residues, and in the `{1, π^2, ζ(3)}` basis.
3. Explicit closed evaluations for `m = 1, 2, 3` and the benchmark `₃F₂` trigamma identities at
   `m = 1, 2`.
-/

namespace OMA.P_mo_285121

open OMA.S_mo_285121

/-! ### Part 1: Pochhammer, Gamma, and general `a > 0` convergence -/

private lemma poch_succ (a : ℝ) (n : ℕ) : poch a (n + 1) = poch a n * (a + (n : ℝ)) := by
  simp [poch, Finset.prod_range_succ]

private lemma poch_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < poch a n := by
  unfold poch
  apply Finset.prod_pos
  intro k _
  positivity

private lemma poch_add_one_mul (a : ℝ) (n : ℕ) :
    a * poch (a + 1) n = poch a n * (a + (n : ℝ)) := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch_succ, poch_succ]
    push_cast
    calc a * (poch (a + 1) n * (a + 1 + (n : ℝ)))
        = (a * poch (a + 1) n) * (a + 1 + (n : ℝ)) := by ring
      _ = (poch a n * (a + (n : ℝ))) * (a + 1 + (n : ℝ)) := by rw [ih]
      _ = poch a n * (a + (n : ℝ)) * (a + ((n : ℝ) + 1)) := by ring

private lemma poch_div_poch_add_one {a : ℝ} (ha : 0 < a) (n : ℕ) :
    poch a n / poch (a + 1) n = a / (a + (n : ℝ)) := by
  have h1 : poch (a + 1) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
  have h2 : a + (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  linarith [poch_add_one_mul a n]

private lemma poch_eq_gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    poch a n = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := by
  induction n with
  | zero =>
    have hG : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
    simp [poch, hG]
  | succ n ih =>
    rw [poch_succ, ih]
    have hpos : a + (n : ℝ) ≠ 0 := by positivity
    have hadd : a + ((n + 1 : ℕ) : ℝ) = (a + (n : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one hpos]
    ring

private lemma hyper4F3Term_eq_gamma {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hyper4F3Term a n =
      (a ^ 2 * Real.Gamma (2 * a) / (Real.Gamma a) ^ 2) *
        ((Real.Gamma (a + (n : ℝ))) ^ 2 /
          ((a + (n : ℝ)) ^ 2 * Real.Gamma (2 * a + (n : ℝ)) * (n.factorial : ℝ))) := by
  unfold hyper4F3Term
  have hpa : poch a n = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := poch_eq_gamma_div ha n
  have hp2a : poch (2 * a) n = Real.Gamma (2 * a + (n : ℝ)) / Real.Gamma (2 * a) :=
    poch_eq_gamma_div (by linarith) n
  have hdiv : poch a n / poch (a + 1) n = a / (a + (n : ℝ)) := poch_div_poch_add_one ha n
  have hG1 : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
  have hG2 : Real.Gamma (2 * a) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG2n : Real.Gamma (2 * a + (n : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hpa1 : poch (a + 1) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have han : a + (n : ℝ) ≠ 0 := by positivity
  have hsplit : (poch a n) ^ 4 / ((poch (a + 1) n) ^ 2 * poch (2 * a) n * (n.factorial : ℝ)) =
      (poch a n / poch (a + 1) n) ^ 2 * ((poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ))) := by
    field_simp
  rw [hsplit, hdiv, hpa, hp2a]
  field_simp

private lemma hyper3F2Term_eq_ratio {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hyper3F2Term a n =
      (a / (a + (n : ℝ))) * ((poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ))) := by
  unfold hyper3F2Term
  have hdiv := poch_div_poch_add_one ha n
  have hpa1 : poch (a + 1) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
  have hp2a : poch (2 * a) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have han : a + (n : ℝ) ≠ 0 := by positivity
  have hsplit : (poch a n) ^ 3 / (poch (a + 1) n * poch (2 * a) n * (n.factorial : ℝ)) =
      (poch a n / poch (a + 1) n) * ((poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ))) := by
    field_simp
  rw [hsplit, hdiv]

private lemma hyper4F3Term_le_hyper3F2Term {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hyper4F3Term a n ≤ hyper3F2Term a n := by
  have h4 : hyper4F3Term a n =
      (a / (a + (n : ℝ))) * hyper3F2Term a n := by
    unfold hyper4F3Term hyper3F2Term
    have hdiv := poch_div_poch_add_one ha n
    have hpa1 : poch (a + 1) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
    have hp2a : poch (2 * a) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have h1 : (poch a n) ^ 4 / ((poch (a + 1) n) ^ 2 * poch (2 * a) n * (n.factorial : ℝ)) =
        (poch a n / poch (a + 1) n) *
          ((poch a n) ^ 3 / (poch (a + 1) n * poch (2 * a) n * (n.factorial : ℝ))) := by
      field_simp
    rw [h1, hdiv]
  rw [h4]
  have h3_nonneg : 0 ≤ hyper3F2Term a n := by
    unfold hyper3F2Term
    have h1 := poch_pos ha n
    have h2 := poch_pos (by linarith : 0 < a + 1) n
    have h3 := poch_pos (by linarith : 0 < 2 * a) n
    positivity
  have hfrac : a / (a + (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

private lemma baseRatio_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ)) ≤ C / ((n : ℝ) + 1) := by
  set u : ℕ → ℝ := fun n => (poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ))
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n => by
    have h1 := poch_pos ha n
    have h2 := poch_pos (by linarith : 0 < 2 * a) n
    positivity
  set K : ℕ := Nat.ceil (a ^ 2) + 1
  have hK : a ^ 2 + 1 ≤ (K : ℝ) := by
    have := Nat.le_ceil (a ^ 2)
    push_cast [K]
    linarith
  set N0 : ℕ := Nat.ceil (((K : ℝ) + 1) * a ^ 2) + 1
  have hN0 : ((K : ℝ) + 1) * a ^ 2 ≤ (N0 : ℝ) := by
    have := Nat.le_ceil (((K : ℝ) + 1) * a ^ 2)
    push_cast [N0]
    linarith
  have hstep : ∀ n : ℕ, N0 ≤ n → (((n + 1 : ℕ) : ℝ) + (K : ℝ)) * u (n + 1) ≤
      ((n : ℝ) + (K : ℝ)) * u n := by
    intro n hn
    have hnr : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hrec : u (n + 1) = u n * ((a + (n : ℝ)) ^ 2 / ((2 * a + (n : ℝ)) * ((n : ℝ) + 1))) := by
      simp only [u, poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have h1 : poch (2 * a) n ≠ 0 := ne_of_gt (poch_pos (by linarith) n)
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      have h3 : 2 * a + (n : ℝ) ≠ 0 := by positivity
      have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hrec]
    have hden : 0 < (2 * a + (n : ℝ)) * ((n : ℝ) + 1) := by positivity
    have hrat : (((n + 1 : ℕ) : ℝ) + (K : ℝ)) * (a + (n : ℝ)) ^ 2 ≤
        ((n : ℝ) + (K : ℝ)) * ((2 * a + (n : ℝ)) * ((n : ℝ) + 1)) := by
      push_cast
      have hdiff : ((n : ℝ) + (K : ℝ)) * ((2 * a + (n : ℝ)) * ((n : ℝ) + 1)) -
          ((n : ℝ) + 1 + (K : ℝ)) * (a + (n : ℝ)) ^ 2 =
          ((K : ℝ) - a ^ 2) * (n : ℝ) + 2 * a * (K : ℝ) - ((K : ℝ) + 1) * a ^ 2 := by ring
      nlinarith
    have hmul : (((n + 1 : ℕ) : ℝ) + (K : ℝ)) *
        ((a + (n : ℝ)) ^ 2 / ((2 * a + (n : ℝ)) * ((n : ℝ) + 1))) ≤ (n : ℝ) + (K : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hden]
      exact hrat
    calc (((n + 1 : ℕ) : ℝ) + (K : ℝ)) *
          (u n * ((a + (n : ℝ)) ^ 2 / ((2 * a + (n : ℝ)) * ((n : ℝ) + 1))))
        = u n * ((((n + 1 : ℕ) : ℝ) + (K : ℝ)) *
            ((a + (n : ℝ)) ^ 2 / ((2 * a + (n : ℝ)) * ((n : ℝ) + 1)))) := by ring
      _ ≤ u n * ((n : ℝ) + (K : ℝ)) := mul_le_mul_of_nonneg_left hmul (hu_nonneg n)
      _ = ((n : ℝ) + (K : ℝ)) * u n := by ring
  have htail : ∀ n : ℕ, N0 ≤ n → ((n : ℝ) + (K : ℝ)) * u n ≤ ((N0 : ℝ) + (K : ℝ)) * u N0 := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (N0 + d) (Nat.le_add_right N0 d)
      have h2 := ih (Nat.le_add_right N0 d)
      have heq : N0 + (d + 1) = (N0 + d) + 1 := by omega
      rw [heq]
      linarith
  set C1 : ℝ := ((N0 : ℝ) + (K : ℝ)) * u N0
  have hC1 : 0 ≤ C1 := mul_nonneg (by positivity) (hu_nonneg N0)
  set C2 : ℝ := ∑ i ∈ Finset.range N0, (((i : ℝ) + 1) * u i)
  have hC2 : 0 ≤ C2 := Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hu_nonneg i))
  refine ⟨C1 + C2, by linarith, fun n => ?_⟩
  by_cases hn : N0 ≤ n
  · have h1 := htail n hn
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by nlinarith
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    calc u n * ((n : ℝ) + 1)
        ≤ u n * ((n : ℝ) + (K : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (hu_nonneg n)
      _ = ((n : ℝ) + (K : ℝ)) * u n := by ring
      _ ≤ C1 := h1
      _ ≤ C1 + C2 := by linarith
  · push Not at hn
    have hmem : n ∈ Finset.range N0 := Finset.mem_range.mpr hn
    have hle : ((n : ℝ) + 1) * u n ≤ C2 :=
      Finset.single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) * u i)
        (fun i _ => mul_nonneg (by positivity) (hu_nonneg i)) hmem
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma summable_hyper3F2Term {a : ℝ} (ha : 0 < a) : Summable (hyper3F2Term a) := by
  obtain ⟨C, hC, hbound⟩ := baseRatio_bound ha
  have hsum_inv : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    rw [← summable_nat_add_iff 1] at h
    exact h.congr (fun n => by push_cast; rfl)
  have hdom : Summable (fun n : ℕ => (a * C / min 1 a) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2)) :=
    hsum_inv.mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · unfold hyper3F2Term
    have h1 := poch_pos ha n
    have h2 := poch_pos (by linarith : 0 < a + 1) n
    have h3 := poch_pos (by linarith : 0 < 2 * a) n
    positivity
  · rw [hyper3F2Term_eq_ratio ha n]
    have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
    have hden_le : min 1 a * ((n : ℝ) + 1) ≤ a + (n : ℝ) := by
      have h1 : min 1 a ≤ 1 := min_le_left 1 a
      have h2 : min 1 a ≤ a := min_le_right 1 a
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_le : a / (a + (n : ℝ)) ≤ a / (min 1 a * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (le_of_lt ha) (by positivity) hden_le
    have hu_nonneg : 0 ≤ (poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ)) := by
      have h1 := poch_pos ha n
      have h2 := poch_pos (by linarith : 0 < 2 * a) n
      positivity
    calc (a / (a + (n : ℝ))) * ((poch a n) ^ 2 / (poch (2 * a) n * (n.factorial : ℝ)))
        ≤ (a / (min 1 a * ((n : ℝ) + 1))) * (C / ((n : ℝ) + 1)) :=
          mul_le_mul hinv_le (hbound n) hu_nonneg (by positivity)
      _ = (a * C / min 1 a) * ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          have hne1 : min 1 a ≠ 0 := ne_of_gt hmin_pos
          have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp

private lemma summable_hyper4F3Term {a : ℝ} (ha : 0 < a) : Summable (hyper4F3Term a) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (hyper4F3Term_le_hyper3F2Term ha)
    (summable_hyper3F2Term ha)
  unfold hyper4F3Term
  have h1 := poch_pos ha n
  have h2 := poch_pos (by linarith : 0 < a + 1) n
  have h3 := poch_pos (by linarith : 0 < 2 * a) n
  positivity

/-! ### Part 2: Rational term & algebraic partial-fraction decomposition for integer `m ≥ 1` -/

private noncomputable def ratTerm (m n : ℕ) : ℝ :=
  (∏ j ∈ Finset.Ico 1 m, ((n : ℝ) + (j : ℝ))) /
    (((n : ℝ) + (m : ℝ)) ^ 3 * ∏ k ∈ Finset.Ico 1 m, ((n : ℝ) + (m : ℝ) + (k : ℝ)))

private lemma poch_nat_eq_factorial_div {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    poch (m : ℝ) n = ((m + n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) := by
  induction n with
  | zero =>
    have hfac : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
    simp [poch, hfac]
  | succ n ih =>
    rw [poch_succ, ih]
    have h1 : m + (n + 1) - 1 = (m + n - 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.cast_mul]
    have h2 : (((m + n - 1) + 1 : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := by
      have h3 : (m + n - 1) + 1 = m + n := by omega
      rw [h3]; push_cast; ring
    rw [h2]
    ring

private lemma prod_Ico_add_eq_factorial_div (m n : ℕ) (hm : 1 ≤ m) :
    ∏ j ∈ Finset.Ico 1 m, ((n : ℝ) + (j : ℝ)) =
      ((m + n - 1).factorial : ℝ) / (n.factorial : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      simp [hfac]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [Finset.prod_Ico_succ_top hm1, ih hm1]
      have h1 : m + 1 + n - 1 = (m + n - 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.cast_mul]
      have h2 : (((m + n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by
        have h3 : (m + n - 1) + 1 = n + m := by omega
        rw [h3]; push_cast; ring
      rw [h2]
      ring

private lemma prod_Ico_shift_eq_factorial_div (m n : ℕ) (hm : 1 ≤ m) :
    ((n : ℝ) + (m : ℝ)) * ∏ k ∈ Finset.Ico 1 m, ((n : ℝ) + (m : ℝ) + (k : ℝ)) =
      ((2 * m + n - 1).factorial : ℝ) / ((m + n - 1).factorial : ℝ) := by
  have hshift : ∏ k ∈ Finset.Ico 1 m, ((n : ℝ) + (m : ℝ) + (k : ℝ)) =
      ∏ k ∈ Finset.Ico 1 m, (((n + m : ℕ) : ℝ) + (k : ℝ)) := by
    apply Finset.prod_congr rfl
    intro k _
    push_cast; ring
  rw [hshift, prod_Ico_add_eq_factorial_div m (n + m) hm]
  have h1 : m + (n + m) - 1 = 2 * m + n - 1 := by omega
  rw [h1]
  have h2 : n + m = (m + n - 1) + 1 := by omega
  rw [h2, Nat.factorial_succ, Nat.cast_mul]
  have h3 : (((m + n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by
    have h4 : (m + n - 1) + 1 = n + m := by omega
    rw [h4]; push_cast; ring
  rw [h3]
  have hnm : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hfac : ((m + n - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma prefactor_gamma_eq {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2) =
      (m : ℝ) ^ 2 * ((2 * m - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) ^ 2 := by
  have hG2m : Real.Gamma (2 * (m : ℝ) + 1) = ((2 * m).factorial : ℝ) := by
    have h : (2 * (m : ℝ) + 1) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h, Real.Gamma_nat_eq_factorial]
  have hGm : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    have h : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      have h1 : m - 1 + 1 = m := by omega
      exact_mod_cast h1.symm
    rw [h, Real.Gamma_nat_eq_factorial]
  rw [hG2m, hGm]
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  conv_lhs => rw [h2m, Nat.factorial_succ, Nat.cast_mul]
  have h2m' : (((2 * m - 1) + 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
    exact_mod_cast h2m.symm
  rw [h2m']
  ring

private lemma hyper4F3Term_nat_eq_ratTerm {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    hyper4F3Term (m : ℝ) n =
      ((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2)) * ratTerm m n := by
  rw [prefactor_gamma_eq hm]
  unfold hyper4F3Term ratTerm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiv := poch_div_poch_add_one hm_pos n
  have hp1 := poch_nat_eq_factorial_div hm n
  have hp2 := poch_nat_eq_factorial_div (by omega : 1 ≤ 2 * m) n
  have hp2' : poch (2 * (m : ℝ)) n = ((2 * m + n - 1).factorial : ℝ) / ((2 * m - 1).factorial : ℝ) := by
    have : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact hp2
  have hnum := prod_Ico_add_eq_factorial_div m n hm
  have hden := prod_Ico_shift_eq_factorial_div m n hm
  have hpa1 : poch ((m : ℝ) + 1) n ≠ 0 := ne_of_gt (poch_pos (by positivity) n)
  have hp2a : poch (2 * (m : ℝ)) n ≠ 0 := ne_of_gt (poch_pos (by positivity) n)
  have hfacn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfacm : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac2m : ((2 * m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfacmn : ((m + n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac2mn : ((2 * m + n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hnm : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hprod : ∏ k ∈ Finset.Ico 1 m, ((n : ℝ) + (m : ℝ) + (k : ℝ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun k _ => by positivity))
  have hsplit : (poch (m : ℝ) n) ^ 4 /
      ((poch ((m : ℝ) + 1) n) ^ 2 * poch (2 * (m : ℝ)) n * (n.factorial : ℝ)) =
      (poch (m : ℝ) n / poch ((m : ℝ) + 1) n) ^ 2 *
        ((poch (m : ℝ) n) ^ 2 / (poch (2 * (m : ℝ)) n * (n.factorial : ℝ))) := by
    field_simp
  rw [hsplit, hdiv, hp1, hp2', hnum]
  have hden_eq : ∏ k ∈ Finset.Ico 1 m, ((n : ℝ) + (m : ℝ) + (k : ℝ)) =
      ((2 * m + n - 1).factorial : ℝ) / (((m + n - 1).factorial : ℝ) * ((n : ℝ) + (m : ℝ))) := by
    rw [eq_div_iff (mul_ne_zero hfacmn hnm)]
    have h := congrArg (· * ((m + n - 1).factorial : ℝ)) hden
    field_simp at h ⊢
    linarith
  rw [hden_eq]
  have hmn_comm : (m : ℝ) + (n : ℝ) = (n : ℝ) + (m : ℝ) := add_comm _ _
  rw [hmn_comm]
  field_simp

/-! ### Polynomial partial-fraction identity -/

private lemma prod_Ico_neg_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.Ico 1 m, (-(m : ℝ) + (j : ℝ)) =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hshift : ∏ j ∈ Finset.Ico 1 (m + 1), (-((m + 1 : ℕ) : ℝ) + (j : ℝ)) =
          (-(m : ℝ)) * ∏ j ∈ Finset.Ico 1 m, (-(m : ℝ) + (j : ℝ)) := by
        have h1mem : (1 : ℕ) ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        rw [← Finset.mul_prod_erase _ _ h1mem]
        rw [← Finset.sdiff_singleton_eq_erase]
        have h1 : -((m + 1 : ℕ) : ℝ) + (1 : ℕ) = -(m : ℝ) := by push_cast; ring
        rw [h1]
        congr 1
        refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hj₁ hj₂
          omega
        · intro b hb
          simp only [Finset.mem_Ico] at hb
          refine ⟨b + 1, ?_, by omega⟩
          simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
          omega
        · intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hj
          have hje : (j - 1 : ℕ) + 1 = j := by omega
          have hjr : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hje
          push_cast; linarith
      rw [hshift, ih]
      have hpow : (-1 : ℝ) ^ (m + 1 - 1) = (-1 : ℝ) * (-1 : ℝ) ^ (m - 1) := by
        have : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      have hfac : ((m + 1 - 1).factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, Nat.cast_mul]
        have h2 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast (show m - 1 + 1 = m by omega)
        rw [h2]
      rw [hpow, hfac]
      ring

private lemma prod_Ico_id_eq_factorial (m : ℕ) :
    ∏ k ∈ Finset.Ico 1 m, (k : ℝ) = ((m - 1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [Finset.prod_Ico_succ_top hm1, ih]
      have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.cast_mul]
      have h2 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (show m - 1 + 1 = m by omega)
      rw [h2]; ring

private lemma prod_Ico_pole_num {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    ∏ j ∈ Finset.Ico 1 m, (-((m + k : ℕ) : ℝ) + (j : ℝ)) =
      (-1 : ℝ) ^ (m - 1) * (((m + k - 1).factorial : ℝ) / (k.factorial : ℝ)) := by
  have hsign : ∏ j ∈ Finset.Ico 1 m, (-((m + k : ℕ) : ℝ) + (j : ℝ)) =
      ∏ j ∈ Finset.Ico 1 m, ((-1 : ℝ) * (((m + k - j : ℕ) : ℝ))) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hsub : (m + k - j : ℕ) + j = m + k := by omega
    have hsubr : ((m + k - j : ℕ) : ℝ) + (j : ℝ) = ((m + k : ℕ) : ℝ) := by exact_mod_cast hsub
    linarith
  rw [hsign, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  congr 1
  have hshift : ∏ j ∈ Finset.Ico 1 m, ((m + k - j : ℕ) : ℝ) =
      ∏ j ∈ Finset.Ico 1 m, ((k : ℝ) + (j : ℝ)) := by
    refine Finset.prod_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      exact ⟨m - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have h1 : m + k - j = k + (m - j) := by omega
      rw [h1]; push_cast; ring
  rw [hshift, prod_Ico_add_eq_factorial_div m k (by omega)]

private lemma prod_Ico_pole_den {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    ∏ r ∈ (Finset.Ico 1 m).erase k, ((r : ℝ) - (k : ℝ)) =
      (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * ((m - 1 - k).factorial : ℝ) := by
  have hpart : (Finset.Ico 1 m).erase k = Finset.Ico 1 k ∪ Finset.Ico (k + 1) m := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico (k + 1) m) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_Ico] at hr1 hr2
    omega
  rw [hpart, Finset.prod_union hdisj]
  have hleft : ∏ r ∈ Finset.Ico 1 k, ((r : ℝ) - (k : ℝ)) =
      (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) := by
    have h1 : ∏ r ∈ Finset.Ico 1 k, ((r : ℝ) - (k : ℝ)) =
        ∏ r ∈ Finset.Ico 1 k, (-(k : ℝ) + (r : ℝ)) := by
      apply Finset.prod_congr rfl; intro r _; ring
    rw [h1, prod_Ico_neg_eq_factorial k]
  have hright : ∏ r ∈ Finset.Ico (k + 1) m, ((r : ℝ) - (k : ℝ)) =
      ((m - 1 - k).factorial : ℝ) := by
    have h2 : ∏ r ∈ Finset.Ico (k + 1) m, ((r : ℝ) - (k : ℝ)) =
        ∏ j ∈ Finset.Ico 1 (m - k), (j : ℝ) := by
      refine Finset.prod_bij (fun r _ => r - k) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        simp only [Finset.mem_Ico] at hr
        have hsub : (r - k : ℕ) + k = r := by omega
        have hsubr : ((r - k : ℕ) : ℝ) + (k : ℝ) = (r : ℝ) := by exact_mod_cast hsub
        linarith
    rw [h2, prod_Ico_id_eq_factorial (m - k)]
    have h3 : m - k - 1 = m - 1 - k := by omega
    rw [h3]
  rw [hleft, hright]

private lemma pfResidue_mul_den {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    pfResidue m k * ((-(k : ℝ)) ^ 3 * ∏ r ∈ (Finset.Ico 1 m).erase k, ((r : ℝ) - (k : ℝ))) =
      ∏ j ∈ Finset.Ico 1 m, (-((m + k : ℕ) : ℝ) + (j : ℝ)) := by
  rw [prod_Ico_pole_den hk1 hkm, prod_Ico_pole_num hk1 hkm]
  unfold pfResidue
  have hc1 : ((m + k - 1).choose k : ℝ) * (k.factorial : ℝ) * ((m - 1).factorial : ℝ) =
      ((m + k - 1).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + k - 1 by omega)
    have hsub : m + k - 1 - k = m - 1 := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hc2 : ((m - 1).choose k : ℝ) * (k.factorial : ℝ) * ((m - 1 - k).factorial : ℝ) =
      ((m - 1).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ m - 1 by omega)
    exact_mod_cast h
  have hkfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, Nat.cast_mul]
    have h2 : (((k - 1) + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h1.symm
    rw [h2]
  have hsign : (-1 : ℝ) ^ (m - k - 1) * (-1 : ℝ) * (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (m - 1) := by
    have h1 : (-1 : ℝ) ^ (m - k - 1) * (-1 : ℝ) * (-1 : ℝ) ^ (k - 1) =
        (-1 : ℝ) ^ ((m - k - 1) + 1 + (k - 1)) := by ring
    rw [h1]
    congr 1
    omega
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hmf_ne : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hkmf_ne : ((m - 1 - k).factorial : ℝ) ≠ 0 := by positivity
  have hch1 : ((m + k - 1).choose k : ℝ) =
      ((m + k - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((m - 1).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hkf_ne hmf_ne)]
    linarith
  have hch2 : ((m - 1).choose k : ℝ) =
      ((m - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((m - 1 - k).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hkf_ne hkmf_ne)]
    linarith
  rw [hch1, hch2]
  have hcube : (-(k : ℝ)) ^ 3 = (-1 : ℝ) * (k : ℝ) ^ 3 := by ring
  rw [hcube]
  calc (-1 : ℝ) ^ (m - k - 1) *
        (((m + k - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((m - 1).factorial : ℝ))) *
        (((m - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((m - 1 - k).factorial : ℝ))) /
        (k : ℝ) ^ 2 *
        ((-1 : ℝ) * (k : ℝ) ^ 3 *
          ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * ((m - 1 - k).factorial : ℝ)))
      = ((-1 : ℝ) ^ (m - k - 1) * (-1 : ℝ) * (-1 : ℝ) ^ (k - 1)) *
        (((m + k - 1).factorial : ℝ) * ((k : ℝ) * ((k - 1).factorial : ℝ)) /
          ((k.factorial : ℝ) * (k.factorial : ℝ))) := by
        field_simp
    _ = (-1 : ℝ) ^ (m - 1) * (((m + k - 1).factorial : ℝ) / (k.factorial : ℝ)) := by
        rw [hsign, ← hkfac]
        field_simp

private lemma eval_derivative_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (Polynomial.derivative (∏ i ∈ s, f i)).eval x =
      ∑ i ∈ s, (Polynomial.derivative (f i)).eval x * ∏ j ∈ s.erase i, (f j).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne.symm
    have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [her, Finset.prod_insert hnot]
    ring

private lemma ratTerm_partial_fraction {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ratTerm m n =
      (-1 : ℝ) ^ (m - 1) / ((n : ℝ) + (m : ℝ)) ^ 3 +
      (-1 : ℝ) ^ m * (2 * harmonicSum m) / ((n : ℝ) + (m : ℝ)) ^ 2 +
      ∑ k ∈ Finset.Ico 1 m, pfResidue m k *
        ((1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) - (1 : ℝ) / ((n : ℝ) + (m : ℝ))) := by
  classical
  set s : Finset ℕ := Finset.Ico 1 m
  set P : Polynomial ℝ := ∏ j ∈ s, (Polynomial.X + Polynomial.C (j : ℝ))
  set W : Polynomial ℝ := ∏ k ∈ s, (Polynomial.X + Polynomial.C ((m : ℝ) + (k : ℝ)))
  set Wk : ℕ → Polynomial ℝ := fun k =>
    ∏ r ∈ s.erase k, (Polynomial.X + Polynomial.C ((m : ℝ) + (r : ℝ)))
  set L : Polynomial ℝ := Polynomial.X + Polynomial.C (m : ℝ)
  set A3 : ℝ := (-1 : ℝ) ^ (m - 1)
  set A2 : ℝ := (-1 : ℝ) ^ m * (2 * harmonicSum m)
  set Q : Polynomial ℝ :=
    Polynomial.C A3 * W +
    Polynomial.C A2 * L * W +
    ∑ k ∈ s, Polynomial.C (-(k : ℝ) * pfResidue m k) * L ^ 2 * Wk k
  set D : Polynomial ℝ := P - Q
  have hdeg_lin : ∀ c : ℝ, (Polynomial.X + Polynomial.C c).natDegree ≤ 1 := fun c => by
    have := Polynomial.natDegree_X_add_C c
    omega
  have hdeg_P : P.natDegree ≤ m - 1 := by
    calc P.natDegree ≤ ∑ j ∈ s, (Polynomial.X + Polynomial.C (j : ℝ)).natDegree :=
          Polynomial.natDegree_prod_le s _
      _ ≤ ∑ _j ∈ s, 1 :=
          Finset.sum_le_sum (f := fun j : ℕ => (Polynomial.X + Polynomial.C (j : ℝ)).natDegree)
            (fun j _ => hdeg_lin (j : ℝ))
      _ = m - 1 := by simp [s]
  have hdeg_W : W.natDegree ≤ m - 1 := by
    calc W.natDegree ≤ ∑ k ∈ s, (Polynomial.X + Polynomial.C ((m : ℝ) + (k : ℝ))).natDegree :=
          Polynomial.natDegree_prod_le s _
      _ ≤ ∑ _k ∈ s, 1 :=
          Finset.sum_le_sum (f := fun k : ℕ => (Polynomial.X + Polynomial.C ((m : ℝ) + (k : ℝ))).natDegree)
            (fun k _ => hdeg_lin _)
      _ = m - 1 := by simp [s]
  have hdeg_Wk : ∀ k ∈ s, (Wk k).natDegree ≤ m - 2 := fun k hk => by
    calc (Wk k).natDegree
        ≤ ∑ r ∈ s.erase k, (Polynomial.X + Polynomial.C ((m : ℝ) + (r : ℝ))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _r ∈ s.erase k, 1 :=
          Finset.sum_le_sum (f := fun r : ℕ => (Polynomial.X + Polynomial.C ((m : ℝ) + (r : ℝ))).natDegree)
            (fun r _ => hdeg_lin _)
      _ = (s.erase k).card := by simp
      _ = m - 2 := by
        rw [Finset.card_erase_of_mem hk]
        simp only [s, Nat.card_Ico]
        omega
  have hdeg_L : L.natDegree ≤ 1 := hdeg_lin (m : ℝ)
  have hdeg_Q : Q.natDegree ≤ m := by
    have h1 : (Polynomial.C A3 * W).natDegree ≤ m := by
      calc (Polynomial.C A3 * W).natDegree
          ≤ (Polynomial.C A3).natDegree + W.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + (m - 1) := by rw [Polynomial.natDegree_C]; omega
        _ ≤ m := by omega
    have h2 : (Polynomial.C A2 * L * W).natDegree ≤ m := by
      calc (Polynomial.C A2 * L * W).natDegree
          ≤ (Polynomial.C A2 * L).natDegree + W.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C A2).natDegree + L.natDegree + W.natDegree := by
          have := Polynomial.natDegree_mul_le (p := Polynomial.C A2) (q := L); omega
        _ ≤ 0 + 1 + (m - 1) := by rw [Polynomial.natDegree_C]; omega
        _ = m := by omega
    have h3 : (∑ k ∈ s, Polynomial.C (-(k : ℝ) * pfResidue m k) * L ^ 2 * Wk k).natDegree ≤ m := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
      have hL2 : (L ^ 2).natDegree ≤ 2 := by
        calc (L ^ 2).natDegree ≤ 2 * L.natDegree := Polynomial.natDegree_pow_le
          _ ≤ 2 := by omega
      have hwk := hdeg_Wk k hk
      have hkm : 2 ≤ m := by
        simp only [s, Finset.mem_Ico] at hk; omega
      calc (Polynomial.C (-(k : ℝ) * pfResidue m k) * L ^ 2 * Wk k).natDegree
          ≤ (Polynomial.C (-(k : ℝ) * pfResidue m k) * L ^ 2).natDegree + (Wk k).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C (-(k : ℝ) * pfResidue m k)).natDegree + (L ^ 2).natDegree +
              (Wk k).natDegree := by
            have := Polynomial.natDegree_mul_le
              (p := Polynomial.C (-(k : ℝ) * pfResidue m k)) (q := L ^ 2); omega
        _ ≤ 0 + 2 + (m - 2) := by rw [Polynomial.natDegree_C]; omega
        _ = m := by omega
    calc Q.natDegree
        ≤ max (Polynomial.C A3 * W + Polynomial.C A2 * L * W).natDegree
            (∑ k ∈ s, Polynomial.C (-(k : ℝ) * pfResidue m k) * L ^ 2 * Wk k).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max (max (Polynomial.C A3 * W).natDegree (Polynomial.C A2 * L * W).natDegree) m := by
          apply max_le_max _ h3
          exact Polynomial.natDegree_add_le _ _
      _ ≤ m := by omega
  have hdeg_D : D.natDegree ≤ m := by
    calc D.natDegree ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ m := by omega
  have hL_negm : L.eval (-(m : ℝ)) = 0 := by simp [L]
  have hP_negm : P.eval (-(m : ℝ)) = (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact prod_Ico_neg_eq_factorial m
  have hW_negm : W.eval (-(m : ℝ)) = ((m - 1).factorial : ℝ) := by
    simp only [W, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have : ∏ k ∈ s, (-(m : ℝ) + ((m : ℝ) + (k : ℝ))) = ∏ k ∈ s, (k : ℝ) := by
      apply Finset.prod_congr rfl; intro k _; ring
    rw [this]
    exact prod_Ico_id_eq_factorial m
  have hD_negm : D.eval (-(m : ℝ)) = 0 := by
    simp only [D, Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_pow, hL_negm]
    rw [hP_negm, hW_negm]
    simp [A3]
  have hP'_negm : (Polynomial.derivative P).eval (-(m : ℝ)) =
      -((-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) * harmonicSum m := by
    rw [eval_derivative_prod]
    have hterm : ∀ j ∈ s,
        (Polynomial.derivative (Polynomial.X + Polynomial.C (j : ℝ))).eval (-(m : ℝ)) *
          ∏ r ∈ s.erase j, (Polynomial.X + Polynomial.C (r : ℝ)).eval (-(m : ℝ)) =
        ((-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ)) / (-(m : ℝ) + (j : ℝ)) := by
      intro j hj
      have hd : (Polynomial.derivative (Polynomial.X + Polynomial.C (j : ℝ))).eval (-(m : ℝ)) = 1 := by
        simp
      rw [hd, one_mul]
      have hne : -(m : ℝ) + (j : ℝ) ≠ 0 := by
        simp only [s, Finset.mem_Ico] at hj
        have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj.2
        linarith
      rw [eq_div_iff hne]
      have hmul := Finset.mul_prod_erase s (fun r => -(m : ℝ) + (r : ℝ)) hj
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [mul_comm, hmul]
      exact prod_Ico_neg_eq_factorial m
    rw [Finset.sum_congr rfl hterm]
    have hsum : ∑ j ∈ s, (1 : ℝ) / (-(m : ℝ) + (j : ℝ)) = -harmonicSum m := by
      unfold harmonicSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [s, Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [s, Finset.mem_Ico] at hj₁ hj₂; omega
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        exact ⟨m - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [s, Finset.mem_Ico] at hj
        have hsub : (m - j : ℕ) + j = m := by omega
        have hsubr : ((m - j : ℕ) : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast hsub
        have hne : ((m - j : ℕ) : ℝ) ≠ 0 := by
          have : 0 < m - j := by omega
          positivity
        have hne' : -(m : ℝ) + (j : ℝ) ≠ 0 := by
          have hjm : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj.2
          linarith
        field_simp
        linarith
    rw [Finset.sum_congr rfl (fun j _ => (div_eq_mul_one_div _ _))]
    rw [← Finset.mul_sum, hsum]
    ring
  have hW'_negm : (Polynomial.derivative W).eval (-(m : ℝ)) =
      ((m - 1).factorial : ℝ) * harmonicSum m := by
    rw [eval_derivative_prod]
    have hterm : ∀ k ∈ s,
        (Polynomial.derivative (Polynomial.X + Polynomial.C ((m : ℝ) + (k : ℝ)))).eval (-(m : ℝ)) *
          ∏ r ∈ s.erase k, (Polynomial.X + Polynomial.C ((m : ℝ) + (r : ℝ))).eval (-(m : ℝ)) =
        ((m - 1).factorial : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      have hd : (Polynomial.derivative (Polynomial.X + Polynomial.C ((m : ℝ) + (k : ℝ)))).eval
          (-(m : ℝ)) = 1 := by simp
      rw [hd, one_mul]
      have hne : (k : ℝ) ≠ 0 := by
        simp only [s, Finset.mem_Ico] at hk
        have hk0 : 0 < k := by omega
        positivity
      rw [mul_one_div, eq_div_iff hne]
      have hsimp : ∏ r ∈ s.erase k, (Polynomial.X + Polynomial.C ((m : ℝ) + (r : ℝ))).eval (-(m : ℝ)) =
          ∏ r ∈ s.erase k, (r : ℝ) := by
        apply Finset.prod_congr rfl; intro r _
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring
      rw [hsimp, mul_comm, Finset.mul_prod_erase s (fun r => (r : ℝ)) hk]
      exact prod_Ico_id_eq_factorial m
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rfl
  have hD'_negm : (Polynomial.derivative D).eval (-(m : ℝ)) = 0 := by
    have hder_sum : (Polynomial.derivative
        (∑ k ∈ s, Polynomial.C (-(k : ℝ) * pfResidue m k) * L ^ 2 * Wk k)).eval (-(m : ℝ)) = 0 := by
      rw [map_sum, Polynomial.eval_finsetSum]
      apply Finset.sum_eq_zero
      intro k _
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_pow]
      simp [hL_negm]
    have hL' : (Polynomial.derivative L).eval (-(m : ℝ)) = 1 := by simp [L]
    have hQ' : (Polynomial.derivative Q).eval (-(m : ℝ)) =
        A3 * (Polynomial.derivative W).eval (-(m : ℝ)) + A2 * W.eval (-(m : ℝ)) := by
      simp only [Q, Polynomial.derivative_add, Polynomial.eval_add, hder_sum, add_zero]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add]
      simp [hL_negm, hL']
    simp only [D, Polynomial.derivative_sub, Polynomial.eval_sub, hQ', hP'_negm, hW'_negm, hW_negm]
    have hsign : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    simp only [A3, A2, hsign]
    ring
  have hdvd : L ∣ D := by
    have hroot : D.IsRoot (-(m : ℝ)) := hD_negm
    have h1 : Polynomial.X - Polynomial.C (-(m : ℝ)) ∣ D := Polynomial.dvd_iff_isRoot.mpr hroot
    have h2 : L = Polynomial.X - Polynomial.C (-(m : ℝ)) := by simp [L, sub_neg_eq_add]
    rwa [h2]
  obtain ⟨E, hDE⟩ := hdvd
  have hE_negm : E.eval (-(m : ℝ)) = 0 := by
    have h1 := congrArg (fun p => (Polynomial.derivative p).eval (-(m : ℝ))) hDE
    rw [hD'_negm, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hL_negm] at h1
    have hL' : (Polynomial.derivative L).eval (-(m : ℝ)) = 1 := by simp [L]
    rw [hL'] at h1
    linarith
  have hE_poles : ∀ k ∈ s, E.eval (-((m + k : ℕ) : ℝ)) = 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkm : k < m := (Finset.mem_Ico.mp hk).2
    have hW_pole : W.eval (-((m + k : ℕ) : ℝ)) = 0 := by
      simp only [W, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hk ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; ring
    have hL_pole : L.eval (-((m + k : ℕ) : ℝ)) = -(k : ℝ) := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; ring
    have hWk_other : ∀ r ∈ s, r ≠ k → (Wk r).eval (-((m + k : ℕ) : ℝ)) = 0 := by
      intro r _ hrk
      simp only [Wk, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrk.symm, hk⟩) ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; ring
    have hQ_pole : Q.eval (-((m + k : ℕ) : ℝ)) =
        pfResidue m k * ((-(k : ℝ)) ^ 3 * ∏ r ∈ s.erase k, ((r : ℝ) - (k : ℝ))) := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hW_pole,
        mul_zero, zero_add, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.eval_pow, hL_pole]
        have hwk_eval : (Wk k).eval (-((m + k : ℕ) : ℝ)) =
            ∏ r ∈ s.erase k, ((r : ℝ) - (k : ℝ)) := by
          simp only [Wk, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C]
          apply Finset.prod_congr rfl; intro r _; push_cast; ring
        rw [hwk_eval]
        ring
      · intro r hr hrk
        simp only [hWk_other r hr hrk, mul_zero]
      · intro hnot; exact absurd hk hnot
    have hD_pole : D.eval (-((m + k : ℕ) : ℝ)) = 0 := by
      simp only [D, Polynomial.eval_sub, hQ_pole]
      have hP_pole : P.eval (-((m + k : ℕ) : ℝ)) =
          ∏ j ∈ s, (-((m + k : ℕ) : ℝ) + (j : ℝ)) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [hP_pole, pfResidue_mul_den hk1 hkm, sub_self]
    have h1 := congrArg (fun p => p.eval (-((m + k : ℕ) : ℝ))) hDE
    rw [hD_pole, Polynomial.eval_mul, hL_pole] at h1
    have hkne : -(k : ℝ) ≠ 0 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      linarith
    exact (mul_eq_zero.mp h1.symm).resolve_left hkne
  have hE_zero : E = 0 := by
    by_contra hEne
    have hLne : L ≠ 0 := Polynomial.X_add_C_ne_zero (m : ℝ)
    have hdeg_E : E.natDegree < m := by
      have h1 : D.natDegree = L.natDegree + E.natDegree := by
        rw [hDE, Polynomial.natDegree_mul hLne hEne]
      have hL1 : L.natDegree = 1 := Polynomial.natDegree_X_add_C (m : ℝ)
      omega
    set pts : Finset ℝ := (Finset.range m).image (fun k => -((m + k : ℕ) : ℝ))
    have hcard : pts.card = m := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range m
      · intro a b hab
        have : ((m + a : ℕ) : ℝ) = ((m + b : ℕ) : ℝ) := by linarith
        have : m + a = m + b := Nat.cast_injective this
        omega
    have hzero_pts : ∀ x ∈ pts, E.eval x = 0 := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0; simpa using hE_negm
      · exact hE_poles k (Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk⟩)
    exact hEne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' E pts hzero_pts
      (by omega))
  have hPQ : P = Q := by
    have hD0 : D = 0 := by rw [hDE, hE_zero, mul_zero]
    exact sub_eq_zero.mp hD0
  have heval := congrArg (fun p => p.eval (n : ℝ)) hPQ
  simp only [P, Q, W, Wk, L, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_finsetSum] at heval
  unfold ratTerm
  have hnm_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hW_ne : ∏ k ∈ s, ((n : ℝ) + ((m : ℝ) + (k : ℝ))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun k _ => by positivity))
  have hW_eq : ∏ k ∈ s, ((n : ℝ) + (m : ℝ) + (k : ℝ)) =
      ∏ k ∈ s, ((n : ℝ) + ((m : ℝ) + (k : ℝ))) := by
    apply Finset.prod_congr rfl; intro k _; ring
  rw [hW_eq, heval]
  have hsum_term :
      (∑ k ∈ s, -(k : ℝ) * pfResidue m k * ((n : ℝ) + (m : ℝ)) ^ 2 *
        ∏ r ∈ s.erase k, ((n : ℝ) + ((m : ℝ) + (r : ℝ)))) /
      (((n : ℝ) + (m : ℝ)) ^ 3 * ∏ k ∈ s, ((n : ℝ) + ((m : ℝ) + (k : ℝ)))) =
      ∑ k ∈ s, pfResidue m k *
        ((1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) - (1 : ℝ) / ((n : ℝ) + (m : ℝ))) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hsplitW : ∏ r ∈ s, ((n : ℝ) + ((m : ℝ) + (r : ℝ))) =
        ((n : ℝ) + ((m : ℝ) + (k : ℝ))) *
          ∏ r ∈ s.erase k, ((n : ℝ) + ((m : ℝ) + (r : ℝ))) :=
      (Finset.mul_prod_erase s (fun r => (n : ℝ) + ((m : ℝ) + (r : ℝ))) hk).symm
    have hWk_ne : ∏ r ∈ s.erase k, ((n : ℝ) + ((m : ℝ) + (r : ℝ))) ≠ 0 :=
      ne_of_gt (Finset.prod_pos (fun r _ => by positivity))
    have hnmk_ne : (n : ℝ) + (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
    rw [hsplitW]
    have hadd : (n : ℝ) + ((m : ℝ) + (k : ℝ)) = (n : ℝ) + (m : ℝ) + (k : ℝ) := by ring
    rw [hadd]
    field_simp
    ring
  rw [add_div, add_div, hsum_term]
  congr 1
  congr 1
  · field_simp [A3]
  · field_simp [A2]

/-! ### Part 3: Telescoping summation & closed-form evaluations -/

private lemma hasSum_telescope_shift (m k : ℕ) (hm : 1 ≤ m) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) - (1 : ℝ) / ((n : ℝ) + (m : ℝ)))
      (- ∑ j ∈ Finset.range k, (1 : ℝ) / ((m + j : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self, Finset.range_zero, Finset.sum_empty, neg_zero]
    exact hasSum_zero
  | succ k ih =>
    have hstep : HasSum (fun n : ℕ =>
        (1 : ℝ) / ((n : ℝ) + (m : ℝ) + ((k + 1 : ℕ) : ℝ)) -
        (1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)))
        (-((1 : ℝ) / ((m + k : ℕ) : ℝ))) := by
      have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range N,
          ((1 : ℝ) / ((n : ℝ) + (m : ℝ) + ((k + 1 : ℕ) : ℝ)) -
            (1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ))) =
          (1 : ℝ) / ((N : ℝ) + (m : ℝ) + (k : ℝ)) - (1 : ℝ) / ((m + k : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ, ihN]
          push_cast; ring
      have hneg : HasSum (fun n : ℕ =>
          (1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) -
          (1 : ℝ) / ((n : ℝ) + (m : ℝ) + ((k + 1 : ℕ) : ℝ)))
          ((1 : ℝ) / ((m + k : ℕ) : ℝ)) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have h1' : ∀ N : ℕ, ∑ n ∈ Finset.range N,
              ((1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) -
                (1 : ℝ) / ((n : ℝ) + (m : ℝ) + ((k + 1 : ℕ) : ℝ))) =
              (1 : ℝ) / ((m + k : ℕ) : ℝ) - (1 : ℝ) / ((N : ℝ) + (m : ℝ) + (k : ℝ)) := by
            intro N
            have := congrArg Neg.neg (h1 N)
            simpa [Finset.sum_neg_distrib] using this
          simp_rw [h1']
          have htend : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + (m : ℝ) + (k : ℝ)))
              Filter.atTop (nhds 0) := by
            have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            refine squeeze_zero (fun N => by positivity) (fun N => ?_) h0
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
            exact div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) k])
          simpa using htend.const_sub ((1 : ℝ) / ((m + k : ℕ) : ℝ))
        · intro n
          have hle : (n : ℝ) + (m : ℝ) + (k : ℝ) ≤ (n : ℝ) + (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity) hle
          linarith
      refine hneg.neg.congr_fun (fun n => by ring)
    have hsum := ih.add hstep
    rw [Finset.sum_range_succ, neg_add]
    refine hsum.congr_fun (fun n => ?_)
    ring

private lemma summable_inv_add_pow (x : ℝ) (hx : 0 < x) {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ => (1 : ℝ) / (x + (n : ℝ)) ^ p) := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ p) := by
    have h := Real.summable_one_div_nat_pow.mpr hp
    rw [← summable_nat_add_iff 1] at h
    exact h.congr (fun n => by push_cast; rfl)
  have hdom : Summable (fun n : ℕ => (1 / (min 1 x) ^ p) * ((1 : ℝ) / ((n : ℝ) + 1) ^ p)) :=
    h1.mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have hmin_pos : 0 < min 1 x := lt_min zero_lt_one hx
  have hle : min 1 x * ((n : ℝ) + 1) ≤ x + (n : ℝ) := by
    have h1' : min 1 x ≤ 1 := min_le_left 1 x
    have h2' : min 1 x ≤ x := min_le_right 1 x
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (min 1 x * ((n : ℝ) + 1)) ^ p ≤ (x + (n : ℝ)) ^ p :=
    pow_le_pow_left₀ (by positivity) hle p
  calc (1 : ℝ) / (x + (n : ℝ)) ^ p
      ≤ (1 : ℝ) / (min 1 x * ((n : ℝ) + 1)) ^ p :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
    _ = (1 / (min 1 x) ^ p) * ((1 : ℝ) / ((n : ℝ) + 1) ^ p) := by
        rw [mul_pow]; ring

private lemma trigamma_nat_eq {m : ℕ} (hm : 1 ≤ m) :
    trigamma (m : ℝ) = Real.pi ^ 2 / 6 - ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 2 := by
  have hzeta2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  have hshift := (hasSum_nat_add_iff' (m - 1)).mpr hzeta2
  have heq : (fun n : ℕ => (1 : ℝ) / ((((n + (m - 1)) + 1 : ℕ) : ℝ)) ^ 2) =
      (fun n : ℕ => (1 : ℝ) / ((m : ℝ) + (n : ℝ)) ^ 2) := by
    funext n
    have h1 : n + (m - 1) + 1 = m + n := by omega
    rw [h1]; push_cast; ring
  rw [heq] at hshift
  have hfin : ∑ i ∈ Finset.range (m - 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 =
      ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hfin] at hshift
  exact hshift.tsum_eq

private lemma neg_half_tetragamma_nat_eq {m : ℕ} (hm : 1 ≤ m) :
    -(1 / 2 : ℝ) * tetragamma (m : ℝ) = zeta3 - ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 3 := by
  have hsum3 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    rw [← summable_nat_add_iff 1] at h
    exact h.congr (fun n => by push_cast; rfl)
  have hzeta3 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) zeta3 := hsum3.hasSum
  have hshift := (hasSum_nat_add_iff' (m - 1)).mpr hzeta3
  have heq : (fun n : ℕ => (1 : ℝ) / ((((n + (m - 1)) + 1 : ℕ) : ℝ)) ^ 3) =
      (fun n : ℕ => (1 : ℝ) / ((m : ℝ) + (n : ℝ)) ^ 3) := by
    funext n
    have h1 : n + (m - 1) + 1 = m + n := by omega
    rw [h1]; push_cast; ring
  rw [heq] at hshift
  have hfin : ∑ i ∈ Finset.range (m - 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 3 =
      ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 3 := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hfin] at hshift
  unfold tetragamma
  have hts : ∑' n : ℕ, (1 : ℝ) / ((m : ℝ) + (n : ℝ)) ^ 3 =
      zeta3 - ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 3 := hshift.tsum_eq
  rw [hts]
  ring

private lemma hyper4F3Val_nat_polygamma {m : ℕ} (hm : 1 ≤ m) :
    hyper4F3Val (m : ℝ) =
      ((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2)) *
        ((-1 : ℝ) ^ (m - 1) * (-(1 / 2 : ℝ) * tetragamma (m : ℝ)) +
          (-1 : ℝ) ^ m * (2 * harmonicSum m) * trigamma (m : ℝ) +
          ratTelescope m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsum3 : HasSum (fun n : ℕ => (-1 : ℝ) ^ (m - 1) / ((n : ℝ) + (m : ℝ)) ^ 3)
      ((-1 : ℝ) ^ (m - 1) * (-(1 / 2 : ℝ) * tetragamma (m : ℝ))) := by
    have h0 : HasSum (fun n : ℕ => (1 : ℝ) / ((m : ℝ) + (n : ℝ)) ^ 3)
        (-(1 / 2 : ℝ) * tetragamma (m : ℝ)) := by
      have hs := (summable_inv_add_pow (m : ℝ) hm_pos (by norm_num : 1 < 3)).hasSum
      have hval : -(1 / 2 : ℝ) * tetragamma (m : ℝ) =
          ∑' n : ℕ, (1 : ℝ) / ((m : ℝ) + (n : ℝ)) ^ 3 := by
        unfold tetragamma; ring
      rwa [hval]
    refine (h0.mul_left ((-1 : ℝ) ^ (m - 1))).congr_fun (fun n => ?_)
    rw [add_comm (m : ℝ) (n : ℝ)]; ring
  have hsum2 : HasSum (fun n : ℕ => (-1 : ℝ) ^ m * (2 * harmonicSum m) / ((n : ℝ) + (m : ℝ)) ^ 2)
      ((-1 : ℝ) ^ m * (2 * harmonicSum m) * trigamma (m : ℝ)) := by
    have h0 : HasSum (fun n : ℕ => (1 : ℝ) / ((m : ℝ) + (n : ℝ)) ^ 2) (trigamma (m : ℝ)) :=
      (summable_inv_add_pow (m : ℝ) hm_pos (by norm_num : 1 < 2)).hasSum
    refine (h0.mul_left ((-1 : ℝ) ^ m * (2 * harmonicSum m))).congr_fun (fun n => ?_)
    rw [add_comm (m : ℝ) (n : ℝ)]; ring
  have hsum_tel : HasSum (fun n : ℕ =>
      ∑ k ∈ Finset.Ico 1 m, pfResidue m k *
        ((1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) - (1 : ℝ) / ((n : ℝ) + (m : ℝ))))
      (ratTelescope m) := by
    have hterm : ∀ k ∈ Finset.Ico 1 m,
        HasSum (fun n : ℕ => pfResidue m k *
          ((1 : ℝ) / ((n : ℝ) + (m : ℝ) + (k : ℝ)) - (1 : ℝ) / ((n : ℝ) + (m : ℝ))))
          (-(pfResidue m k * ∑ j ∈ Finset.range k, (1 : ℝ) / ((m + j : ℕ) : ℝ))) := by
      intro k _
      simpa [mul_neg] using (hasSum_telescope_shift m k hm).mul_left (pfResidue m k)
    have hfin := hasSum_sum hterm
    simpa [ratTelescope, Finset.sum_neg_distrib] using hfin
  have hrat : HasSum (ratTerm m)
      ((-1 : ℝ) ^ (m - 1) * (-(1 / 2 : ℝ) * tetragamma (m : ℝ)) +
        (-1 : ℝ) ^ m * (2 * harmonicSum m) * trigamma (m : ℝ) +
        ratTelescope m) := by
    refine ((hsum3.add hsum2).add hsum_tel).congr_fun (fun n => ?_)
    exact ratTerm_partial_fraction hm n
  have hfull := hrat.mul_left
    ((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2))
  have hfull' : HasSum (hyper4F3Term (m : ℝ))
      (((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2)) *
        ((-1 : ℝ) ^ (m - 1) * (-(1 / 2 : ℝ) * tetragamma (m : ℝ)) +
          (-1 : ℝ) ^ m * (2 * harmonicSum m) * trigamma (m : ℝ) +
          ratTelescope m)) :=
    hfull.congr_fun (fun n => hyper4F3Term_nat_eq_ratTerm hm n)
  exact hfull'.tsum_eq

private lemma hyper4F3Val_nat_basis {m : ℕ} (hm : 1 ≤ m) :
    hyper4F3Val (m : ℝ) =
      ((m : ℝ) * Real.Gamma (2 * (m : ℝ) + 1) / (2 * (Real.Gamma (m : ℝ)) ^ 2)) *
        ((-1 : ℝ) ^ (m - 1) * zeta3 +
          (-1 : ℝ) ^ m * (harmonicSum m / 3) * Real.pi ^ 2 +
          ((-1 : ℝ) ^ m * ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 3 +
            (-1 : ℝ) ^ (m + 1) * (2 * harmonicSum m) *
              ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / (j : ℝ) ^ 2 +
            ratTelescope m)) := by
  rw [hyper4F3Val_nat_polygamma hm, neg_half_tetragamma_nat_eq hm, trigamma_nat_eq hm]
  congr 1
  have hsign1 : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hsign2 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
    rw [pow_succ]; ring
  rw [hsign2, hsign1]
  ring

/-! ### Part 4: Concrete evaluations for `m = 1, 2, 3` and `₃F₂` at `m = 1, 2` -/

private lemma hyper4F3Val_one : hyper4F3Val 1 = zeta3 := by
  have h := hyper4F3Val_nat_basis (m := 1) le_rfl
  rw [prefactor_gamma_eq (m := 1) le_rfl] at h
  simp only [Nat.cast_one, harmonicSum, ratTelescope, Finset.Ico_self, Finset.sum_empty] at h
  norm_num at h
  exact h

private lemma hyper4F3Val_two : hyper4F3Val 2 = -24 * zeta3 + 8 * Real.pi ^ 2 - 48 := by
  have h := hyper4F3Val_nat_basis (m := 2) (by decide)
  rw [prefactor_gamma_eq (m := 2) (by decide)] at h
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simp only [Nat.cast_ofNat, harmonicSum, ratTelescope, pfResidue, hIco,
    Finset.sum_singleton, Finset.range_one] at h
  norm_num at h
  linarith

private lemma hyper4F3Val_three : hyper4F3Val 3 = 270 * zeta3 - 135 * Real.pi ^ 2 + 2025 / 2 := by
  have h := hyper4F3Val_nat_basis (m := 3) (by decide)
  rw [prefactor_gamma_eq (m := 3) (by decide)] at h
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  simp only [Nat.cast_ofNat, harmonicSum, ratTelescope, pfResidue, hIco,
    Finset.sum_insert h12, Finset.sum_singleton, Finset.range_one, Finset.sum_range_succ] at h
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [hc42] at h
  norm_num at h
  linarith

private lemma trigamma_one : trigamma 1 = Real.pi ^ 2 / 6 := by
  have h := trigamma_nat_eq (m := 1) le_rfl
  simpa using h

private lemma trigamma_half : trigamma (1 / 2) = Real.pi ^ 2 / 2 := by
  have hsum_all : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  have hs_even : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have h := hsum_all.mul_left (1 / 4 : ℝ)
    have hval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rw [hval] at h
    refine h.congr_fun (fun n => ?_)
    push_cast
    field_simp
    ring
  have hodd_val : ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    have h1 : (∑' n : ℕ, (1 : ℝ) / (((2 * n) + 1 : ℕ) : ℝ) ^ 2) +
        (∑' n : ℕ, (1 : ℝ) / (((2 * n + 1) + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
      have hinj_even : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp at h; omega
      have hinj_odd : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp at h; omega
      have hev : Summable (fun n : ℕ => (1 : ℝ) / (((2 * n) + 1 : ℕ) : ℝ) ^ 2) :=
        hsum_all.summable.comp_injective hinj_even
      have hod : Summable (fun n : ℕ => (1 : ℝ) / (((2 * n + 1) + 1 : ℕ) : ℝ) ^ 2) :=
        hsum_all.summable.comp_injective hinj_odd
      have ht := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) hev hod
      rw [ht, hsum_all.tsum_eq]
    have h2 : ∑' n : ℕ, (1 : ℝ) / (((2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 24 := by
      have : (fun n : ℕ => (1 : ℝ) / (((2 * n + 1) + 1 : ℕ) : ℝ) ^ 2) =
          (fun n : ℕ => (1 : ℝ) / ((2 * n + 2 : ℕ) : ℝ) ^ 2) := by
        funext n; congr 3
      rw [this, hs_even.tsum_eq]
    linarith
  have htri : trigamma (1 / 2) = 4 * ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    unfold trigamma
    rw [← tsum_mul_left]
    congr 1; funext n
    push_cast
    field_simp
    ring
  rw [htri, hodd_val]
  ring

private lemma trigamma_three_halves : trigamma (3 / 2) = Real.pi ^ 2 / 2 - 4 := by
  have h0 : HasSum (fun n : ℕ => (1 : ℝ) / ((1 / 2 : ℝ) + (n : ℝ)) ^ 2) (Real.pi ^ 2 / 2) := by
    rw [← trigamma_half]
    exact (summable_inv_add_pow (1 / 2) (by norm_num) (by norm_num : 1 < 2)).hasSum
  have h1 := (hasSum_nat_add_iff' 1).mpr h0
  have heq : (fun n : ℕ => (1 : ℝ) / ((1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ 2) =
      (fun n : ℕ => (1 : ℝ) / ((3 / 2 : ℝ) + (n : ℝ)) ^ 2) := by
    funext n; push_cast; ring
  rw [heq] at h1
  have hts := h1.tsum_eq
  unfold trigamma
  simp only [one_div] at hts ⊢
  norm_num at hts ⊢
  exact hts

private lemma hyper3F2Val_one :
    hyper3F2Val 1 = Real.Gamma 3 / (4 * (Real.Gamma 1) ^ 2) * (trigamma (1 / 2) - trigamma 1) := by
  have hG3 : Real.Gamma 3 = 2 := by
    have : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  rw [hG3, hG1, trigamma_half, trigamma_one]
  have hterm : ∀ n : ℕ, hyper3F2Term 1 n = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [hyper3F2Term_eq_ratio zero_lt_one n]
    have hp1 := poch_nat_eq_factorial_div (m := 1) le_rfl n
    have hp2 := poch_nat_eq_factorial_div (m := 2) (by decide) n
    have hp2' : poch (2 * (1 : ℝ)) n = ((2 + n - 1).factorial : ℝ) / ((2 - 1).factorial : ℝ) := by
      simpa using hp2
    rw [show poch (1 : ℝ) n = ((1 + n - 1).factorial : ℝ) / ((1 - 1).factorial : ℝ) by simpa using hp1,
      hp2']
    have h1 : 1 + n - 1 = n := by omega
    have h2 : 2 + n - 1 = n + 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  unfold hyper3F2Val
  simp_rw [hterm]
  have hzeta2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  rw [hzeta2.tsum_eq]
  ring

private lemma hyper3F2Val_two :
    hyper3F2Val 2 = Real.Gamma 5 / (4 * (Real.Gamma 2) ^ 2) * (trigamma 1 - trigamma (3 / 2)) := by
  have hG5 : Real.Gamma 5 = 24 := by
    have : (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num
  have hG2 : Real.Gamma 2 = 1 := by
    have : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num
  rw [hG5, hG2, trigamma_one, trigamma_three_halves]
  have hterm : ∀ n : ℕ, hyper3F2Term 2 n =
      12 * ((-1 : ℝ) / ((n : ℝ) + 2) ^ 2 +
        2 * ((1 : ℝ) / ((n : ℝ) + 2) - (1 : ℝ) / ((n : ℝ) + 3))) := by
    intro n
    rw [hyper3F2Term_eq_ratio (by norm_num) n]
    have hp2 := poch_nat_eq_factorial_div (m := 2) (by decide) n
    have hp4 := poch_nat_eq_factorial_div (m := 4) (by decide) n
    have hp2' : poch (2 : ℝ) n = ((n + 1).factorial : ℝ) := by
      have := hp2
      have h1 : 2 + n - 1 = n + 1 := by omega
      rw [h1] at this; simpa using this
    have hp4' : poch (2 * (2 : ℝ)) n = ((n + 3).factorial : ℝ) / 6 := by
      have := hp4
      have h1 : 4 + n - 1 = n + 3 := by omega
      rw [h1] at this
      have h4 : (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, this]; norm_num
    rw [hp2', hp4']
    have hfac3 : ((n + 3).factorial : ℝ) =
        ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      push_cast; ring
    have hfac1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [hfac3, hfac1]
    have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  have hsum2 : HasSum (fun n : ℕ => (-1 : ℝ) / ((n : ℝ) + 2) ^ 2) (-(Real.pi ^ 2 / 6 - 1)) := by
    have h0 : HasSum (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) + (n : ℝ)) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
      have hs := (summable_inv_add_pow 2 (by norm_num) (by norm_num : 1 < 2)).hasSum
      have ht := trigamma_nat_eq (m := 2) (by decide)
      have hIco : Finset.Ico 1 2 = {1} := by decide
      simp only [Nat.cast_ofNat, hIco, Finset.sum_singleton, Nat.cast_one, one_pow, div_one] at ht
      rwa [← ht]
    refine (h0.neg).congr_fun (fun n => ?_)
    rw [add_comm (2 : ℝ) (n : ℝ)]; ring
  have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) - (1 : ℝ) / ((n : ℝ) + 3)) (1 / 2) := by
    have h := (hasSum_telescope_shift 2 1 (by decide)).neg
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.cast_ofNat,
      Nat.cast_one, neg_neg] at h
    refine h.congr_fun (fun n => ?_)
    ring
  have hfull := (hsum2.add (htel.mul_left 2)).mul_left 12
  have hfull' : HasSum (hyper3F2Term 2) (12 * (-(Real.pi ^ 2 / 6 - 1) + 2 * (1 / 2))) := by
    refine hfull.congr_fun (fun n => ?_)
    rw [hterm n]
  unfold hyper3F2Val
  rw [hfull'.tsum_eq]
  ring

end OMA.P_mo_285121

open OMA.P_mo_285121 in
theorem OMA.solution : type_of% @OMA.S_mo_285121.main :=
  ⟨fun _ ha => ⟨summable_hyper4F3Term ha, summable_hyper3F2Term ha, hyper4F3Term_eq_gamma ha⟩,
   fun _ hm => ⟨hyper4F3Val_nat_polygamma hm, hyper4F3Val_nat_basis hm⟩,
   ⟨hyper4F3Val_one, hyper4F3Val_two, hyper4F3Val_three⟩,
   ⟨hyper3F2Val_one, hyper3F2Val_two⟩⟩
