import OMAStatements.S_mo_374867
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof for `mo-374867`: Periodic Fourier Sobolev Embedding vs. Euclidean Sobolev Embedding

Source: https://mathoverflow.net/questions/374867

We prove all three parts of `OMA.S_mo_374867.main`:
1. **Lattice summability & Griffiths–Harris periodic Sobolev lemma**:
   For `n ≥ 1`, using the product inequality `∏_j (1 + k_j^2) ≤ (1 + |k|^2)^n` and `p`-series
   convergence with exponent `2 (⌊n/2⌋ + 1) / n > 1`, we prove `∑_{k ∈ ℤ^n} (1 + |k|^2)^{-(⌊n/2⌋+1)} < ∞`.
   By Cauchy–Schwarz and induction on the order of `iteratedFDeriv` of `x ↦ u_k e^{i ⟨k, x⟩}`,
   we apply `contDiff_tsum` and Weierstrass M-test to obtain `ContDiff ℝ s`, `2πℤ^n`-periodicity,
   uniform convergence, and exact Fourier coefficient recovery via orthogonality on `[0, 2π]^n`.
2. **Norm equivalence `H_s(T^n) ≃ W^{s,2}(T^n)`**:
   For any trigonometric polynomial `P`, Parseval's identity on `[0, 2π]^n` gives the exact
   partial-derivative `L^2` norm `∑_{α : Fin m → Fin n} ‖∂_α P‖_{L^2}^2 = ∑_{k ∈ S} |k|^{2m} ‖u_k‖^2`,
   and equivalence between operator norm `‖D^m P(x)‖` and coordinate partial derivatives yields
   explicit constants `c, C > 0` depending only on `n, s`.
3. **Derivation from Euclidean Sobolev embedding via cutoff localization**:
   Multiplying a trigonometric polynomial `P` by a smooth compactly supported bump function `χ`
   equal to `1` on an open neighborhood of `[0, 2π]^n` with support in `[-2π, 4π]^n`, Leibniz's
   rule (`norm_iteratedFDeriv_mul_le`), periodicity of `P` across the `3^n` translates of `[0, 2π]^n`,
   and Part 2 reduce the periodic `C^s` bound directly to the Euclidean `W^{m,2}(ℝ^n) ↪ C^s(ℝ^n)`
   embedding hypothesis.
-/

open MeasureTheory Filter Set Topology Metric
open scoped BigOperators

namespace OMA.P_mo_374867

open OMA.S_mo_374867

/-! ### Section 1: Lattice summability on `ℤ^n` -/

/-- For `e > 1/2`, the 1D series `∑_{m ∈ ℤ} ((1 + m^2)^e)⁻¹` is summable. -/
lemma summable_int_one_add_sq_rpow_inv {e : ℝ} (he : 1 / 2 < e) :
    Summable (fun m : ℤ => ((1 + (m : ℝ) ^ 2) ^ e)⁻¹) := by
  have he_pos : 0 < e := by linarith
  have h2e : 1 < 2 * e := by linarith
  have hnat : Summable (fun m : ℕ => ((1 + (m : ℝ) ^ 2) ^ e)⁻¹) := by
    have hp : Summable (fun m : ℕ => ((m : ℝ) ^ (2 * e))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr h2e
    have h0 : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) :=
      summable_of_finite_support ((Set.finite_singleton (0 : ℕ)).subset fun m hm => by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hm
        exact hm)
    refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ (hp.add h0)
    intro m
    by_cases hm : m = 0
    · subst hm
      have h2e_ne : (2 * e : ℝ) ≠ 0 := by linarith
      simp [Real.zero_rpow h2e_ne]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have h1 : (m : ℝ) ^ (2 * e) ≤ (1 + (m : ℝ) ^ 2) ^ e := by
        rw [Real.rpow_mul hm_pos.le, Real.rpow_two]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) he_pos.le
      have h2 : ((1 + (m : ℝ) ^ 2) ^ e)⁻¹ ≤ ((m : ℝ) ^ (2 * e))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) h1
      simp only [Pi.add_apply, hm, ↓reduceIte, add_zero]
      exact h2
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  have hneg : (fun m : ℕ => ((1 + ((-(m : ℤ) : ℤ) : ℝ) ^ 2) ^ e)⁻¹) =
      fun m : ℕ => ((1 + (m : ℝ) ^ 2) ^ e)⁻¹ :=
    funext fun m => by simp
  rw [hneg]
  exact hnat

/-- Product of `n` summable 1D series over `Fin n → ℤ` is summable. -/
lemma summable_pi_prod_int {g : ℤ → ℝ} (hg_nn : ∀ m, 0 ≤ g m) (hg : Summable g) (n : ℕ) :
    Summable (fun k : Fin n → ℤ => ∏ j : Fin n, g (k j)) := by
  induction n with
  | zero =>
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) => g p.1 * ∏ j : Fin n, g (p.2 j)) := by
      refine (summable_prod_of_nonneg (fun p => mul_nonneg (hg_nn p.1)
        (Finset.prod_nonneg fun j _ => hg_nn _))).mpr ⟨fun a => ih.mul_left (g a), ?_⟩
      simp_rw [tsum_mul_left]
      exact hg.mul_right _
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      { toFun := fun k => (k 0, fun j => k j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun k => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun j => by simp) }
    have heq : (fun k : Fin (n + 1) → ℤ => ∏ j : Fin (n + 1), g (k j)) =
        (fun p : ℤ × (Fin n → ℤ) => g p.1 * ∏ j : Fin n, g (p.2 j)) ∘ e :=
      funext fun k => Fin.prod_univ_succ (fun j => g (k j))
    rw [heq]
    exact e.summable_iff.mpr hprod

/-- Key lattice summability: for `n ≥ 1`, `∑_{k ∈ ℤ^n} (1 + |k|²)^{-(⌊n/2⌋ + 1)} < ∞`. -/
lemma summable_hsWeight_inv {n : ℕ} (hn : 0 < n) :
    Summable (fun k : Fin n → ℤ => (hsWeight n (n / 2 + 1) k)⁻¹) := by
  let e : ℝ := ((n / 2 + 1 : ℕ) : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : n < 2 * (n / 2 + 1) := by omega
  have he_gt : 1 / 2 < e := by
    dsimp only [e]
    rw [div_lt_div_iff₀ two_pos hn_pos]
    have hlt_r : (n : ℝ) < 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have h1d : Summable (fun m : ℤ => ((1 + (m : ℝ) ^ 2) ^ e)⁻¹) :=
    summable_int_one_add_sq_rpow_inv he_gt
  have hnd : Summable (fun k : Fin n → ℤ => ∏ j : Fin n, ((1 + (k j : ℝ) ^ 2) ^ e)⁻¹) :=
    summable_pi_prod_int (fun m => by positivity) h1d n
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hnd
  · unfold hsWeight; positivity
  · unfold hsWeight
    have hbase_ge : ∀ j : Fin n, 1 + (k j : ℝ) ^ 2 ≤ 1 + ∑ i : Fin n, (k i : ℝ) ^ 2 := by
      intro j
      have hterm := Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      linarith
    have hprod_le : ∏ j : Fin n, (1 + (k j : ℝ) ^ 2) ≤ (1 + ∑ i : Fin n, (k i : ℝ) ^ 2) ^ n := by
      calc ∏ j : Fin n, (1 + (k j : ℝ) ^ 2)
          ≤ ∏ _j : Fin n, (1 + ∑ i : Fin n, (k i : ℝ) ^ 2) :=
            Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => hbase_ge j)
        _ = (1 + ∑ i : Fin n, (k i : ℝ) ^ 2) ^ n := by simp
    have hsum_pos : 0 < 1 + ∑ i : Fin n, (k i : ℝ) ^ 2 := by
      have : 0 ≤ ∑ i : Fin n, (k i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have hprod_rpow : (∏ j : Fin n, (1 + (k j : ℝ) ^ 2)) ^ e =
        ∏ j : Fin n, (1 + (k j : ℝ) ^ 2) ^ e := by
      have hgen : ∀ s : Finset (Fin n),
          (∏ j ∈ s, (1 + (k j : ℝ) ^ 2)) ^ e = ∏ j ∈ s, (1 + (k j : ℝ) ^ 2) ^ e := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons,
            Real.mul_rpow (by positivity) (Finset.prod_nonneg fun j _ => by positivity), ih]
      exact hgen Finset.univ
    have he_nn : 0 ≤ e := by linarith
    have hrpow : ∏ j : Fin n, (1 + (k j : ℝ) ^ 2) ^ e ≤
        (1 + ∑ i : Fin n, (k i : ℝ) ^ 2) ^ (n / 2 + 1) := by
      rw [← hprod_rpow]
      calc (∏ j : Fin n, (1 + (k j : ℝ) ^ 2)) ^ e
          ≤ ((1 + ∑ i : Fin n, (k i : ℝ) ^ 2) ^ n) ^ e :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun j _ => by positivity) hprod_le he_nn
        _ = (1 + ∑ i : Fin n, (k i : ℝ) ^ 2) ^ ((n : ℝ) * e) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_pos.le]
        _ = (1 + ∑ i : Fin n, (k i : ℝ) ^ 2) ^ (n / 2 + 1) := by
            have hne : (n : ℝ) * e = ((n / 2 + 1 : ℕ) : ℝ) := by
              dsimp only [e]; exact mul_div_cancel₀ _ hn_pos.ne'
            rw [hne, Real.rpow_natCast]
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (by positivity) _) hrpow

/-- Cauchy–Schwarz summability: if `u ∈ H_{s + ⌊n/2⌋ + 1}(T^n)`, then for every `m ≤ s`,
`∑_{k ∈ ℤ^n} (1 + |k|²)^{m/2} ‖u_k‖ < ∞`. -/
lemma summable_weighted_norm_of_inHs {n s : ℕ} (hn : 0 < n) {u : (Fin n → ℤ) → ℂ}
    (hu : InHs n (s + n / 2 + 1) u) {m : ℕ} (hm : m ≤ s) :
    Summable (fun k : Fin n → ℤ => (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2) * ‖u k‖) := by
  have hlat : Summable (fun k : Fin n → ℤ => (hsWeight n (n / 2 + 1) k)⁻¹) :=
    summable_hsWeight_inv hn
  have hcomb : Summable (fun k : Fin n → ℤ =>
      (1 / 2 : ℝ) * (hsWeight n (s + n / 2 + 1) k * ‖u k‖ ^ 2 + (hsWeight n (n / 2 + 1) k)⁻¹)) :=
    (hu.add hlat).mul_left (1 / 2)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hcomb
  set B : ℝ := 1 + ∑ j : Fin n, (k j : ℝ) ^ 2
  have hB_ge : 1 ≤ B := by
    have : 0 ≤ ∑ j : Fin n, (k j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hB_pos : 0 < B := by linarith
  -- By AM-GM: `a * b ≤ (1/2) * (a^2 + b^2)` with `a = B^{(m + n/2 + 1)/2} ‖u k‖`, `b = B^{-(n/2 + 1)/2}`.
  let a : ℝ := B ^ (((m + (n / 2 + 1) : ℕ) : ℝ) / 2) * ‖u k‖
  let b : ℝ := B ^ (-(((n / 2 + 1 : ℕ) : ℝ) / 2))
  have hab : B ^ ((m : ℝ) / 2) * ‖u k‖ = a * b := by
    dsimp only [a, b]
    rw [mul_right_comm, ← Real.rpow_add hB_pos]
    congr 2
    push_cast
    ring
  have ha_sq : a ^ 2 ≤ hsWeight n (s + n / 2 + 1) k * ‖u k‖ ^ 2 := by
    dsimp only [a, hsWeight]
    rw [mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
    have hexp : (((m + (n / 2 + 1) : ℕ) : ℝ) / 2) * (2 : ℕ) = ((m + (n / 2 + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
    have hpow_le : B ^ (m + (n / 2 + 1)) ≤ B ^ (s + n / 2 + 1) :=
      pow_le_pow_right₀ hB_ge (by omega)
    exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  have hb_sq : b ^ 2 = (hsWeight n (n / 2 + 1) k)⁻¹ := by
    dsimp only [b, hsWeight]
    rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]
    have hexp : -(((n / 2 + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((n / 2 + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg hB_pos.le, Real.rpow_natCast]
  have hamgm : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  rw [hab, ← hb_sq]
  linarith

/-! ### Section 2: Derivatives and orthogonality of Fourier modes -/

/-- The continuous `ℝ`-linear functional `L_k(x) = i ∑_j k_j x_j` on `Fin n → ℝ`. -/
noncomputable def modeLinearMap (n : ℕ) (k : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ j : Fin n, (Complex.I * (k j : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j))

lemma modeLinearMap_apply (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    modeLinearMap n k x = Complex.I * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ) := by
  simp only [modeLinearMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma fourierMode_eq_exp_modeLinearMap (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    fourierMode n k x = Complex.exp (modeLinearMap n k x) := by
  rw [fourierMode, modeLinearMap_apply]

lemma norm_fourierMode (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖fourierMode n k x‖ = 1 := by
  rw [fourierMode]
  have h : Complex.I * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ) =
      ((∑ j : Fin n, (k j : ℝ) * x j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_modeLinearMap_le (n : ℕ) (k : Fin n → ℤ) :
    ‖modeLinearMap n k‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [modeLinearMap_apply, norm_mul, Complex.norm_I, one_mul]
  have htri : ‖∑ j : Fin n, (k j : ℂ) * (x j : ℂ)‖ ≤ ∑ j : Fin n, |(k j : ℝ)| * ‖x‖ := by
    calc ‖∑ j : Fin n, (k j : ℂ) * (x j : ℂ)‖
        ≤ ∑ j : Fin n, ‖(k j : ℂ) * (x j : ℂ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |(k j : ℝ)| * |x j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, |(k j : ℝ)| * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  rw [← Finset.sum_mul] at htri
  have hcs : (∑ j : Fin n, |(k j : ℝ)|) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (k j : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => |(k j : ℝ)|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sq_abs] at h
    linarith
  have hcs_sqrt : ∑ j : Fin n, |(k j : ℝ)| ≤
      Real.sqrt (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (n : ℝ) * ∑ j : Fin n, (k j : ℝ) ^ 2 ≤ (n : ℝ) * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact hcs.trans h1
  exact htri.trans (mul_le_mul_of_nonneg_right hcs_sqrt (norm_nonneg x))

lemma contDiff_fourierMode (n : ℕ) (k : Fin n → ℤ) :
    ContDiff ℝ ⊤ (fourierMode n k) := by
  have h : fourierMode n k = fun x => Complex.exp (modeLinearMap n k x) :=
    funext (fourierMode_eq_exp_modeLinearMap n k)
  rw [h]
  have hexp : ContDiff ℂ ⊤ Complex.exp := Complex.contDiff_exp
  exact (hexp.restrict_scalars ℝ).comp (modeLinearMap n k).contDiff

/-- Exact evaluation of `iteratedFDeriv ℝ m (fun x => a * exp(L x)) x` on `m` vectors. -/
lemma iteratedFDeriv_mul_exp_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) :
    ∀ (m : ℕ) (a : ℂ) (x : E) (v : Fin m → E),
      iteratedFDeriv ℝ m (fun y => a * Complex.exp (L y)) x v =
        a * Complex.exp (L x) * ∏ i : Fin m, L (v i)
  | 0, a, x, v => by
    simp [iteratedFDeriv_zero_apply]
  | m + 1, a, x, v => by
    rw [iteratedFDeriv_succ_apply_right]
    have hfderiv : fderiv ℝ (fun y => a * Complex.exp (L y)) =
        fun y => (a * Complex.exp (L y)) • L := by
      funext y
      have h1 : HasFDerivAt (fun y => Complex.exp (L y)) (Complex.exp (L y) • L) y := by
        have hexp : HasDerivAt Complex.exp (Complex.exp (L y)) (L y) := Complex.hasDerivAt_exp _
        have hcomp := (hexp.hasFDerivAt.restrictScalars ℝ).comp y L.hasFDerivAt
        have hlin : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L y))).restrictScalars ℝ).comp L =
            Complex.exp (L y) • L := by
          apply ContinuousLinearMap.ext
          intro u
          simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
        rwa [hlin] at hcomp
      have h2 := h1.const_mul a
      rw [h2.fderiv]
      apply ContinuousLinearMap.ext
      intro w
      simp [smul_eq_mul, mul_assoc]
    have heval : (fun y => fderiv ℝ (fun z => a * Complex.exp (L z)) y (v (Fin.last m))) =
        fun y => (a * L (v (Fin.last m))) * Complex.exp (L y) := by
      funext y
      rw [hfderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hcomp :
        iteratedFDeriv ℝ m (fun y => fderiv ℝ (fun z => a * Complex.exp (L z)) y) x (Fin.init v) (v (Fin.last m)) =
        iteratedFDeriv ℝ m (fun y => (a * L (v (Fin.last m))) * Complex.exp (L y)) x (Fin.init v) := by
      let ev : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (v (Fin.last m))
      have hcd : ContDiff ℝ ⊤ (fun y => fderiv ℝ (fun z => a * Complex.exp (L z)) y) := by
        rw [hfderiv]
        have hexp : ContDiff ℂ ⊤ Complex.exp := Complex.contDiff_exp
        have hsc : ContDiff ℝ ⊤ (fun y => a * Complex.exp (L y)) :=
          contDiff_const.mul ((hexp.restrict_scalars ℝ).comp L.contDiff)
        have hlin : ContDiff ℝ ⊤ (fun c : ℂ => c • L) :=
          ((ContinuousLinearMap.toSpanSingleton ℂ L).restrictScalars ℝ).contDiff
        exact hlin.comp hsc
      have h : iteratedFDeriv ℝ m (ev ∘ fun y => fderiv ℝ (fun z => a * Complex.exp (L z)) y) x =
          ev.compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (fun y => fderiv ℝ (fun z => a * Complex.exp (L z)) y) x) :=
        ev.iteratedFDeriv_comp_left hcd.contDiffAt (by simp)
      have happ := congr_arg (fun T => T (Fin.init v)) h
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ev, ContinuousLinearMap.apply_apply] at happ
      rw [← happ]
      have hev_eq : ev ∘ (fun y => fderiv ℝ (fun z => a * Complex.exp (L z)) y) =
          fun y => (a * L (v (Fin.last m))) * Complex.exp (L y) := heval
      rw [hev_eq]
    rw [hcomp, iteratedFDeriv_mul_exp_apply L m (a * L (v (Fin.last m))) x (Fin.init v), Fin.prod_univ_castSucc]
    dsimp only [Fin.init]
    ring

/-- Operator-norm bound on `iteratedFDeriv ℝ m (fun y => a * exp(L y)) x`. -/
lemma norm_iteratedFDeriv_mul_exp_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (m : ℕ) (a : ℂ) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y => a * Complex.exp (L y)) x‖ ≤
      ‖a‖ * ‖Complex.exp (L x)‖ * ‖L‖ ^ m := by
  refine (iteratedFDeriv ℝ m (fun y => a * Complex.exp (L y)) x).opNorm_le_bound (by positivity) fun v => ?_
  rw [iteratedFDeriv_mul_exp_apply, norm_mul, norm_mul, norm_prod]
  calc ‖a‖ * ‖Complex.exp (L x)‖ * ∏ i : Fin m, ‖L (v i)‖
      ≤ ‖a‖ * ‖Complex.exp (L x)‖ * ∏ i : Fin m, (‖L‖ * ‖v i‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => L.le_opNorm (v i)
    _ = ‖a‖ * ‖Complex.exp (L x)‖ * ‖L‖ ^ m * ∏ i : Fin m, ‖v i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

lemma norm_iteratedFDeriv_mode_le (n m : ℕ) (k : Fin n → ℤ) (a : ℂ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ m (fun y => a * fourierMode n k y) x‖ ≤
      ‖a‖ * (Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2) := by
  have heq : (fun y => a * fourierMode n k y) = fun y => a * Complex.exp (modeLinearMap n k y) :=
    funext fun y => by rw [fourierMode_eq_exp_modeLinearMap]
  rw [heq]
  have h1 := norm_iteratedFDeriv_mul_exp_le (modeLinearMap n k) m a x
  have hexp1 : ‖Complex.exp (modeLinearMap n k x)‖ = 1 := by
    rw [← fourierMode_eq_exp_modeLinearMap, norm_fourierMode]
  rw [hexp1, mul_one] at h1
  have hL := norm_modeLinearMap_le n k
  have hL_pow : ‖modeLinearMap n k‖ ^ m ≤
      (Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2) := by
    have h2 : ‖modeLinearMap n k‖ ^ m ≤
        (Real.sqrt (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (k j : ℝ) ^ 2)) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) hL m
    have hsq_pow : (Real.sqrt (1 + ∑ j : Fin n, (k j : ℝ) ^ 2)) ^ m =
        (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [mul_pow, hsq_pow] at h2
    exact h2
  calc ‖iteratedFDeriv ℝ m (fun y => a * Complex.exp (modeLinearMap n k y)) x‖
      ≤ ‖a‖ * ‖modeLinearMap n k‖ ^ m := h1
    _ ≤ ‖a‖ * ((Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hL_pow (norm_nonneg a)
    _ = ‖a‖ * (Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2) := by ring

/-- 1D Fourier orthogonality on `[0, 2π]`. -/
lemma integral_Icc_exp_int_mul_I (m : ℤ) :
    ∫ t in Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · subst hm
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [if_neg hm]
    have hcm : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      rwa [mul_div_cancel_right₀ _ hcm] at h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi]
    simp

/-- `n`-dimensional Fourier orthogonality on `torusBox n = [0, 2π]^n`. -/
lemma integral_torusBox_fourierMode (n : ℕ) (k : Fin n → ℤ) :
    ∫ x in torusBox n, fourierMode n k x =
      if k = 0 then (2 * Real.pi : ℂ) ^ n else 0 := by
  have hprod : (fun x : Fin n → ℝ => fourierMode n k x) =
      fun x => ∏ j : Fin n, Complex.exp (Complex.I * (k j : ℂ) * (x j : ℂ)) := by
    funext x
    rw [fourierMode, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => by ring_nf
  rw [hprod]
  have hpi : volume.restrict (torusBox n) =
      Measure.pi (fun _ : Fin n => volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))) = _
    exact Measure.restrict_pi_pi _ _
  rw [hpi, integral_fintype_prod_eq_prod (fun j (t : ℝ) => Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)))]
  simp_rw [integral_Icc_exp_int_mul_I]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, k j₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hk (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-! ### Section 3: Part 1 — Griffiths–Harris periodic Fourier Sobolev lemma -/

lemma part1_griffiths_harris (n s : ℕ) (hn : 0 < n) (u : (Fin n → ℤ) → ℂ)
    (hu : InHs n (s + n / 2 + 1) u) :
    ContDiff ℝ s (fourierSeries n u) ∧
    IsPeriodic2Pi n (fourierSeries n u) ∧
    TendstoUniformly (fun S : Finset (Fin n → ℤ) => trigPoly n S u)
      (fourierSeries n u) atTop ∧
    (∀ k : Fin n → ℤ,
      (1 / (2 * Real.pi) ^ n : ℂ) *
        ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k) := by
  have hbound_summable : ∀ m : ℕ, m ≤ s →
      Summable (fun k : Fin n → ℤ =>
        ‖u k‖ * (Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2)) := by
    intro m hm
    have h1 := (summable_weighted_norm_of_inHs hn hu hm).mul_left ((Real.sqrt (n : ℝ)) ^ m)
    have heq : (fun k : Fin n → ℤ =>
        ‖u k‖ * (Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2)) =
        fun k : Fin n → ℤ =>
          (Real.sqrt (n : ℝ)) ^ m * ((1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2) * ‖u k‖) :=
      funext fun k => by ring
    rw [heq]
    exact h1
  have hcontDiff : ContDiff ℝ s (fourierSeries n u) := by
    unfold fourierSeries
    refine contDiff_tsum (v := fun m k =>
        ‖u k‖ * (Real.sqrt (n : ℝ)) ^ m * (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ ((m : ℝ) / 2))
      (fun k => (contDiff_const.mul (contDiff_fourierMode n k)).of_le le_top)
      (fun m hm => hbound_summable m (by exact_mod_cast hm))
      (fun m k x _ => norm_iteratedFDeriv_mode_le n m k (u k) x)
  have hperiodic : IsPeriodic2Pi n (fourierSeries n u) := by
    intro x m
    unfold fourierSeries
    congr 1
    funext k
    congr 1
    unfold fourierMode
    have hsum : Complex.I * ∑ j : Fin n, (k j : ℂ) * ((x j + 2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) =
        Complex.I * (∑ j : Fin n, (k j : ℂ) * (x j : ℂ)) +
        ((∑ j : Fin n, k j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hu_summable : Summable (fun k : Fin n → ℤ => ‖u k‖) := by
    simpa using hbound_summable 0 (Nat.zero_le s)
  have hunif : TendstoUniformly (fun S : Finset (Fin n → ℤ) => trigPoly n S u)
      (fourierSeries n u) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hhas : Tendsto (fun S : Finset (Fin n → ℤ) => ∑ k ∈ S, ‖u k‖) atTop (𝓝 (∑' k, ‖u k‖)) :=
      hu_summable.hasSum
    rw [Metric.tendsto_atTop] at hhas
    rcases hhas ε hε with ⟨S₀, hS₀⟩
    filter_upwards [Filter.eventually_ge_atTop S₀] with S hS x
    rw [dist_eq_norm]
    have hhas_x : HasSum (fun k => u k * fourierMode n k x) (fourierSeries n u x) := by
      refine Summable.hasSum (Summable.of_norm ?_)
      simpa [norm_mul, norm_fourierMode] using hu_summable
    have hsub : fourierSeries n u x - trigPoly n S u x =
        ∑' k : {k : Fin n → ℤ // k ∉ S}, u k.1 * fourierMode n k.1 x := by
      have h1 := hhas_x.tsum_eq
      rw [trigPoly, ← h1]
      have hsplit := hhas_x.summable.sum_add_tsum_compl (s := S)
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [hsub]
    have hnorm_le : ‖∑' k : {k : Fin n → ℤ // k ∉ S}, u k.1 * fourierMode n k.1 x‖ ≤
        ∑' k : {k : Fin n → ℤ // k ∉ S}, ‖u k.1‖ := by
      have hsum_c : Summable (fun k : {k : Fin n → ℤ // k ∉ S} => ‖u k.1‖) :=
        hu_summable.comp_injective Subtype.val_injective
      calc ‖∑' k : {k : Fin n → ℤ // k ∉ S}, u k.1 * fourierMode n k.1 x‖
          ≤ ∑' k : {k : Fin n → ℤ // k ∉ S}, ‖u k.1 * fourierMode n k.1 x‖ :=
            norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_fourierMode] using hsum_c)
        _ = ∑' k : {k : Fin n → ℤ // k ∉ S}, ‖u k.1‖ := by
            congr 1; funext k; rw [norm_mul, norm_fourierMode, mul_one]
    have htail_eq : ∑' k : {k : Fin n → ℤ // k ∉ S}, ‖u k.1‖ =
        (∑' k, ‖u k‖) - ∑ k ∈ S, ‖u k‖ := by
      have hsplit := hu_summable.sum_add_tsum_compl (s := S)
      exact eq_sub_of_add_eq' hsplit
    have htail_lt : (∑' k, ‖u k‖) - ∑ k ∈ S, ‖u k‖ < ε := by
      have hdist := hS₀ S hS
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hu_summable.sum_le_tsum S (fun _ _ => norm_nonneg _)))] at hdist
      exact hdist
    linarith
  have hcoeff : ∀ k : Fin n → ℤ,
      (1 / (2 * Real.pi) ^ n : ℂ) *
        ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k := by
    intro k
    have hvol_fin : IsFiniteMeasure (volume.restrict (torusBox n)) := by
      refine ⟨?_⟩
      rw [torusBox, Measure.restrict_apply_univ]
      change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
        (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))) < ⊤
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    have hmode_mul : ∀ m x, (u m * fourierMode n m x) * fourierMode n (-k) x =
        u m * fourierMode n (m - k) x := by
      intro m x
      rw [mul_assoc]
      congr 1
      unfold fourierMode
      rw [← Complex.exp_add]
      congr 1
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by simp [sub_eq_add_neg]; ring
    have hint_eq : ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x =
        ∑' m : Fin n → ℤ, ∫ x in torusBox n, (u m * fourierMode n m x) * fourierMode n (-k) x := by
      have heq_fn : (fun x => fourierSeries n u x * fourierMode n (-k) x) =
          fun x => ∑' m : Fin n → ℤ, (u m * fourierMode n m x) * fourierMode n (-k) x := by
        funext x
        rw [fourierSeries, tsum_mul_right]
      rw [heq_fn]
      refine integral_tsum (fun m => ?_) ?_
      · exact ((continuous_const.mul (contDiff_fourierMode n m).continuous).mul
          (contDiff_fourierMode n (-k)).continuous).aestronglyMeasurable
      · have hconst : Summable (fun m => ‖u m‖ * (2 * Real.pi) ^ n) :=
          hu_summable.mul_right _
        refine ne_of_lt ?_
        have hvol_box : volume (torusBox n) = ENNReal.ofReal ((2 * Real.pi) ^ n) := by
          rw [torusBox]
          change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
            (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))) = _
          rw [Measure.pi_pi]
          simp [Real.volume_Icc, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hle : ∑' m : Fin n → ℤ, ∫⁻ x in torusBox n,
            ‖(u m * fourierMode n m x) * fourierMode n (-k) x‖ₑ ≤
            ∑' m : Fin n → ℤ, ENNReal.ofReal (‖u m‖ * (2 * Real.pi) ^ n) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          have hpt : ∀ x, ‖(u m * fourierMode n m x) * fourierMode n (-k) x‖ₑ =
              ENNReal.ofReal ‖u m‖ := by
            intro x
            rw [hmode_mul, ← ofReal_norm_eq_enorm, norm_mul, norm_fourierMode, mul_one]
          simp_rw [hpt, setLIntegral_const, hvol_box,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact le_rfl
        have hlt_top : ∑' m : Fin n → ℤ, ENNReal.ofReal (‖u m‖ * (2 * Real.pi) ^ n) < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hconst]
          exact ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt hle hlt_top
    rw [hint_eq]
    have hterm : ∀ m : Fin n → ℤ,
        ∫ x in torusBox n, (u m * fourierMode n m x) * fourierMode n (-k) x =
          if m = k then u k * (2 * Real.pi : ℂ) ^ n else 0 := by
      intro m
      simp_rw [hmode_mul, integral_const_mul, integral_torusBox_fourierMode]
      by_cases hmk : m = k
      · subst hmk; simp
      · have hne : m - k ≠ 0 := sub_ne_zero.mpr hmk
        simp [hmk, hne]
    simp_rw [hterm, tsum_ite_eq]
    have hpi_ne : ((2 * Real.pi : ℂ) ^ n) ≠ 0 := by
      refine pow_ne_zero n ?_
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    field_simp [hpi_ne]
  exact ⟨hcontDiff, hperiodic, hunif, hcoeff⟩

/-! ### Section 4: Part 2 — Parseval equivalence of `H_s(T^n)` and `W^{s,2}(T^n)` -/

/-- Exact partial derivative evaluation of a trigonometric polynomial along `α : Fin m → Fin n`. -/
lemma iteratedFDeriv_trigPoly_basis (n m : ℕ) (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ)
    (x : Fin n → ℝ) (α : Fin m → Fin n) :
    iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1) =
      ∑ k ∈ S, (u k * ∏ i : Fin m, (Complex.I * (k (α i) : ℂ))) * fourierMode n k x := by
  unfold trigPoly
  rw [iteratedFDeriv_sum (fun k _ => (contDiff_const.mul (contDiff_fourierMode n k)).of_le le_top)]
  simp only [Finset.sum_apply, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heq : (fun y => u k * fourierMode n k y) =
      fun y => u k * Complex.exp (modeLinearMap n k y) :=
    funext fun y => by rw [fourierMode_eq_exp_modeLinearMap]
  rw [heq, iteratedFDeriv_mul_exp_apply, ← fourierMode_eq_exp_modeLinearMap]
  have hprod : ∏ i : Fin m, modeLinearMap n k (Pi.single (α i) 1) =
      ∏ i : Fin m, (Complex.I * (k (α i) : ℂ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [modeLinearMap_apply]
    have hsingle : ∑ j : Fin n, (k j : ℂ) * (((Pi.single (α i) (1 : ℝ) : Fin n → ℝ) j : ℝ) : ℂ) = (k (α i) : ℂ) := by
      rw [Finset.sum_eq_single (α i)]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
  rw [hprod]
  ring

/-- Parseval identity on `torusBox n` for a finite trigonometric polynomial. -/
lemma parseval_trigPoly (n : ℕ) (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    (1 / (2 * Real.pi) ^ n) *
      ∫ x in torusBox n, ‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2 =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hnorm_sq : ∀ x : Fin n → ℝ,
      (‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2 : ℂ) =
        ∑ k ∈ S, ∑ l ∈ S, (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x := by
    intro x
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    have hconj : starRingEnd ℂ (fourierMode n l x) = fourierMode n (-l) x := by
      unfold fourierMode
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal, map_intCast,
        Pi.neg_apply, Int.cast_neg]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmul : fourierMode n k x * fourierMode n (-l) x = fourierMode n (k - l) x := by
      unfold fourierMode
      rw [← Complex.exp_add]
      congr 1
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by simp [sub_eq_add_neg]; ring
    rw [hconj]
    calc (c k * fourierMode n k x) * (starRingEnd ℂ (c l) * fourierMode n (-l) x)
        = (c k * starRingEnd ℂ (c l)) * (fourierMode n k x * fourierMode n (-l) x) := by ring
      _ = (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x := by rw [hmul]
  have hint_c :
      (∫ x in torusBox n, (‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2 : ℂ)) =
        (2 * Real.pi : ℂ) ^ n * ∑ k ∈ S, (‖c k‖ ^ 2 : ℂ) := by
    simp_rw [hnorm_sq]
    have hcont : ∀ k l : Fin n → ℤ,
        IntegrableOn (fun x => (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x) (torusBox n) := by
      intro k l
      have hcomp : IsCompact (torusBox n) := isCompact_univ_pi fun _ => isCompact_Icc
      exact (continuous_const.mul (contDiff_fourierMode n (k - l)).continuous).continuousOn.integrableOn_compact hcomp
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hcont k l]
    have hinner : ∀ k ∈ S,
        ∫ x in torusBox n, (∑ l ∈ S, (c k * starRingEnd ℂ (c l)) * fourierMode n (k - l) x) =
          (2 * Real.pi : ℂ) ^ n * (‖c k‖ ^ 2 : ℂ) := by
      intro k hk
      rw [integral_finset_sum _ fun l _ => hcont k l]
      simp_rw [integral_const_mul, integral_torusBox_fourierMode]
      rw [Finset.sum_eq_single k]
      · simp [Complex.mul_conj', mul_comm]
      · intro l _ hlk
        have hne : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlk)
        simp [hne]
      · intro h; exact absurd hk h
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hcast : ((∫ x in torusBox n, ‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in torusBox n, (‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2 : ℂ) := by
    have hint_r : Integrable (fun x => ‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2)
        (volume.restrict (torusBox n)) := by
      have hcomp : IsCompact (torusBox n) := isCompact_univ_pi fun _ => isCompact_Icc
      have hcont : Continuous (fun x => ‖∑ k ∈ S, c k * fourierMode n k x‖ ^ 2) :=
        ((continuous_finset_sum S fun k _ =>
          continuous_const.mul (contDiff_fourierMode n k).continuous).norm).pow 2
      exact hcont.continuousOn.integrableOn_compact hcomp
    have h := Complex.ofRealCLM.integral_comp_comm hint_r
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at h
    exact h.symm
  rw [hint_c] at hcast
  have hre := congr_arg Complex.re hcast
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, map_sum] at hre
  have hpi_re : ((2 * Real.pi : ℂ) ^ n * ∑ k ∈ S, (‖c k‖ ^ 2 : ℂ)).re =
      (2 * Real.pi) ^ n * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    have h1 : (2 * Real.pi : ℂ) ^ n = (((2 * Real.pi) ^ n : ℝ) : ℂ) := by push_cast; rfl
    have h2 : ∑ k ∈ S, (‖c k‖ ^ 2 : ℂ) = ((∑ k ∈ S, ‖c k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hpi_re] at hre
  rw [hre]
  have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  field_simp [hpi_ne]

/-- Multilinear operator norm equivalence with coordinate evaluations on `Fin n → ℝ`. -/
lemma multilinear_norm_equiv {n m : ℕ} (hn : 0 < n)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℂ) :
    (∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖ ^ 2) / (n : ℝ) ^ m ≤ ‖T‖ ^ 2 ∧
    ‖T‖ ^ 2 ≤ (n : ℝ) ^ m * ∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  constructor
  · rw [div_le_iff₀ hn_pos]
    calc ∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖ ^ 2
        ≤ ∑ _α : Fin m → Fin n, ‖T‖ ^ 2 := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h1 : ‖T (fun i => Pi.single (α i) 1)‖ ≤ ‖T‖ := by
            calc ‖T (fun i => Pi.single (α i) 1)‖
                ≤ ‖T‖ * ∏ i : Fin m, ‖(Pi.single (α i) (1 : ℝ) : Fin n → ℝ)‖ := T.le_opNorm _
              _ = ‖T‖ := by
                  have hsing : ∀ j : Fin n, ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := fun j => by
                    rw [Pi.norm_single, norm_one]
                  simp [hsing]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖T‖ ^ 2 * (n : ℝ) ^ m := by
          simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · -- Upper bound on `‖T‖`: expand `v i = ∑ r, v i r • Pi.single r 1`.
    have hT_le : ‖T‖ ≤ ∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖ := by
      refine T.opNorm_le_bound
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
      have hv_eq : v = fun i => ∑ r : Fin n, (v i r) • (Pi.single r (1 : ℝ) : Fin n → ℝ) := by
        funext i j
        simp [Finset.sum_apply, Pi.single_apply]
      have hexpand : T v = ∑ α : Fin m → Fin n,
          (∏ i : Fin m, v i (α i)) • T (fun i => Pi.single (α i) 1) := by
        conv_lhs => rw [hv_eq]
        rw [T.map_sum_finset]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [T.map_smul_univ]
      rw [hexpand]
      calc ‖∑ α : Fin m → Fin n, (∏ i : Fin m, v i (α i)) • T (fun i => Pi.single (α i) 1)‖
          ≤ ∑ α : Fin m → Fin n, ‖(∏ i : Fin m, v i (α i)) • T (fun i => Pi.single (α i) 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ α : Fin m → Fin n, (∏ i : Fin m, ‖v i‖) * ‖T (fun i => Pi.single (α i) 1)‖ := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i) (α i)
        _ = (∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖) * ∏ i : Fin m, ‖v i‖ := by
            rw [← Finset.mul_sum, mul_comm]
    have hsq := pow_le_pow_left₀ (norm_nonneg T) hT_le 2
    have hcs : (∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖) ^ 2 ≤
        (n : ℝ) ^ m * ∑ α : Fin m → Fin n, ‖T (fun i => Pi.single (α i) 1)‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun α : Fin m → Fin n => ‖T (fun i => Pi.single (α i) 1)‖) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h
      linarith
    exact hsq.trans hcs

/-- Exact Parseval identity for the sum of `L^2` norms of all `m`-th order partial derivatives. -/
lemma sum_partial_L2_trigPoly (n m : ℕ) (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) :
    ∑ α : Fin m → Fin n,
      (1 / (2 * Real.pi) ^ n) *
        ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1)‖ ^ 2 =
      ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 := by
  have h1 : ∀ α : Fin m → Fin n,
      (1 / (2 * Real.pi) ^ n) *
        ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1)‖ ^ 2 =
        ∑ k ∈ S, ‖u k‖ ^ 2 * ∏ i : Fin m, (k (α i) : ℝ) ^ 2 := by
    intro α
    simp_rw [iteratedFDeriv_trigPoly_basis]
    rw [parseval_trigPoly]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, sq_abs]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  exact (Fintype.sum_pow (fun j : Fin n => (k j : ℝ) ^ 2) m).symm

/-- Part 2: Explicit equivalence between `hsNormSqFin n s S u` and `torusSobolevNormSq n s (trigPoly n S u)`. -/
lemma part2_norm_equiv (n s : ℕ) (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
        c * hsNormSqFin n s S u ≤ torusSobolevNormSq n s (trigPoly n S u) ∧
        torusSobolevNormSq n s (trigPoly n S u) ≤ C * hsNormSqFin n s S u := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine ⟨1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s), (n : ℝ) ^ s, by positivity, by positivity, ?_⟩
  intro S u
  have hcomp : IsCompact (torusBox n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hcd_P : ContDiff ℝ ⊤ (trigPoly n S u) :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_fourierMode n k)
  -- Compare each term `m ≤ s` of `torusSobolevNormSq` with `∑_k |k|^{2m} ‖u_k‖^2`.
  have hterm_bounds : ∀ m ∈ Finset.range (s + 1),
      (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) / (n : ℝ) ^ m ≤
        (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 ∧
      (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2 ≤
        (n : ℝ) ^ m * ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 := by
    intro m _
    have hint_op : IntegrableOn (fun x => ‖iteratedFDeriv ℝ m (trigPoly n S u) x‖ ^ 2) (torusBox n) :=
      (((hcd_P.continuous_iteratedFDeriv (by simp)).norm.pow 2).continuousOn).integrableOn_compact hcomp
    have hint_part : ∀ α : Fin m → Fin n,
        IntegrableOn (fun x => ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1)‖ ^ 2)
          (torusBox n) := by
      intro α
      have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1)‖ ^ 2) :=
        ((((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Fin n → ℝ) ℂ
          (fun i => Pi.single (α i) 1)).continuous.comp
          (hcd_P.continuous_iteratedFDeriv (by simp))).norm).pow 2)
      exact hcont.continuousOn.integrableOn_compact hcomp
    have hsum_int :
        ∑ α : Fin m → Fin n,
          (1 / (2 * Real.pi) ^ n) *
            ∫ x in torusBox n, ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1)‖ ^ 2 =
        (1 / (2 * Real.pi) ^ n) *
          ∫ x in torusBox n, ∑ α : Fin m → Fin n,
            ‖iteratedFDeriv ℝ m (trigPoly n S u) x (fun i => Pi.single (α i) 1)‖ ^ 2 := by
      rw [← Finset.mul_sum, integral_finset_sum _ fun α _ => hint_part α]
    rw [← sum_partial_L2_trigPoly n m S u, hsum_int]
    have hpi_nn : (0 : ℝ) ≤ 1 / (2 * Real.pi) ^ n := by positivity
    constructor
    · rw [div_eq_mul_inv, mul_comm _ (((n : ℝ) ^ m)⁻¹), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hpi_nn
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((integrable_finset_sum _ fun α _ => hint_part α).const_mul _) hint_op
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => ?_
      rw [← div_eq_inv_mul]
      exact (multilinear_norm_equiv hn (iteratedFDeriv ℝ m (trigPoly n S u) x)).1
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hpi_nn
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_op
        ((integrable_finset_sum _ fun α _ => hint_part α).const_mul _)
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => ?_
      exact (multilinear_norm_equiv hn (iteratedFDeriv ℝ m (trigPoly n S u) x)).2
  -- Polynomial equivalence: `1/(2^s) * (1 + B)^s ≤ ∑_{m ≤ s} B^m ≤ (1 + B)^s` for `B ≥ 0`.
  have hpoly : ∀ B : ℝ, 0 ≤ B →
      (1 / (2 : ℝ) ^ s) * (1 + B) ^ s ≤ ∑ m ∈ Finset.range (s + 1), B ^ m ∧
      ∑ m ∈ Finset.range (s + 1), B ^ m ≤ (1 + B) ^ s := by
    intro B hB
    have hbinom : (1 + B) ^ s = ∑ m ∈ Finset.range (s + 1), (s.choose m : ℝ) * B ^ m := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
    constructor
    · rw [hbinom, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hch : (s.choose m : ℝ) ≤ (2 : ℝ) ^ s := by
        exact_mod_cast Nat.choose_le_two_pow s m
      have h1 : (1 / (2 : ℝ) ^ s) * ((s.choose m : ℝ) * B ^ m) ≤ 1 * B ^ m := by
        have : (1 / (2 : ℝ) ^ s) * (s.choose m : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hch
        calc (1 / (2 : ℝ) ^ s) * ((s.choose m : ℝ) * B ^ m)
            = ((1 / (2 : ℝ) ^ s) * (s.choose m : ℝ)) * B ^ m := by ring
          _ ≤ 1 * B ^ m := mul_le_mul_of_nonneg_right this (pow_nonneg hB m)
      linarith
    · rw [hbinom]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (1 : ℝ) ≤ (s.choose m : ℝ) := by
        exact_mod_cast Nat.choose_pos hm_le
      nlinarith [pow_nonneg hB m]
  constructor
  · calc (1 / ((2 : ℝ) ^ s * (n : ℝ) ^ s)) * hsNormSqFin n s S u
        = (1 / (n : ℝ) ^ s) * ∑ k ∈ S, ((1 / (2 : ℝ) ^ s) * hsWeight n s k) * ‖u k‖ ^ 2 := by
          unfold hsNormSqFin
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (1 / (n : ℝ) ^ s) * ∑ k ∈ S,
            (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (hpoly _ (Finset.sum_nonneg fun j _ => sq_nonneg _)).1 (sq_nonneg _)
      _ = ∑ m ∈ Finset.range (s + 1),
            (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) / (n : ℝ) ^ s := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [one_div_mul_eq_div]
      _ ≤ ∑ m ∈ Finset.range (s + 1),
            (∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2) / (n : ℝ) ^ m := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact div_le_div_of_nonneg_left
            (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg
              (Finset.sum_nonneg fun j _ => sq_nonneg _) m) (sq_nonneg _))
            (by positivity) (pow_le_pow_right₀ hn_ge hm_le)
      _ ≤ torusSobolevNormSq n s (trigPoly n S u) :=
          Finset.sum_le_sum fun m hm => (hterm_bounds m hm).1
  · calc torusSobolevNormSq n s (trigPoly n S u)
        ≤ ∑ m ∈ Finset.range (s + 1),
            (n : ℝ) ^ m * ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 :=
          Finset.sum_le_sum fun m hm => (hterm_bounds m hm).2
      _ ≤ ∑ m ∈ Finset.range (s + 1),
            (n : ℝ) ^ s * ∑ k ∈ S, (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m * ‖u k‖ ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn_ge hm_le)
            (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg
              (Finset.sum_nonneg fun j _ => sq_nonneg _) m) (sq_nonneg _))
      _ = (n : ℝ) ^ s * ∑ k ∈ S,
            (∑ m ∈ Finset.range (s + 1), (∑ j : Fin n, (k j : ℝ) ^ 2) ^ m) * ‖u k‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (n : ℝ) ^ s * hsNormSqFin n s S u := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (hpoly _ (Finset.sum_nonneg fun j _ => sq_nonneg _)).2 (sq_nonneg _)

/-! ### Section 5: Part 3 — Deriving periodic Sobolev embedding from Euclidean Sobolev embedding -/

/-- Translation invariance of `iteratedFDeriv` for a `2πℤ^n`-periodic function. -/
lemma eventuallyEq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x :=
  (h.iteratedFDeriv ℝ j).eq_of_nhds

lemma iteratedFDeriv_periodic {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hper : IsPeriodic2Pi n φ)
    (j : ℕ) (x : Fin n → ℝ) (m : Fin n → ℤ) :
    iteratedFDeriv ℝ j φ (x + fun i => 2 * Real.pi * (m i : ℝ)) = iteratedFDeriv ℝ j φ x := by
  have hshift : (fun y => φ (y + fun i => 2 * Real.pi * (m i : ℝ))) = φ :=
    funext fun y => hper y m
  have h : iteratedFDeriv ℝ j (fun y => φ (y + fun i => 2 * Real.pi * (m i : ℝ))) x =
      iteratedFDeriv ℝ j φ (x + fun i => 2 * Real.pi * (m i : ℝ)) :=
    iteratedFDeriv_comp_add_right j (fun i => 2 * Real.pi * (m i : ℝ)) x
  rw [hshift] at h
  exact h.symm

/-- Integral of a nonnegative `2πℤ^n`-periodic continuous function over `[-2π, 4π]^n` equals
at most `3^n` times its integral over `[0, 2π]^n`. -/
lemma setIntegral_bigBox_le_periodic {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_per : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ), g (x + fun i => 2 * Real.pi * (m i : ℝ)) = g x) :
    ∫ x in closedBall (fun _ : Fin n => Real.pi) (3 * Real.pi), g x ≤
      (3 : ℝ) ^ n * ∫ x in torusBox n, g x := by
  let bigBox : Set (Fin n → ℝ) := closedBall (fun _ : Fin n => Real.pi) (3 * Real.pi)
  let shift (a : Fin n → Fin 3) : Fin n → ℝ :=
    fun i => 2 * Real.pi * (((a i).val : ℤ) - 1 : ℤ)
  have hcov : bigBox ⊆ ⋃ a : Fin n → Fin 3, (fun y => y + shift a) '' torusBox n := by
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)] at hx
    have hrange : ∀ i : Fin n, -2 * Real.pi ≤ x i ∧ x i ≤ 4 * Real.pi := by
      intro i
      have hi := hx i
      rw [Real.dist_eq, abs_le] at hi
      constructor <;> linarith
    let a : Fin n → Fin 3 := fun i =>
      if x i < 0 then ⟨0, by omega⟩
      else if x i < 2 * Real.pi then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    refine ⟨x - shift a, ?_, sub_add_cancel x (shift a)⟩
    intro i _
    have ⟨hlo, hhi⟩ := hrange i
    simp only [Pi.sub_apply, shift, a]
    split_ifs with h1 h2
    · constructor <;> push_cast <;> linarith
    · constructor <;> push_cast <;> linarith
    · constructor <;> push_cast <;> linarith
  have hcomp_big : IsCompact bigBox := isCompact_closedBall _ _
  have hint_big : IntegrableOn g bigBox := hg_cont.continuousOn.integrableOn_compact hcomp_big
  have hint_piece : ∀ a : Fin n → Fin 3,
      IntegrableOn g ((fun y => y + shift a) '' torusBox n) := by
    intro a
    have hcomp : IsCompact ((fun y => y + shift a) '' torusBox n) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_id.add continuous_const)
    exact hg_cont.continuousOn.integrableOn_compact hcomp
  have hpiece_eq : ∀ a : Fin n → Fin 3,
      ∫ x in (fun y => y + shift a) '' torusBox n, g x = ∫ x in torusBox n, g x := by
    intro a
    have hmp : MeasurePreserving (fun y => y + shift a) volume volume :=
      measurePreserving_add_right volume (shift a)
    have h1 := hmp.setIntegral_image_emb (measurableEmbedding_addRight (shift a)) g (torusBox n)
    rw [h1]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun y _ => ?_
    exact hg_per y (fun i => ((a i).val : ℤ) - 1)
  have hpiece_meas : ∀ a : Fin n → Fin 3, MeasurableSet ((fun y => y + shift a) '' torusBox n) :=
    fun a => ((isCompact_univ_pi fun _ => isCompact_Icc).image
      (continuous_id.add continuous_const)).measurableSet
  have hind_le : ∀ x : Fin n → ℝ,
      bigBox.indicator g x ≤
        ∑ a : Fin n → Fin 3, ((fun y => y + shift a) '' torusBox n).indicator g x := by
    intro x
    by_cases hx : x ∈ bigBox
    · rw [Set.indicator_of_mem hx]
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨a₀, ha₀⟩
      calc g x = ((fun y => y + shift a₀) '' torusBox n).indicator g x :=
            (Set.indicator_of_mem ha₀ g).symm
        _ ≤ ∑ a : Fin n → Fin 3, ((fun y => y + shift a) '' torusBox n).indicator g x :=
            Finset.single_le_sum
              (f := fun a : Fin n → Fin 3 => ((fun y => y + shift a) '' torusBox n).indicator g x)
              (fun a _ => Set.indicator_nonneg (fun y _ => hg_nn y) x) (Finset.mem_univ a₀)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun a _ => Set.indicator_nonneg (fun y _ => hg_nn y) x
  calc ∫ x in bigBox, g x
      = ∫ x, bigBox.indicator g x := (integral_indicator isClosed_closedBall.measurableSet).symm
    _ ≤ ∫ x, ∑ a : Fin n → Fin 3, ((fun y => y + shift a) '' torusBox n).indicator g x :=
        integral_mono (hint_big.integrable_indicator isClosed_closedBall.measurableSet)
          (integrable_finset_sum _ fun a _ => (hint_piece a).integrable_indicator (hpiece_meas a))
          hind_le
    _ = ∑ a : Fin n → Fin 3, ∫ x, ((fun y => y + shift a) '' torusBox n).indicator g x :=
        integral_finset_sum _ fun a _ => (hint_piece a).integrable_indicator (hpiece_meas a)
    _ = ∑ a : Fin n → Fin 3, ∫ x in (fun y => y + shift a) '' torusBox n, g x :=
        Finset.sum_congr rfl fun a _ => integral_indicator (hpiece_meas a)
    _ = ∑ _a : Fin n → Fin 3, ∫ x in torusBox n, g x :=
        Finset.sum_congr rfl fun a _ => hpiece_eq a
    _ = (3 : ℝ) ^ n * ∫ x in torusBox n, g x := by
        simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]

/-- Part 3: Smooth cutoff localization derives the periodic `H_{s + ⌊n/2⌋ + 1}(T^n) ↪ C^s(T^n)`
embedding estimate directly from the Euclidean Sobolev embedding `W^{m,2}(ℝ^n) ↪ C^s(ℝ^n)`. -/
lemma part3_from_euclidean (n s : ℕ) (hn : 0 < n)
    (hEuc : ∃ C_sob : ℝ, 0 < C_sob ∧
      ∀ f : (Fin n → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∀ x : Fin n → ℝ,
          ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j f x‖ ≤
            C_sob * Real.sqrt (euclideanSobolevNormSq n (s + n / 2 + 1) f)) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ),
        ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
          C_per * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u) := by
  rcases hEuc with ⟨C_sob, hC_sob, hsob⟩
  let m : ℕ := s + n / 2 + 1
  rcases part2_norm_equiv n m hn with ⟨_c₂, C₂, _hc₂, hC₂, hpart2⟩
  -- Construct a smooth compactly supported bump `χ` equal to `1` on `ball c (2π)` with support in `closedBall c (3π)`.
  let c : Fin n → ℝ := fun _ => Real.pi
  let χ : ContDiffBump c := ⟨2 * Real.pi, 3 * Real.pi, by positivity, by linarith [Real.pi_pos]⟩
  let χC : (Fin n → ℝ) → ℂ := fun y => (χ y : ℂ)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  have hχC_smooth : ContDiff ℝ (⊤ : ℕ∞) χC :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp hχ_smooth
  have hχC_supp : HasCompactSupport χC := by
    refine χ.hasCompactSupport.comp_left Complex.ofReal_zero
  -- Uniform bound `M_χ ≥ 1` on `‖iteratedFDeriv ℝ i χC y‖` for all `i ≤ m` and `y ∈ ℝ^n`.
  have hχ_bdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ i ∈ Finset.range (m + 1), ∀ y : Fin n → ℝ,
      ‖iteratedFDeriv ℝ i χC y‖ ≤ M := by
    have hex : ∀ i : ℕ, ∃ B : ℝ, ∀ y : Fin n → ℝ, ‖iteratedFDeriv ℝ i χC y‖ ≤ B := by
      intro i
      have hcont : Continuous (fun y => ‖iteratedFDeriv ℝ i χC y‖) :=
        (hχC_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
      have hcomp : IsCompact (closedBall c (3 * Real.pi)) := isCompact_closedBall _ _
      rcases hcomp.exists_bound_of_continuousOn hcont.continuousOn with ⟨B, hB⟩
      refine ⟨max B 0, fun y => ?_⟩
      by_cases hy : y ∈ closedBall c (3 * Real.pi)
      · have hle : ‖iteratedFDeriv ℝ i χC y‖ ≤ B := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB y hy
        exact hle.trans (le_max_left _ _)
      · have hzero : iteratedFDeriv ℝ i χC y = 0 := by
          have hev : χC =ᶠ[𝓝 y] 0 := by
            have hopen : IsOpen (closedBall c (3 * Real.pi))ᶜ := isClosed_closedBall.isOpen_compl
            filter_upwards [hopen.mem_nhds hy] with z hz
            have hdist : 3 * Real.pi ≤ dist z c :=
              (not_le.mp (Metric.mem_closedBall.not.mp hz)).le
            simp [χC, χ.zero_of_le_dist hdist]
          rw [eventuallyEq_iteratedFDeriv hev i]
          simp
        rw [hzero, norm_zero]
        exact le_max_right _ _
    choose B hB using hex
    refine ⟨max 1 (∑ i ∈ Finset.range (m + 1), max (B i) 0), le_max_left _ _, fun i hi y => ?_⟩
    exact (hB i y).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun j _ => le_max_right (B j) 0) hi).trans (le_max_right _ _)))
  rcases hχ_bdd with ⟨M, hM_ge, hM⟩
  -- Assemble the constant `C_per`.
  let K : ℝ := (m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * M ^ 2 * (3 : ℝ) ^ n * (2 * Real.pi) ^ n * C₂
  have hK_pos : 0 < K := by positivity
  refine ⟨C_sob * Real.sqrt K, mul_pos hC_sob (Real.sqrt_pos.mpr hK_pos), ?_⟩
  intro S u x
  let P : (Fin n → ℝ) → ℂ := trigPoly n S u
  have hP_smooth : ContDiff ℝ ⊤ P :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_fourierMode n k)
  have hP_per : IsPeriodic2Pi n P := by
    intro y q
    dsimp only [P, trigPoly]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold fourierMode
    have hsum : Complex.I * ∑ j : Fin n, (k j : ℂ) * ((y j + 2 * Real.pi * (q j : ℝ) : ℝ) : ℂ) =
        Complex.I * (∑ j : Fin n, (k j : ℂ) * (y j : ℂ)) +
        ((∑ j : Fin n, k j * q j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Shift `x` into `torusBox n` using `2πℤ^n`-periodicity!
  let q : Fin n → ℤ := fun i => -Int.floor (x i / (2 * Real.pi))
  let x₀ : Fin n → ℝ := x + fun i => 2 * Real.pi * (q i : ℝ)
  have hx₀_box : x₀ ∈ torusBox n := by
    intro i _
    have hpi : 0 < 2 * Real.pi := by positivity
    have hfl := Int.floor_le (x i / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (x i / (2 * Real.pi))
    simp only [x₀, Pi.add_apply, q, Int.cast_neg]
    constructor
    · have := (mul_le_mul_of_nonneg_left hfl hpi.le)
      rw [mul_div_cancel₀ _ hpi.ne'] at this
      linarith
    · have := (mul_lt_mul_of_pos_left hlt hpi)
      rw [mul_div_cancel₀ _ hpi.ne'] at this
      linarith
  have hx₀_ball : x₀ ∈ ball c χ.rIn := by
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
    intro i
    have hi := hx₀_box i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.1, hi.2, Real.pi_pos]
  -- Let `f = χC * P`, which is smooth and compactly supported, and agrees with `P` near `x₀`.
  let f : (Fin n → ℝ) → ℂ := fun y => χC y * P y
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := hχC_smooth.mul (hP_smooth.of_le le_top)
  have hf_supp : HasCompactSupport f := hχC_supp.mul_right
  have hf_eq_near : f =ᶠ[𝓝 x₀] P := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx₀_ball] with y hy
    simp [f, χC, hy]
  have hlhs_eq : ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j P x‖ =
      ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j f x₀‖ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← iteratedFDeriv_periodic hP_per j x q, ← eventuallyEq_iteratedFDeriv hf_eq_near j]
  rw [hlhs_eq]
  have hsob_app := hsob f hf_smooth hf_supp x₀
  -- Bound `euclideanSobolevNormSq n m f ≤ K * hsNormSqFin n m S u`.
  have heuc_le : euclideanSobolevNormSq n m f ≤ K * hsNormSqFin n m S u := by
    unfold euclideanSobolevNormSq
    have hterm_le : ∀ j ∈ Finset.range (m + 1),
        ∫ y : Fin n → ℝ, ‖iteratedFDeriv ℝ j f y‖ ^ 2 ≤
          ((2 : ℝ) ^ (2 * m) * M ^ 2 * (3 : ℝ) ^ n * (2 * Real.pi) ^ n) *
            torusSobolevNormSq n m P := by
      intro j hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      -- Support of `iteratedFDeriv ℝ j f` is contained in `bigBox = closedBall c (3π)`.
      have hsupp_j : ∀ y, y ∉ closedBall c (3 * Real.pi) → ‖iteratedFDeriv ℝ j f y‖ ^ 2 = 0 := by
        intro y hy
        have hopen : IsOpen (closedBall c (3 * Real.pi))ᶜ := isClosed_closedBall.isOpen_compl
        have hev : f =ᶠ[𝓝 y] 0 := by
          filter_upwards [hopen.mem_nhds hy] with z hz
          have hdist : 3 * Real.pi ≤ dist z c :=
            (not_le.mp (Metric.mem_closedBall.not.mp hz)).le
          simp [f, χC, χ.zero_of_le_dist hdist]
        rw [eventuallyEq_iteratedFDeriv hev j]
        simp
      have hint_eq_big :
          ∫ y : Fin n → ℝ, ‖iteratedFDeriv ℝ j f y‖ ^ 2 =
            ∫ y in closedBall c (3 * Real.pi), ‖iteratedFDeriv ℝ j f y‖ ^ 2 := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_j]
      rw [hint_eq_big]
      -- Pointwise Leibniz bound via `norm_iteratedFDeriv_mul_le`.
      have hleib : ∀ y : Fin n → ℝ,
          ‖iteratedFDeriv ℝ j f y‖ ^ 2 ≤
            (2 : ℝ) ^ (2 * m) * M ^ 2 *
              ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2 := by
        intro y
        have h1 := norm_iteratedFDeriv_mul_le hχC_smooth (hP_smooth.of_le le_top) y (n := j) (WithTop.coe_le_coe.mpr le_top)
        have h2 : ‖iteratedFDeriv ℝ j f y‖ ≤
            M * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ (j - i) P y‖ := by
          rw [Finset.mul_sum]
          refine h1.trans (Finset.sum_le_sum fun i hi => ?_)
          have hi_le : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj_le
          have hMi := hM i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)) y
          calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χC y‖ * ‖iteratedFDeriv ℝ (j - i) P y‖
              ≤ (j.choose i : ℝ) * M * ‖iteratedFDeriv ℝ (j - i) P y‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMi (Nat.cast_nonneg _)) (norm_nonneg _)
            _ = M * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ (j - i) P y‖) := by ring
        have hsum_ch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        have hcs : (∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ (j - i) P y‖) ^ 2 ≤
            (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) ^ 2) *
            (∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) P y‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hch_sq : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m) := by
          have hsq_le : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) ^ 2 ≤
              (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) ^ 2 := by
            -- Elementary: for `a_i ≥ 0`, `∑ a_i^2 ≤ (∑ a_i)^2`.
            calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) ^ 2
                ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                    (∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ)) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  rw [sq]
                  exact mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (fun l _ => Nat.cast_nonneg _) hi) (Nat.cast_nonneg _)
              _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) ^ 2 := by
                  rw [← Finset.sum_mul, sq]
          rw [hsum_ch, ← pow_mul] at hsq_le
          exact hsq_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have hP_sub : ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) P y‖ ^ 2 ≤
            ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2 := by
          have hrev : ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) P y‖ ^ 2 =
              ∑ l ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2 :=
            Finset.sum_range_reflect (fun l => ‖iteratedFDeriv ℝ l P y‖ ^ 2) (j + 1)
          rw [hrev]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hj_le)) (fun _ _ _ => sq_nonneg _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rw [mul_pow] at hsq
        calc ‖iteratedFDeriv ℝ j f y‖ ^ 2
            ≤ M ^ 2 * ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) ^ 2) *
                (∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) P y‖ ^ 2)) :=
              hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg M))
          _ ≤ M ^ 2 * ((2 : ℝ) ^ (2 * m) *
                ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hch_sq hP_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
                (sq_nonneg M)
          _ = (2 : ℝ) ^ (2 * m) * M ^ 2 *
                ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2 := by ring
      have hcomp_big : IsCompact (closedBall c (3 * Real.pi)) := isCompact_closedBall _ _
      have hint_lhs : IntegrableOn (fun y => ‖iteratedFDeriv ℝ j f y‖ ^ 2) (closedBall c (3 * Real.pi)) :=
        ((hf_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.pow 2).continuousOn.integrableOn_compact hcomp_big
      have hcont_sumP : Continuous (fun y => ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2) :=
        continuous_finset_sum _ fun l _ => (hP_smooth.continuous_iteratedFDeriv (by simp)).norm.pow 2
      have hint_rhs : IntegrableOn (fun y => (2 : ℝ) ^ (2 * m) * M ^ 2 *
          ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2) (closedBall c (3 * Real.pi)) :=
        (continuous_const.mul hcont_sumP).continuousOn.integrableOn_compact hcomp_big
      have hbig_per : ∫ y in closedBall c (3 * Real.pi),
          (∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2) ≤
          (3 : ℝ) ^ n * ∫ y in torusBox n,
            (∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2) :=
        setIntegral_bigBox_le_periodic hcont_sumP (fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (fun y q => by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [iteratedFDeriv_periodic hP_per l y q])
      have hbox_eq : ∫ y in torusBox n,
          (∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2) =
          (2 * Real.pi) ^ n * torusSobolevNormSq n m P := by
        have hcomp_box : IsCompact (torusBox n) := isCompact_univ_pi fun _ => isCompact_Icc
        have hint_l : ∀ l ∈ Finset.range (m + 1),
            Integrable (fun y => ‖iteratedFDeriv ℝ l P y‖ ^ 2) (volume.restrict (torusBox n)) :=
          fun l _ =>
            ((hP_smooth.continuous_iteratedFDeriv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hcomp_box
        unfold torusSobolevNormSq
        rw [integral_finset_sum (Finset.range (m + 1)) hint_l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
        field_simp [hpi_ne]
      calc ∫ y in closedBall c (3 * Real.pi), ‖iteratedFDeriv ℝ j f y‖ ^ 2
          ≤ ∫ y in closedBall c (3 * Real.pi),
              (2 : ℝ) ^ (2 * m) * M ^ 2 * ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2 :=
            setIntegral_mono_on hint_lhs hint_rhs isClosed_closedBall.measurableSet fun y _ => hleib y
        _ = (2 : ℝ) ^ (2 * m) * M ^ 2 *
              ∫ y in closedBall c (3 * Real.pi), ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l P y‖ ^ 2 :=
            integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ (2 * m) * M ^ 2 *
              ((3 : ℝ) ^ n * ((2 * Real.pi) ^ n * torusSobolevNormSq n m P)) := by
            rw [← hbox_eq]
            exact mul_le_mul_of_nonneg_left hbig_per (by positivity)
        _ = ((2 : ℝ) ^ (2 * m) * M ^ 2 * (3 : ℝ) ^ n * (2 * Real.pi) ^ n) *
              torusSobolevNormSq n m P := by ring
    calc ∑ j ∈ Finset.range (m + 1), ∫ y : Fin n → ℝ, ‖iteratedFDeriv ℝ j f y‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (m + 1),
            ((2 : ℝ) ^ (2 * m) * M ^ 2 * (3 : ℝ) ^ n * (2 * Real.pi) ^ n) *
              torusSobolevNormSq n m P :=
          Finset.sum_le_sum hterm_le
      _ = ((m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * M ^ 2 * (3 : ℝ) ^ n * (2 * Real.pi) ^ n) *
            torusSobolevNormSq n m P := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * M ^ 2 * (3 : ℝ) ^ n * (2 * Real.pi) ^ n) *
            (C₂ * hsNormSqFin n m S u) :=
          mul_le_mul_of_nonneg_left (hpart2 S u).2 (by positivity)
      _ = K * hsNormSqFin n m S u := by dsimp only [K]; ring
  calc ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j f x₀‖
      ≤ C_sob * Real.sqrt (euclideanSobolevNormSq n m f) := hsob_app
    _ ≤ C_sob * Real.sqrt (K * hsNormSqFin n m S u) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt heuc_le) hC_sob.le
    _ = (C_sob * Real.sqrt K) * Real.sqrt (hsNormSqFin n m S u) := by
        rw [Real.sqrt_mul hK_pos.le, mul_assoc]

/-! ### Section 6: Assemble all three parts -/

theorem main_proof :
    (∀ (n s : ℕ), 0 < n → ∀ (u : (Fin n → ℤ) → ℂ), InHs n (s + n / 2 + 1) u →
      ContDiff ℝ s (fourierSeries n u) ∧
      IsPeriodic2Pi n (fourierSeries n u) ∧
      TendstoUniformly (fun S : Finset (Fin n → ℤ) => trigPoly n S u)
        (fourierSeries n u) atTop ∧
      (∀ k : Fin n → ℤ,
        (1 / (2 * Real.pi) ^ n : ℂ) *
          ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k)) ∧
    (∀ (n s : ℕ), 0 < n →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
          c * hsNormSqFin n s S u ≤ torusSobolevNormSq n s (trigPoly n S u) ∧
          torusSobolevNormSq n s (trigPoly n S u) ≤ C * hsNormSqFin n s S u) ∧
    (∀ (n s : ℕ), 0 < n →
      (∃ C_sob : ℝ, 0 < C_sob ∧
        ∀ f : (Fin n → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
          ∀ x : Fin n → ℝ,
            ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j f x‖ ≤
              C_sob * Real.sqrt (euclideanSobolevNormSq n (s + n / 2 + 1) f)) →
      ∃ C_per : ℝ, 0 < C_per ∧
        ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ),
          ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
            C_per * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u)) :=
  ⟨part1_griffiths_harris, part2_norm_equiv, part3_from_euclidean⟩

end OMA.P_mo_374867

/-- Main theorem establishing `OMA.S_mo_374867.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_374867.main :=
  OMA.P_mo_374867.main_proof
