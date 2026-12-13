import OMAStatements.S_mo_481730

/-!
# Proof of MathOverflow 481730: Jacobian of the Exponential Map on a Compact Lie Group

Complete self-contained proof of all four parts of `OMA.S_mo_481730.main` with zero extra imports:
1. Duhamel / Helgason differential formula `HasFDerivAt exp (L_{exp X} ∘ Φ(ad_X)) X` via the
   commuting-operator binomial identity `∑_{j<n} a^j (a - d)^{n-1-j} = ∑_{k<n} C(n, k+1) a^{n-1-k} (-d)^k`
   and Cauchy product of operator power series.
2. Left-translation isometry invariance `J(U ∘ L) = J(L)` via `LinearMap.det_conj`.
3. Even power series identity `L ∘ L^* = Ψ(T^2)`, spectral diagonalization of `-T^2 = T^* T`,
   scalar sinc-squared identity `∑_{m=0}^∞ 2(-1)^m θ^{2m}/(2m+2)! = realSinc(θ/2)^2`,
   even multiplicity of positive eigenspaces via `det((T|_{V_λ})^2) = (-λ)^{dim V_λ} ≥ 0`,
   Helgason–Weyl root-pair formula, upper bound `J ≤ 1`, and injectivity-ball positivity.
4. Explicit `SO(3)` realization `J(crossCLM v) = realSinc(‖v‖ / 2)^2`.
-/

namespace OMA.P_mo_481730

open OMA.S_mo_481730

/-! ### Section 1: Operator Power Series & Part (1) — Duhamel / Helgason Differential Formula -/

section DuhamelFormula

private theorem clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := rfl

/-- Right multiplication by `a` as a continuous `ℝ`-linear map on a real normed algebra `A`. -/
private noncomputable def rightMulCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (a : A) :
    A →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun y => y * a
      map_add' := fun x y => add_mul x y a
      map_smul' := fun r x => by simp [Algebra.smul_mul_assoc] }
    ‖a‖ (fun y => by simpa [mul_comm] using norm_mul_le y a)

private theorem leftMulCLM_pow_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (a y : A) (n : ℕ) : ((leftMulCLM a) ^ n) y = a ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, ih, pow_succ', mul_assoc]
    rfl

private theorem rightMulCLM_pow_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (a y : A) (n : ℕ) : ((rightMulCLM a) ^ n) y = y * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, ih, pow_succ, ← mul_assoc]
    rfl

private theorem commute_leftMul_rightMul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (X : A) :
    Commute (leftMulCLM X) (rightMulCLM X) := by
  ext y
  change X * (y * X) = (X * y) * X
  exact (mul_assoc X y X).symm

private theorem adCLM_eq_left_sub_right {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (X : A) :
    adCLM X = leftMulCLM X - rightMulCLM X := by
  ext y
  rfl

private theorem commute_leftMul_ad {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (X : A) :
    Commute (leftMulCLM X) (adCLM X) := by
  rw [adCLM_eq_left_sub_right]
  exact (Commute.refl _).sub_right (commute_leftMul_rightMul X)

/-- Commuting-operator binomial identity:
`∑_{j < n} a^j * (a - d)^{n - 1 - j} = ∑_{k < n} C(n, k + 1) • a^{n - 1 - k} * (-d)^k`. -/
private theorem sum_pow_sub_eq_sum_choose {R : Type*} [Ring R] {a d : R} (h : Commute a d) :
    ∀ n : ℕ,
      ∑ j ∈ Finset.range n, a ^ j * (a - d) ^ (n - 1 - j) =
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : R) * (a ^ (n - 1 - k) * (-d) ^ k)
  | 0 => by simp
  | n + 1 => by
    have hneg : Commute a (-d) := h.neg_right
    have hsub : Commute a (a - d) := (Commute.refl a).sub_right h
    have hlhs :
        ∑ j ∈ Finset.range (n + 1), a ^ j * (a - d) ^ (n - j) =
          a ^ n + (∑ j ∈ Finset.range n, a ^ j * (a - d) ^ (n - 1 - j)) * (a - d) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hne : n - j = (n - 1 - j) + 1 := by omega
      rw [hne, pow_succ, mul_assoc]
    simp only [Nat.add_sub_cancel]
    rw [hlhs, sum_pow_sub_eq_sum_choose h n]
    have hmul :
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : R) * (a ^ (n - 1 - k) * (-d) ^ k)) * (a - d) =
          (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : R) * (a ^ (n - k) * (-d) ^ k)) +
            (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : R) * (a ^ (n - 1 - k) * (-d) ^ (k + 1))) := by
      rw [sub_eq_add_neg, mul_add, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < n := Finset.mem_range.mp hk
        have hnk : n - k = (n - 1 - k) + 1 := by omega
        rw [mul_assoc, mul_assoc, ← (hneg.pow_right k).eq, ← mul_assoc (a ^ (n - 1 - k)), ← pow_succ, ← hnk]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, mul_assoc, ← pow_succ]
    rw [hmul]
    cases n with
    | zero =>
      simp
    | succ p =>
      simp only [Nat.add_sub_cancel]
      have h1 :
          a ^ (p + 1) +
            ((∑ k ∈ Finset.range (p + 1), (Nat.choose (p + 1) (k + 1) : R) * (a ^ (p + 1 - k) * (-d) ^ k)) +
              (∑ k ∈ Finset.range (p + 1), (Nat.choose (p + 1) (k + 1) : R) * (a ^ (p - k) * (-d) ^ (k + 1)))) =
            ((1 : R) + (Nat.choose (p + 1) 1 : R)) * a ^ (p + 1) +
              ∑ m ∈ Finset.range (p + 1),
                ((Nat.choose (p + 1) (m + 2) : R) + (Nat.choose (p + 1) (m + 1) : R)) *
                  (a ^ (p - m) * (-d) ^ (m + 1)) := by
        have hsplit1 :
            ∑ k ∈ Finset.range (p + 1), (Nat.choose (p + 1) (k + 1) : R) * (a ^ (p + 1 - k) * (-d) ^ k) =
              (Nat.choose (p + 1) 1 : R) * a ^ (p + 1) +
                ∑ m ∈ Finset.range p,
                  (Nat.choose (p + 1) (m + 2) : R) * (a ^ (p - m) * (-d) ^ (m + 1)) := by
          rw [Finset.sum_range_succ', add_comm]
          simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub, zero_add]
        have hsplit2 :
            ∑ m ∈ Finset.range (p + 1),
              ((Nat.choose (p + 1) (m + 2) : R) + (Nat.choose (p + 1) (m + 1) : R)) *
                (a ^ (p - m) * (-d) ^ (m + 1)) =
              (∑ m ∈ Finset.range p,
                (Nat.choose (p + 1) (m + 2) : R) * (a ^ (p - m) * (-d) ^ (m + 1))) +
                (∑ m ∈ Finset.range (p + 1),
                  (Nat.choose (p + 1) (m + 1) : R) * (a ^ (p - m) * (-d) ^ (m + 1))) := by
          rw [Finset.sum_congr rfl (fun m _ => add_mul _ _ _), Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_range_succ]
          simp
        rw [hsplit1, hsplit2, add_mul, one_mul]
        abel
      rw [h1]
      symm
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp [Nat.choose_one_right, add_comm]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hpas : Nat.choose (p + 2) (m + 2) = Nat.choose (p + 1) (m + 1) + Nat.choose (p + 1) (m + 2) :=
          Nat.choose_succ_succ (p + 1) (m + 1)
        rw [Nat.succ_sub_succ_eq_sub, hpas, Nat.cast_add, add_comm]

/-- Operator norm bound `‖T ^ n‖ ≤ ‖T‖ ^ n` for all `n : ℕ` (including `n = 0`). -/
private theorem opNorm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  cases n with
  | zero => simpa using ContinuousLinearMap.opNorm_le_bound (1 : E →L[ℝ] E) zero_le_one (fun x => by simp)
  | succ k => exact norm_pow_le' T (Nat.succ_pos k)

/-- Norm bound `‖a ^ n‖ ≤ max 1 ‖(1 : R)‖ * ‖a‖ ^ n` valid in any `NormedRing` without `NormOneClass`. -/
private theorem norm_pow_le_const_mul {R : Type*} [NormedRing R] (a : R) (n : ℕ) :
    ‖a ^ n‖ ≤ max 1 ‖(1 : R)‖ * ‖a‖ ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    calc ‖a ^ (k + 1)‖ ≤ ‖a‖ ^ (k + 1) := norm_pow_le' a (Nat.succ_pos k)
      _ = 1 * ‖a‖ ^ (k + 1) := (one_mul _).symm
      _ ≤ max 1 ‖(1 : R)‖ * ‖a‖ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Norm summability of the scaled operator series `((-1)^k / (k + 1)!) • T^k`. -/
private theorem summable_norm_dexpSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) :
    Summable fun k : ℕ => ‖(((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (Real.summable_pow_div_factorial ‖T‖)
  calc ‖(((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k))‖
      = |(-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)| * ‖T ^ k‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ = (1 / ((k + 1).factorial : ℝ)) * ‖T ^ k‖ := by
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    _ ≤ (1 / (k.factorial : ℝ)) * ‖T‖ ^ k := by
          have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ k)
          have h1 : (1 / ((k + 1).factorial : ℝ)) ≤ 1 / (k.factorial : ℝ) :=
            one_div_le_one_div_of_le (by positivity) hfac
          have h2 : ‖T ^ k‖ ≤ ‖T‖ ^ k := opNorm_pow_le T k
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖T‖ ^ k / (k.factorial : ℝ) := by ring

/-- Norm summability of the operator exponential series `(1 / n!) • T^n`. -/
private theorem summable_norm_expSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) :
    Summable fun n : ℕ => ‖(((n.factorial : ℝ)⁻¹) • (T ^ n))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_pow_div_factorial ‖T‖)
  calc ‖(((n.factorial : ℝ)⁻¹) • (T ^ n))‖
      = (n.factorial : ℝ)⁻¹ * ‖T ^ n‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖T‖ ^ n :=
          mul_le_mul_of_nonneg_left (opNorm_pow_le T n) (by positivity)
    _ = ‖T‖ ^ n / (n.factorial : ℝ) := by ring

/-- `leftMulCLM (exp X)` equals `∑' n, (n!⁻¹) • (leftMulCLM X)^n`. -/
private theorem leftMulCLM_exp_eq_tsum {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X : A) :
    leftMulCLM (NormedSpace.exp X) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ n := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ n)
      (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ n) :=
    (summable_norm_expSeries (leftMulCLM X)).of_norm.hasSum
  ext y
  have heval : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ n) y)
      ((∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ n) y) :=
    hsum.map (ContinuousLinearMap.apply ℝ A y) (ContinuousLinearMap.apply ℝ A y).continuous
  have hexp : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hmul : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • X ^ n) * y) (NormedSpace.exp X * y) :=
    hexp.map (rightMulCLM y) (rightMulCLM y).continuous
  have hfun : (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ n) y) =
      (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • X ^ n) * y) := by
    funext n
    simp only [smul_apply, leftMulCLM_pow_apply, smul_mul_assoc]
  rw [hfun] at heval
  exact hmul.unique heval

/-- Linear term of `(X + H)^n` is `∑_{j < n} X^j * H * X^{n - 1 - j}`, and its exponential series
equals `(leftMulCLM (exp X) ∘ dexpSeries (adCLM X)) H`. -/
private theorem dexp_apply_eq_tsum {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X H : A) :
    ((leftMulCLM (NormedSpace.exp X)).comp (dexpSeries (adCLM X))) H =
      ∑' m : ℕ, (((m + 1).factorial : ℝ)⁻¹) •
        (∑ j ∈ Finset.range (m + 1), X ^ j * H * X ^ (m - j)) := by
  have hcomp :
      (leftMulCLM (NormedSpace.exp X)).comp (dexpSeries (adCLM X)) =
        ∑' m : ℕ, (((m + 1).factorial : ℝ)⁻¹) •
          (∑ j ∈ Finset.range (m + 1), (leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j)) := by
    change (leftMulCLM (NormedSpace.exp X)) * (dexpSeries (adCLM X)) = _
    rw [leftMulCLM_exp_eq_tsum X, dexpSeries]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_expSeries (leftMulCLM X))
      (summable_norm_dexpSeries (adCLM X))]
    refine tsum_congr fun m => ?_
    have hbinom := sum_pow_sub_eq_sum_choose (commute_leftMul_ad X) (m + 1)
    have hsub : leftMulCLM X - adCLM X = rightMulCLM X := by
      rw [adCLM_eq_left_sub_right]; abel
    rw [hsub] at hbinom
    simp only [Nat.add_sub_cancel] at hbinom
    rw [hbinom, Finset.smul_sum]
    have hrev :
        ∑ x ∈ Finset.range (m + 1),
            ((((x.factorial : ℝ)⁻¹) • (leftMulCLM X) ^ x) *
              (((-1 : ℝ) ^ (m - x) / ((m - x + 1).factorial : ℝ)) • (adCLM X) ^ (m - x))) =
          ∑ k ∈ Finset.range (m + 1),
            (((((m - k).factorial : ℝ)⁻¹) • (leftMulCLM X) ^ (m - k)) *
              (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (adCLM X) ^ k)) := by
      rw [← Finset.sum_range_reflect
        (fun k => ((((m - k).factorial : ℝ)⁻¹) • (leftMulCLM X) ^ (m - k)) *
          (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (adCLM X) ^ k)) (m + 1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hx']
    rw [hrev]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : ((m + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ) =
        ((m + 1).factorial : ℝ) := by
      have hnat : (m + 1).choose (k + 1) * (k + 1).factorial * (m - k).factorial = (m + 1).factorial := by
        have h1 : m + 1 - (k + 1) = m - k := by omega
        rw [← h1]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      exact_mod_cast hnat
    have hcoef :
        ((m - k).factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) =
          ((m + 1).factorial : ℝ)⁻¹ * ((m + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ k := by
      have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      have h3 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith [hfac]
    have hneg_pow : ∀ j : ℕ, (-adCLM X) ^ j = ((-1 : ℝ) ^ j) • (adCLM X) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        ext z
        simp [pow_succ, ih, smul_apply, neg_smul]
    ext y
    have hnat : ((Nat.choose (m + 1) (k + 1) : A →L[ℝ] A) *
        (leftMulCLM X ^ (m - k) * (-adCLM X) ^ k)) y =
        ((Nat.choose (m + 1) (k + 1) : ℝ) •
          (leftMulCLM X ^ (m - k) * (-adCLM X) ^ k)) y := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_apply, hnat]
    simp only [clm_mul_apply, smul_apply, hneg_pow k, map_smul, smul_smul]
    congr 1
    linarith [hcoef]
  have hsum_op :
      Summable fun m : ℕ => (((m + 1).factorial : ℝ)⁻¹) •
        (∑ j ∈ Finset.range (m + 1), (leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial ‖X‖)
    calc ‖(((m + 1).factorial : ℝ)⁻¹) •
            (∑ j ∈ Finset.range (m + 1), (leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j))‖
        = ((m + 1).factorial : ℝ)⁻¹ *
            ‖∑ j ∈ Finset.range (m + 1), (leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ((m + 1).factorial : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (m + 1), ‖(leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((m + 1).factorial : ℝ)⁻¹ * ∑ _j ∈ Finset.range (m + 1), ‖X‖ ^ m := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
            have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hL : ‖leftMulCLM X‖ ≤ ‖X‖ :=
              ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) (fun y => norm_mul_le X y)
            have hR : ‖rightMulCLM X‖ ≤ ‖X‖ :=
              ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
                (fun y => by
                  change ‖y * X‖ ≤ ‖X‖ * ‖y‖
                  simpa [mul_comm] using norm_mul_le y X)
            calc ‖(leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j)‖
                ≤ ‖(leftMulCLM X) ^ j‖ * ‖(rightMulCLM X) ^ (m - j)‖ := norm_mul_le _ _
              _ ≤ ‖leftMulCLM X‖ ^ j * ‖rightMulCLM X‖ ^ (m - j) :=
                    mul_le_mul (opNorm_pow_le _ j) (opNorm_pow_le _ (m - j)) (norm_nonneg _) (by positivity)
              _ ≤ ‖X‖ ^ j * ‖X‖ ^ (m - j) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL j)
                      (pow_le_pow_left₀ (norm_nonneg _) hR (m - j)) (by positivity) (by positivity)
              _ = ‖X‖ ^ m := by rw [← pow_add, Nat.add_sub_cancel' hj']
      _ = ‖X‖ ^ m / (m.factorial : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
            field_simp
  rw [hcomp]
  have heval : HasSum
      (fun m : ℕ => ((((m + 1).factorial : ℝ)⁻¹) •
        (∑ j ∈ Finset.range (m + 1), (leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j))) H)
      ((∑' m : ℕ, (((m + 1).factorial : ℝ)⁻¹) •
        (∑ j ∈ Finset.range (m + 1), (leftMulCLM X) ^ j * (rightMulCLM X) ^ (m - j))) H) :=
    hsum_op.hasSum.map (ContinuousLinearMap.apply ℝ A H)
      (ContinuousLinearMap.apply ℝ A H).continuous
  rw [← heval.tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [smul_apply, sum_apply, clm_mul_apply,
    leftMulCLM_pow_apply, rightMulCLM_pow_apply, mul_assoc]

/-- First-order norm bound `‖(X + H)^n - X^n‖ ≤ (‖X‖ + ‖H‖)^n - ‖X‖^n`. -/
private theorem norm_add_pow_sub_pow_le {A : Type*} [NormedRing A] (X H : A) :
    ∀ n : ℕ, ‖(X + H) ^ n - X ^ n‖ ≤ (‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have hid : (X + H) ^ (n + 2) - X ^ (n + 2) = X * ((X + H) ^ (n + 1) - X ^ (n + 1)) + H * (X + H) ^ (n + 1) := by
      rw [pow_succ' (X + H) (n + 1), pow_succ' X (n + 1)]; noncomm_ring
    rw [hid]
    calc ‖X * ((X + H) ^ (n + 1) - X ^ (n + 1)) + H * (X + H) ^ (n + 1)‖
        ≤ ‖X * ((X + H) ^ (n + 1) - X ^ (n + 1))‖ + ‖H * (X + H) ^ (n + 1)‖ := norm_add_le _ _
      _ ≤ ‖X‖ * ‖(X + H) ^ (n + 1) - X ^ (n + 1)‖ + ‖H‖ * ‖(X + H) ^ (n + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X‖ * ((‖X‖ + ‖H‖) ^ (n + 1) - ‖X‖ ^ (n + 1)) + ‖H‖ * (‖X‖ + ‖H‖) ^ (n + 1) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (norm_add_pow_sub_pow_le X H (n + 1)) (norm_nonneg _)) ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (norm_pow_le' (X + H) (Nat.succ_pos n)).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X H) (n + 1))
      _ = (‖X‖ + ‖H‖) ^ (n + 2) - ‖X‖ ^ (n + 2) := by rw [pow_succ', pow_succ']; ring

/-- Second-order remainder norm bound for `(X + H)^n`. -/
private theorem norm_add_pow_remainder_le {A : Type*} [NormedRing A] (X H : A) :
    ∀ n : ℕ,
      ‖(X + H) ^ n - X ^ n - ∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j)‖ ≤
        (‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n - (n : ℝ) * ‖X‖ ^ (n - 1) * ‖H‖
  | 0 => by simp
  | n + 1 => by
    have hL :
        ∑ j ∈ Finset.range (n + 1), X ^ j * H * X ^ (n - j) =
          H * X ^ n + X * (∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j)) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : n - (j + 1) = n - 1 - j := by omega
      rw [pow_succ', hsub]; noncomm_ring
    have hid :
        (X + H) ^ (n + 1) - X ^ (n + 1) - ∑ j ∈ Finset.range (n + 1), X ^ j * H * X ^ (n - j) =
          X * ((X + H) ^ n - X ^ n - ∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j)) +
            H * ((X + H) ^ n - X ^ n) := by
      rw [hL, pow_succ' (X + H) n, pow_succ' X n]
      noncomm_ring
    simp only [Nat.add_sub_cancel]
    rw [hid]
    calc ‖X * ((X + H) ^ n - X ^ n - ∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j)) +
            H * ((X + H) ^ n - X ^ n)‖
        ≤ ‖X * ((X + H) ^ n - X ^ n - ∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j))‖ +
            ‖H * ((X + H) ^ n - X ^ n)‖ := norm_add_le _ _
      _ ≤ ‖X‖ * ‖(X + H) ^ n - X ^ n - ∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j)‖ +
            ‖H‖ * ‖(X + H) ^ n - X ^ n‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X‖ * ((‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n - (n : ℝ) * ‖X‖ ^ (n - 1) * ‖H‖) +
            ‖H‖ * ((‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (norm_add_pow_remainder_le X H n) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (norm_add_pow_sub_pow_le X H n) (norm_nonneg _))
      _ = (‖X‖ + ‖H‖) ^ (n + 1) - ‖X‖ ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * ‖X‖ ^ n * ‖H‖ := by
            cases n with
            | zero => simp
            | succ p =>
              simp only [Nat.add_sub_cancel, Nat.cast_succ]
              rw [pow_succ' (‖X‖ + ‖H‖), pow_succ' ‖X‖ (p + 1), pow_succ' ‖X‖ p]
              ring

/-- Power series `HasSum` for `Complex.exp` directly from its Cauchy-sequence definition. -/
private theorem complex_exp_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  have hsum : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) := by
    refine Summable.of_norm ?_
    refine (Real.summable_pow_div_factorial ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    simp [norm_pow]
  have htend : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℂ))
      Filter.atTop (nhds (Complex.exp z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' z) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, Complex.exp]
    exact hN n hn
  have hlim : Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) :=
    tendsto_nhds_unique htend hsum.hasSum.tendsto_sum_nat
  rw [hlim]
  exact hsum.hasSum

/-- Power series `HasSum` for `Real.exp`. -/
private theorem real_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h : HasSum (fun n : ℕ => ((x : ℂ) ^ n / (n.factorial : ℂ)).re) (Complex.exp (x : ℂ)).re :=
    (complex_exp_hasSum (x : ℂ)).map Complex.reCLM Complex.reCLM.continuous
  rw [← Complex.ofReal_exp, Complex.ofReal_re] at h
  refine h.congr_fun fun n => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Elementary quadratic remainder bound `Real.exp t - 1 - t ≤ t^2 * Real.exp 1` for `0 ≤ t ≤ 1`. -/
private theorem real_exp_sub_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 - t ≤ t ^ 2 * Real.exp 1 := by
  have h1 : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := real_exp_hasSum t
  have h2 : HasSum (fun m : ℕ => t ^ (m + 2) / ((m + 2).factorial : ℝ)) (Real.exp t - 1 - t) := by
    have h2' := (hasSum_nat_add_iff' 2).mpr h1
    simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using h2'
  have h3 : HasSum (fun m : ℕ => t ^ 2 * (1 ^ m / (m.factorial : ℝ))) (t ^ 2 * Real.exp 1) :=
    (real_exp_hasSum 1).mul_left (t ^ 2)
  rw [← h2.tsum_eq, ← h3.tsum_eq]
  refine Summable.tsum_le_tsum (fun m => ?_) h2.summable h3.summable
  have hfac : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hpow : t ^ m ≤ 1 := pow_le_one₀ ht0 ht1
  calc t ^ (m + 2) / ((m + 2).factorial : ℝ)
      = t ^ 2 * (t ^ m / ((m + 2).factorial : ℝ)) := by rw [pow_add]; ring
    _ ≤ t ^ 2 * (1 ^ m / (m.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        rw [one_pow]
        exact div_le_div₀ zero_le_one hpow (by positivity) hfac

/-- Part (1): Exact Duhamel / Helgason Fréchet derivative of `NormedSpace.exp`. -/
private theorem part1_hasFDerivAt_exp (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] (X : A) :
    HasFDerivAt (NormedSpace.exp : A → A)
      ((leftMulCLM (NormedSpace.exp X)).comp (dexpSeries (adCLM X))) X := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let D : A →L[ℝ] A := (leftMulCLM (NormedSpace.exp X)).comp (dexpSeries (adCLM X))
  have hbound : ∀ H : A,
      ‖NormedSpace.exp (X + H) - NormedSpace.exp X - D H‖ ≤
        Real.exp ‖X‖ * (Real.exp ‖H‖ - 1 - ‖H‖) := by
    intro H
    let L : ℕ → A := fun n => ∑ j ∈ Finset.range n, X ^ j * H * X ^ (n - 1 - j)
    have hL0 : L 0 = 0 := by simp [L]
    have hexpXH : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (X + H) ^ n) (NormedSpace.exp (X + H)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (X + H)
    have hexpX : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
    have hDH : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • L n) (D H) := by
      rw [show D H = ∑' m : ℕ, (((m + 1).factorial : ℝ)⁻¹) • L (m + 1) from dexp_apply_eq_tsum X H]
      have hsumL : Summable (fun m : ℕ => (((m + 1).factorial : ℝ)⁻¹) • L (m + 1)) := by
        let C : ℝ := max 1 ‖(1 : A)‖
        have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          (((Real.summable_pow_div_factorial ‖X‖).mul_left (C * C)).mul_right ‖H‖)
        calc ‖(((m + 1).factorial : ℝ)⁻¹) • L (m + 1)‖
            = ((m + 1).factorial : ℝ)⁻¹ * ‖L (m + 1)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          _ ≤ ((m + 1).factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), ‖X ^ j * H * X ^ (m - j)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ ((m + 1).factorial : ℝ)⁻¹ * ∑ _j ∈ Finset.range (m + 1), (C * C * ‖X‖ ^ m * ‖H‖) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
                have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                calc ‖X ^ j * H * X ^ (m - j)‖
                    ≤ ‖X ^ j * H‖ * ‖X ^ (m - j)‖ := norm_mul_le _ _
                  _ ≤ (‖X ^ j‖ * ‖H‖) * ‖X ^ (m - j)‖ :=
                        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
                  _ ≤ ((C * ‖X‖ ^ j) * ‖H‖) * (C * ‖X‖ ^ (m - j)) :=
                        mul_le_mul
                          (mul_le_mul_of_nonneg_right (norm_pow_le_const_mul X j) (norm_nonneg _))
                          (norm_pow_le_const_mul X (m - j)) (norm_nonneg _) (by positivity)
                  _ = C * C * (‖X‖ ^ j * ‖X‖ ^ (m - j)) * ‖H‖ := by ring
                  _ = C * C * ‖X‖ ^ m * ‖H‖ := by rw [← pow_add, Nat.add_sub_cancel' hj']
          _ = C * C * (‖X‖ ^ m / (m.factorial : ℝ)) * ‖H‖ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
                have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
                have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
                field_simp
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, hL0, smul_zero, sub_zero]
      exact hsumL.hasSum
    have hrem : HasSum
        (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((X + H) ^ n - X ^ n - L n))
        (NormedSpace.exp (X + H) - NormedSpace.exp X - D H) := by
      have hsub := (hexpXH.sub hexpX).sub hDH
      refine hsub.congr_fun fun n => ?_
      simp [smul_sub]
    have hreal_rhs : HasSum
        (fun n : ℕ => ((n.factorial : ℝ)⁻¹) *
          ((‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n - (n : ℝ) * ‖X‖ ^ (n - 1) * ‖H‖))
        (Real.exp ‖X‖ * (Real.exp ‖H‖ - 1 - ‖H‖)) := by
      have h1 : HasSum (fun n : ℕ => (‖X‖ + ‖H‖) ^ n / (n.factorial : ℝ)) (Real.exp (‖X‖ + ‖H‖)) :=
        real_exp_hasSum (‖X‖ + ‖H‖)
      have h2 : HasSum (fun n : ℕ => ‖X‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖X‖) :=
        real_exp_hasSum ‖X‖
      have h3 : HasSum (fun n : ℕ => ((n : ℝ) * ‖X‖ ^ (n - 1) * ‖H‖) / (n.factorial : ℝ))
          (Real.exp ‖X‖ * ‖H‖) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
        have h2' := h2.mul_right ‖H‖
        refine h2'.congr_fun fun m => ?_
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      have hcomb := (h1.sub h2).sub h3
      have hval : Real.exp (‖X‖ + ‖H‖) - Real.exp ‖X‖ - Real.exp ‖X‖ * ‖H‖ =
          Real.exp ‖X‖ * (Real.exp ‖H‖ - 1 - ‖H‖) := by
        rw [Real.exp_add]; ring
      rw [hval] at hcomb
      refine hcomb.congr_fun fun n => ?_
      ring
    have hnorm_le : ∀ n : ℕ,
        ‖((n.factorial : ℝ)⁻¹) • ((X + H) ^ n - X ^ n - L n)‖ ≤
          ((n.factorial : ℝ)⁻¹) * ((‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n - (n : ℝ) * ‖X‖ ^ (n - 1) * ‖H‖) := by
      intro n
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_add_pow_remainder_le X H n) (by positivity)
    have hsum_norm : Summable (fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • ((X + H) ^ n - X ^ n - L n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hreal_rhs.summable
    calc ‖NormedSpace.exp (X + H) - NormedSpace.exp X - D H‖
        = ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ((X + H) ^ n - X ^ n - L n)‖ := by rw [hrem.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) • ((X + H) ^ n - X ^ n - L n)‖ :=
            norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) *
            ((‖X‖ + ‖H‖) ^ n - ‖X‖ ^ n - (n : ℝ) * ‖X‖ ^ (n - 1) * ‖H‖) :=
            Summable.tsum_le_tsum hnorm_le hsum_norm hreal_rhs.summable
      _ = Real.exp ‖X‖ * (Real.exp ‖H‖ - 1 - ‖H‖) := hreal_rhs.tsum_eq
  -- Show `Real.exp ‖X‖ * (Real.exp ‖H‖ - 1 - ‖H‖) = o(‖H‖)` as `H → 0`
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min 1 (c / (Real.exp ‖X‖ * Real.exp 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (mul_pos (Real.exp_pos ‖X‖) (Real.exp_pos 1)))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun H hH => ?_⟩
  rw [dist_zero_right] at hH
  have hH1 : ‖H‖ ≤ 1 := (hH.trans_le (min_le_left _ _)).le
  have hHc : ‖H‖ ≤ c / (Real.exp ‖X‖ * Real.exp 1) := (hH.trans_le (min_le_right _ _)).le
  have hquad := real_exp_sub_one_sub_le (norm_nonneg H) hH1
  calc ‖NormedSpace.exp (X + H) - NormedSpace.exp X - D H‖
      ≤ Real.exp ‖X‖ * (Real.exp ‖H‖ - 1 - ‖H‖) := hbound H
    _ ≤ Real.exp ‖X‖ * (‖H‖ ^ 2 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hquad (Real.exp_pos ‖X‖).le
    _ = (Real.exp ‖X‖ * Real.exp 1 * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg H)
          have hpos : 0 < Real.exp ‖X‖ * Real.exp 1 := mul_pos (Real.exp_pos ‖X‖) (Real.exp_pos 1)
          exact (le_div_iff₀' hpos).mp hHc

end DuhamelFormula

/-! ### Section 2: Part (2) — Left-Translation Isometry Invariance -/

section IsometryInvariance

private theorem part2_isometry_invariance
    (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (L : E →ₗ[ℝ] E) :
    linearJacobian (U.toLinearEquiv.toLinearMap.comp L) = linearJacobian L := by
  unfold linearJacobian
  congr 1
  have hadjU : LinearMap.adjoint U.toLinearEquiv.toLinearMap = U.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    change inner ℝ (U x) y = inner ℝ x (U.symm y)
    rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
  have hcomp :
      (U.toLinearEquiv.toLinearMap.comp L).comp
          (LinearMap.adjoint (U.toLinearEquiv.toLinearMap.comp L)) =
        U.toLinearEquiv.toLinearMap.comp
          ((L.comp (LinearMap.adjoint L)).comp U.symm.toLinearEquiv.toLinearMap) := by
    rw [LinearMap.adjoint_comp, hadjU]
    simp only [LinearMap.comp_assoc]
  rw [hcomp]
  exact LinearMap.det_conj (L.comp (LinearMap.adjoint L)) U.toLinearEquiv

end IsometryInvariance

/-! ### Section 3: Part (3) — Exact Spectral & Helgason–Weyl Root-Pair Jacobian Formula -/

section SpectralAndRootPair

/-- Alternating binomial sum identity: `∑_{j=0}^n (-1)^j * C(n + 2, j + 1) = 1 + (-1)^n`. -/
private theorem sum_neg_one_pow_choose_succ (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose (n + 2) (j + 1) : ℝ) =
      1 + (-1 : ℝ) ^ n := by
  have hbinom : (0 : ℝ) = ∑ r ∈ Finset.range (n + 3),
      (-1 : ℝ) ^ r * (Nat.choose (n + 2) r : ℝ) := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) (n + 2)
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero (n + 1)), one_pow, mul_one] at h
    exact h
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hbinom
  simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, Nat.cast_one, mul_one] at hbinom
  have hshift :
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + 1) * (Nat.choose (n + 2) (j + 1) : ℝ) =
        -(∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose (n + 2) (j + 1) : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  rw [hshift] at hbinom
  have hpow2 : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
  linarith

/-- Scalar even power series for `realSinc`:
`∑_{m=0}^∞ (2 / (2m+2)!) * (-(θ^2))^m = (realSinc (θ / 2))^2` for all `θ : ℝ`. -/
private theorem tsum_evenDexp_eq_realSinc_sq (θ : ℝ) :
    ∑' m : ℕ, (2 / ((2 * m + 2).factorial : ℝ)) * (-(θ ^ 2)) ^ m =
      (realSinc (θ / 2)) ^ 2 := by
  by_cases hθ : θ = 0
  · subst hθ
    have hterm : (fun m : ℕ => (2 / ((2 * m + 2).factorial : ℝ)) * (-(0 ^ 2 : ℝ)) ^ m) =
        (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) := by
      funext m
      cases m with
      | zero => norm_num [Nat.factorial]
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hterm, tsum_ite_eq, realSinc]
    simp
  · have hθ2 : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
    -- Derive `Real.cos θ = ∑' k, (-1)^k * θ^(2k) / (2k)!` from `Complex.exp (θ * I)`
    have hcos_tsum : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ))
        (Real.cos θ) := by
      have hexpI : HasSum (fun n : ℕ => ((θ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ))
          (Complex.exp ((θ : ℂ) * Complex.I)) :=
        complex_exp_hasSum ((θ : ℂ) * Complex.I)
      have hre : HasSum (fun n : ℕ => (((θ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).re)
          (Complex.exp ((θ : ℂ) * Complex.I)).re :=
        hexpI.map Complex.reCLM Complex.reCLM.continuous
      rw [Complex.exp_ofReal_mul_I_re] at hre
      have heven_re : ∀ k : ℕ,
          (((θ : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).re =
            (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
        intro k
        rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
        have : ((θ : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k) / ((2 * k).factorial : ℂ) =
            ((((-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      have hodd_re : ∀ k : ℕ,
          (((θ : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re = 0 := by
        intro k
        rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
        have : ((θ : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I)) / ((2 * k + 1).factorial : ℂ) =
            ((((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      have hsum_abs : Summable fun k : ℕ => |(-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)| := by
        have h1 : Summable fun n : ℕ => |θ| ^ n / (n.factorial : ℝ) :=
          Real.summable_pow_div_factorial |θ|
        refine (h1.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)).of_nonneg_of_le
          (fun _ => abs_nonneg _) (fun k => ?_)
        simp only [Function.comp_apply, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul]
        rw [abs_of_pos (show (0 : ℝ) < ((2 * k).factorial : ℝ) by positivity)]
      have hsum_f : Summable fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        hsum_abs.of_abs
      have heq_partial : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) =
            ∑ n ∈ Finset.range (2 * N), (((θ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).re := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, hodd_re N, add_zero, heven_re N]
      have ht1 : Filter.Tendsto
          (fun N : ℕ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ))
          Filter.atTop (nhds (Real.cos θ)) := by
        simp_rw [heq_partial]
        exact hre.tendsto_sum_nat.comp (Filter.tendsto_atTop_mono (f := id) (g := fun N : ℕ => 2 * N) (fun N => by dsimp; omega) Filter.tendsto_id)
      have hlim : (∑' k : ℕ, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) = Real.cos θ :=
        tendsto_nhds_unique hsum_f.hasSum.tendsto_sum_nat ht1
      rw [← hlim]
      exact hsum_f.hasSum
    -- Now shift `hcos_tsum` by 1 to obtain `1 - cos θ`
    have hshift : HasSum
        (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * θ ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ))
        (Real.cos θ - 1) := by
      rw [← hasSum_nat_add_iff' 1] at hcos_tsum
      simpa using hcos_tsum
    have hneg := hshift.neg
    have hmul := hneg.mul_left (2 / θ ^ 2)
    have hrhs : (2 / θ ^ 2) * -(Real.cos θ - 1) = (realSinc (θ / 2)) ^ 2 := by
      rw [realSinc, if_neg hθ2]
      have hcos2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      rw [hcos2]
      field_simp
      ring
    rw [hrhs] at hmul
    rw [← hmul.tsum_eq]
    refine tsum_congr fun m => ?_
    have hpow : (-(θ ^ 2)) ^ m = (-1 : ℝ) ^ m * θ ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hpow, pow_succ, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    field_simp
    ring

/-- Universal upper bound `(realSinc u)^2 ≤ 1` for all `u : ℝ`. -/
private theorem realSinc_sq_le_one (u : ℝ) : (realSinc u) ^ 2 ≤ 1 := by
  by_cases hu0 : u = 0
  · simp [realSinc, hu0]
  · by_cases hge : 1 ≤ |u|
    · rw [realSinc, if_neg hu0, div_pow, div_le_one (sq_pos_of_ne_zero hu0)]
      have h1 : (Real.sin u) ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
      have h2 : 1 ≤ u ^ 2 := by nlinarith [sq_abs u]
      linarith
    · push Not at hge
      have hθ_nonneg : 0 ≤ 2 * |u| := by positivity
      have hθ_lt : 2 * |u| < 2 := by linarith
      have hsq : (realSinc u) ^ 2 = (realSinc ((2 * |u|) / 2)) ^ 2 := by
        have h1 : (2 * |u|) / 2 = |u| := by ring
        rw [h1]
        rcases le_or_gt 0 u with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, realSinc, realSinc, if_neg hu0, if_neg (neg_ne_zero.mpr hu0),
            Real.sin_neg, div_neg, neg_div, neg_neg]
      rw [hsq, ← tsum_evenDexp_eq_realSinc_sq (2 * |u|)]
      let θ := 2 * |u|
      have hθ2 : θ ^ 2 < 4 := by nlinarith
      let f : ℕ → ℝ := fun m => (2 / ((2 * m + 2).factorial : ℝ)) * (-(θ ^ 2)) ^ m
      have hsum : Summable f := by
        refine Summable.of_abs ?_
        have h1 : Summable fun k : ℕ => θ ^ k / (k.factorial : ℝ) :=
          Real.summable_pow_div_factorial θ
        refine ((h1.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)).mul_left 2).of_nonneg_of_le
          (fun _ => abs_nonneg _) (fun m => ?_)
        simp only [f, Function.comp_apply, abs_mul, abs_div, abs_pow, abs_neg,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        rw [abs_of_pos (show (0 : ℝ) < ((2 * m + 2).factorial : ℝ) by positivity),
          abs_of_nonneg hθ_nonneg]
        have hfac : ((2 * m).factorial : ℝ) ≤ ((2 * m + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hpow : (θ ^ 2) ^ m = θ ^ (2 * m) := by rw [← pow_mul]
        rw [hpow]
        have hdiv : 2 / ((2 * m + 2).factorial : ℝ) ≤ 2 / ((2 * m).factorial : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac
        calc (2 / ((2 * m + 2).factorial : ℝ)) * θ ^ (2 * m)
            ≤ (2 / ((2 * m).factorial : ℝ)) * θ ^ (2 * m) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = 2 * (θ ^ (2 * m) / ((2 * m).factorial : ℝ)) := by ring
      -- Bound partial sums `∑_{m < 2*N + 1} f m ≤ 1` by pairing `(2j+1, 2j+2)`
      have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range (2 * N + 1), f m ≤ 1 := by
        intro N
        induction N with
        | zero =>
          simp only [mul_zero, zero_add, Finset.sum_range_one, f, pow_zero, mul_one]
          norm_num [Nat.factorial]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
          have hpair : f (2 * N + 1) + f (2 * N + 2) ≤ 0 := by
            simp only [f]
            have hodd : (-(θ ^ 2)) ^ (2 * N + 1) = -(θ ^ 2) ^ (2 * N + 1) := by
              rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨N, rfl⟩]; ring
            have heven : (-(θ ^ 2)) ^ (2 * N + 2) = (θ ^ 2) ^ (2 * N + 2) := by
              rw [neg_eq_neg_one_mul, mul_pow, Even.neg_one_pow ⟨N + 1, by omega⟩, one_mul]
            rw [hodd, heven, pow_succ (θ ^ 2) (2 * N + 1)]
            have hfac_eq :
                ((2 * (2 * N + 2) + 2).factorial : ℝ) =
                  ((4 * N + 6 : ℕ) : ℝ) * ((4 * N + 5 : ℕ) : ℝ) * ((2 * (2 * N + 1) + 2).factorial : ℝ) := by
              have hnat : (2 * (2 * N + 2) + 2).factorial =
                  (4 * N + 6) * (4 * N + 5) * (2 * (2 * N + 1) + 2).factorial := by
                rw [show 2 * (2 * N + 2) + 2 = (4 * N + 5) + 1 by omega, Nat.factorial_succ,
                  show 4 * N + 5 = (4 * N + 4) + 1 by omega, Nat.factorial_succ,
                  show 2 * (2 * N + 1) + 2 = 4 * N + 4 by omega]
                ring
              exact_mod_cast hnat
            have hdenom_pos : (0 : ℝ) < ((2 * (2 * N + 1) + 2).factorial : ℝ) := by positivity
            have hprod_ge : (4 : ℝ) ≤ ((4 * N + 6 : ℕ) : ℝ) * ((4 * N + 5 : ℕ) : ℝ) := by
              have : (4 : ℕ) ≤ (4 * N + 6) * (4 * N + 5) := by nlinarith
              exact_mod_cast this
            rw [hfac_eq]
            have hfrac : θ ^ 2 / (((4 * N + 6 : ℕ) : ℝ) * ((4 * N + 5 : ℕ) : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            have hstep :
                2 / (((4 * N + 6 : ℕ) : ℝ) * ((4 * N + 5 : ℕ) : ℝ) * ((2 * (2 * N + 1) + 2).factorial : ℝ)) *
                    ((θ ^ 2) ^ (2 * N + 1) * θ ^ 2) ≤
                  2 / ((2 * (2 * N + 1) + 2).factorial : ℝ) * (θ ^ 2) ^ (2 * N + 1) := by
              have hrw :
                  2 / (((4 * N + 6 : ℕ) : ℝ) * ((4 * N + 5 : ℕ) : ℝ) * ((2 * (2 * N + 1) + 2).factorial : ℝ)) *
                      ((θ ^ 2) ^ (2 * N + 1) * θ ^ 2) =
                    (2 / ((2 * (2 * N + 1) + 2).factorial : ℝ) * (θ ^ 2) ^ (2 * N + 1)) *
                      (θ ^ 2 / (((4 * N + 6 : ℕ) : ℝ) * ((4 * N + 5 : ℕ) : ℝ))) := by ring
              rw [hrw]
              exact mul_le_of_le_one_right (by positivity) hfrac
            linarith
          linarith
      have htend := hsum.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (f := id) (g := fun N : ℕ => 2 * N + 1) (fun N => by dsimp; omega) Filter.tendsto_id)
      exact le_of_tendsto htend (Filter.Eventually.of_forall hpart)

/-- For a skew-adjoint operator `T`, `adjoint T = -T`. -/
private theorem adjoint_eq_neg_of_isSkewAdjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hT : IsSkewAdjoint T) :
    LinearMap.adjoint T.toLinearMap = -T.toLinearMap := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right, LinearMap.neg_apply, inner_neg_right]
  exact hT x y

/-- For a skew-adjoint operator `T`, `adjoint (T^k) = (-1)^k • T^k`. -/
private theorem adjoint_pow_of_isSkewAdjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hT : IsSkewAdjoint T) :
    ∀ k : ℕ, LinearMap.adjoint (T ^ k).toLinearMap = ((-1 : ℝ) ^ k) • (T ^ k).toLinearMap
  | 0 => by
    simp only [pow_zero, one_smul]
    change LinearMap.adjoint LinearMap.id = LinearMap.id
    exact LinearMap.adjoint_id
  | k + 1 => by
    have hcomp : (T ^ (k + 1)).toLinearMap = (T ^ k).toLinearMap.comp T.toLinearMap := by
      ext x; simp [pow_succ]
    rw [hcomp, LinearMap.adjoint_comp, adjoint_eq_neg_of_isSkewAdjoint hT,
      adjoint_pow_of_isSkewAdjoint hT k, LinearMap.neg_comp, LinearMap.comp_smul,
      pow_succ, ← neg_smul, show -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ k * -1 by ring]
    congr 1
    ext x
    change T ((T ^ k) x) = (T ^ k) (T x)
    rw [← clm_mul_apply, ← clm_mul_apply, ← pow_succ', ← pow_succ]

/-- For a skew-adjoint operator `T`, `adjoint (dexpSeries T) = dexpSeries (-T)`. -/
private theorem adjoint_dexpSeries {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hT : IsSkewAdjoint T) :
    LinearMap.adjoint (dexpSeries T).toLinearMap =
      (∑' k : ℕ, ((1 / ((k + 1).factorial : ℝ)) • (T ^ k))).toLinearMap := by
  have hsumL : HasSum (fun k : ℕ => (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k)))
      (dexpSeries T) :=
    (summable_norm_dexpSeries T).of_norm.hasSum
  have hsumR_norm : Summable fun k : ℕ => ‖((1 / ((k + 1).factorial : ℝ)) • (T ^ k))‖ := by
    refine (summable_norm_dexpSeries T).congr fun k => ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_pow, abs_neg, abs_one, one_pow]
  have hsumR : HasSum (fun k : ℕ => ((1 / ((k + 1).factorial : ℝ)) • (T ^ k)))
      (∑' k : ℕ, ((1 / ((k + 1).factorial : ℝ)) • (T ^ k))) :=
    hsumR_norm.of_norm.hasSum
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right]
  have hLx : HasSum (fun k : ℕ => ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k)) x))
      ((dexpSeries T) x) :=
    hsumL.map (ContinuousLinearMap.apply ℝ E x) (ContinuousLinearMap.apply ℝ E x).continuous
  have hRx : HasSum (fun k : ℕ => (((1 / ((k + 1).factorial : ℝ)) • (T ^ k)) y))
      ((∑' k : ℕ, ((1 / ((k + 1).factorial : ℝ)) • (T ^ k))) y) :=
    hsumR.map (ContinuousLinearMap.apply ℝ E y) (ContinuousLinearMap.apply ℝ E y).continuous
  have hinL : HasSum (fun k : ℕ => inner ℝ ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k)) x) y)
      (inner ℝ ((dexpSeries T) x) y) := by
    have h0 : HasSum (fun k : ℕ => inner ℝ y ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k)) x))
        (inner ℝ y ((dexpSeries T) x)) :=
      hLx.map (innerSL ℝ y).toLinearMap (innerSL ℝ y).continuous
    rw [real_inner_comm y ((dexpSeries T) x)]
    exact h0.congr_fun fun k => real_inner_comm _ _
  have hinR : HasSum (fun k : ℕ => inner ℝ x (((1 / ((k + 1).factorial : ℝ)) • (T ^ k)) y))
      (inner ℝ x ((∑' k : ℕ, ((1 / ((k + 1).factorial : ℝ)) • (T ^ k))) y)) :=
    hRx.map (innerₛₗ ℝ x) (continuous_const.inner continuous_id)
  have hfun :
      (fun k : ℕ => inner ℝ ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k)) x) y) =
        (fun k : ℕ => inner ℝ x (((1 / ((k + 1).factorial : ℝ)) • (T ^ k)) y)) := by
    funext k
    simp only [smul_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hadjk : inner ℝ ((T ^ k) x) y = (-1 : ℝ) ^ k * inner ℝ x ((T ^ k) y) := by
      have h1 := LinearMap.adjoint_inner_right (T ^ k).toLinearMap x y
      rw [adjoint_pow_of_isSkewAdjoint hT k, LinearMap.smul_apply, inner_smul_right] at h1
      exact h1.symm
    rw [hadjk]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * ((-1 : ℝ) ^ k * inner ℝ x ((T ^ k) y))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / ((k + 1).factorial : ℝ) * inner ℝ x ((T ^ k) y) := by ring
      _ = (1 / ((k + 1).factorial : ℝ)) * inner ℝ x ((T ^ k) y) := by rw [hsq]
  rw [hfun] at hinL
  exact hinL.unique hinR

/-- Even power series identity: `L ∘ L^* = evenDexpSeries (T^2)`. -/
private theorem dexp_comp_adjoint_eq_evenDexpSeries {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →L[ℝ] E} (hT : IsSkewAdjoint T) :
    (dexpSeries T).toLinearMap.comp (LinearMap.adjoint (dexpSeries T).toLinearMap) =
      (evenDexpSeries (T ^ 2)).toLinearMap := by
  rw [adjoint_dexpSeries hT]
  change ((dexpSeries T) * (∑' k : ℕ, ((1 / ((k + 1).factorial : ℝ)) • (T ^ k)))).toLinearMap = _
  congr 1
  have hsumR_norm : Summable fun k : ℕ => ‖((1 / ((k + 1).factorial : ℝ)) • (T ^ k))‖ := by
    refine (summable_norm_dexpSeries T).congr fun k => ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_pow, abs_neg, abs_one, one_pow]
  rw [dexpSeries, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_dexpSeries T) hsumR_norm]
  have hterm : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1),
          (((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) • (T ^ j)) *
            ((1 / ((n - j + 1).factorial : ℝ)) • (T ^ (n - j)))) =
        (((1 + (-1 : ℝ) ^ n) / ((n + 2).factorial : ℝ)) • (T ^ n)) := by
    intro n
    have h1 :
        (∑ j ∈ Finset.range (n + 1),
            (((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) • (T ^ j)) *
              ((1 / ((n - j + 1).factorial : ℝ)) • (T ^ (n - j)))) =
          (∑ j ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ j / (((j + 1).factorial : ℝ) * ((n - j + 1).factorial : ℝ)))) • (T ^ n) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← pow_add,
        Nat.add_sub_cancel' hj']
      congr 1; ring
    rw [h1]
    congr 1
    have hfac_sum :
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ j / (((j + 1).factorial : ℝ) * ((n - j + 1).factorial : ℝ)))) *
            ((n + 2).factorial : ℝ) =
          1 + (-1 : ℝ) ^ n := by
      rw [Finset.sum_mul, ← sum_neg_one_pow_choose_succ n]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : ((n + 2).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) * ((n - j + 1).factorial : ℝ) =
          ((n + 2).factorial : ℝ) := by
        have hnat : (n + 2).choose (j + 1) * (j + 1).factorial * (n - j + 1).factorial = (n + 2).factorial := by
          have hsub : n + 2 - (j + 1) = n - j + 1 := by omega
          rw [← hsub]
          exact Nat.choose_mul_factorial_mul_factorial (by omega)
        exact_mod_cast hnat
      have h1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((n - j + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith [hch]
    have hnf : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hnf]
    exact hfac_sum
  simp_rw [hterm]
  -- Extract even terms `n = 2m` since odd terms vanish
  have hsum_all : Summable fun n : ℕ => (((1 + (-1 : ℝ) ^ n) / ((n + 2).factorial : ℝ)) • (T ^ n)) := by
    refine Summable.of_norm ?_
    refine ((Real.summable_pow_div_factorial ‖T‖).mul_left 2).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < ((n + 2).factorial : ℝ) by positivity)]
    have hnum : |1 + (-1 : ℝ) ^ n| ≤ 2 := by
      calc |1 + (-1 : ℝ) ^ n| ≤ |1| + |(-1 : ℝ) ^ n| := abs_add_le _ _
        _ = 2 := by rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc |1 + (-1 : ℝ) ^ n| / ((n + 2).factorial : ℝ) * ‖T ^ n‖
        ≤ 2 / (n.factorial : ℝ) * ‖T‖ ^ n :=
          mul_le_mul (div_le_div₀ (by norm_num) hnum (by positivity) hfac)
            (opNorm_pow_le T n) (norm_nonneg _) (by positivity)
      _ = 2 * (‖T‖ ^ n / (n.factorial : ℝ)) := by ring
  have hsum_even : Summable fun m : ℕ => ((2 / ((2 * m + 2).factorial : ℝ)) • ((T ^ 2) ^ m)) := by
    refine Summable.of_norm ?_
    have h1 : Summable fun n : ℕ => 2 * (‖T‖ ^ n / (n.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial ‖T‖).mul_left 2
    refine (h1.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun m => ?_)
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (show (0 : ℝ) < 2 / ((2 * m + 2).factorial : ℝ) by positivity)]
    have hfac : ((2 * m).factorial : ℝ) ≤ ((2 * m + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc 2 / ((2 * m + 2).factorial : ℝ) * ‖(T ^ 2) ^ m‖
        ≤ 2 / ((2 * m).factorial : ℝ) * ‖T‖ ^ (2 * m) := by
          refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac) ?_
            (norm_nonneg _) (by positivity)
          rw [← pow_mul]
          exact opNorm_pow_le T (2 * m)
      _ = 2 * (‖T‖ ^ (2 * m) / ((2 * m).factorial : ℝ)) := by ring
  have hpart : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((2 / ((2 * m + 2).factorial : ℝ)) • ((T ^ 2) ^ m)) =
        ∑ n ∈ Finset.range (2 * N), (((1 + (-1 : ℝ) ^ n) / ((n + 2).factorial : ℝ)) • (T ^ n)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hodd : 1 + (-1 : ℝ) ^ (2 * N + 1) = 0 := by
        rw [Odd.neg_one_pow ⟨N, rfl⟩]; norm_num
      have heven : 1 + (-1 : ℝ) ^ (2 * N) = 2 := by
        rw [Even.neg_one_pow ⟨N, by omega⟩]; norm_num
      simp only [hodd, heven, zero_div, zero_smul, add_zero, ← pow_mul]
  have ht1 : Filter.Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.range N, ((2 / ((2 * m + 2).factorial : ℝ)) • ((T ^ 2) ^ m)))
      Filter.atTop (nhds (∑' n : ℕ, (((1 + (-1 : ℝ) ^ n) / ((n + 2).factorial : ℝ)) • (T ^ n)))) := by
    have h0 : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (((1 + (-1 : ℝ) ^ n) / ((n + 2).factorial : ℝ)) • (T ^ n)))
        Filter.atTop (nhds (∑' n : ℕ, (((1 + (-1 : ℝ) ^ n) / ((n + 2).factorial : ℝ)) • (T ^ n)))) :=
      hsum_all.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (f := id) (g := fun N : ℕ => 2 * N) (fun N => by dsimp; omega) Filter.tendsto_id)
    simpa only [← hpart] using h0
  have ht2 := hsum_even.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

/-- Even multiplicity of positive eigenspaces of `S = -T^2` for any skew-adjoint `T`. -/
private theorem even_finrank_eigenspace_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →L[ℝ] E) {μ : ℝ} (hμ : 0 < μ) :
    Even (Module.finrank ℝ (Module.End.eigenspace (-(T ^ 2).toLinearMap) μ)) := by
  let S : E →ₗ[ℝ] E := -(T ^ 2).toLinearMap
  let V := Module.End.eigenspace S μ
  have hT_mem : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcomm : S (T v) = T (S v) := by
      simp only [S, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, map_neg]
      congr 1
    rw [hcomm, hv, map_smul]
  let T_res : V →ₗ[ℝ] V := T.toLinearMap.restrict hT_mem
  have hsq : T_res.comp T_res = (-μ) • (LinearMap.id : V →ₗ[ℝ] V) := by
    apply LinearMap.ext
    intro ⟨v, hv⟩
    apply Subtype.ext
    rw [Module.End.mem_eigenspace_iff] at hv
    change T (T v) = (-μ) • v
    have hneg : -(T (T v)) = μ • v := by
      simpa [S, sq, clm_mul_apply] using hv
    rw [neg_smul, ← hneg, neg_neg]
  have hdet := congrArg LinearMap.det hsq
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  have hnonneg : 0 ≤ (-μ) ^ (Module.finrank ℝ V) := by
    rw [← hdet]; exact mul_self_nonneg _
  rw [neg_eq_neg_one_mul, mul_pow] at hnonneg
  have hpos : 0 < μ ^ (Module.finrank ℝ V) := pow_pos hμ _
  have hsign : 0 ≤ (-1 : ℝ) ^ (Module.finrank ℝ V) :=
    nonneg_of_mul_nonneg_left hnonneg hpos
  rcases Nat.even_or_odd (Module.finrank ℝ V) with he | ho
  · exact he
  · rw [Odd.neg_one_pow ho] at hsign
    linarith

/-- Part (3): Exact spectral and Helgason–Weyl root-pair formula for `linearJacobian (dexpSeries T)`. -/
private theorem part3_spectral_and_root_pair
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) (hd : Module.finrank ℝ E = d)
    (T : E →L[ℝ] E) (hT : IsSkewAdjoint T) :
    let L : E →L[ℝ] E := dexpSeries T
    let S : E →ₗ[ℝ] E := -(T ^ 2).toLinearMap
    ∃ hS : S.IsSymmetric,
      L.toLinearMap.comp (LinearMap.adjoint L.toLinearMap) =
        (evenDexpSeries (T ^ 2)).toLinearMap ∧
      (∀ i : Fin d, 0 ≤ hS.eigenvalues hd i) ∧
      linearJacobian L.toLinearMap =
        ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| ∧
      (∃ (m : ℕ) (α : Fin m → ℝ),
        2 * m ≤ d ∧
        (∀ r : Fin m, 0 < α r) ∧
        linearJacobian L.toLinearMap = ∏ r : Fin m, (realSinc (α r / 2)) ^ 2 ∧
        linearJacobian L.toLinearMap ≤ 1 ∧
        ((∀ r : Fin m, α r < 2 * Real.pi) → 0 < linearJacobian L.toLinearMap)) := by
  intro L S
  have hS : S.IsSymmetric := by
    intro x y
    change inner ℝ (-(T (T x))) y = inner ℝ x (-(T (T y)))
    rw [inner_neg_left, inner_neg_right, hT (T x) y, hT x (T y)]; ring
  have hLLstar : L.toLinearMap.comp (LinearMap.adjoint L.toLinearMap) =
      (evenDexpSeries (T ^ 2)).toLinearMap :=
    dexp_comp_adjoint_eq_evenDexpSeries hT
  let b := hS.eigenvectorBasis hd
  let ev := hS.eigenvalues hd
  have hev_nonneg : ∀ i : Fin d, 0 ≤ ev i := by
    intro i
    have hbi : S (b i) = ev i • b i := hS.apply_eigenvectorBasis hd i
    have hnorm1 : inner ℝ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have hinner : inner ℝ (S (b i)) (b i) = ‖T (b i)‖ ^ 2 := by
      change inner ℝ (-(T (T (b i)))) (b i) = _
      rw [inner_neg_left, hT (T (b i)) (b i), neg_neg, real_inner_self_eq_norm_sq]
    rw [hbi, inner_smul_left, RCLike.conj_to_real, hnorm1, mul_one] at hinner
    rw [hinner]
    exact sq_nonneg _
  -- Action of `evenDexpSeries (T^2)` on each basis vector `b i`
  have hLL_apply : ∀ i : Fin d,
      (evenDexpSeries (T ^ 2)) (b i) = (realSinc (Real.sqrt (ev i) / 2)) ^ 2 • b i := by
    intro i
    have hT2 : (T ^ 2) (b i) = (-(Real.sqrt (ev i) ^ 2)) • b i := by
      have hbi : -(T ^ 2) (b i) = ev i • b i := hS.apply_eigenvectorBasis hd i
      rw [Real.sq_sqrt (hev_nonneg i), neg_smul]
      exact neg_eq_iff_eq_neg.mp hbi
    have hT2_pow : ∀ m : ℕ, ((T ^ 2) ^ m) (b i) = ((-(Real.sqrt (ev i) ^ 2)) ^ m) • b i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', clm_mul_apply, ih, map_smul, hT2, smul_smul, pow_succ']
        ring_nf
    have hsum_even : Summable fun m : ℕ => ((2 / ((2 * m + 2).factorial : ℝ)) • ((T ^ 2) ^ m)) := by
      refine Summable.of_norm ?_
      have h1 : Summable fun n : ℕ => 2 * (‖T‖ ^ n / (n.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial ‖T‖).mul_left 2
      refine (h1.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun m => ?_)
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (show (0 : ℝ) < 2 / ((2 * m + 2).factorial : ℝ) by positivity)]
      have hfac : ((2 * m).factorial : ℝ) ≤ ((2 * m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      calc 2 / ((2 * m + 2).factorial : ℝ) * ‖(T ^ 2) ^ m‖
          ≤ 2 / ((2 * m).factorial : ℝ) * ‖T‖ ^ (2 * m) := by
            refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac) ?_
              (norm_nonneg _) (by positivity)
            rw [← pow_mul]; exact opNorm_pow_le T (2 * m)
        _ = 2 * (‖T‖ ^ (2 * m) / ((2 * m).factorial : ℝ)) := by ring
    have heval := hsum_even.hasSum.map (ContinuousLinearMap.apply ℝ E (b i))
      (ContinuousLinearMap.apply ℝ E (b i)).continuous
    have hscalar_sum : HasSum
        (fun m : ℕ => ((2 / ((2 * m + 2).factorial : ℝ)) * (-(Real.sqrt (ev i) ^ 2)) ^ m) • b i)
        ((realSinc (Real.sqrt (ev i) / 2)) ^ 2 • b i) := by
      have hsc : Summable fun m : ℕ => (2 / ((2 * m + 2).factorial : ℝ)) * (-(Real.sqrt (ev i) ^ 2)) ^ m := by
        refine Summable.of_abs ?_
        let θ := Real.sqrt (ev i)
        have h1 : Summable fun n : ℕ => 2 * (θ ^ n / (n.factorial : ℝ)) :=
          (Real.summable_pow_div_factorial θ).mul_left 2
        refine (h1.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)).of_nonneg_of_le
          (fun _ => abs_nonneg _) (fun m => ?_)
        simp only [Function.comp_apply, abs_mul, abs_div, abs_pow, abs_neg,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        rw [abs_of_pos (show (0 : ℝ) < ((2 * m + 2).factorial : ℝ) by positivity),
          abs_of_nonneg (Real.sqrt_nonneg (ev i))]
        have hfac : ((2 * m).factorial : ℝ) ≤ ((2 * m + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hpow : (θ ^ 2) ^ m = θ ^ (2 * m) := by rw [← pow_mul]
        change 2 / ((2 * m + 2).factorial : ℝ) * (θ ^ 2) ^ m ≤ 2 * (θ ^ (2 * m) / ((2 * m).factorial : ℝ))
        rw [hpow]
        calc 2 / ((2 * m + 2).factorial : ℝ) * θ ^ (2 * m)
            ≤ 2 / ((2 * m).factorial : ℝ) * θ ^ (2 * m) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac)
                (by positivity)
          _ = 2 * (θ ^ (2 * m) / ((2 * m).factorial : ℝ)) := by ring
      have hh := hsc.hasSum
      rw [tsum_evenDexp_eq_realSinc_sq (Real.sqrt (ev i))] at hh
      exact hh.smul_const (b i)
    have heval' : HasSum
        (fun m : ℕ => ((2 / ((2 * m + 2).factorial : ℝ)) * (-(Real.sqrt (ev i) ^ 2)) ^ m) • b i)
        ((evenDexpSeries (T ^ 2)) (b i)) :=
      heval.congr_fun fun m => by
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply, hT2_pow m,
          smul_smul]
    exact heval'.unique hscalar_sum
  -- Compute determinant in the orthonormal eigenbasis `b`
  have hdet : LinearMap.det (L.toLinearMap.comp (LinearMap.adjoint L.toLinearMap)) =
      ∏ i : Fin d, (realSinc (Real.sqrt (ev i) / 2)) ^ 2 := by
    rw [hLLstar, ← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (evenDexpSeries (T ^ 2)).toLinearMap =
        Matrix.diagonal (fun i : Fin d => (realSinc (Real.sqrt (ev i) / 2)) ^ 2) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (b.toBasis.repr ((evenDexpSeries (T ^ 2)) (b j))) i = _
      rw [hLL_apply j, map_smul, Finsupp.smul_apply, smul_eq_mul]
      change (realSinc (Real.sqrt (ev j) / 2)) ^ 2 * (b.toBasis.repr (b.toBasis j)) i = _
      rw [b.toBasis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hmat, Matrix.det_diagonal]
  have hjac : linearJacobian L.toLinearMap =
      ∏ i : Fin d, |realSinc (Real.sqrt (ev i) / 2)| := by
    unfold linearJacobian
    rw [hdet]
    have hsq_prod : (∏ i : Fin d, (realSinc (Real.sqrt (ev i) / 2)) ^ 2) =
        (∏ i : Fin d, |realSinc (Real.sqrt (ev i) / 2)|) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => (sq_abs _).symm
    rw [hsq_prod, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => abs_nonneg _)]
  -- Group positive eigenvalues by value (each occurs with even multiplicity)
  have hcard_even : ∀ μ : ℝ, 0 < μ → Even (Finset.univ.filter (fun i : Fin d => ev i = μ)).card := by
    intro μ hμ
    have hcard_eq : (Finset.univ.filter (fun i : Fin d => ev i = μ)).card =
        Module.finrank ℝ (Module.End.eigenspace S μ) := by
      let I : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => ev i = μ)
      let f : I → Module.End.eigenspace S μ := fun ⟨i, hi⟩ =>
        ⟨b i, by
          rw [Module.End.mem_eigenspace_iff]
          have heq : ev i = μ := (Finset.mem_filter.mp hi).2
          rw [← heq]
          exact hS.apply_eigenvectorBasis hd i⟩
      have hli : LinearIndependent ℝ f := by
        have hcomp : LinearIndependent ℝ (Subtype.val ∘ f) := by
          exact b.toBasis.linearIndependent.comp (fun x : I => x.1) Subtype.val_injective
        exact LinearIndependent.of_comp (Module.End.eigenspace S μ).subtype hcomp
      have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
        intro ⟨v, hv_mem⟩ _
        have hv : S v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
        -- Express `v` in basis `b`; coordinates outside `I` vanish
        have hv_eq : v = ∑ i ∈ I, (b.toBasis.repr v i) • b i := by
          conv_lhs => rw [← b.toBasis.sum_repr v]
          symm
          apply Finset.sum_subset (Finset.subset_univ I)
          intro i _ hi
          have hne : ev i ≠ μ := by
            intro heq; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          have hcoord : b.toBasis.repr v i = 0 := by
            have h1 : inner ℝ (S v) (b i) = μ * inner ℝ v (b i) := by
              rw [hv, inner_smul_left, RCLike.conj_to_real]
            have h2 : inner ℝ (S v) (b i) = ev i * inner ℝ v (b i) := by
              rw [hS v (b i), hS.apply_eigenvectorBasis hd i, inner_smul_right]
              rfl
            have h3 : (ev i - μ) * inner ℝ v (b i) = 0 := by linarith
            have h4 : inner ℝ v (b i) = 0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)
            have hrepr : b.toBasis.repr v i = inner ℝ (b i) v := b.repr_apply_apply v i
            rw [hrepr, real_inner_comm, h4]
          rw [hcoord, zero_smul]
        have hv_sub : (⟨v, hv_mem⟩ : Module.End.eigenspace S μ) =
            ∑ x : I, (b.toBasis.repr v x.1) • f x := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, f]
          rw [Finset.sum_coe_sort I (fun i => (b.toBasis.repr v i) • b i)]
          exact hv_eq
        rw [hv_sub]
        exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      let bV : Module.Basis I ℝ (Module.End.eigenspace S μ) := Module.Basis.mk hli hsp
      rw [Module.finrank_eq_card_basis bV, Fintype.card_coe]
    rw [hcard_eq]
    exact even_finrank_eigenspace_pos T hμ
  -- Build the finite multiset / list of positive root values `α : Fin m → ℝ`
  let posVals : Finset ℝ := (Finset.univ.image ev).filter (fun μ => 0 < μ)
  have hhalf : ∀ μ ∈ posVals, ∃ c : ℕ, (Finset.univ.filter (fun i : Fin d => ev i = μ)).card = 2 * c := by
    intro μ hμ
    obtain ⟨c, hc⟩ := hcard_even μ (Finset.mem_filter.mp hμ).2
    exact ⟨c, by omega⟩
  let halfCard : ℝ → ℕ := fun μ => (Finset.univ.filter (fun i : Fin d => ev i = μ)).card / 2
  have htwo_half : ∀ μ ∈ posVals, 2 * halfCard μ = (Finset.univ.filter (fun i : Fin d => ev i = μ)).card := by
    intro μ hμ
    obtain ⟨c, hc⟩ := hhalf μ hμ
    simp only [halfCard, hc]
    omega
  let pairsIdx := posVals.sigma (fun μ => Finset.range (halfCard μ))
  let m := pairsIdx.card
  let eqv : Fin m ≃ pairsIdx := (Fintype.equivFinOfCardEq (Fintype.card_coe pairsIdx)).symm
  let α : Fin m → ℝ := fun r => Real.sqrt (eqv r).1.1
  have h2m_le : 2 * m ≤ d := by
    have hm_sum : m = ∑ μ ∈ posVals, halfCard μ := by
      simp [m, pairsIdx, Finset.card_sigma]
    have h2m_sum : 2 * m = ∑ μ ∈ posVals, (Finset.univ.filter (fun i : Fin d => ev i = μ)).card := by
      rw [hm_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ hμ => htwo_half μ hμ
    rw [h2m_sum, ← Finset.card_biUnion]
    · exact (Finset.card_le_univ _).trans (by simp)
    · intro μ₁ _ μ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hα_pos : ∀ r : Fin m, 0 < α r := by
    intro r
    have hmem : (eqv r).1.1 ∈ posVals := (Finset.mem_sigma.mp (eqv r).2).1
    exact Real.sqrt_pos.mpr (Finset.mem_filter.mp hmem).2
  have hprod_root : linearJacobian L.toLinearMap = ∏ r : Fin m, (realSinc (α r / 2)) ^ 2 := by
    rw [hjac]
    -- Restrict product over `Fin d` to indices with `ev i > 0`
    let posIdx : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => 0 < ev i)
    have hrestrict : (∏ i : Fin d, |realSinc (Real.sqrt (ev i) / 2)|) =
        ∏ i ∈ posIdx, |realSinc (Real.sqrt (ev i) / 2)| := by
      symm
      apply Finset.prod_subset (Finset.subset_univ posIdx)
      intro i _ hi
      have hle : ev i ≤ 0 := not_lt.mp fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have h0 : ev i = 0 := le_antisymm hle (hev_nonneg i)
      simp [h0, realSinc]
    rw [hrestrict]
    -- Partition `posIdx` by value `μ ∈ posVals`
    have hpart_pos : posIdx = posVals.biUnion (fun μ => Finset.univ.filter (fun i : Fin d => ev i = μ)) := by
      ext i
      simp only [posIdx, posVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro hpos
        exact ⟨ev i, ⟨⟨i, rfl⟩, hpos⟩, rfl⟩
      · rintro ⟨μ, ⟨_, hμ⟩, rfl⟩
        exact hμ
    rw [hpart_pos, Finset.prod_biUnion]
    · have hprod_each :
          (∏ μ ∈ posVals, ∏ i ∈ Finset.univ.filter (fun i : Fin d => ev i = μ),
              |realSinc (Real.sqrt (ev i) / 2)|) =
            ∏ μ ∈ posVals, ((realSinc (Real.sqrt μ / 2)) ^ 2) ^ (halfCard μ) := by
        refine Finset.prod_congr rfl fun μ hμ => ?_
        have hconst :
            (∏ i ∈ Finset.univ.filter (fun i : Fin d => ev i = μ),
                |realSinc (Real.sqrt (ev i) / 2)|) =
              |realSinc (Real.sqrt μ / 2)| ^ (Finset.univ.filter (fun i : Fin d => ev i = μ)).card := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        rw [hconst, ← htwo_half μ hμ, pow_mul, sq_abs]
      rw [hprod_each]
      -- Match with `∏ r : Fin m, (realSinc (α r / 2)) ^ 2`
      have hsigma_prod :
          (∏ r : Fin m, (realSinc (α r / 2)) ^ 2) =
            ∏ x ∈ pairsIdx, (realSinc (Real.sqrt x.1 / 2)) ^ 2 := by
        rw [← Finset.prod_coe_sort pairsIdx (fun x => (realSinc (Real.sqrt x.1 / 2)) ^ 2)]
        exact Fintype.prod_equiv eqv _ _ (fun r => rfl)
      rw [hsigma_prod, Finset.prod_sigma]
      refine Finset.prod_congr rfl fun μ _ => ?_
      dsimp only
      rw [Finset.prod_const, Finset.card_range]
    · intro μ₁ _ μ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
  have hle_one : linearJacobian L.toLinearMap ≤ 1 := by
    rw [hprod_root]
    exact Finset.prod_le_one (fun r _ => sq_nonneg _) (fun r _ => realSinc_sq_le_one (α r / 2))
  have hinj_pos : (∀ r : Fin m, α r < 2 * Real.pi) → 0 < linearJacobian L.toLinearMap := by
    intro hlt
    rw [hprod_root]
    refine Finset.prod_pos fun r _ => ?_
    have hpos_half : 0 < α r / 2 := half_pos (hα_pos r)
    have hlt_pi : α r / 2 < Real.pi := by linarith [hlt r]
    have hsin : 0 < Real.sin (α r / 2) := Real.sin_pos_of_pos_of_lt_pi hpos_half hlt_pi
    rw [realSinc, if_neg hpos_half.ne']
    exact sq_pos_of_pos (div_pos hsin hpos_half)
  exact ⟨hS, hLLstar, hev_nonneg, hjac, ⟨m, α, h2m_le, hα_pos, hprod_root, hle_one, hinj_pos⟩⟩

end SpectralAndRootPair

/-! ### Section 4: Part (4) — Explicit `SO(3)` Realization -/

section SO3Realization

private theorem crossCLM_isSkewAdjoint (v : EuclideanSpace ℝ (Fin 3)) :
    IsSkewAdjoint (crossCLM v) := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  change y 0 * (v 1 * x 2 - v 2 * x 1) + y 1 * (v 2 * x 0 - v 0 * x 2) +
      y 2 * (v 0 * x 1 - v 1 * x 0) =
    -((v 1 * y 2 - v 2 * y 1) * x 0 + (v 2 * y 0 - v 0 * y 2) * x 1 +
      (v 0 * y 1 - v 1 * y 0) * x 2)
  ring

private theorem neg_crossCLM_sq_apply (v y : EuclideanSpace ℝ (Fin 3)) :
    (-(crossCLM v ^ 2).toLinearMap) y = (‖v‖ ^ 2) • y - (inner ℝ v y) • v := by
  have hnorm : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
  have hinner : inner ℝ v y = v 0 * y 0 + v 1 * y 1 + v 2 * y 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    ring
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnorm, hinner]
  change -((crossCLM v) ((crossCLM v) y) i) = _
  fin_cases i
  · change -(v 1 * (v 0 * y 1 - v 1 * y 0) - v 2 * (v 2 * y 0 - v 0 * y 2)) =
        (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * y 0 - (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) * v 0
    ring
  · change -(v 2 * (v 1 * y 2 - v 2 * y 1) - v 0 * (v 0 * y 1 - v 1 * y 0)) =
        (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * y 1 - (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) * v 1
    ring
  · change -(v 0 * (v 2 * y 0 - v 0 * y 2) - v 1 * (v 1 * y 2 - v 2 * y 1)) =
        (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * y 2 - (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) * v 2
    ring

private theorem part4_so3 (v : EuclideanSpace ℝ (Fin 3)) :
    IsSkewAdjoint (crossCLM v) ∧
    linearJacobian (dexpSeries (crossCLM v)).toLinearMap = (realSinc (‖v‖ / 2)) ^ 2 := by
  have hskew := crossCLM_isSkewAdjoint v
  refine ⟨hskew, ?_⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨hS, _, hev_nonneg, hjac, _⟩ :=
    part3_spectral_and_root_pair (EuclideanSpace ℝ (Fin 3)) 3 hdim (crossCLM v) hskew
  rw [hjac]
  let S : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := -(crossCLM v ^ 2).toLinearMap
  let b := hS.eigenvectorBasis hdim
  let ev := hS.eigenvalues hdim
  by_cases hv : v = 0
  · subst hv
    have hev0 : ∀ i : Fin 3, ev i = 0 := by
      intro i
      have hbi : S (b i) = ev i • b i := hS.apply_eigenvectorBasis hdim i
      have hS0 : S (b i) = 0 := by
        rw [neg_crossCLM_sq_apply]; simp
      rw [hS0] at hbi
      have hne : b i ≠ 0 := b.toBasis.ne_zero i
      exact (smul_eq_zero.mp hbi.symm).resolve_right hne
    dsimp only [ev] at hev0
    simp only [hev0, Real.sqrt_zero, zero_div, realSinc, ite_true, abs_one,
      Finset.prod_const_one, norm_zero, one_pow]
  · -- For `v ≠ 0`: every eigenvalue `ev i` is either `0` or `‖v‖^2`, and `∑ ev i = 2 * ‖v‖^2`
    have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hev_dich : ∀ i : Fin 3, ev i = 0 ∨ ev i = ‖v‖ ^ 2 := by
      intro i
      have hbi : (‖v‖ ^ 2) • b i - (inner ℝ v (b i)) • v = ev i • b i := by
        rw [← neg_crossCLM_sq_apply]
        exact hS.apply_eigenvectorBasis hdim i
      by_cases hperp : inner ℝ v (b i) = 0
      · right
        rw [hperp, zero_smul, sub_zero] at hbi
        exact (smul_left_injective ℝ (b.toBasis.ne_zero i) hbi).symm
      · left
        have hSv : S v = 0 := by
          rw [neg_crossCLM_sq_apply, real_inner_self_eq_norm_sq, sub_self]
        have h1 : inner ℝ v (S (b i)) = 0 := by
          rw [← hS v (b i), hSv, inner_zero_left]
        rw [hS.apply_eigenvectorBasis hdim i, inner_smul_right] at h1
        exact (mul_eq_zero.mp h1).resolve_right hperp
    have htrace : ev 0 + ev 1 + ev 2 = 2 * ‖v‖ ^ 2 := by
      -- Trace of `S` in orthonormal basis `b` equals trace of `S` in standard basis `e`
      have htr_b : LinearMap.trace ℝ _ S = ev 0 + ev 1 + ev 2 := by
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis S, Matrix.trace, Fin.sum_univ_three]
        have hdiag : ∀ i : Fin 3,
            LinearMap.toMatrix b.toBasis b.toBasis S i i = ev i := by
          intro i
          rw [LinearMap.toMatrix_apply]
          change (b.toBasis.repr (S (b i))) i = ev i
          rw [hS.apply_eigenvectorBasis hdim i, map_smul, Finsupp.smul_apply, smul_eq_mul]
          change ev i * (b.toBasis.repr (b.toBasis i)) i = ev i
          rw [b.toBasis.repr_self, Finsupp.single_eq_same, mul_one]
        simp [Matrix.diag_apply, hdiag]
      have htr_std : LinearMap.trace ℝ _ S = 2 * ‖v‖ ^ 2 := by
        let e := EuclideanSpace.basisFun (Fin 3) ℝ
        rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis S, Matrix.trace, Fin.sum_univ_three]
        have hnorm : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct, Fin.sum_univ_three]
        have hdiag_e : ∀ i : Fin 3,
            LinearMap.toMatrix e.toBasis e.toBasis S i i = ‖v‖ ^ 2 - v i * v i := by
          intro i
          rw [LinearMap.toMatrix_apply]
          change (S (e i)) i = ‖v‖ ^ 2 - v i * v i
          rw [neg_crossCLM_sq_apply]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e,
            EuclideanSpace.basisFun_apply]
          have hin : inner ℝ v (EuclideanSpace.single i (1 : ℝ)) = v i := by
            simp [EuclideanSpace.inner_single_right]
          rw [hin]
          change ‖v‖ ^ 2 * (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i - v i * v i = ‖v‖ ^ 2 - v i * v i
          simp
        simp only [Matrix.diag_apply, hdiag_e]
        linarith
      linarith
    -- Among `ev 0, ev 1, ev 2 ∈ {0, ‖v‖^2}` summing to `2 * ‖v‖^2`, exactly two equal `‖v‖^2` and one is `0`
    rw [Fin.prod_univ_three]
    dsimp only [ev] at hev_dich htrace
    rcases hev_dich 0 with h0 | h0 <;> rcases hev_dich 1 with h1 | h1 <;> rcases hev_dich 2 with h2 | h2
    all_goals first
      | linarith
      | (rw [h0, h1, h2]
         simp only [Real.sqrt_zero, zero_div, realSinc, ite_true, abs_one, one_mul, mul_one,
           Real.sqrt_sq (norm_nonneg v)]
         rw [← sq, sq_abs])

end SO3Realization

end OMA.P_mo_481730

/-- Official solution theorem matching `OMA.S_mo_481730.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_481730.main :=
  ⟨OMA.P_mo_481730.part1_hasFDerivAt_exp,
   OMA.P_mo_481730.part2_isometry_invariance,
   OMA.P_mo_481730.part3_spectral_and_root_pair,
   OMA.P_mo_481730.part4_so3⟩
