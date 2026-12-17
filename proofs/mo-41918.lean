import OMAStatements.S_mo_41918
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace OMA.P_mo_41918

open OMA.S_mo_41918

/-! ### 1. Basic norm, `ℚ`, and `finSum` lemmas -/

private theorem rat_sq_eq_one_of_nonneg {x : ℚ} (hx : 0 ≤ x) (hsq : x * x = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have h1 : x * x < 1 := by
      have ha : x * x ≤ x * 1 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hx
      rw [mul_one] at ha
      exact lt_of_le_of_lt ha hlt
    rw [hsq] at h1
    exact absurd h1 (lt_irrefl 1)
  · rfl
  · have h1 : 1 < x * x := by
      have ha : 1 * x ≤ x * x := mul_le_mul_of_nonneg_right (le_of_lt hgt) (le_trans zero_le_one (le_of_lt hgt))
      rw [one_mul] at ha
      exact lt_of_lt_of_le hgt ha
    rw [hsq] at h1
    exact absurd h1 (lt_irrefl 1)

private theorem val_neg_one {K : Type} [Field K] (N : ValuedFieldNorm K) : N.val (-1) = 1 := by
  apply rat_sq_eq_one_of_nonneg (N.val_nonneg (-1))
  rw [← N.val_mul, neg_mul_neg, one_mul, N.val_one]

private theorem val_neg {K : Type} [Field K] (N : ValuedFieldNorm K) (a : K) :
    N.val (-a) = N.val a := by
  have h : -a = (-1) * a := by rw [neg_mul, one_mul]
  rw [h, N.val_mul, val_neg_one, one_mul]

private theorem val_pos_of_ne_zero {K : Type} [Field K] (N : ValuedFieldNorm K)
    {a : K} (ha : a ≠ 0) : 0 < N.val a := by
  have hne : N.val a ≠ 0 := by
    intro h0
    have h1 : N.val (a * a⁻¹) = 1 := by rw [mul_inv_cancel₀ ha, N.val_one]
    rw [N.val_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  exact lt_of_le_of_ne (N.val_nonneg a) hne.symm

private theorem val_inv {K : Type} [Field K] (N : ValuedFieldNorm K)
    {a : K} (ha : a ≠ 0) : N.val a⁻¹ = (N.val a)⁻¹ := by
  have hv : N.val a ≠ 0 := ne_of_gt (val_pos_of_ne_zero N ha)
  have h1 : N.val a * N.val a⁻¹ = 1 := by rw [← N.val_mul, mul_inv_cancel₀ ha, N.val_one]
  have h2 : (N.val a)⁻¹ * (N.val a * N.val a⁻¹) = (N.val a)⁻¹ * 1 := congrArg (fun t => (N.val a)⁻¹ * t) h1
  rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul, mul_one] at h2
  exact h2

private theorem finSum_congr {α : Type} [Zero α] [Add α] {h1 h2 : ℕ → α} {n : ℕ}
    (h : ∀ k < n, h1 k = h2 k) : finSum h1 n = finSum h2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem finSum_zero {α : Type} [AddCommMonoid α] {h : ℕ → α} {n : ℕ}
    (hz : ∀ k < n, h k = 0) : finSum h n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih (fun k hk => hz k (Nat.lt_succ_of_lt hk)), hz n (Nat.lt_succ_self n), add_zero]

private theorem finSum_add {α : Type} [AddCommMonoid α] (h1 h2 : ℕ → α) (n : ℕ) :
    finSum (fun k => h1 k + h2 k) n = finSum h1 n + finSum h2 n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    unfold finSum
    rw [ih]
    ac_rfl

private theorem finSum_mul_left {α : Type} [Semiring α] (c : α) (h : ℕ → α) (n : ℕ) :
    c * finSum h n = finSum (fun k => c * h k) n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    unfold finSum
    rw [mul_add, ih]

private theorem finSum_mul_right {α : Type} [Semiring α] (h : ℕ → α) (c : α) (n : ℕ) :
    finSum h n * c = finSum (fun k => h k * c) n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    unfold finSum
    rw [add_mul, ih]

private theorem finSum_split_head {α : Type} [AddCommMonoid α] (h : ℕ → α) (n : ℕ) :
    finSum h (n + 1) = h 0 + finSum (fun k => h (k + 1)) n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    unfold finSum
    rw [ih, add_assoc]

private theorem finSum_le {h1 h2 : ℕ → ℚ} {n : ℕ}
    (hle : ∀ k < n, h1 k ≤ h2 k) : finSum h1 n ≤ finSum h2 n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    unfold finSum
    exact add_le_add (ih (fun k hk => hle k (Nat.lt_succ_of_lt hk))) (hle n (Nat.lt_succ_self n))

private theorem finSum_nonneg {h : ℕ → ℚ} {n : ℕ}
    (h0 : ∀ k < n, 0 ≤ h k) : 0 ≤ finSum h n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    unfold finSum
    exact add_nonneg (ih (fun k hk => h0 k (Nat.lt_succ_of_lt hk))) (h0 n (Nat.lt_succ_self n))

private theorem finSum_const (c : ℚ) (n : ℕ) :
    finSum (fun _ => c) n = (n : ℚ) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    unfold finSum
    rw [ih, Nat.cast_succ, add_mul, one_mul]

private theorem finSum_rev {α : Type} [AddCommMonoid α] (h : ℕ → α) (n : ℕ) :
    finSum (fun k => h (n - 1 - k)) n = finSum h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_split_head]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hshift : finSum (fun k => h (n + 1 - 1 - (k + 1))) n = finSum (fun k => h (n - 1 - k)) n := by
      apply finSum_congr
      intro k hk
      have heq : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      rw [heq]
    rw [hshift, ih, add_comm]
    rfl

private theorem val_finSum_le {K : Type} [Field K] (N : ValuedFieldNorm K) (h : ℕ → K) (n : ℕ) :
    N.val (finSum h n) ≤ finSum (fun k => N.val (h k)) n := by
  induction n with
  | zero =>
    unfold finSum
    rw [N.val_zero]
  | succ n ih =>
    unfold finSum
    exact le_trans (N.val_add_le _ _) (add_le_add ih (le_refl _))

private theorem val_finSum_le_ultra {K : Type} [Field K] (N : ValuedFieldNorm K)
    (hU : ∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b))
    {B : ℚ} (hB : 0 ≤ B) {h : ℕ → K} {n : ℕ}
    (hle : ∀ k < n, N.val (h k) ≤ B) : N.val (finSum h n) ≤ B := by
  induction n with
  | zero =>
    unfold finSum
    rw [N.val_zero]
    exact hB
  | succ n ih =>
    unfold finSum
    exact le_trans (hU _ _) (max_le (ih (fun k hk => hle k (Nat.lt_succ_of_lt hk))) (hle n (Nat.lt_succ_self n)))

private theorem nat_succ_le_two_pow (n : ℕ) : ((n + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : ((n + 1 + 1 : ℕ) : ℚ) ≤ 2 * ((n + 1 : ℕ) : ℚ) := by
      have : (n + 2 : ℕ) ≤ 2 * (n + 1) := by omega
      exact_mod_cast this
    calc
      ((n + 1 + 1 : ℕ) : ℚ) ≤ 2 * ((n + 1 : ℕ) : ℚ) := h1
      _ ≤ 2 * (2 : ℚ) ^ n := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℚ) ^ (n + 1) := by rw [pow_succ']

private theorem rat_pow_le_pow {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) n)

private theorem rat_pow_mono_exp {R : ℚ} (hR : 1 ≤ R) {a b : ℕ} (hab : a ≤ b) :
    R ^ a ≤ R ^ b := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [pow_succ]
    calc
      R ^ a ≤ R ^ m := ih
      _ = R ^ m * 1 := (mul_one _).symm
      _ ≤ R ^ m * R := mul_le_mul_of_nonneg_left hR (pow_nonneg hR0 m)

/-! ### 2. Closure of analytic series under addition and Cauchy product -/

private theorem analytic_add_mul (K : Type) [Field K] (N : ValuedFieldNorm K) (f g : FPS K)
    (hf : IsAnalytic N f) (hg : IsAnalytic N g) :
    IsAnalytic N (fpsAdd f g) ∧ IsAnalytic N (fpsMul f g) := by
  rcases hf with ⟨C1, R1, hC1, hR1, hf⟩
  rcases hg with ⟨C2, R2, hC2, hR2, hg⟩
  let R : ℚ := max R1 R2
  have hR : 0 ≤ R := le_trans hR1 (le_max_left R1 R2)
  have hR1R : R1 ≤ R := le_max_left R1 R2
  have hR2R : R2 ≤ R := le_max_right R1 R2
  constructor
  · refine ⟨C1 + C2, R, add_nonneg hC1 hC2, hR, fun n => ?_⟩
    have hf' : N.val (f n) ≤ C1 * R ^ n :=
      le_trans (hf n) (mul_le_mul_of_nonneg_left (rat_pow_le_pow hR1 hR1R n) hC1)
    have hg' : N.val (g n) ≤ C2 * R ^ n :=
      le_trans (hg n) (mul_le_mul_of_nonneg_left (rat_pow_le_pow hR2 hR2R n) hC2)
    calc
      N.val (fpsAdd f g n) ≤ N.val (f n) + N.val (g n) := N.val_add_le _ _
      _ ≤ C1 * R ^ n + C2 * R ^ n := add_le_add hf' hg'
      _ = (C1 + C2) * R ^ n := (add_mul C1 C2 (R ^ n)).symm
  · refine ⟨C1 * C2, 2 * R, mul_nonneg hC1 hC2, mul_nonneg (by norm_num) hR, fun n => ?_⟩
    have hsum : N.val (fpsMul f g n) ≤ finSum (fun _ => C1 * C2 * R ^ n) (n + 1) := by
      refine le_trans (val_finSum_le N _ _) (finSum_le fun i hi => ?_)
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      have hfi : N.val (f i) ≤ C1 * R ^ i :=
        le_trans (hf i) (mul_le_mul_of_nonneg_left (rat_pow_le_pow hR1 hR1R i) hC1)
      have hgi : N.val (g (n - i)) ≤ C2 * R ^ (n - i) :=
        le_trans (hg (n - i)) (mul_le_mul_of_nonneg_left (rat_pow_le_pow hR2 hR2R (n - i)) hC2)
      rw [N.val_mul]
      calc
        N.val (f i) * N.val (g (n - i)) ≤ (C1 * R ^ i) * (C2 * R ^ (n - i)) :=
          mul_le_mul hfi hgi (N.val_nonneg _) (mul_nonneg hC1 (pow_nonneg hR i))
        _ = C1 * C2 * (R ^ i * R ^ (n - i)) := by ring
        _ = C1 * C2 * R ^ (i + (n - i)) := by rw [← pow_add]
        _ = C1 * C2 * R ^ n := by rw [Nat.add_sub_of_le hi_le]
    rw [finSum_const] at hsum
    calc
      N.val (fpsMul f g n) ≤ ((n + 1 : ℕ) : ℚ) * (C1 * C2 * R ^ n) := hsum
      _ ≤ (2 : ℚ) ^ n * (C1 * C2 * R ^ n) :=
        mul_le_mul_of_nonneg_right (nat_succ_le_two_pow n) (mul_nonneg (mul_nonneg hC1 hC2) (pow_nonneg hR n))
      _ = C1 * C2 * ((2 : ℚ) ^ n * R ^ n) := by ring
      _ = C1 * C2 * (2 * R) ^ n := by rw [← mul_pow]

/-! ### 3. Formal Implicit Function Theorem and Congruence mod `x^c` -/

private theorem fpsPow_zero_of_lt {K : Type} [Semiring K] {y : FPS K} (hy0 : y 0 = 0) :
    ∀ {j n : ℕ}, n < j → fpsPow y j n = 0 := by
  intro j
  induction j with
  | zero =>
    intro n hn
    exact absurd hn (Nat.not_lt_zero n)
  | succ j ih =>
    intro n hn
    unfold fpsPow fpsMul
    apply finSum_zero
    intro i hi
    rcases Nat.lt_or_ge i j with hij | hij
    · rw [ih hij, zero_mul]
    · have hni : n - i = 0 := by omega
      rw [hni, hy0, mul_zero]

private theorem fpsPow_one {K : Type} [Semiring K] (y : FPS K) (n : ℕ) :
    fpsPow y 1 n = y n := by
  change fpsMul fpsOne y n = y n
  unfold fpsMul
  rw [finSum_split_head]
  have hrest : finSum (fun k => fpsOne (k + 1) * y (n - (k + 1))) n = 0 := by
    apply finSum_zero
    intro k _
    unfold fpsOne
    simp
  rw [hrest, add_zero]
  unfold fpsOne
  simp

private theorem fpsPow_congr {K : Type} [Semiring K] {y1 y2 : FPS K} {m : ℕ}
    (h : ∀ k ≤ m, y1 k = y2 k) : ∀ (j r : ℕ), r ≤ m → fpsPow y1 j r = fpsPow y2 j r := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro r hr
    unfold fpsPow fpsMul
    apply finSum_congr
    intro i hi
    have hi_le : i ≤ m := by omega
    have hri_le : r - i ≤ m := by omega
    rw [ih i hi_le, h (r - i) hri_le]

private theorem fpsPow_congr_ge2 {K : Type} [Semiring K] {y1 y2 : FPS K}
    (h1 : y1 0 = 0) (h2 : y2 0 = 0) {n j : ℕ} (hj : 2 ≤ j)
    (heq : ∀ k < n, y1 k = y2 k) : fpsPow y1 j n = fpsPow y2 j n := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' : 1 ≤ j' := by omega
  unfold fpsPow fpsMul
  apply finSum_congr
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [fpsPow_zero_of_lt h1 hj', fpsPow_zero_of_lt h2 hj', zero_mul, zero_mul]
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
    · rw [Nat.sub_self, h1, h2, mul_zero, mul_zero]
    · have hprev : ∀ k ≤ i, y1 k = y2 k := fun k hk => heq k (lt_of_le_of_lt hk hilt)
      rw [fpsPow_congr hprev j' i (le_refl i), heq (n - i) (by omega)]

private def evalTail {K : Type} [Zero K] [One K] [Add K] [Mul K] (F : FPS2 K) (y : FPS K) (n : ℕ) : K :=
  finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) n) (n - 1) +
  finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow y j (n - (i + 1))) (n - (i + 1) + 1)) n

private theorem evalFPS2_split {K : Type} [Semiring K] (F : FPS2 K) (y : FPS K)
    {n : ℕ} (hn : 1 ≤ n) :
    evalFPS2 F y n = F 0 1 * y n + evalTail F y n := by
  unfold evalFPS2 evalTail
  rw [finSum_split_head]
  have hn1 : n + 1 = (n - 1) + 2 := by omega
  have hi0 : finSum (fun j => F 0 j * fpsPow y j (n - 0)) (n - 0 + 1) =
      F 0 1 * y n + finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) n) (n - 1) := by
    rw [Nat.sub_zero, hn1]
    rw [finSum_split_head, finSum_split_head]
    have hj0 : fpsPow y 0 n = 0 := by
      unfold fpsPow fpsOne
      have : n ≠ 0 := by omega
      simp [this]
    rw [hj0, mul_zero, zero_add, fpsPow_one]
  rw [hi0, add_assoc]

private theorem evalTail_congr {K : Type} [Semiring K] (F : FPS2 K) {y1 y2 : FPS K}
    (h1 : y1 0 = 0) (h2 : y2 0 = 0) {n : ℕ}
    (heq : ∀ k < n, y1 k = y2 k) : evalTail F y1 n = evalTail F y2 n := by
  unfold evalTail
  congr 1
  · apply finSum_congr
    intro j _
    rw [fpsPow_congr_ge2 h1 h2 (by omega) heq]
  · apply finSum_congr
    intro i hi
    apply finSum_congr
    intro j _
    have hni : n - (i + 1) < n := by omega
    have hprev : ∀ k ≤ n - (i + 1), y1 k = y2 k := fun k hk => heq k (lt_of_le_of_lt hk hni)
    rw [fpsPow_congr hprev j (n - (i + 1)) (le_refl _)]

private def solveFPS {K : Type} [Field K] (F : FPS2 K) : ℕ → K
  | 0 => 0
  | n + 1 =>
    -(F 0 1)⁻¹ * evalTail F (fun k => if k < n + 1 then solveFPS F k else 0) (n + 1)

private theorem solveFPS_zero {K : Type} [Field K] (F : FPS2 K) : solveFPS F 0 = 0 := by unfold solveFPS; rfl

private theorem solveFPS_succ {K : Type} [Field K] (F : FPS2 K) (n : ℕ) :
    solveFPS F (n + 1) = -(F 0 1)⁻¹ * evalTail F (solveFPS F) (n + 1) := by
  conv_lhs => unfold solveFPS
  congr 1
  exact evalTail_congr F (by simp [solveFPS_zero]) (solveFPS_zero F) (fun k hk => by simp [hk])

private theorem solveFPS_is_sol {K : Type} [Field K] (F : FPS2 K)
    (h00 : F 0 0 = 0) (h01 : F 0 1 ≠ 0) :
    ∀ n : ℕ, evalFPS2 F (solveFPS F) n = 0 := by
  intro n
  cases n with
  | zero =>
    simp [evalFPS2, finSum, fpsPow, fpsOne, h00]
  | succ n =>
    rw [evalFPS2_split F (solveFPS F) (Nat.succ_pos n), solveFPS_succ]
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h01, one_mul, neg_add_cancel]

private theorem solveFPS_cong {K : Type} [Field K] (F : FPS2 K) (h01 : F 0 1 ≠ 0)
    (c : ℕ) (y0 : FPS K) (hy0 : y0 0 = 0)
    (hsol : ∀ n < c, evalFPS2 F y0 n = 0) :
    fpsCong c (solveFPS F) y0 := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [solveFPS_zero, hy0]
    | succ m =>
      have htail : evalTail F (solveFPS F) (m + 1) = evalTail F y0 (m + 1) := by
        apply evalTail_congr F (solveFPS_zero F) hy0
        intro k hk
        exact ih k hk (lt_trans hk hn)
      have h1 : F 0 1 * solveFPS F (m + 1) + evalTail F y0 (m + 1) = 0 := by
        rw [← htail, solveFPS_succ, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h01, one_mul, neg_add_cancel]
      have h2 : F 0 1 * y0 (m + 1) + evalTail F y0 (m + 1) = 0 := by
        rw [← evalFPS2_split F y0 (Nat.succ_pos m)]
        exact hsol (m + 1) hn
      have heq : F 0 1 * solveFPS F (m + 1) = F 0 1 * y0 (m + 1) := by
        have hsub := congrArg (fun t => t - evalTail F y0 (m + 1)) (h1.trans h2.symm)
        simpa [add_sub_cancel_right] using hsub
      exact mul_left_cancel₀ h01 heq

private theorem formal_implicit_function (K : Type) [Field K] (F : FPS2 K)
    (h00 : F 0 0 = 0) (h01 : F 0 1 ≠ 0) :
    ∃ y : FPS K,
      y 0 = 0 ∧ (∀ n : ℕ, evalFPS2 F y n = 0) ∧
      ∀ z : FPS K, z 0 = 0 → (∀ n : ℕ, evalFPS2 F z n = 0) → z = y := by
  refine ⟨solveFPS F, solveFPS_zero F, solveFPS_is_sol F h00 h01, ?_⟩
  intro z hz0 hzsol
  funext n
  exact (solveFPS_cong F h01 (n + 1) z hz0 (fun k _ => hzsol k) n (Nat.lt_succ_self n)).symm

/-! ### 4. Cauchy Majorant Method (`G(x) = ∑_{n ≥ 1} β^n / (16 n^2) x^n`) -/

private theorem inv_sq_sum_le (m : ℕ) (hm : 1 ≤ m) :
    finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) m ≤ 2 - (m : ℚ)⁻¹ := by
  induction m with
  | zero => exact absurd hm (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      simp [finSum]
      norm_num
    | succ m =>
      unfold finSum
      have ihm := ih (Nat.succ_pos m)
      have hm1 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m
      have hm2 : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos (m + 1)
      have hstep : (((m + 1 + 1 : ℕ) : ℚ) ^ 2)⁻¹ ≤ ((m + 1 : ℕ) : ℚ)⁻¹ - ((m + 1 + 1 : ℕ) : ℚ)⁻¹ := by
        have hdiff : ((m + 1 : ℕ) : ℚ)⁻¹ - ((m + 2 : ℕ) : ℚ)⁻¹ =
            (((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ))⁻¹ := by
          field_simp
          push_cast
          ring
        change (((m + 2 : ℕ) : ℚ) ^ 2)⁻¹ ≤ ((m + 1 : ℕ) : ℚ)⁻¹ - ((m + 2 : ℕ) : ℚ)⁻¹
        rw [hdiff]
        have hle : ((m + 1 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) ≤ ((m + 2 : ℕ) : ℚ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt hm2)
        exact inv_anti₀ (mul_pos hm1 hm2) hle
      linarith

private theorem inv_sq_sum_le_two (m : ℕ) :
    finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) m ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold finSum; norm_num
  · have h := inv_sq_sum_le m hm
    have hinv : (0 : ℚ) ≤ (m : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
    linarith

private theorem inv_sq_conv_le {n : ℕ} (hn : 2 ≤ n) :
    finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) ≤
      16 * ((n : ℚ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ k < n - 1,
      (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹ ≤
      4 * ((n : ℚ) ^ 2)⁻¹ * ((((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ + (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) := by
    intro k hk
    have ha_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
    have hb_pos : (0 : ℚ) < ((n - (k + 1) : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n - (k + 1))
    have ha2 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) ^ 2 := sq_pos_of_pos ha_pos
    have hb2 : (0 : ℚ) < ((n - (k + 1) : ℕ) : ℚ) ^ 2 := sq_pos_of_pos hb_pos
    rcases le_or_gt n (2 * (n - (k + 1))) with hle | hgt
    · have hleQ : (n : ℚ) ≤ 2 * ((n - (k + 1) : ℕ) : ℚ) := by exact_mod_cast hle
      have hsq : (n : ℚ) ^ 2 ≤ 4 * ((n - (k + 1) : ℕ) : ℚ) ^ 2 := by nlinarith
      have hinv : (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹ ≤ 4 * ((n : ℚ) ^ 2)⁻¹ := by
        have h1 : (4 * ((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹ ≤ ((n : ℚ) ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hn_pos) hsq
        have h4 : (4 : ℚ) * (4 * ((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹ = (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹ := by
          field_simp
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt (inv_pos.mpr ha2))
      have hb_nn : (0 : ℚ) ≤ (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹ := le_of_lt (inv_pos.mpr hb2)
      have hn_nn : (0 : ℚ) ≤ 4 * ((n : ℚ) ^ 2)⁻¹ := by positivity
      nlinarith
    · have hle : n ≤ 2 * (k + 1) := by omega
      have hleQ : (n : ℚ) ≤ 2 * ((k + 1 : ℕ) : ℚ) := by exact_mod_cast hle
      have hsq : (n : ℚ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℚ) ^ 2 := by nlinarith
      have hinv : (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ ≤ 4 * ((n : ℚ) ^ 2)⁻¹ := by
        have h1 : (4 * ((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ ≤ ((n : ℚ) ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hn_pos) hsq
        have h4 : (4 : ℚ) * (4 * ((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ = (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ := by
          field_simp
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hinv (le_of_lt (inv_pos.mpr hb2))
      have ha_nn : (0 : ℚ) ≤ (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ := le_of_lt (inv_pos.mpr ha2)
      have hn_nn : (0 : ℚ) ≤ 4 * ((n : ℚ) ^ 2)⁻¹ := by positivity
      nlinarith
  have h1 := finSum_le hterm
  rw [← finSum_mul_left, finSum_add] at h1
  have hrev : finSum (fun k => (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) =
      finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) := by
    have hcongr : finSum (fun k => (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) =
        finSum (fun k => ((((n - 1 - 1 - k) + 1 : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) := by
      apply finSum_congr
      intro k hk
      have heq : n - (k + 1) = (n - 1 - 1 - k) + 1 := by omega
      rw [heq]
    rw [hcongr]
    exact finSum_rev (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) (n - 1)
  rw [hrev] at h1
  have h2 := inv_sq_sum_le_two (n - 1)
  have hn_nn : (0 : ℚ) ≤ 4 * ((n : ℚ) ^ 2)⁻¹ := by positivity
  calc
    finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) (n - 1)
      ≤ 4 * ((n : ℚ) ^ 2)⁻¹ * (finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) +
        finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) (n - 1)) := h1
    _ ≤ 4 * ((n : ℚ) ^ 2)⁻¹ * (2 + 2) := mul_le_mul_of_nonneg_left (add_le_add h2 h2) hn_nn
    _ = 16 * ((n : ℚ) ^ 2)⁻¹ := by ring

private def majG (β : ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else β ^ n / (16 * (n : ℚ) ^ 2)

private theorem majG_zero (β : ℚ) : majG β 0 = 0 := rfl

private theorem majG_nonneg {β : ℚ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ majG β n := by
  unfold majG
  split
  · exact le_refl 0
  · positivity

private theorem majG_mul_le {β : ℚ} (hβ : 0 ≤ β) (n : ℕ) :
    fpsMul (majG β) (majG β) n ≤ majG β n := by
  cases n with
  | zero =>
    simp [fpsMul, finSum, majG]
  | succ m =>
    cases m with
    | zero =>
      simp [fpsMul, finSum, majG]
      positivity
    | succ m =>
      let n := m + 2
      have hn : 2 ≤ n := by omega
      unfold fpsMul
      rw [finSum_split_head]
      rw [majG_zero, zero_mul, zero_add]
      have hlast : finSum (fun k => majG β (k + 1) * majG β (n - (k + 1))) n =
          finSum (fun k => majG β (k + 1) * majG β (n - (k + 1))) (n - 1) := by
        change finSum (fun k => majG β (k + 1) * majG β (n - (k + 1))) (m + 1) +
            majG β (m + 2) * majG β (n - (m + 2)) =
            finSum (fun k => majG β (k + 1) * majG β (n - (k + 1))) (m + 1)
        have hzero : n - (m + 2) = 0 := by omega
        rw [hzero, majG_zero, mul_zero, add_zero]
      rw [hlast]
      have hrew : finSum (fun k => majG β (k + 1) * majG β (n - (k + 1))) (n - 1) =
          (β ^ n / 256) *
            finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) (n - 1) := by
        rw [finSum_mul_left]
        apply finSum_congr
        intro k hk
        have hne1 : k + 1 ≠ 0 := by omega
        have hne2 : n - (k + 1) ≠ 0 := by omega
        unfold majG
        simp only [hne1, hne2, ↓reduceIte]
        have hexp : β ^ (k + 1) * β ^ (n - (k + 1)) = β ^ n := by
          rw [← pow_add]
          congr 1
          omega
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
        calc
          β ^ (k + 1) * (16⁻¹ * (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) *
              (β ^ (n - (k + 1)) * (16⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹))
            = (β ^ (k + 1) * β ^ (n - (k + 1))) * (16⁻¹ * 16⁻¹) *
                ((((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) := by ring
          _ = β ^ n * 256⁻¹ *
                ((((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) := by
              rw [hexp]; norm_num
      rw [hrew]
      have hconv := inv_sq_conv_le hn
      have hcoeff_nn : 0 ≤ β ^ n / 256 := by positivity
      calc
        β ^ n / 256 *
            finSum (fun k => (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹ * (((n - (k + 1) : ℕ) : ℚ) ^ 2)⁻¹) (n - 1)
          ≤ β ^ n / 256 * (16 * ((n : ℚ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hconv hcoeff_nn
        _ = β ^ n / (16 * (n : ℚ) ^ 2) := by ring
        _ = majG β n := by
          unfold majG
          have hne : n ≠ 0 := by omega
          simp [hne]

private theorem majG_pow_le {β : ℚ} (hβ : 0 ≤ β) :
    ∀ {j : ℕ}, 1 ≤ j → ∀ n : ℕ, fpsPow (majG β) j n ≤ majG β n := by
  intro j hj
  induction j with
  | zero => exact absurd hj (by omega)
  | succ j ih =>
    cases j with
    | zero =>
      intro n
      rw [fpsPow_one]
    | succ j =>
      intro n
      have hstep : fpsPow (majG β) (j + 2) n ≤ fpsMul (majG β) (majG β) n := by
        unfold fpsPow fpsMul
        apply finSum_le
        intro i _
        exact mul_le_mul_of_nonneg_right (ih (Nat.succ_pos j) i) (majG_nonneg hβ (n - i))
      exact le_trans hstep (majG_mul_le hβ n)

private theorem majG_shift_le {β : ℚ} (hβ : 0 < β) {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    majG β (n - i) ≤ (4 / β) ^ i * majG β n := by
  have hne1 : n - i ≠ 0 := by omega
  have hne2 : n ≠ 0 := by omega
  unfold majG
  simp only [hne1, hne2, ↓reduceIte]
  have h2pow : ((i + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ i := nat_succ_le_two_pow i
  have hnat : n ≤ (n - i) * (i + 1) := by
    have h1 : 1 ≤ n - i := by omega
    have h2 : i ≤ (n - i) * i := Nat.le_mul_of_pos_left i h1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hQ : (n : ℚ) ≤ ((n - i : ℕ) : ℚ) * (2 : ℚ) ^ i := by
    calc
      (n : ℚ) ≤ ((n - i : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      _ ≤ ((n - i : ℕ) : ℚ) * (2 : ℚ) ^ i :=
        mul_le_mul_of_nonneg_left h2pow (Nat.cast_nonneg _)
  have hsq : (n : ℚ) ^ 2 ≤ ((n - i : ℕ) : ℚ) ^ 2 * (4 : ℚ) ^ i := by
    have h4 : ((2 : ℚ) ^ i) ^ 2 = (4 : ℚ) ^ i := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc
      (n : ℚ) ^ 2 ≤ (((n - i : ℕ) : ℚ) * (2 : ℚ) ^ i) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℚ) n]
      _ = ((n - i : ℕ) : ℚ) ^ 2 * ((2 : ℚ) ^ i) ^ 2 := by rw [mul_pow]
      _ = ((n - i : ℕ) : ℚ) ^ 2 * (4 : ℚ) ^ i := by rw [h4]
  have hβpow : β ^ n = β ^ (n - i) * β ^ i := by
    rw [← pow_add]
    congr 1
    omega
  have hni_pos : (0 : ℚ) < ((n - i : ℕ) : ℚ) ^ 2 := by
    have : (0 : ℚ) < ((n - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n - i)
    exact sq_pos_of_pos this
  have hn_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact sq_pos_of_pos this
  have hβi_pos : (0 : ℚ) < β ^ i := pow_pos hβ i
  rw [div_pow, hβpow]
  have htarget : (4 : ℚ) ^ i / β ^ i * (β ^ (n - i) * β ^ i / (16 * (n : ℚ) ^ 2)) =
      β ^ (n - i) * (4 : ℚ) ^ i / (16 * (n : ℚ) ^ 2) := by
    field_simp
  rw [htarget, div_le_div_iff₀ (by positivity) (by positivity)]
  have hβni_nn : 0 ≤ β ^ (n - i) := pow_nonneg (le_of_lt hβ) (n - i)
  nlinarith

private theorem finSum_geom_aux {r : ℚ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (m : ℕ) :
    finSum (fun k => r ^ (k + 1)) m + 2 * r ^ (m + 1) ≤ 2 * r := by
  induction m with
  | zero =>
    unfold finSum
    simp
  | succ m ih =>
    unfold finSum
    have hstep : r ^ (m + 1) + 2 * r ^ (m + 2) ≤ 2 * r ^ (m + 1) := by
      have hrp : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 (m + 1)
      have hpow : r ^ (m + 2) = r ^ (m + 1) * r := pow_succ r (m + 1)
      nlinarith
    linarith

private theorem finSum_geom_le {r : ℚ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (m : ℕ) :
    finSum (fun k => r ^ (k + 1)) m ≤ 2 * r := by
  have h := finSum_geom_aux hr0 hr m
  have hp : 0 ≤ 2 * r ^ (m + 1) := by positivity
  linarith

private theorem finSum_geom2_le {r : ℚ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (m : ℕ) :
    finSum (fun k => r ^ (k + 2)) m ≤ 2 * r ^ 2 := by
  have heq : finSum (fun k => r ^ (k + 2)) m = r * finSum (fun k => r ^ (k + 1)) m := by
    rw [finSum_mul_left]
    apply finSum_congr
    intro k _
    rw [pow_succ']
  rw [heq, sq]
  calc
    r * finSum (fun k => r ^ (k + 1)) m ≤ r * (2 * r) :=
      mul_le_mul_of_nonneg_left (finSum_geom_le hr0 hr m) hr0
    _ = 2 * (r * r) := by ring

private theorem fpsPow_scale (c : ℚ) (g : FPS ℚ) :
    ∀ (j n : ℕ), fpsPow (fun k => c * g k) j n = c ^ j * fpsPow g j n := by
  intro j
  induction j with
  | zero =>
    intro n
    unfold fpsPow
    simp
  | succ j ih =>
    intro n
    unfold fpsPow fpsMul
    rw [pow_succ, finSum_mul_left]
    apply finSum_congr
    intro i _
    rw [ih i]
    ring

private theorem fpsPow_nonneg {u : FPS ℚ} (hu : ∀ k, 0 ≤ u k) :
    ∀ (j m : ℕ), 0 ≤ fpsPow u j m := by
  intro j
  induction j with
  | zero =>
    intro m
    unfold fpsPow fpsOne
    split
    · exact zero_le_one
    · exact le_refl 0
  | succ j ih =>
    intro m
    unfold fpsPow fpsMul
    exact finSum_nonneg fun i _ => mul_nonneg (ih i) (hu (m - i))

private theorem val_fpsPow_le {K : Type} [Field K] (N : ValuedFieldNorm K)
    {y : FPS K} {u : FPS ℚ} (hu : ∀ k, 0 ≤ u k) {m : ℕ}
    (hle : ∀ k ≤ m, N.val (y k) ≤ u k) :
    ∀ (j r : ℕ), r ≤ m → N.val (fpsPow y j r) ≤ fpsPow u j r := by
  intro j
  induction j with
  | zero =>
    intro r _
    unfold fpsPow fpsOne
    split
    · rw [N.val_one]
    · rw [N.val_zero]
  | succ j ih =>
    intro r hr
    unfold fpsPow fpsMul
    refine le_trans (val_finSum_le N _ _) (finSum_le fun i hi => ?_)
    rw [N.val_mul]
    exact mul_le_mul (ih i (by omega)) (hle (r - i) (by omega))
      (N.val_nonneg _) (fpsPow_nonneg hu j i)

private theorem val_fpsPow_le_ge2 {K : Type} [Field K] (N : ValuedFieldNorm K)
    {y : FPS K} {u : FPS ℚ} (hy0 : y 0 = 0) (hu : ∀ k, 0 ≤ u k)
    {n j : ℕ} (hj : 2 ≤ j) (hle : ∀ k < n, N.val (y k) ≤ u k) :
    N.val (fpsPow y j n) ≤ fpsPow u j n := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' : 1 ≤ j' := by omega
  unfold fpsPow fpsMul
  refine le_trans (val_finSum_le N _ _) (finSum_le fun i hi => ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [fpsPow_zero_of_lt hy0 hj', zero_mul, N.val_zero]
    exact mul_nonneg (fpsPow_nonneg hu j' 0) (hu (n - 0))
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
    · rw [Nat.sub_self, hy0, mul_zero, N.val_zero]
      exact mul_nonneg (fpsPow_nonneg hu j' i) (hu 0)
    · rw [N.val_mul]
      have hprev : ∀ k ≤ i, N.val (y k) ≤ u k := fun k hk => hle k (lt_of_le_of_lt hk hilt)
      exact mul_le_mul (val_fpsPow_le N hu hprev j' i (le_refl i)) (hle (n - i) (by omega))
        (N.val_nonneg _) (fpsPow_nonneg hu j' i)

private theorem solveFPS_isAnalytic (K : Type) [Field K] (N : ValuedFieldNorm K) (F : FPS2 K)
    (hF : IsAnalytic2 N F) (h01 : F 0 1 ≠ 0) :
    IsAnalytic N (solveFPS F) := by
  rcases hF with ⟨M, R0, hM, hR0, hFbound⟩
  let R : ℚ := R0 + 1
  have hR_pos : 0 < R := by linarith
  have hR_nn : 0 ≤ R := le_of_lt hR_pos
  have hF' : ∀ i j : ℕ, N.val (F i j) ≤ M * R ^ (i + j) := fun i j =>
    le_trans (hFbound i j) (mul_le_mul_of_nonneg_left (rat_pow_le_pow hR0 (by linarith) (i + j)) hM)
  let μ : ℚ := (N.val (F 0 1))⁻¹ * M
  have hμ : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr (N.val_nonneg _)) hM
  let lam : ℚ := (4 * μ * R ^ 2 + 2 * R + 1)⁻¹
  have hden_pos : 0 < 4 * μ * R ^ 2 + 2 * R + 1 := by positivity
  have hlam_pos : 0 < lam := inv_pos.mpr hden_pos
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  have hRlam_le : R * lam ≤ 1 / 2 := by
    have : 2 * R ≤ 4 * μ * R ^ 2 + 2 * R + 1 := by nlinarith [sq_nonneg R]
    rw [div_eq_mul_inv, one_mul]
    have hmul : R * lam * (4 * μ * R ^ 2 + 2 * R + 1) = R := by
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hden_pos), mul_one]
    nlinarith
  have h4μR2lam : 4 * μ * R ^ 2 * lam ≤ 1 := by
    have : 4 * μ * R ^ 2 ≤ 4 * μ * R ^ 2 + 2 * R + 1 := by linarith
    have hmul : 4 * μ * R ^ 2 * lam ≤ (4 * μ * R ^ 2 + 2 * R + 1) * lam :=
      mul_le_mul_of_nonneg_right this hlam_nn
    rwa [mul_inv_cancel₀ (ne_of_gt hden_pos)] at hmul
  let β : ℚ := 4 * R * (64 * μ / lam + 1) + 64 * μ * R ^ 2 + 8 * R + 1
  have hβ_pos : 0 < β := by positivity
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have h4Rβ_le : 4 * R / β ≤ 1 / 2 := by
    have h8R : 8 * R ≤ β := by
      have : 0 ≤ 4 * R * (64 * μ / lam + 1) + 64 * μ * R ^ 2 + 1 := by positivity
      linarith
    rw [div_le_div_iff₀ hβ_pos (by norm_num)]
    linarith
  have h16μR2β : 16 * μ * R ^ 2 / β ≤ 1 / 4 := by
    have h64 : 64 * μ * R ^ 2 ≤ β := by
      have : 0 ≤ 4 * R * (64 * μ / lam + 1) + 8 * R + 1 := by positivity
      linarith
    rw [div_le_div_iff₀ hβ_pos (by norm_num)]
    linarith
  have hβ_big : 4 * R * (64 * μ / lam + 1) ≤ β := by
    have : 0 ≤ 64 * μ * R ^ 2 + 8 * R + 1 := by positivity
    linarith
  let u : FPS ℚ := fun n => lam * majG β n
  have hu_nn : ∀ n, 0 ≤ u n := fun n => mul_nonneg hlam_nn (majG_nonneg hβ_nn n)
  have hmain : ∀ n : ℕ, N.val (solveFPS F n) ≤ u n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        rw [solveFPS_zero, N.val_zero]
        exact hu_nn 0
      | succ m =>
        let n := m + 1
        have hn_pos : 1 ≤ n := Nat.succ_pos m
        have hstep : N.val (solveFPS F n) = (N.val (F 0 1))⁻¹ * N.val (evalTail F (solveFPS F) n) := by
          rw [solveFPS_succ, N.val_mul, val_neg, val_inv N h01]
        rw [hstep]
        unfold evalTail
        have htri : N.val (finSum (fun j => F 0 (j + 2) * fpsPow (solveFPS F) (j + 2) n) (n - 1) +
            finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow (solveFPS F) j (n - (i + 1))) (n - (i + 1) + 1)) n) ≤
            finSum (fun j => M * R ^ (j + 2) * fpsPow u (j + 2) n) (n - 1) +
            finSum (fun i => finSum (fun j => M * R ^ (i + 1 + j) * fpsPow u j (n - (i + 1))) (n - (i + 1) + 1)) n := by
          refine le_trans (N.val_add_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (val_finSum_le N _ _) (finSum_le fun j _ => ?_)
            rw [N.val_mul]
            have hF0 := hF' 0 (j + 2)
            rw [Nat.zero_add] at hF0
            exact mul_le_mul hF0 (val_fpsPow_le_ge2 N (solveFPS_zero F) hu_nn (by omega) ih)
              (N.val_nonneg _) (by positivity)
          · refine le_trans (val_finSum_le N _ _) (finSum_le fun i hi => ?_)
            refine le_trans (val_finSum_le N _ _) (finSum_le fun j _ => ?_)
            rw [N.val_mul]
            have hprev : ∀ k ≤ n - (i + 1), N.val (solveFPS F k) ≤ u k :=
              fun k hk => ih k (by omega)
            exact mul_le_mul (hF' (i + 1) j) (val_fpsPow_le N hu_nn hprev j (n - (i + 1)) (le_refl _))
              (N.val_nonneg _) (by positivity)
        have hpart1 : (N.val (F 0 1))⁻¹ *
            finSum (fun j => M * R ^ (j + 2) * fpsPow u (j + 2) n) (n - 1) ≤ (1 / 2) * u n := by
          have h1 : finSum (fun j => M * R ^ (j + 2) * fpsPow u (j + 2) n) (n - 1) ≤
              M * (finSum (fun j => (R * lam) ^ (j + 2)) (n - 1) * majG β n) := by
            rw [finSum_mul_right, finSum_mul_left]
            apply finSum_le
            intro j _
            have hpow : fpsPow u (j + 2) n ≤ lam ^ (j + 2) * majG β n := by
              change fpsPow (fun k => lam * majG β k) (j + 2) n ≤ lam ^ (j + 2) * majG β n
              rw [fpsPow_scale]
              exact mul_le_mul_of_nonneg_left (majG_pow_le hβ_nn (by omega) n) (pow_nonneg hlam_nn _)
            calc
              M * R ^ (j + 2) * fpsPow u (j + 2) n
                ≤ M * R ^ (j + 2) * (lam ^ (j + 2) * majG β n) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = M * ((R * lam) ^ (j + 2) * majG β n) := by rw [mul_pow]; ring
          have hgeom := finSum_geom2_le (mul_nonneg hR_nn hlam_nn) hRlam_le (n - 1)
          have hgnn := majG_nonneg hβ_nn n
          calc
            (N.val (F 0 1))⁻¹ * finSum (fun j => M * R ^ (j + 2) * fpsPow u (j + 2) n) (n - 1)
              ≤ (N.val (F 0 1))⁻¹ * (M * (finSum (fun j => (R * lam) ^ (j + 2)) (n - 1) * majG β n)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (N.val_nonneg _))
            _ = μ * finSum (fun j => (R * lam) ^ (j + 2)) (n - 1) * majG β n := by
                dsimp only [μ]; ring
            _ ≤ μ * (2 * (R * lam) ^ 2) * majG β n :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hμ) hgnn
            _ = (1 / 2) * (4 * μ * R ^ 2 * lam) * (lam * majG β n) := by ring
            _ ≤ (1 / 2) * 1 * (lam * majG β n) := by
                apply mul_le_mul_of_nonneg_right _ (mul_nonneg hlam_nn hgnn)
                nlinarith
            _ = (1 / 2) * u n := by dsimp only [u]; ring
        have hpart2_split :
            finSum (fun i => finSum (fun j => M * R ^ (i + 1 + j) * fpsPow u j (n - (i + 1))) (n - (i + 1) + 1)) n =
            M * R ^ n +
            finSum (fun i => finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1))) n := by
          have hinner : ∀ i < n,
              finSum (fun j => M * R ^ (i + 1 + j) * fpsPow u j (n - (i + 1))) (n - (i + 1) + 1) =
              M * R ^ (i + 1) * fpsOne (n - (i + 1)) +
              finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1)) := by
            intro i _
            rw [finSum_split_head]
            rfl
          rw [finSum_congr hinner, finSum_add]
          congr 1
          have hlast : finSum (fun i => M * R ^ (i + 1) * fpsOne (n - (i + 1))) n = M * R ^ n := by
            change finSum (fun i => M * R ^ (i + 1) * fpsOne (n - (i + 1))) m +
                M * R ^ (m + 1) * fpsOne (n - (m + 1)) = M * R ^ n
            have hz : finSum (fun i => M * R ^ (i + 1) * fpsOne (n - (i + 1))) m = 0 := by
              apply finSum_zero
              intro i hi
              unfold fpsOne
              have hne : n - (i + 1) ≠ 0 := by omega
              simp [hne]
            rw [hz, zero_add]
            unfold fpsOne
            simp [n]
          exact hlast
        have hpart2a : (N.val (F 0 1))⁻¹ * (M * R ^ n) ≤ (1 / 4) * u n := by
          have h1 : (N.val (F 0 1))⁻¹ * (M * R ^ n) = μ * R ^ n := by dsimp only [μ]; ring
          rw [h1]
          have hn_ne : n ≠ 0 := by omega
          have hu_eq : u n = lam * (β ^ n / (16 * (n : ℚ) ^ 2)) := by
            dsimp only [u]; unfold majG; simp [hn_ne]
          rw [hu_eq]
          have hn_le_2n : (n : ℚ) ≤ (2 : ℚ) ^ n := by
            have := nat_succ_le_two_pow (n - 1)
            have h1 : (n - 1 + 1 : ℕ) = n := by omega
            rw [h1] at this
            calc
              (n : ℚ) ≤ (2 : ℚ) ^ (n - 1) := this
              _ ≤ (2 : ℚ) ^ n := rat_pow_mono_exp (by norm_num) (by omega)
          have hn2_le_4n : (n : ℚ) ^ 2 ≤ (4 : ℚ) ^ n := by
            have h4 : ((2 : ℚ) ^ n) ^ 2 = (4 : ℚ) ^ n := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            calc
              (n : ℚ) ^ 2 ≤ ((2 : ℚ) ^ n) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℚ) n]
              _ = (4 : ℚ) ^ n := h4
          have hβ_pow : (64 * μ / lam) * (4 * R) ^ n ≤ β ^ n := by
            have hbase : 4 * R * (64 * μ / lam + 1) ≤ β := hβ_big
            have hpow : (4 * R * (64 * μ / lam + 1)) ^ n ≤ β ^ n :=
              rat_pow_le_pow (by positivity) hbase n
            have hge1 : 1 ≤ (64 * μ / lam + 1) := by
              have : 0 ≤ 64 * μ / lam := by positivity
              linarith
            have hpow2 : (64 * μ / lam + 1) ≤ (64 * μ / lam + 1) ^ n := by
              simpa [pow_one] using rat_pow_mono_exp hge1 hn_pos
            have hmul : (64 * μ / lam) * (4 * R) ^ n ≤ (4 * R) ^ n * (64 * μ / lam + 1) ^ n := by
              have h4R_nn : 0 ≤ (4 * R) ^ n := by positivity
              nlinarith
            rw [← mul_pow] at hmul
            exact le_trans hmul hpow
          have h64 : 64 * μ * (n : ℚ) ^ 2 * R ^ n ≤ lam * β ^ n := by
            have h1 : 64 * μ * (n : ℚ) ^ 2 * R ^ n ≤ 64 * μ * (4 : ℚ) ^ n * R ^ n := by
              have hnn : 0 ≤ 64 * μ * R ^ n := by positivity
              nlinarith
            have h2 : 64 * μ * (4 : ℚ) ^ n * R ^ n = lam * ((64 * μ / lam) * (4 * R) ^ n) := by
              rw [mul_pow]; field_simp
            calc
              64 * μ * (n : ℚ) ^ 2 * R ^ n ≤ lam * ((64 * μ / lam) * (4 * R) ^ n) := by linarith
              _ ≤ lam * β ^ n := mul_le_mul_of_nonneg_left hβ_pow hlam_nn
          have hden : (0 : ℚ) < 64 * (n : ℚ) ^ 2 := by
            have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
            positivity
          rw [show (1 / 4 : ℚ) * (lam * (β ^ n / (16 * (n : ℚ) ^ 2))) =
              lam * β ^ n / (64 * (n : ℚ) ^ 2) by ring]
          rw [le_div_iff₀ hden]
          linarith
        have hpart2b : (N.val (F 0 1))⁻¹ *
            finSum (fun i => finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1))) n ≤
            (1 / 4) * u n := by
          have hinner : ∀ i < n,
              finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1)) ≤
              M * (4 * R / β) ^ (i + 1) * (2 * R * lam) * majG β n := by
            intro i hi
            rcases Nat.eq_or_lt_of_le (show i + 1 ≤ n by omega) with h_eq | hilt
            · have h0 : n - (i + 1) = 0 := by omega
              rw [h0]; unfold finSum
              have : 0 ≤ majG β n := majG_nonneg hβ_nn n
              positivity
            · have hle_j : finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1)) ≤
                  M * R ^ (i + 1) * majG β (n - (i + 1)) * finSum (fun j => (R * lam) ^ (j + 1)) (n - (i + 1)) := by
                rw [finSum_mul_left]
                apply finSum_le
                intro j _
                have hpow : fpsPow u (j + 1) (n - (i + 1)) ≤ lam ^ (j + 1) * majG β (n - (i + 1)) := by
                  change fpsPow (fun k => lam * majG β k) (j + 1) (n - (i + 1)) ≤ _
                  rw [fpsPow_scale]
                  exact mul_le_mul_of_nonneg_left (majG_pow_le hβ_nn (Nat.succ_pos j) _) (pow_nonneg hlam_nn _)
                calc
                  M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))
                    ≤ M * R ^ (i + 1 + (j + 1)) * (lam ^ (j + 1) * majG β (n - (i + 1))) :=
                      mul_le_mul_of_nonneg_left hpow (by positivity)
                  _ = M * R ^ (i + 1) * majG β (n - (i + 1)) * (R * lam) ^ (j + 1) := by
                      rw [pow_add, mul_pow]; ring
              have hgeom := finSum_geom_le (mul_nonneg hR_nn hlam_nn) hRlam_le (n - (i + 1))
              have hshift := majG_shift_le hβ_pos (Nat.succ_pos i) hilt
              have hgnn := majG_nonneg hβ_nn (n - (i + 1))
              calc
                finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1))
                  ≤ M * R ^ (i + 1) * majG β (n - (i + 1)) * (2 * (R * lam)) :=
                    le_trans hle_j (mul_le_mul_of_nonneg_left hgeom (by positivity))
                _ ≤ M * R ^ (i + 1) * ((4 / β) ^ (i + 1) * majG β n) * (2 * (R * lam)) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_left hshift (by positivity)
                _ = M * (4 * R / β) ^ (i + 1) * (2 * R * lam) * majG β n := by
                    have hmul : R ^ (i + 1) * (4 / β) ^ (i + 1) = (4 * R / β) ^ (i + 1) := by
                      rw [← mul_pow]; congr 1; ring
                    calc
                      M * R ^ (i + 1) * ((4 / β) ^ (i + 1) * majG β n) * (2 * (R * lam))
                        = M * (R ^ (i + 1) * (4 / β) ^ (i + 1)) * (2 * R * lam) * majG β n := by ring
                      _ = M * (4 * R / β) ^ (i + 1) * (2 * R * lam) * majG β n := by rw [hmul]
          have hsum_i : finSum (fun i => finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1))) n ≤
              M * (2 * R * lam) * majG β n * finSum (fun i => (4 * R / β) ^ (i + 1)) n := by
            rw [finSum_mul_left]
            refine le_trans (finSum_le hinner) (finSum_le fun i _ => ?_)
            exact le_of_eq (by ring)
          have hgeom_i := finSum_geom_le (by positivity) h4Rβ_le n
          have hgnn := majG_nonneg hβ_nn n
          calc
            (N.val (F 0 1))⁻¹ *
                finSum (fun i => finSum (fun j => M * R ^ (i + 1 + (j + 1)) * fpsPow u (j + 1) (n - (i + 1))) (n - (i + 1))) n
              ≤ (N.val (F 0 1))⁻¹ * (M * (2 * R * lam) * majG β n * (2 * (4 * R / β))) := by
                apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (N.val_nonneg _))
                exact le_trans hsum_i (mul_le_mul_of_nonneg_left hgeom_i (by positivity))
            _ = (16 * μ * R ^ 2 / β) * (lam * majG β n) := by dsimp only [μ]; ring
            _ ≤ (1 / 4) * (lam * majG β n) :=
                mul_le_mul_of_nonneg_right h16μR2β (mul_nonneg hlam_nn hgnn)
            _ = (1 / 4) * u n := rfl
        have htotal : (N.val (F 0 1))⁻¹ *
            N.val (finSum (fun j => F 0 (j + 2) * fpsPow (solveFPS F) (j + 2) n) (n - 1) +
              finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow (solveFPS F) j (n - (i + 1))) (n - (i + 1) + 1)) n) ≤
            (1 / 2) * u n + ((1 / 4) * u n + (1 / 4) * u n) := by
          have hm := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (N.val_nonneg (F 0 1)))
          rw [mul_add, hpart2_split, mul_add] at hm
          exact le_trans hm (add_le_add hpart1 (add_le_add hpart2a hpart2b))
        linarith
  refine ⟨lam, β, hlam_nn, hβ_nn, fun n => le_trans (hmain n) ?_⟩
  dsimp only [u]
  apply mul_le_mul_of_nonneg_left _ hlam_nn
  unfold majG
  split
  · next h0 => rw [h0, pow_zero]; exact zero_le_one
  · next hne =>
    have hge1 : (1 : ℚ) ≤ 16 * (n : ℚ) ^ 2 := by
      have h1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
      nlinarith
    exact div_le_self (pow_nonneg hβ_nn n) hge1

private theorem artin_analytic_approximation (K : Type) [Field K] (N : ValuedFieldNorm K) (F : FPS2 K)
    (hF : IsAnalytic2 N F) (h00 : F 0 0 = 0) (h01 : F 0 1 ≠ 0) :
    ∃ y : FPS K,
      IsAnalytic N y ∧ y 0 = 0 ∧ (∀ n : ℕ, evalFPS2 F y n = 0) ∧
      ∀ (c : ℕ) (y0 : FPS K),
        y0 0 = 0 → (∀ n : ℕ, n < c → evalFPS2 F y0 n = 0) → fpsCong c y y0 :=
  ⟨solveFPS F,
   solveFPS_isAnalytic K N F hF h01,
   solveFPS_zero F,
   solveFPS_is_sol F h00 h01,
   solveFPS_cong F h01⟩

/-! ### 5. Ultrametric sharpening (`|y_n| ≤ R^{3n - 2}`) -/

private theorem val_fpsPow_ultra {K : Type} [Field K] (N : ValuedFieldNorm K)
    (hU : ∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b))
    {R : ℚ} (hR : 1 ≤ R) {y : FPS K} (hy0 : y 0 = 0) {n : ℕ}
    (ih : ∀ k, 1 ≤ k → k < n → N.val (y k) ≤ R ^ (3 * k - 2)) :
    ∀ (j m : ℕ), 1 ≤ j → (m < n ∨ (m = n ∧ 2 ≤ j)) →
      N.val (fpsPow y j m) ≤ R ^ (3 * m - 2 * j) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  intro j
  induction j with
  | zero =>
    intro _ hj; exact absurd hj (by omega)
  | succ j ihj =>
    intro m _ hm
    cases j with
    | zero =>
      rw [fpsPow_one]
      have hmlt : m < n := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [hy0, N.val_zero]; exact pow_nonneg hR0 _
      · exact ih m hmpos hmlt
    | succ j =>
      rcases Nat.lt_or_ge m (j + 2) with hlt | hge
      · rw [fpsPow_zero_of_lt hy0 hlt, N.val_zero]
        exact pow_nonneg hR0 _
      · unfold fpsPow fpsMul
        apply val_finSum_le_ultra N hU (pow_nonneg hR0 _)
        intro i hi
        rcases Nat.lt_or_ge i (j + 1) with hilt | hige
        · rw [fpsPow_zero_of_lt hy0 hilt, zero_mul, N.val_zero]
          exact pow_nonneg hR0 _
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | him
          · rw [Nat.sub_self, hy0, mul_zero, N.val_zero]
            exact pow_nonneg hR0 _
          · rw [N.val_mul]
            have hi_lt : i < n := by omega
            have hmi_pos : 1 ≤ m - i := by omega
            have hmi_lt : m - i < n := by omega
            have h1 := ihj i (Nat.succ_pos j) (Or.inl hi_lt)
            have h2 := ih (m - i) hmi_pos hmi_lt
            have hprod : N.val (fpsPow y (j + 1) i) * N.val (y (m - i)) ≤
                R ^ (3 * i - 2 * (j + 1)) * R ^ (3 * (m - i) - 2) :=
              mul_le_mul h1 h2 (N.val_nonneg _) (pow_nonneg hR0 _)
            rw [← pow_add] at hprod
            have hexp : (3 * i - 2 * (j + 1)) + (3 * (m - i) - 2) = 3 * m - 2 * (j + 2) := by omega
            rwa [hexp] at hprod

private theorem ultrametric_sharpening (K : Type) [Field K] (N : ValuedFieldNorm K)
    (F : FPS2 K) (R : ℚ)
    (hU : ∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b))
    (hR : 1 ≤ R)
    (hF : ∀ i j : ℕ, N.val (F i j) ≤ R ^ (i + j))
    (_h00 : F 0 0 = 0) (h01 : N.val (F 0 1) = 1)
    (y : FPS K) (hy0 : y 0 = 0) (hysol : ∀ n : ℕ, evalFPS2 F y n = 0) :
    ∀ n : ℕ, 1 ≤ n → N.val (y n) ≤ R ^ (3 * n - 2) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hsplit := evalFPS2_split F y hn
    rw [hysol n] at hsplit
    have hyn : F 0 1 * y n = -evalTail F y n :=
      eq_neg_of_add_eq_zero_left hsplit.symm
    have hval_eq : N.val (y n) = N.val (evalTail F y n) := by
      have h1 := congrArg N.val hyn
      rw [N.val_mul, h01, one_mul, val_neg] at h1
      exact h1
    rw [hval_eq]
    unfold evalTail
    have hB : 0 ≤ R ^ (3 * n - 2) := pow_nonneg hR0 _
    refine le_trans (hU _ _) (max_le ?_ ?_)
    · apply val_finSum_le_ultra N hU hB
      intro j _
      rcases Nat.lt_or_ge n (j + 2) with hlt | hge
      · rw [fpsPow_zero_of_lt hy0 hlt, mul_zero, N.val_zero]
        exact hB
      · rw [N.val_mul]
        have h1 := hF 0 (j + 2)
        rw [Nat.zero_add] at h1
        have h2 := val_fpsPow_ultra N hU hR hy0 (fun k hk1 hk2 => ih k hk2 hk1) (j + 2) n (by omega) (Or.inr ⟨rfl, by omega⟩)
        have hprod := mul_le_mul h1 h2 (N.val_nonneg _) (pow_nonneg hR0 _)
        rw [← pow_add] at hprod
        exact le_trans hprod (rat_pow_mono_exp hR (by omega))
    · apply val_finSum_le_ultra N hU hB
      intro i hi
      apply val_finSum_le_ultra N hU hB
      intro j _
      cases j with
      | zero =>
        rcases Nat.eq_or_lt_of_le (show i + 1 ≤ n by omega) with h_eq | hilt
        · have h0 : n - (i + 1) = 0 := by omega
          rw [h0]
          unfold fpsPow fpsOne
          simp only [↓reduceIte, mul_one]
          have h1 := hF (i + 1) 0
          rw [Nat.add_zero] at h1
          exact le_trans h1 (rat_pow_mono_exp hR (by omega))
        · unfold fpsPow fpsOne
          have hne : n - (i + 1) ≠ 0 := by omega
          simp only [hne, ↓reduceIte, mul_zero, N.val_zero]
          exact hB
      | succ j =>
        rcases Nat.lt_or_ge (n - (i + 1)) (j + 1) with hlt | hge
        · rw [fpsPow_zero_of_lt hy0 hlt, mul_zero, N.val_zero]
          exact hB
        · rw [N.val_mul]
          have h1 := hF (i + 1) (j + 1)
          have h2 := val_fpsPow_ultra N hU hR hy0 (fun k hk1 hk2 => ih k hk2 hk1) (j + 1) (n - (i + 1))
            (Nat.succ_pos j) (Or.inl (by omega))
          have hprod := mul_le_mul h1 h2 (N.val_nonneg _) (pow_nonneg hR0 _)
          rw [← pow_add] at hprod
          exact le_trans hprod (rat_pow_mono_exp hR (by omega))

end OMA.P_mo_41918

theorem OMA.solution : type_of% @OMA.S_mo_41918.main :=
  ⟨OMA.P_mo_41918.analytic_add_mul,
   OMA.P_mo_41918.formal_implicit_function,
   OMA.P_mo_41918.artin_analytic_approximation,
   OMA.P_mo_41918.ultrametric_sharpening⟩
