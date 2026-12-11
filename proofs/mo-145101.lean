import OMAStatements.S_mo_145101

namespace OMA.P_mo_145101

open OMA.S_mo_145101
open LaurentPolynomial

/-! ### Section 1: Laurent Polynomial, Quantum Integer, and Abstract Cubic Serre Identities -/

private lemma T_mul_T (a b : ℤ) :
    (T a : LaurentPolynomial ℚ) * T b = T (a + b) :=
  (LaurentPolynomial.T_add a b).symm

private lemma T_sub_ne_zero : (T 1 - T (-1) : LaurentPolynomial ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : LaurentPolynomial ℚ => p.coeff 1) h
  simp [AddMonoidAlgebra.coeff_sub] at h1

private lemma T_injective {a b : ℤ} (h : (T a : LaurentPolynomial ℚ) = T b) : a = b := by
  have hc := congrArg (fun p : LaurentPolynomial ℚ => p.coeff a) h
  simp only [LaurentPolynomial.T_apply, ↓reduceIte] at hc
  by_contra hne
  have hne' : b ≠ a := Ne.symm hne
  simp only [hne', ↓reduceIte] at hc
  exact one_ne_zero hc

private lemma qInt_zero : qInt 0 = 0 := by
  simp [qInt]

private lemma qInt_succ (m : ℕ) :
    qInt (m + 1) = (T 1 : LaurentPolynomial ℚ) * qInt m + T (-(m : ℤ)) := by
  unfold qInt
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [T_mul_T]
    congr 1
    simp only [Fin.val_castSucc]
    push_cast
    ring
  · congr 1
    push_cast
    ring

private lemma qInt_mul_sub (m : ℕ) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) * qInt m = T (m : ℤ) - T (-(m : ℤ)) := by
  induction m with
  | zero => simp [qInt_zero]
  | succ m ih =>
    rw [qInt_succ]
    have h1 : (T 1 - T (-1) : LaurentPolynomial ℚ) * (T 1 * qInt m + T (-(m : ℤ))) =
        T 1 * ((T 1 - T (-1) : LaurentPolynomial ℚ) * qInt m) +
        (T 1 * T (-(m : ℤ)) - T (-1) * T (-(m : ℤ))) := by ring
    rw [h1, ih]
    have h2 : (T 1 : LaurentPolynomial ℚ) * (T (m : ℤ) - T (-(m : ℤ))) =
        T (1 + (m : ℤ)) - T (1 + -(m : ℤ)) := by
      rw [mul_sub, T_mul_T, T_mul_T]
    rw [h2, T_mul_T, T_mul_T]
    have ha : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hb : (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [ha, hb]
    ring

private lemma qInt_commutator_id (n k : ℕ) (hk : k ≤ n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) *
      (qInt (k + 1) * qInt (n - k) - qInt (n - k + 1) * qInt k) =
    T ((n : ℤ) - 2 * (k : ℤ)) - T (2 * (k : ℤ) - (n : ℤ)) := by
  apply mul_left_cancel₀ T_sub_ne_zero
  have hlhs :
      (T 1 - T (-1) : LaurentPolynomial ℚ) *
        ((T 1 - T (-1) : LaurentPolynomial ℚ) *
          (qInt (k + 1) * qInt (n - k) - qInt (n - k + 1) * qInt k)) =
      ((T 1 - T (-1) : LaurentPolynomial ℚ) * qInt (k + 1)) *
        ((T 1 - T (-1) : LaurentPolynomial ℚ) * qInt (n - k)) -
      ((T 1 - T (-1) : LaurentPolynomial ℚ) * qInt (n - k + 1)) *
        ((T 1 - T (-1) : LaurentPolynomial ℚ) * qInt k) := by ring
  rw [hlhs, qInt_mul_sub, qInt_mul_sub, qInt_mul_sub, qInt_mul_sub]
  have h1 : ∀ a b c d : ℤ,
      ((T a : LaurentPolynomial ℚ) - T b) * (T c - T d) =
        T (a + c) - T (a + d) - T (b + c) + T (b + d) := fun a b c d => by
    calc
      ((T a : LaurentPolynomial ℚ) - T b) * (T c - T d)
          = (T a : LaurentPolynomial ℚ) * T c - (T a : LaurentPolynomial ℚ) * T d -
            (T b : LaurentPolynomial ℚ) * T c + (T b : LaurentPolynomial ℚ) * T d := by ring
      _ = T (a + c) - T (a + d) - T (b + c) + T (b + d) := by
            rw [T_mul_T, T_mul_T, T_mul_T, T_mul_T]
  rw [h1, h1, h1]
  have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hk
  have e1 : ((k + 1 : ℕ) : ℤ) + ((n - k : ℕ) : ℤ) = ((n - k + 1 : ℕ) : ℤ) + (k : ℤ) := by
    push_cast [hnk]; ring
  have e2 : -((k + 1 : ℕ) : ℤ) + -((n - k : ℕ) : ℤ) = -((n - k + 1 : ℕ) : ℤ) + -(k : ℤ) := by
    push_cast [hnk]; ring
  have e3 : ((k + 1 : ℕ) : ℤ) + -((n - k : ℕ) : ℤ) = 1 + (2 * (k : ℤ) - (n : ℤ)) := by
    push_cast [hnk]; ring
  have e4 : -((k + 1 : ℕ) : ℤ) + ((n - k : ℕ) : ℤ) = -1 + ((n : ℤ) - 2 * (k : ℤ)) := by
    push_cast [hnk]; ring
  have e5 : ((n - k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1 + ((n : ℤ) - 2 * (k : ℤ)) := by
    push_cast [hnk]; ring
  have e6 : -((n - k + 1 : ℕ) : ℤ) + (k : ℤ) = -1 + (2 * (k : ℤ) - (n : ℤ)) := by
    push_cast [hnk]; ring
  rw [e1, e2, e3, e4, e5, e6]
  ring

private lemma qInt_three : qInt 3 = (T 2 : LaurentPolynomial ℚ) + 1 + T (-2) := by
  rw [qInt_succ, qInt_succ, qInt_succ, qInt_zero]
  simp only [mul_zero, zero_add, Nat.cast_zero, neg_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [mul_add, T_mul_T, T_mul_T, T_mul_T]
  have h0 : (T 0 : LaurentPolynomial ℚ) = 1 := LaurentPolynomial.T_zero
  norm_num [h0]

/-- Abstract cubic quantum Serre identity for any `ℚ[q, q⁻¹]`-linear operators `e, f, t, tinv`
on a torsion-free `ℚ[q, q⁻¹]`-module satisfying `t e = q² e t`, `t⁻¹ e = q⁻² e t⁻¹`, and
`(q - q⁻¹)(e f - f e) = t - t⁻¹`. -/
private lemma abstract_cubic_serre {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℚ) M]
    (hsmul_inj : ∀ x : M, (T 1 - T (-1) : LaurentPolynomial ℚ) • x = 0 → x = 0)
    (e f t tinv : M → M)
    (he_sub : ∀ x y, e (x - y) = e x - e y)
    (he_smul : ∀ (c : LaurentPolynomial ℚ) x, e (c • x) = c • e x)
    (ht_e : ∀ x, t (e x) = (T 2 : LaurentPolynomial ℚ) • e (t x))
    (htinv_e : ∀ x, tinv (e x) = (T (-2) : LaurentPolynomial ℚ) • e (tinv x))
    (hcomm : ∀ x, (T 1 - T (-1) : LaurentPolynomial ℚ) • (e (f x) - f (e x)) = t x - tinv x)
    (v : M) :
    e (e (e (f v))) - qInt 3 • e (e (f (e v))) +
      qInt 3 • e (f (e (e v))) - f (e (e (e v))) = 0 := by
  apply hsmul_inj
  set c : LaurentPolynomial ℚ := T 1 - T (-1)
  set a : LaurentPolynomial ℚ := T 2 + T (-2)
  have hgroup :
      e (e (e (f v))) - qInt 3 • e (e (f (e v))) +
        qInt 3 • e (f (e (e v))) - f (e (e (e v))) =
      e (e (e (f v) - f (e v))) - a • e (e (f (e v)) - f (e (e v))) +
        (e (f (e (e v))) - f (e (e (e v)))) := by
    rw [qInt_three]
    have hq3 : (T 2 + 1 + T (-2) : LaurentPolynomial ℚ) = 1 + a := by
      simp only [a]; ring
    rw [hq3, he_sub, he_sub, he_sub, add_smul (1 : LaurentPolynomial ℚ) a, add_smul (1 : LaurentPolynomial ℚ) a, one_smul, one_smul, smul_sub]
    abel
  rw [hgroup, smul_add, smul_sub, ← he_smul, ← he_smul, smul_comm c a, ← he_smul]
  rw [hcomm v, hcomm (e v), hcomm (e (e v))]
  rw [ht_e v, htinv_e v, ht_e (e v), htinv_e (e v), ht_e v, htinv_e v]
  rw [he_sub, he_sub, he_sub, he_smul, he_smul]
  have h1 : (T 2 : LaurentPolynomial ℚ) * T 2 = T 4 := by rw [T_mul_T]; norm_num
  have h2 : (T (-2) : LaurentPolynomial ℚ) * T (-2) = T (-4) := by rw [T_mul_T]; norm_num
  have h3 : (T 2 : LaurentPolynomial ℚ) * T (-2) = 1 := by rw [T_mul_T]; simp
  have h4 : (T (-2) : LaurentPolynomial ℚ) * T 2 = 1 := by rw [T_mul_T]; simp
  have hcoeff1 : (1 : LaurentPolynomial ℚ) - a * T 2 + T 2 * T 2 = 0 := by
    simp only [a]
    calc
      (1 : LaurentPolynomial ℚ) - (T 2 + T (-2)) * T 2 + T 2 * T 2
          = 1 - (T (-2) : LaurentPolynomial ℚ) * T 2 := by ring
      _ = 1 - 1 := by rw [h4]
      _ = 0 := sub_self 1
  have hcoeff2 : (-1 : LaurentPolynomial ℚ) + a * T (-2) - T (-2) * T (-2) = 0 := by
    simp only [a]
    calc
      (-1 : LaurentPolynomial ℚ) + (T 2 + T (-2)) * T (-2) - T (-2) * T (-2)
          = -1 + (T 2 : LaurentPolynomial ℚ) * T (-2) := by ring
      _ = -1 + 1 := by rw [h3]
      _ = 0 := neg_add_cancel 1
  set x := e (e (t v))
  set y := e (e (tinv v))
  have hre :
      (x - y) - a • ((T 2 : LaurentPolynomial ℚ) • x - (T (-2) : LaurentPolynomial ℚ) • y) +
        ((T 2 : LaurentPolynomial ℚ) • ((T 2 : LaurentPolynomial ℚ) • x) -
          (T (-2) : LaurentPolynomial ℚ) • ((T (-2) : LaurentPolynomial ℚ) • y)) =
      ((1 : LaurentPolynomial ℚ) - a * T 2 + T 2 * T 2) • x +
      ((-1 : LaurentPolynomial ℚ) + a * T (-2) - T (-2) * T (-2)) • y := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
        add_smul, sub_smul, one_smul, sub_smul, add_smul, neg_smul, one_smul]
    abel
  rw [hre, hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero]

/-! ### Section 2: Part 1 (`V_{x=1}` is a `U'_q(\widehat{\mathfrak{sl}}_2)`-module) -/

private lemma eval_smul_inj (n : ℕ) (v : EvalMod n)
    (h : (T 1 - T (-1) : LaurentPolynomial ℚ) • v = 0) : v = 0 := by
  funext k
  have hk := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  exact (mul_eq_zero.mp hk).resolve_left T_sub_ne_zero

private lemma evalT0_evalT1 (n : ℕ) (v : EvalMod n) : evalT0 n (evalT1 n v) = v := by
  funext k
  simp only [evalT0, evalT1, ← mul_assoc, T_mul_T]
  have hz : 2 * (k.val : ℤ) - (n : ℤ) + ((n : ℤ) - 2 * (k.val : ℤ)) = 0 := by ring
  rw [hz, LaurentPolynomial.T_zero, one_mul]

private lemma evalT1_evalT0 (n : ℕ) (v : EvalMod n) : evalT1 n (evalT0 n v) = v := by
  funext k
  simp only [evalT0, evalT1, ← mul_assoc, T_mul_T]
  have hz : (n : ℤ) - 2 * (k.val : ℤ) + (2 * (k.val : ℤ) - (n : ℤ)) = 0 := by ring
  rw [hz, LaurentPolynomial.T_zero, one_mul]

private lemma evalT1_evalE1 (n : ℕ) (v : EvalMod n) :
    evalT1 n (evalE1 n v) = (T 2 : LaurentPolynomial ℚ) • evalE1 n (evalT1 n v) := by
  funext k
  simp only [evalT1, evalE1, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have he : (n : ℤ) - 2 * (k.val : ℤ) = 2 + ((n : ℤ) - 2 * ((k.val + 1 : ℕ) : ℤ)) := by
      push_cast; ring
    calc
      (T ((n : ℤ) - 2 * (k.val : ℤ)) : LaurentPolynomial ℚ) * (qInt (n - k.val) * v ⟨k.val + 1, h⟩)
          = ((T 2 : LaurentPolynomial ℚ) * T ((n : ℤ) - 2 * ((k.val + 1 : ℕ) : ℤ))) *
              (qInt (n - k.val) * v ⟨k.val + 1, h⟩) := by rw [T_mul_T, ← he]
      _ = (T 2 : LaurentPolynomial ℚ) * (qInt (n - k.val) *
            (T ((n : ℤ) - 2 * ((k.val + 1 : ℕ) : ℤ)) * v ⟨k.val + 1, h⟩)) := by ring
  · simp

private lemma evalT1_evalF1 (n : ℕ) (v : EvalMod n) :
    evalT1 n (evalF1 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF1 n (evalT1 n v) := by
  funext k
  simp only [evalT1, evalF1, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hsub : ((k.val - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1 := Nat.cast_sub h
    have he : (n : ℤ) - 2 * (k.val : ℤ) = -2 + ((n : ℤ) - 2 * ((k.val - 1 : ℕ) : ℤ)) := by
      rw [hsub]; ring
    calc
      (T ((n : ℤ) - 2 * (k.val : ℤ)) : LaurentPolynomial ℚ) * (qInt k.val * v _)
          = ((T (-2) : LaurentPolynomial ℚ) * T ((n : ℤ) - 2 * ((k.val - 1 : ℕ) : ℤ))) *
              (qInt k.val * v _) := by rw [T_mul_T, ← he]
      _ = (T (-2) : LaurentPolynomial ℚ) * (qInt k.val *
            (T ((n : ℤ) - 2 * ((k.val - 1 : ℕ) : ℤ)) * v _)) := by ring
  · simp

private lemma evalT0_evalE0 (n : ℕ) (v : EvalMod n) :
    evalT0 n (evalE0 n v) = (T 2 : LaurentPolynomial ℚ) • evalE0 n (evalT0 n v) := by
  unfold evalE0
  have h := congrArg (evalT0 n) (evalT1_evalF1 n (evalT0 n v))
  rw [evalT0_evalT1, evalT1_evalT0] at h
  have hlin : ∀ (c : LaurentPolynomial ℚ) (w : EvalMod n),
      evalT0 n (c • w) = c • evalT0 n w := fun c w => by
    funext k; simp only [evalT0, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin] at h
  have h2 := congrArg (fun w : EvalMod n => (T 2 : LaurentPolynomial ℚ) • w) h
  rw [smul_smul, T_mul_T] at h2
  simp only [add_neg_cancel, LaurentPolynomial.T_zero, one_smul] at h2
  exact h2.symm

private lemma evalT0_evalF0 (n : ℕ) (v : EvalMod n) :
    evalT0 n (evalF0 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF0 n (evalT0 n v) := by
  unfold evalF0
  have h := congrArg (evalT0 n) (evalT1_evalE1 n (evalT0 n v))
  rw [evalT0_evalT1, evalT1_evalT0] at h
  have hlin : ∀ (c : LaurentPolynomial ℚ) (w : EvalMod n),
      evalT0 n (c • w) = c • evalT0 n w := fun c w => by
    funext k; simp only [evalT0, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin] at h
  have h2 := congrArg (fun w : EvalMod n => (T (-2) : LaurentPolynomial ℚ) • w) h
  rw [smul_smul, T_mul_T] at h2
  simp only [neg_add_cancel, LaurentPolynomial.T_zero, one_smul] at h2
  exact h2.symm

private lemma eval_comm_1 (n : ℕ) (v : EvalMod n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) =
      evalT1 n v - evalT0 n v := by
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, evalE1, evalF1, evalT1, evalT0]
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hterm1 :
      (if h : k.val + 1 < n + 1 then
          qInt (n - k.val) *
            (if 0 < k.val + 1 then qInt (k.val + 1) * v ⟨k.val + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (k.val + 1) 1) h⟩ else 0)
        else 0) =
      qInt (k.val + 1) * qInt (n - k.val) * v k := by
    by_cases h : k.val + 1 < n + 1
    · simp only [h, ↓reduceDIte, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      ring
    · simp only [h, ↓reduceDIte]
      have hkn : k.val = n := by omega
      simp only [hkn, Nat.sub_self, qInt_zero, mul_zero, zero_mul]
  have hterm2 :
      (if 0 < k.val then
          qInt k.val *
            (if h' : k.val - 1 + 1 < n + 1 then
                qInt (n - (k.val - 1)) * v ⟨k.val - 1 + 1, h'⟩
              else 0)
        else 0) =
      qInt (n - k.val + 1) * qInt k.val * v k := by
    by_cases h : 0 < k.val
    · have h' : k.val - 1 + 1 < n + 1 := by omega
      have hsub : n - (k.val - 1) = n - k.val + 1 := by omega
      have hfin : (⟨k.val - 1 + 1, h'⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      simp only [h, ↓reduceIte, h', ↓reduceDIte, hsub, hfin]
      ring
    · simp only [h, ↓reduceIte]
      have hk0 : k.val = 0 := by omega
      simp only [hk0, qInt_zero, mul_zero, zero_mul]
  rw [hterm1, hterm2]
  calc
    (T 1 - T (-1) : LaurentPolynomial ℚ) *
        (qInt (k.val + 1) * qInt (n - k.val) * v k - qInt (n - k.val + 1) * qInt k.val * v k)
        = ((T 1 - T (-1) : LaurentPolynomial ℚ) *
            (qInt (k.val + 1) * qInt (n - k.val) - qInt (n - k.val + 1) * qInt k.val)) * v k := by
          ring
    _ = (T ((n : ℤ) - 2 * (k.val : ℤ)) - T (2 * (k.val : ℤ) - (n : ℤ))) * v k := by
          rw [qInt_commutator_id n k.val hk]
    _ = T ((n : ℤ) - 2 * (k.val : ℤ)) * v k - T (2 * (k.val : ℤ) - (n : ℤ)) * v k := by ring

private lemma evalE1_sub (n : ℕ) (x y : EvalMod n) :
    evalE1 n (x - y) = evalE1 n x - evalE1 n y := by
  funext k; simp only [evalE1, Pi.sub_apply]; split_ifs <;> ring

private lemma evalE1_smul (n : ℕ) (c : LaurentPolynomial ℚ) (x : EvalMod n) :
    evalE1 n (c • x) = c • evalE1 n x := by
  funext k; simp only [evalE1, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma evalF1_sub (n : ℕ) (x y : EvalMod n) :
    evalF1 n (x - y) = evalF1 n x - evalF1 n y := by
  funext k; simp only [evalF1, Pi.sub_apply]; split_ifs <;> ring

private lemma evalF1_smul (n : ℕ) (c : LaurentPolynomial ℚ) (x : EvalMod n) :
    evalF1 n (c • x) = c • evalF1 n x := by
  funext k; simp only [evalF1, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma eval_part1 (n : ℕ) (v : EvalMod n) :
    evalT0 n (evalT1 n v) = v ∧
    evalT1 n (evalT0 n v) = v ∧
    evalT1 n (evalE1 n v) = (T 2 : LaurentPolynomial ℚ) • evalE1 n (evalT1 n v) ∧
    evalT1 n (evalF1 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF1 n (evalT1 n v) ∧
    evalT0 n (evalE0 n v) = (T 2 : LaurentPolynomial ℚ) • evalE0 n (evalT0 n v) ∧
    evalT0 n (evalF0 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF0 n (evalT0 n v) ∧
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) =
      evalT1 n v - evalT0 n v ∧
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v)) =
      evalT0 n v - evalT1 n v ∧
    evalE0 n (evalF1 n v) = evalF1 n (evalE0 n v) ∧
    evalE1 n (evalF0 n v) = evalF0 n (evalE1 n v) ∧
    evalE1 n (evalE1 n (evalE1 n (evalE0 n v)))
      - qInt 3 • evalE1 n (evalE1 n (evalE0 n (evalE1 n v)))
      + qInt 3 • evalE1 n (evalE0 n (evalE1 n (evalE1 n v)))
      - evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) = 0 ∧
    evalE0 n (evalE0 n (evalE0 n (evalE1 n v)))
      - qInt 3 • evalE0 n (evalE0 n (evalE1 n (evalE0 n v)))
      + qInt 3 • evalE0 n (evalE1 n (evalE0 n (evalE0 n v)))
      - evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) = 0 := by
  have hcomm0 :
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v)) =
        evalT0 n v - evalT1 n v := by
    unfold evalE0 evalF0
    have h := congrArg (fun w : EvalMod n => -w) (eval_comm_1 n v)
    rw [← smul_neg, neg_sub, neg_sub] at h
    exact h
  refine ⟨evalT0_evalT1 n v, evalT1_evalT0 n v, evalT1_evalE1 n v, evalT1_evalF1 n v,
    evalT0_evalE0 n v, evalT0_evalF0 n v, eval_comm_1 n v, hcomm0, rfl, rfl, ?_, ?_⟩
  · exact abstract_cubic_serre (eval_smul_inj n) (evalE1 n) (evalE0 n) (evalT1 n) (evalT0 n)
      (evalE1_sub n) (evalE1_smul n)
      (evalT1_evalE1 n) (evalT0_evalF0 n) (eval_comm_1 n) v
  · refine abstract_cubic_serre (eval_smul_inj n) (evalE0 n) (evalE1 n) (evalT0 n) (evalT1 n)
      (evalF1_sub n) (evalF1_smul n)
      (evalT0_evalE0 n) (evalT1_evalF1 n) (fun x => ?_) v
    unfold evalE0
    have h := congrArg (fun w : EvalMod n => -w) (eval_comm_1 n x)
    rw [← smul_neg, neg_sub, neg_sub] at h
    exact h

/-! ### Section 3: Part 2 (Crystal Basis `(L, B)` and Crystal Graph of `V_{x=1}`) -/

private lemma isRegularAtZero_zero : IsRegularAtZero 0 := fun _ _ => by simp

private lemma isRegularAtZero_one : IsRegularAtZero 1 := fun k hk => by
  have h1 : (1 : LaurentPolynomial ℚ) = T 0 := LaurentPolynomial.T_zero.symm
  rw [h1, LaurentPolynomial.T_apply]
  have hne : (0 : ℤ) ≠ k := by omega
  simp [hne]

private lemma isRegularAtZero_add {p q : LaurentPolynomial ℚ}
    (hp : IsRegularAtZero p) (hq : IsRegularAtZero q) : IsRegularAtZero (p + q) :=
  fun k hk => by simp [AddMonoidAlgebra.coeff_add, hp k hk, hq k hk]

private lemma evalZero_zero : evalZero 0 = 0 := by simp [evalZero]

private lemma evalZero_one : evalZero 1 = 1 := by
  have h1 : (1 : LaurentPolynomial ℚ) = T 0 := LaurentPolynomial.T_zero.symm
  rw [evalZero, h1, LaurentPolynomial.T_apply]
  simp

private lemma eval_part2 (n : ℕ) :
    (∀ v : EvalMod n, InEvalLattice n v →
      InEvalLattice n (evalKashiwaraE1 n v) ∧
      InEvalLattice n (evalKashiwaraF1 n v) ∧
      InEvalLattice n (evalKashiwaraE0 n v) ∧
      InEvalLattice n (evalKashiwaraF0 n v)) ∧
    (∀ k : Fin (n + 1),
      InEvalLattice n (evalBasis n k) ∧
      evalModQ n (evalBasis n k) = evalCrystalBasis n k ∧
      evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
        (evalCrystalE n true k).elim 0 (evalCrystalBasis n) ∧
      evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
        (evalCrystalF n true k).elim 0 (evalCrystalBasis n) ∧
      evalModQ n (evalKashiwaraE0 n (evalBasis n k)) =
        (evalCrystalE n false k).elim 0 (evalCrystalBasis n) ∧
      evalModQ n (evalKashiwaraF0 n (evalBasis n k)) =
        (evalCrystalF n false k).elim 0 (evalCrystalBasis n)) ∧
    (∀ (i : Bool) (b b' : Fin (n + 1)),
      evalCrystalF n i b = some b' ↔ evalCrystalE n i b' = some b) ∧
    (∀ (b b' : Fin (n + 1)),
      evalCrystalF n false b = some b' ↔ evalCrystalF n true b' = some b) ∧
    (∀ (i : Bool) (b : Fin (n + 1)),
      (evalPhi n i b : ℤ) - (evalEps n i b : ℤ) = evalWt n i b) ∧
    (∀ b : Fin (n + 1),
      evalEps n false b + evalEps n true b = n ∧
      evalPhi n false b + evalPhi n true b = n) ∧
    (∀ a : Fin (n + 1),
      ∃! b : Fin (n + 1), evalEps n false b = n - a.val ∧ evalEps n true b = a.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have he1 : InEvalLattice n (evalKashiwaraE1 n v) := fun k => by
      simp only [evalKashiwaraE1]; split_ifs with h
      · exact hv ⟨k.val + 1, h⟩
      · exact isRegularAtZero_zero
    have hf1 : InEvalLattice n (evalKashiwaraF1 n v) := fun k => by
      simp only [evalKashiwaraF1]; split_ifs
      · exact hv _
      · exact isRegularAtZero_zero
    exact ⟨he1, hf1, hf1, he1⟩
  · intro k
    have hlat : InEvalLattice n (evalBasis n k) := fun j => by
      simp only [evalBasis]; split_ifs
      · exact isRegularAtZero_one
      · exact isRegularAtZero_zero
    have hmod : evalModQ n (evalBasis n k) = evalCrystalBasis n k := by
      funext j; simp only [evalModQ, evalBasis, evalCrystalBasis]
      split_ifs
      · exact evalZero_one
      · exact evalZero_zero
    have he1 : evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
        (evalCrystalE n true k).elim 0 (evalCrystalBasis n) := by
      funext j
      simp only [evalModQ, evalKashiwaraE1, evalBasis, evalCrystalE, ↓reduceIte]
      by_cases hk : 0 < k.val
      · simp only [hk, ↓reduceIte, Option.elim_some, evalCrystalBasis]
        by_cases hj : j.val + 1 < n + 1
        · simp only [hj, ↓reduceDIte]
          have hiff : (⟨j.val + 1, hj⟩ : Fin (n + 1)) = k ↔
              j = ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ := by
            constructor <;> intro h <;> apply Fin.ext
            · have := congrArg Fin.val h; dsimp at this ⊢; omega
            · have := congrArg Fin.val h; dsimp at this ⊢; omega
          by_cases hjeq : j = ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
          · rw [if_pos (hiff.mpr hjeq), if_pos hjeq]
            exact evalZero_one
          · rw [if_neg (mt hiff.mp hjeq), if_neg hjeq]
            exact evalZero_zero
        · simp only [hj, ↓reduceDIte, evalZero_zero]
          have hne : j ≠ ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; have := k.isLt; omega
          simp [hne]
      · simp only [hk, ↓reduceIte, Option.elim_none, Pi.zero_apply]
        split_ifs with hj heq
        · exfalso; have := congrArg Fin.val heq; dsimp at this; omega
        · exact evalZero_zero
        · exact evalZero_zero
    have hf1 : evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
        (evalCrystalF n true k).elim 0 (evalCrystalBasis n) := by
      funext j
      simp only [evalModQ, evalKashiwaraF1, evalBasis, evalCrystalF, ↓reduceIte]
      by_cases hk : k.val + 1 < n + 1
      · simp only [hk, ↓reduceDIte, Option.elim_some, evalCrystalBasis]
        by_cases hj : 0 < j.val
        · simp only [hj, ↓reduceIte]
          have hiff : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ : Fin (n + 1)) = k ↔
              j = ⟨k.val + 1, hk⟩ := by
            constructor <;> intro h <;> apply Fin.ext
            · have := congrArg Fin.val h; dsimp at this ⊢; omega
            · have := congrArg Fin.val h; dsimp at this ⊢; omega
          by_cases hjeq : j = ⟨k.val + 1, hk⟩
          · rw [if_pos (hiff.mpr hjeq), if_pos hjeq]
            exact evalZero_one
          · rw [if_neg (mt hiff.mp hjeq), if_neg hjeq]
            exact evalZero_zero
        · simp only [hj, ↓reduceIte, evalZero_zero]
          have hne : j ≠ ⟨k.val + 1, hk⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          simp [hne]
      · simp only [hk, ↓reduceDIte, Option.elim_none, Pi.zero_apply]
        split_ifs with hj heq
        · exfalso; have := congrArg Fin.val heq; dsimp at this; have := j.isLt; omega
        · exact evalZero_zero
        · exact evalZero_zero
    exact ⟨hlat, hmod, he1, hf1, hf1, he1⟩
  · intro i b b'
    cases i <;> simp only [evalCrystalF, evalCrystalE, Bool.false_eq_true, ↓reduceIte]
    · constructor <;> intro h
      · split_ifs at h with hb
        cases h
        have hb' : b.val - 1 + 1 < n + 1 := by have := b.isLt; omega
        simp only [hb', ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp; omega)
      · split_ifs at h with hb'
        cases h
        have hb : 0 < b'.val + 1 := Nat.succ_pos _
        simp only [hb, ↓reduceIte, Option.some.injEq]
        exact Fin.ext (by rfl)
    · constructor <;> intro h
      · split_ifs at h with hb
        cases h
        have hb' : 0 < b.val + 1 := Nat.succ_pos _
        simp only [hb', ↓reduceIte, Option.some.injEq]
        exact Fin.ext (by rfl)
      · split_ifs at h with hb'
        cases h
        have hb : b'.val - 1 + 1 < n + 1 := by have := b'.isLt; omega
        simp only [hb, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp; omega)
  · intro b b'
    simp only [evalCrystalF, Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro h
    · split_ifs at h with hb
      cases h
      have hb' : b.val - 1 + 1 < n + 1 := by have := b.isLt; omega
      simp only [hb', ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by dsimp; omega)
    · split_ifs at h with hb'
      cases h
      have hb : 0 < b'.val + 1 := Nat.succ_pos _
      simp only [hb, ↓reduceIte, Option.some.injEq]
      exact Fin.ext (by rfl)
  · intro i b
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.isLt
    cases i <;> simp only [evalPhi, evalEps, evalWt, Bool.false_eq_true, ↓reduceIte] <;>
      rw [Nat.cast_sub hb] <;> ring
  · intro b
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.isLt
    simp only [evalEps, evalPhi, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro a
    refine ⟨a, ⟨rfl, rfl⟩, fun b hb => Fin.ext hb.2⟩

/-! ### Section 4: Part 3 (`V_x` is an Infinite-Dimensional `U_q(\widehat{\mathfrak{sl}}_2)`-module with 1-D Weight Spaces) -/

private lemma aff_smul_inj (n : ℕ) (v : AffMod n)
    (h : (T 1 - T (-1) : LaurentPolynomial ℚ) • v = 0) : v = 0 := by
  refine Finsupp.ext fun p => ?_
  have hp := congrArg (fun f : AffMod n => f p) h
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hp
  exact (mul_eq_zero.mp hp).resolve_left T_sub_ne_zero

private lemma aff_sum_linear {n : ℕ} (f : Fin (n + 1) × ℤ → LaurentPolynomial ℚ → AffMod n)
    (hf0 : ∀ p, f p 0 = 0)
    (hfadd : ∀ p a b, f p (a + b) = f p a + f p b)
    (hfsmul : ∀ p c a, f p (c * a) = c • f p a) :
    (∀ x y : AffMod n, (x + y).sum f = x.sum f + y.sum f) ∧
    (∀ x y : AffMod n, (x - y).sum f = x.sum f - y.sum f) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), (c • x).sum f = c • x.sum f) := by
  have hadd : ∀ x y : AffMod n, (x + y).sum f = x.sum f + y.sum f :=
    fun x y => Finsupp.sum_add_index' hf0 hfadd
  have hsmul : ∀ (c : LaurentPolynomial ℚ) (x : AffMod n), (c • x).sum f = c • x.sum f := by
    intro c x
    induction x using Finsupp.induction with
    | zero => simp [Finsupp.sum_zero_index]
    | single_add p a v hp ha ih =>
      rw [smul_add, hadd, hadd, Finsupp.smul_single, smul_eq_mul,
          Finsupp.sum_single_index (hf0 p), Finsupp.sum_single_index (hf0 p),
          hfsmul, ih, smul_add]
  have hsub : ∀ x y : AffMod n, (x - y).sum f = x.sum f - y.sum f := fun x y => by
    rw [sub_eq_add_neg, hadd, ← neg_one_smul (LaurentPolynomial ℚ) y, hsmul, neg_one_smul,
        ← sub_eq_add_neg]
  exact ⟨hadd, hsub, hsmul⟩

/-- Helper: verify an equality of two linear maps on `AffMod n` by checking on `Finsupp.single p 1`. -/
private lemma aff_linear_ext {n : ℕ} (L R : AffMod n → AffMod n)
    (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hLadd : ∀ x y, L (x + y) = L x + L y) (hRadd : ∀ x y, R (x + y) = R x + R y)
    (hLsmul : ∀ (c : LaurentPolynomial ℚ) x, L (c • x) = c • L x)
    (hRsmul : ∀ (c : LaurentPolynomial ℚ) x, R (c • x) = c • R x)
    (hbasis : ∀ p : Fin (n + 1) × ℤ, L (Finsupp.single p 1) = R (Finsupp.single p 1))
    (v : AffMod n) : L v = R v := by
  induction v using Finsupp.induction with
  | zero => rw [hL0, hR0]
  | single_add p a w _ _ ih =>
    rw [hLadd, hRadd, ih]
    have hsp : Finsupp.single p a = a • Finsupp.single p (1 : LaurentPolynomial ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsp, hLsmul, hRsmul, hbasis p]

/-- Shift operator `u_{k, m} ↦ u_{k, m + 1}` on `V_x` (used in the affine commutator `[e_1, e_0]`). -/
private noncomputable def affShiftPos (n : ℕ) (v : AffMod n) : AffMod n :=
  v.sum fun p c => Finsupp.single (p.1, p.2 + 1) c

private lemma affT1_lin (n : ℕ) :
    (∀ x y, affT1 n (x + y) = affT1 n x + affT1 n y) ∧
    (∀ x y, affT1 n (x - y) = affT1 n x - affT1 n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affT1 n (c • x) = c • affT1 n x) :=
  aff_sum_linear _ (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])
    (fun _ c a => by rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)

private lemma affT0_lin (n : ℕ) :
    (∀ x y, affT0 n (x + y) = affT0 n x + affT0 n y) ∧
    (∀ x y, affT0 n (x - y) = affT0 n x - affT0 n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affT0 n (c • x) = c • affT0 n x) :=
  aff_sum_linear _ (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])
    (fun _ c a => by rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)

private lemma affD_lin (n : ℕ) :
    (∀ x y, affD n (x + y) = affD n x + affD n y) ∧
    (∀ x y, affD n (x - y) = affD n x - affD n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affD n (c • x) = c • affD n x) :=
  aff_sum_linear _ (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])
    (fun _ c a => by rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)

private lemma affShiftPos_lin (n : ℕ) :
    (∀ x y, affShiftPos n (x + y) = affShiftPos n x + affShiftPos n y) ∧
    (∀ x y, affShiftPos n (x - y) = affShiftPos n x - affShiftPos n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affShiftPos n (c • x) = c • affShiftPos n x) :=
  aff_sum_linear _ (fun _ => by simp) (fun _ _ _ => by rw [Finsupp.single_add])
    (fun _ c a => by rw [Finsupp.smul_single, smul_eq_mul])

private lemma affE1_lin (n : ℕ) :
    (∀ x y, affE1 n (x + y) = affE1 n x + affE1 n y) ∧
    (∀ x y, affE1 n (x - y) = affE1 n x - affE1 n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affE1 n (c • x) = c • affE1 n x) :=
  aff_sum_linear _
    (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [mul_add, Finsupp.single_add])
    (fun _ c a => by split_ifs; (rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring); simp)

private lemma affF1_lin (n : ℕ) :
    (∀ x y, affF1 n (x + y) = affF1 n x + affF1 n y) ∧
    (∀ x y, affF1 n (x - y) = affF1 n x - affF1 n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affF1 n (c • x) = c • affF1 n x) :=
  aff_sum_linear _
    (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [mul_add, Finsupp.single_add])
    (fun _ c a => by split_ifs; (rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring); simp)

private lemma affE0_lin (n : ℕ) :
    (∀ x y, affE0 n (x + y) = affE0 n x + affE0 n y) ∧
    (∀ x y, affE0 n (x - y) = affE0 n x - affE0 n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affE0 n (c • x) = c • affE0 n x) :=
  aff_sum_linear _
    (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [mul_add, Finsupp.single_add])
    (fun _ c a => by split_ifs; (rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring); simp)

private lemma affF0_lin (n : ℕ) :
    (∀ x y, affF0 n (x + y) = affF0 n x + affF0 n y) ∧
    (∀ x y, affF0 n (x - y) = affF0 n x - affF0 n y) ∧
    (∀ (c : LaurentPolynomial ℚ) (x : AffMod n), affF0 n (c • x) = c • affF0 n x) :=
  aff_sum_linear _
    (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [mul_add, Finsupp.single_add])
    (fun _ c a => by split_ifs; (rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring); simp)

private lemma affT1_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affT1 n (Finsupp.single p c) = Finsupp.single p (T ((n : ℤ) - 2 * (p.1.val : ℤ)) * c) := by
  simp [affT1, Finsupp.sum_single_index]

private lemma affT0_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affT0 n (Finsupp.single p c) = Finsupp.single p (T (2 * (p.1.val : ℤ) - (n : ℤ)) * c) := by
  simp [affT0, Finsupp.sum_single_index]

private lemma affD_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affD n (Finsupp.single p c) = Finsupp.single p (T p.2 * c) := by
  simp [affD, Finsupp.sum_single_index]

private lemma affShiftPos_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affShiftPos n (Finsupp.single p c) = Finsupp.single (p.1, p.2 + 1) c := by
  simp [affShiftPos, Finsupp.sum_single_index]

private lemma affE1_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affE1 n (Finsupp.single p c) =
      if 0 < p.1.val then
        Finsupp.single
          (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
          (qInt (n + 1 - p.1.val) * c)
      else 0 := by
  unfold affE1
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma affF1_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affF1 n (Finsupp.single p c) =
      if h : p.1.val + 1 < n + 1 then
        Finsupp.single (⟨p.1.val + 1, h⟩, p.2) (qInt (p.1.val + 1) * c)
      else 0 := by
  unfold affF1
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma affE0_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affE0 n (Finsupp.single p c) =
      if h : p.1.val + 1 < n + 1 then
        Finsupp.single (⟨p.1.val + 1, h⟩, p.2 + 1) (qInt (p.1.val + 1) * c)
      else 0 := by
  unfold affE0
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma affF0_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affF0 n (Finsupp.single p c) =
      if 0 < p.1.val then
        Finsupp.single
          (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1)
          (qInt (n + 1 - p.1.val) * c)
      else 0 := by
  unfold affF0
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma affT0_affT1 (n : ℕ) (v : AffMod n) : affT0 n (affT1 n v) = v := by
  refine aff_linear_ext (fun x => affT0 n (affT1 n x)) id
    (by simp [affT1, affT0]) rfl
    (fun x y => by rw [(affT1_lin n).1, (affT0_lin n).1]) (fun _ _ => rfl)
    (fun c x => by rw [(affT1_lin n).2.2, (affT0_lin n).2.2]) (fun _ _ => rfl)
    (fun p => ?_) v
  rw [affT1_single, affT0_single, ← mul_assoc, T_mul_T]
  have hz : 2 * (p.1.val : ℤ) - (n : ℤ) + ((n : ℤ) - 2 * (p.1.val : ℤ)) = 0 := by ring
  rw [hz, LaurentPolynomial.T_zero, one_mul]; rfl

private lemma affT1_affT0 (n : ℕ) (v : AffMod n) : affT1 n (affT0 n v) = v := by
  refine aff_linear_ext (fun x => affT1 n (affT0 n x)) id
    (by simp [affT1, affT0]) rfl
    (fun x y => by rw [(affT0_lin n).1, (affT1_lin n).1]) (fun _ _ => rfl)
    (fun c x => by rw [(affT0_lin n).2.2, (affT1_lin n).2.2]) (fun _ _ => rfl)
    (fun p => ?_) v
  rw [affT0_single, affT1_single, ← mul_assoc, T_mul_T]
  have hz : (n : ℤ) - 2 * (p.1.val : ℤ) + (2 * (p.1.val : ℤ) - (n : ℤ)) = 0 := by ring
  rw [hz, LaurentPolynomial.T_zero, one_mul]; rfl

private lemma affD_affE1 (n : ℕ) (v : AffMod n) : affD n (affE1 n v) = affE1 n (affD n v) := by
  refine aff_linear_ext (fun x => affD n (affE1 n x)) (fun x => affE1 n (affD n x))
    (by simp [affD, affE1]) (by simp [affD, affE1])
    (fun x y => by rw [(affE1_lin n).1, (affD_lin n).1])
    (fun x y => by rw [(affD_lin n).1, (affE1_lin n).1])
    (fun c x => by rw [(affE1_lin n).2.2, (affD_lin n).2.2])
    (fun c x => by rw [(affD_lin n).2.2, (affE1_lin n).2.2])
    (fun p => ?_) v
  rw [affE1_single, affD_single, affE1_single]
  split_ifs
  · rw [affD_single]; congr 1; ring
  · simp [affD]

private lemma affD_affF1 (n : ℕ) (v : AffMod n) : affD n (affF1 n v) = affF1 n (affD n v) := by
  refine aff_linear_ext (fun x => affD n (affF1 n x)) (fun x => affF1 n (affD n x))
    (by simp [affD, affF1]) (by simp [affD, affF1])
    (fun x y => by rw [(affF1_lin n).1, (affD_lin n).1])
    (fun x y => by rw [(affD_lin n).1, (affF1_lin n).1])
    (fun c x => by rw [(affF1_lin n).2.2, (affD_lin n).2.2])
    (fun c x => by rw [(affD_lin n).2.2, (affF1_lin n).2.2])
    (fun p => ?_) v
  rw [affF1_single, affD_single, affF1_single]
  split_ifs
  · rw [affD_single]; congr 1; ring
  · simp [affD]

private lemma affD_affE0 (n : ℕ) (v : AffMod n) :
    affD n (affE0 n v) = (T 1 : LaurentPolynomial ℚ) • affE0 n (affD n v) := by
  refine aff_linear_ext (fun x => affD n (affE0 n x))
    (fun x => (T 1 : LaurentPolynomial ℚ) • affE0 n (affD n x))
    (by simp [affD, affE0]) (by simp [affD, affE0])
    (fun x y => by rw [(affE0_lin n).1, (affD_lin n).1])
    (fun x y => by rw [(affD_lin n).1, (affE0_lin n).1, smul_add])
    (fun c x => by rw [(affE0_lin n).2.2, (affD_lin n).2.2])
    (fun c x => by rw [(affD_lin n).2.2, (affE0_lin n).2.2, smul_comm])
    (fun p => ?_) v
  rw [affE0_single, affD_single, affE0_single]
  split_ifs
  · rw [affD_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    calc
      (T (p.2 + 1) : LaurentPolynomial ℚ) * (qInt (p.1.val + 1) * 1)
          = ((T 1 : LaurentPolynomial ℚ) * T p.2) * (qInt (p.1.val + 1) * 1) := by
              rw [T_mul_T, add_comm]
      _ = (T 1 : LaurentPolynomial ℚ) * (qInt (p.1.val + 1) * (T p.2 * 1)) := by ring
  · simp [affD]

private lemma affD_affF0 (n : ℕ) (v : AffMod n) :
    affD n (affF0 n v) = (T (-1) : LaurentPolynomial ℚ) • affF0 n (affD n v) := by
  refine aff_linear_ext (fun x => affD n (affF0 n x))
    (fun x => (T (-1) : LaurentPolynomial ℚ) • affF0 n (affD n x))
    (by simp [affD, affF0]) (by simp [affD, affF0])
    (fun x y => by rw [(affF0_lin n).1, (affD_lin n).1])
    (fun x y => by rw [(affD_lin n).1, (affF0_lin n).1, smul_add])
    (fun c x => by rw [(affF0_lin n).2.2, (affD_lin n).2.2])
    (fun c x => by rw [(affD_lin n).2.2, (affF0_lin n).2.2, smul_comm])
    (fun p => ?_) v
  rw [affF0_single, affD_single, affF0_single]
  split_ifs
  · rw [affD_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have hsub : p.2 - 1 = (-1 : ℤ) + p.2 := by ring
    calc
      (T (p.2 - 1) : LaurentPolynomial ℚ) * (qInt (n + 1 - p.1.val) * 1)
          = ((T (-1) : LaurentPolynomial ℚ) * T p.2) * (qInt (n + 1 - p.1.val) * 1) := by
              rw [T_mul_T, ← hsub]
      _ = (T (-1) : LaurentPolynomial ℚ) * (qInt (n + 1 - p.1.val) * (T p.2 * 1)) := by ring
  · simp [affD]

private lemma aff_comm_1 (n : ℕ) (v : AffMod n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affF1 n v) - affF1 n (affE1 n v)) =
      affT1 n v - affT0 n v := by
  refine aff_linear_ext
    (fun x => (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affF1 n x) - affF1 n (affE1 n x)))
    (fun x => affT1 n x - affT0 n x)
    (by simp [affE1, affF1]) (by simp [affT1, affT0])
    (fun x y => by
      rw [(affF1_lin n).1, (affE1_lin n).1, (affE1_lin n).1, (affF1_lin n).1, ← smul_add]
      congr 1; abel)
    (fun x y => by rw [(affT1_lin n).1, (affT0_lin n).1]; abel)
    (fun c x => by
      rw [(affF1_lin n).2.2, (affE1_lin n).2.2, (affE1_lin n).2.2, (affF1_lin n).2.2,
          ← smul_sub, smul_comm])
    (fun c x => by rw [(affT1_lin n).2.2, (affT0_lin n).2.2, ← smul_sub])
    (fun p => ?_) v
  rw [affF1_single, affE1_single, affT1_single, affT0_single]
  have hk : p.1.val ≤ n := Nat.lt_succ_iff.mp p.1.isLt
  have h1 :
      affE1 n (if h : p.1.val + 1 < n + 1 then
        Finsupp.single (⟨p.1.val + 1, h⟩, p.2) (qInt (p.1.val + 1) * 1) else 0) =
      Finsupp.single p (qInt (p.1.val + 1) * qInt (n - p.1.val)) := by
    by_cases h : p.1.val + 1 < n + 1
    · simp only [h, ↓reduceDIte, affE1_single, Nat.succ_pos, ↓reduceIte, mul_one]
      have hsub : n + 1 - (p.1.val + 1) = n - p.1.val := by omega
      have hp : ((⟨p.1.val + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (p.1.val + 1) 1) h⟩ : Fin (n + 1)), p.2) = p := by
        ext <;> simp
      rw [hsub, hp, mul_comm]
    · simp only [h, ↓reduceDIte]
      have hpn : p.1.val = n := by omega
      simp [affE1, hpn, qInt_zero]
  have h2 :
      affF1 n (if 0 < p.1.val then
        Finsupp.single (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
          (qInt (n + 1 - p.1.val) * 1) else 0) =
      Finsupp.single p (qInt (n - p.1.val + 1) * qInt p.1.val) := by
    by_cases h : 0 < p.1.val
    · simp only [h, ↓reduceIte, affF1_single, mul_one]
      have h' : p.1.val - 1 + 1 < n + 1 := by omega
      simp only [h', ↓reduceDIte]
      have hsub1 : p.1.val - 1 + 1 = p.1.val := by omega
      have hsub2 : n + 1 - p.1.val = n - p.1.val + 1 := by omega
      have hp : ((⟨p.1.val - 1 + 1, h'⟩ : Fin (n + 1)), p.2) = p :=
        Prod.ext (Fin.ext (by dsimp; omega)) rfl
      rw [hp, hsub1, hsub2, mul_comm]
    · simp only [h, ↓reduceIte]
      have hp0 : p.1.val = 0 := by omega
      simp [affF1, hp0, qInt_zero]
  rw [h1, h2, ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul,
      qInt_commutator_id n p.1.val hk, mul_one, mul_one, Finsupp.single_sub]

private lemma aff_comm_0 (n : ℕ) (v : AffMod n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE0 n (affF0 n v) - affF0 n (affE0 n v)) =
      affT0 n v - affT1 n v := by
  refine aff_linear_ext
    (fun x => (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE0 n (affF0 n x) - affF0 n (affE0 n x)))
    (fun x => affT0 n x - affT1 n x)
    (by simp [affE0, affF0]) (by simp [affT0, affT1])
    (fun x y => by
      rw [(affF0_lin n).1, (affE0_lin n).1, (affE0_lin n).1, (affF0_lin n).1, ← smul_add]
      congr 1; abel)
    (fun x y => by rw [(affT0_lin n).1, (affT1_lin n).1]; abel)
    (fun c x => by
      rw [(affF0_lin n).2.2, (affE0_lin n).2.2, (affE0_lin n).2.2, (affF0_lin n).2.2,
          ← smul_sub, smul_comm])
    (fun c x => by rw [(affT0_lin n).2.2, (affT1_lin n).2.2, ← smul_sub])
    (fun p => ?_) v
  rw [affF0_single, affE0_single, affT0_single, affT1_single]
  have hk : p.1.val ≤ n := Nat.lt_succ_iff.mp p.1.isLt
  have h1 :
      affE0 n (if 0 < p.1.val then
        Finsupp.single (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1)
          (qInt (n + 1 - p.1.val) * 1) else 0) =
      Finsupp.single p (qInt (n - p.1.val + 1) * qInt p.1.val) := by
    by_cases h : 0 < p.1.val
    · simp only [h, ↓reduceIte, affE0_single, mul_one]
      have h' : p.1.val - 1 + 1 < n + 1 := by omega
      simp only [h', ↓reduceDIte]
      have hsub1 : p.1.val - 1 + 1 = p.1.val := by omega
      have hsub2 : n + 1 - p.1.val = n - p.1.val + 1 := by omega
      have hp : ((⟨p.1.val - 1 + 1, h'⟩ : Fin (n + 1)), p.2 - 1 + 1) = p :=
        Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
      rw [hp, hsub1, hsub2, mul_comm]
    · simp only [h, ↓reduceIte]
      have hp0 : p.1.val = 0 := by omega
      simp [affE0, hp0, qInt_zero]
  have h2 :
      affF0 n (if h : p.1.val + 1 < n + 1 then
        Finsupp.single (⟨p.1.val + 1, h⟩, p.2 + 1) (qInt (p.1.val + 1) * 1) else 0) =
      Finsupp.single p (qInt (p.1.val + 1) * qInt (n - p.1.val)) := by
    by_cases h : p.1.val + 1 < n + 1
    · simp only [h, ↓reduceDIte, affF0_single, Nat.succ_pos, ↓reduceIte, mul_one]
      have hsub : n + 1 - (p.1.val + 1) = n - p.1.val := by omega
      have hp : ((⟨p.1.val + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (p.1.val + 1) 1) h⟩ : Fin (n + 1)), p.2 + 1 - 1) = p := by
        ext <;> simp
      rw [hsub, hp, mul_comm]
    · simp only [h, ↓reduceDIte]
      have hpn : p.1.val = n := by omega
      simp [affF0, hpn, qInt_zero]
  rw [h1, h2, ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul, mul_one, mul_one,
      ← Finsupp.single_sub]
  congr 1
  have hneg := congrArg Neg.neg (qInt_commutator_id n p.1.val hk)
  rw [← mul_neg, neg_sub, neg_sub] at hneg
  exact hneg

private lemma affE0_affF1 (n : ℕ) (v : AffMod n) : affE0 n (affF1 n v) = affF1 n (affE0 n v) := by
  refine aff_linear_ext (fun x => affE0 n (affF1 n x)) (fun x => affF1 n (affE0 n x))
    (by simp [affE0, affF1]) (by simp [affE0, affF1])
    (fun x y => by rw [(affF1_lin n).1, (affE0_lin n).1])
    (fun x y => by rw [(affE0_lin n).1, (affF1_lin n).1])
    (fun c x => by rw [(affF1_lin n).2.2, (affE0_lin n).2.2])
    (fun c x => by rw [(affE0_lin n).2.2, (affF1_lin n).2.2])
    (fun p => ?_) v
  rw [affF1_single, affE0_single]
  by_cases h1 : p.1.val + 1 < n + 1
  · simp only [h1, ↓reduceDIte, affE0_single, affF1_single]
  · simp [h1, affE0, affF1]

private lemma affE1_affF0 (n : ℕ) (v : AffMod n) : affE1 n (affF0 n v) = affF0 n (affE1 n v) := by
  refine aff_linear_ext (fun x => affE1 n (affF0 n x)) (fun x => affF0 n (affE1 n x))
    (by simp [affE1, affF0]) (by simp [affE1, affF0])
    (fun x y => by rw [(affF0_lin n).1, (affE1_lin n).1])
    (fun x y => by rw [(affE1_lin n).1, (affF0_lin n).1])
    (fun c x => by rw [(affF0_lin n).2.2, (affE1_lin n).2.2])
    (fun c x => by rw [(affE1_lin n).2.2, (affF0_lin n).2.2])
    (fun p => ?_) v
  rw [affF0_single, affE1_single]
  by_cases h1 : 0 < p.1.val
  · simp only [h1, ↓reduceIte, affE1_single, affF0_single]
  · simp [h1, affE1, affF0]

private lemma affShiftPos_affT1_affE1 (n : ℕ) (v : AffMod n) :
    affShiftPos n (affT1 n (affE1 n v)) =
      (T 2 : LaurentPolynomial ℚ) • affE1 n (affShiftPos n (affT1 n v)) := by
  refine aff_linear_ext (fun x => affShiftPos n (affT1 n (affE1 n x)))
    (fun x => (T 2 : LaurentPolynomial ℚ) • affE1 n (affShiftPos n (affT1 n x)))
    (by simp [affShiftPos, affT1, affE1]) (by simp [affShiftPos, affT1, affE1])
    (fun x y => by rw [(affE1_lin n).1, (affT1_lin n).1, (affShiftPos_lin n).1])
    (fun x y => by rw [(affT1_lin n).1, (affShiftPos_lin n).1, (affE1_lin n).1, smul_add])
    (fun c x => by rw [(affE1_lin n).2.2, (affT1_lin n).2.2, (affShiftPos_lin n).2.2])
    (fun c x => by rw [(affT1_lin n).2.2, (affShiftPos_lin n).2.2, (affE1_lin n).2.2, smul_comm])
    (fun p => ?_) v
  rw [affE1_single, affT1_single, affShiftPos_single, affE1_single]
  by_cases h : 0 < p.1.val
  · simp only [h, ↓reduceIte, affT1_single, affShiftPos_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have hsub : ((p.1.val - 1 : ℕ) : ℤ) = (p.1.val : ℤ) - 1 := Nat.cast_sub h
    have he : (n : ℤ) - 2 * ((p.1.val - 1 : ℕ) : ℤ) = 2 + ((n : ℤ) - 2 * (p.1.val : ℤ)) := by
      rw [hsub]; ring
    calc
      (T ((n : ℤ) - 2 * ((p.1.val - 1 : ℕ) : ℤ)) : LaurentPolynomial ℚ) * (qInt (n + 1 - p.1.val) * 1)
          = ((T 2 : LaurentPolynomial ℚ) * T ((n : ℤ) - 2 * (p.1.val : ℤ))) *
              (qInt (n + 1 - p.1.val) * 1) := by rw [T_mul_T, ← he]
      _ = (T 2 : LaurentPolynomial ℚ) * (qInt (n + 1 - p.1.val) *
            (T ((n : ℤ) - 2 * (p.1.val : ℤ)) * 1)) := by ring
  · simp [h, affT1, affShiftPos]

private lemma affShiftPos_affT0_affE1 (n : ℕ) (v : AffMod n) :
    affShiftPos n (affT0 n (affE1 n v)) =
      (T (-2) : LaurentPolynomial ℚ) • affE1 n (affShiftPos n (affT0 n v)) := by
  refine aff_linear_ext (fun x => affShiftPos n (affT0 n (affE1 n x)))
    (fun x => (T (-2) : LaurentPolynomial ℚ) • affE1 n (affShiftPos n (affT0 n x)))
    (by simp [affShiftPos, affT0, affE1]) (by simp [affShiftPos, affT0, affE1])
    (fun x y => by rw [(affE1_lin n).1, (affT0_lin n).1, (affShiftPos_lin n).1])
    (fun x y => by rw [(affT0_lin n).1, (affShiftPos_lin n).1, (affE1_lin n).1, smul_add])
    (fun c x => by rw [(affE1_lin n).2.2, (affT0_lin n).2.2, (affShiftPos_lin n).2.2])
    (fun c x => by rw [(affT0_lin n).2.2, (affShiftPos_lin n).2.2, (affE1_lin n).2.2, smul_comm])
    (fun p => ?_) v
  rw [affE1_single, affT0_single, affShiftPos_single, affE1_single]
  by_cases h : 0 < p.1.val
  · simp only [h, ↓reduceIte, affT0_single, affShiftPos_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have hsub : ((p.1.val - 1 : ℕ) : ℤ) = (p.1.val : ℤ) - 1 := Nat.cast_sub h
    have he : 2 * ((p.1.val - 1 : ℕ) : ℤ) - (n : ℤ) = -2 + (2 * (p.1.val : ℤ) - (n : ℤ)) := by
      rw [hsub]; ring
    calc
      (T (2 * ((p.1.val - 1 : ℕ) : ℤ) - (n : ℤ)) : LaurentPolynomial ℚ) * (qInt (n + 1 - p.1.val) * 1)
          = ((T (-2) : LaurentPolynomial ℚ) * T (2 * (p.1.val : ℤ) - (n : ℤ))) *
              (qInt (n + 1 - p.1.val) * 1) := by rw [T_mul_T, ← he]
      _ = (T (-2) : LaurentPolynomial ℚ) * (qInt (n + 1 - p.1.val) *
            (T (2 * (p.1.val : ℤ) - (n : ℤ)) * 1)) := by ring
  · simp [h, affT0, affShiftPos]

private lemma affShiftPos_affT0_affE0 (n : ℕ) (v : AffMod n) :
    affShiftPos n (affT0 n (affE0 n v)) =
      (T 2 : LaurentPolynomial ℚ) • affE0 n (affShiftPos n (affT0 n v)) := by
  refine aff_linear_ext (fun x => affShiftPos n (affT0 n (affE0 n x)))
    (fun x => (T 2 : LaurentPolynomial ℚ) • affE0 n (affShiftPos n (affT0 n x)))
    (by simp [affShiftPos, affT0, affE0]) (by simp [affShiftPos, affT0, affE0])
    (fun x y => by rw [(affE0_lin n).1, (affT0_lin n).1, (affShiftPos_lin n).1])
    (fun x y => by rw [(affT0_lin n).1, (affShiftPos_lin n).1, (affE0_lin n).1, smul_add])
    (fun c x => by rw [(affE0_lin n).2.2, (affT0_lin n).2.2, (affShiftPos_lin n).2.2])
    (fun c x => by rw [(affT0_lin n).2.2, (affShiftPos_lin n).2.2, (affE0_lin n).2.2, smul_comm])
    (fun p => ?_) v
  rw [affE0_single, affT0_single, affShiftPos_single, affE0_single]
  by_cases h : p.1.val + 1 < n + 1
  · simp only [h, ↓reduceDIte, affT0_single, affShiftPos_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have he : 2 * ((p.1.val + 1 : ℕ) : ℤ) - (n : ℤ) = 2 + (2 * (p.1.val : ℤ) - (n : ℤ)) := by
      push_cast; ring
    calc
      (T (2 * ((p.1.val + 1 : ℕ) : ℤ) - (n : ℤ)) : LaurentPolynomial ℚ) * (qInt (p.1.val + 1) * 1)
          = ((T 2 : LaurentPolynomial ℚ) * T (2 * (p.1.val : ℤ) - (n : ℤ))) *
              (qInt (p.1.val + 1) * 1) := by rw [T_mul_T, ← he]
      _ = (T 2 : LaurentPolynomial ℚ) * (qInt (p.1.val + 1) *
            (T (2 * (p.1.val : ℤ) - (n : ℤ)) * 1)) := by ring
  · simp [h, affT0, affShiftPos]

private lemma affShiftPos_affT1_affE0 (n : ℕ) (v : AffMod n) :
    affShiftPos n (affT1 n (affE0 n v)) =
      (T (-2) : LaurentPolynomial ℚ) • affE0 n (affShiftPos n (affT1 n v)) := by
  refine aff_linear_ext (fun x => affShiftPos n (affT1 n (affE0 n x)))
    (fun x => (T (-2) : LaurentPolynomial ℚ) • affE0 n (affShiftPos n (affT1 n x)))
    (by simp [affShiftPos, affT1, affE0]) (by simp [affShiftPos, affT1, affE0])
    (fun x y => by rw [(affE0_lin n).1, (affT1_lin n).1, (affShiftPos_lin n).1])
    (fun x y => by rw [(affT1_lin n).1, (affShiftPos_lin n).1, (affE0_lin n).1, smul_add])
    (fun c x => by rw [(affE0_lin n).2.2, (affT1_lin n).2.2, (affShiftPos_lin n).2.2])
    (fun c x => by rw [(affT1_lin n).2.2, (affShiftPos_lin n).2.2, (affE0_lin n).2.2, smul_comm])
    (fun p => ?_) v
  rw [affE0_single, affT1_single, affShiftPos_single, affE0_single]
  by_cases h : p.1.val + 1 < n + 1
  · simp only [h, ↓reduceDIte, affT1_single, affShiftPos_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have he : (n : ℤ) - 2 * ((p.1.val + 1 : ℕ) : ℤ) = -2 + ((n : ℤ) - 2 * (p.1.val : ℤ)) := by
      push_cast; ring
    calc
      (T ((n : ℤ) - 2 * ((p.1.val + 1 : ℕ) : ℤ)) : LaurentPolynomial ℚ) * (qInt (p.1.val + 1) * 1)
          = ((T (-2) : LaurentPolynomial ℚ) * T ((n : ℤ) - 2 * (p.1.val : ℤ))) *
              (qInt (p.1.val + 1) * 1) := by rw [T_mul_T, ← he]
      _ = (T (-2) : LaurentPolynomial ℚ) * (qInt (p.1.val + 1) *
            (T ((n : ℤ) - 2 * (p.1.val : ℤ)) * 1)) := by ring
  · simp [h, affT1, affShiftPos]

private lemma aff_comm_e1_e0 (n : ℕ) (v : AffMod n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affE0 n v) - affE0 n (affE1 n v)) =
      affShiftPos n (affT1 n v) - affShiftPos n (affT0 n v) := by
  refine aff_linear_ext
    (fun x => (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affE0 n x) - affE0 n (affE1 n x)))
    (fun x => affShiftPos n (affT1 n x) - affShiftPos n (affT0 n x))
    (by simp [affE1, affE0]) (by simp [affShiftPos, affT1, affT0])
    (fun x y => by
      rw [(affE0_lin n).1, (affE1_lin n).1, (affE1_lin n).1, (affE0_lin n).1, ← smul_add]
      congr 1; abel)
    (fun x y => by
      rw [(affT1_lin n).1, (affT0_lin n).1, (affShiftPos_lin n).1, (affShiftPos_lin n).1]
      abel)
    (fun c x => by
      rw [(affE0_lin n).2.2, (affE1_lin n).2.2, (affE1_lin n).2.2, (affE0_lin n).2.2,
          ← smul_sub, smul_comm])
    (fun c x => by
      rw [(affT1_lin n).2.2, (affT0_lin n).2.2, (affShiftPos_lin n).2.2, (affShiftPos_lin n).2.2,
          ← smul_sub])
    (fun p => ?_) v
  rw [affE0_single, affE1_single, affT1_single, affT0_single, affShiftPos_single, affShiftPos_single]
  have hk : p.1.val ≤ n := Nat.lt_succ_iff.mp p.1.isLt
  have h1 :
      affE1 n (if h : p.1.val + 1 < n + 1 then
        Finsupp.single (⟨p.1.val + 1, h⟩, p.2 + 1) (qInt (p.1.val + 1) * 1) else 0) =
      Finsupp.single (p.1, p.2 + 1) (qInt (p.1.val + 1) * qInt (n - p.1.val)) := by
    by_cases h : p.1.val + 1 < n + 1
    · simp only [h, ↓reduceDIte, affE1_single, Nat.succ_pos, ↓reduceIte, mul_one]
      have hsub : n + 1 - (p.1.val + 1) = n - p.1.val := by omega
      have hp : ((⟨p.1.val + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (p.1.val + 1) 1) h⟩ : Fin (n + 1)), p.2 + 1) =
          (p.1, p.2 + 1) := by ext <;> simp
      rw [hsub, hp, mul_comm]
    · simp only [h, ↓reduceDIte]
      have hpn : p.1.val = n := by omega
      simp [affE1, hpn, qInt_zero]
  have h2 :
      affE0 n (if 0 < p.1.val then
        Finsupp.single (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
          (qInt (n + 1 - p.1.val) * 1) else 0) =
      Finsupp.single (p.1, p.2 + 1) (qInt (n - p.1.val + 1) * qInt p.1.val) := by
    by_cases h : 0 < p.1.val
    · simp only [h, ↓reduceIte, affE0_single, mul_one]
      have h' : p.1.val - 1 + 1 < n + 1 := by omega
      simp only [h', ↓reduceDIte]
      have hsub1 : p.1.val - 1 + 1 = p.1.val := by omega
      have hsub2 : n + 1 - p.1.val = n - p.1.val + 1 := by omega
      have hp : ((⟨p.1.val - 1 + 1, h'⟩ : Fin (n + 1)), p.2 + 1) = (p.1, p.2 + 1) :=
        Prod.ext (Fin.ext (by dsimp; omega)) rfl
      rw [hp, hsub1, hsub2, mul_comm]
    · simp only [h, ↓reduceIte]
      have hp0 : p.1.val = 0 := by omega
      simp [affE0, hp0, qInt_zero]
  rw [h1, h2, ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul,
      qInt_commutator_id n p.1.val hk, mul_one, mul_one, Finsupp.single_sub]

private lemma affT1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affT1 n v p = T ((n : ℤ) - 2 * (p.1.val : ℤ)) * v p := by
  induction v using Finsupp.induction with
  | zero => simp [affT1]
  | single_add q a w _ _ ih =>
    rw [(affT1_lin n).1, Finsupp.add_apply, Finsupp.add_apply, ih, affT1_single,
        Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private lemma affD_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affD n v p = T p.2 * v p := by
  induction v using Finsupp.induction with
  | zero => simp [affD]
  | single_add q a w _ _ ih =>
    rw [(affD_lin n).1, Finsupp.add_apply, Finsupp.add_apply, ih, affD_single,
        Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private lemma aff_part3 (n : ℕ) :
    (∀ v : AffMod n,
      affT0 n (affT1 n v) = v ∧
      affT1 n (affT0 n v) = v ∧
      affD n (affE1 n v) = affE1 n (affD n v) ∧
      affD n (affF1 n v) = affF1 n (affD n v) ∧
      affD n (affE0 n v) = (T 1 : LaurentPolynomial ℚ) • affE0 n (affD n v) ∧
      affD n (affF0 n v) = (T (-1) : LaurentPolynomial ℚ) • affF0 n (affD n v) ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affF1 n v) - affF1 n (affE1 n v)) =
        affT1 n v - affT0 n v ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE0 n (affF0 n v) - affF0 n (affE0 n v)) =
        affT0 n v - affT1 n v ∧
      affE0 n (affF1 n v) = affF1 n (affE0 n v) ∧
      affE1 n (affF0 n v) = affF0 n (affE1 n v) ∧
      affE1 n (affE1 n (affE1 n (affE0 n v)))
        - qInt 3 • affE1 n (affE1 n (affE0 n (affE1 n v)))
        + qInt 3 • affE1 n (affE0 n (affE1 n (affE1 n v)))
        - affE0 n (affE1 n (affE1 n (affE1 n v))) = 0 ∧
      affE0 n (affE0 n (affE0 n (affE1 n v)))
        - qInt 3 • affE0 n (affE0 n (affE1 n (affE0 n v)))
        + qInt 3 • affE0 n (affE1 n (affE0 n (affE0 n v)))
        - affE1 n (affE0 n (affE0 n (affE0 n v))) = 0) ∧
    (∀ S : Finset (AffMod n), ∃ w : AffMod n,
      ∀ c : S → LaurentPolynomial ℚ, ∑ s : S, c s • (s : AffMod n) ≠ w) ∧
    (∀ (μ m : ℤ) (v : AffMod n),
      affT1 n v = (T μ : LaurentPolynomial ℚ) • v → affD n v = (T m : LaurentPolynomial ℚ) • v →
      (∃ k : Fin (n + 1), (n : ℤ) - 2 * (k.val : ℤ) = μ ∧
        v = (v (k, m)) • affBasis n k m) ∨ v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine ⟨affT0_affT1 n v, affT1_affT0 n v, affD_affE1 n v, affD_affF1 n v,
      affD_affE0 n v, affD_affF0 n v, aff_comm_1 n v, aff_comm_0 n v,
      affE0_affF1 n v, affE1_affF0 n v, ?_, ?_⟩
    · exact abstract_cubic_serre (aff_smul_inj n) (affE1 n) (affE0 n)
        (fun x => affShiftPos n (affT1 n x)) (fun x => affShiftPos n (affT0 n x))
        (affE1_lin n).2.1 (affE1_lin n).2.2
        (affShiftPos_affT1_affE1 n) (affShiftPos_affT0_affE1 n) (aff_comm_e1_e0 n) v
    · refine abstract_cubic_serre (aff_smul_inj n) (affE0 n) (affE1 n)
        (fun x => affShiftPos n (affT0 n x)) (fun x => affShiftPos n (affT1 n x))
        (affE0_lin n).2.1 (affE0_lin n).2.2
        (affShiftPos_affT0_affE0 n) (affShiftPos_affT1_affE0 n) (fun x => ?_) v
      have h := congrArg (fun w : AffMod n => -w) (aff_comm_e1_e0 n x)
      rw [← smul_neg, neg_sub, neg_sub] at h
      exact h
  · intro S
    let M : Finset ℤ := S.biUnion fun s => s.support.image Prod.snd
    let m₀ : ℤ := if h : M.Nonempty then M.max' h + 1 else 0
    let p₀ : Fin (n + 1) × ℤ := (⟨0, Nat.zero_lt_succ n⟩, m₀)
    refine ⟨affBasis n p₀.1 p₀.2, fun c hc => ?_⟩
    have hnotmem : m₀ ∉ M := by
      by_cases hM : M.Nonempty
      · intro hm
        have hle := Finset.le_max' M m₀ hm
        simp only [m₀, hM, ↓reduceDIte] at hle
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hM]
        simp
    have hzero : ∀ s : S, (s : AffMod n) p₀ = 0 := by
      intro s
      by_contra hne
      have hmem_supp : p₀ ∈ (s : AffMod n).support := Finsupp.mem_support_iff.mpr hne
      have hmem_M : m₀ ∈ M := Finset.mem_biUnion.mpr
        ⟨s.1, s.2, Finset.mem_image.mpr ⟨p₀, hmem_supp, rfl⟩⟩
      exact hnotmem hmem_M
    have heval := congrArg (fun f : AffMod n => f p₀) hc
    simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hzero, mul_zero, Finset.sum_const_zero, affBasis, Finsupp.single_eq_same] at heval
    exact zero_ne_one heval
  · intro μ m v hT1 hD
    by_cases hv : v = 0
    · exact Or.inr hv
    · left
      have hne : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
      obtain ⟨⟨k, m'⟩, hmem⟩ := hne
      have hnz : v (k, m') ≠ 0 := Finsupp.mem_support_iff.mp hmem
      have hcoord : ∀ p : Fin (n + 1) × ℤ, v p ≠ 0 →
          (n : ℤ) - 2 * (p.1.val : ℤ) = μ ∧ p.2 = m := by
        intro p hp
        have h1 := congrArg (fun f : AffMod n => f p) hT1
        rw [affT1_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
        have h2 := congrArg (fun f : AffMod n => f p) hD
        rw [affD_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
        exact ⟨T_injective (mul_right_cancel₀ hp h1), T_injective (mul_right_cancel₀ hp h2)⟩
      obtain ⟨hkμ, hm'⟩ := hcoord (k, m') hnz
      subst hm'
      refine ⟨k, hkμ, ?_⟩
      refine Finsupp.ext fun p => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, affBasis, Finsupp.single_apply]
      by_cases hp : p = (k, m')
      · subst hp; simp
      · simp only [Ne.symm hp, ↓reduceIte, mul_zero]
        by_contra hvp
        obtain ⟨hpμ, hpm⟩ := hcoord p hvp
        apply hp
        ext
        · omega
        · exact hpm

/-! ### Section 5: Part 4 (Crystal Basis `(L_x, Aff(B))`, `ℤ`-Covering, and Connectivity) -/

private lemma affKashiwaraE1_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affKashiwaraE1 n (Finsupp.single p c) =
      if 0 < p.1.val then
        Finsupp.single (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2) c
      else 0 := by
  unfold affKashiwaraE1; rw [Finsupp.sum_single_index]; split_ifs <;> simp

private lemma affKashiwaraF1_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affKashiwaraF1 n (Finsupp.single p c) =
      if h : p.1.val + 1 < n + 1 then Finsupp.single (⟨p.1.val + 1, h⟩, p.2) c else 0 := by
  unfold affKashiwaraF1; rw [Finsupp.sum_single_index]; split_ifs <;> simp

private lemma affKashiwaraE0_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affKashiwaraE0 n (Finsupp.single p c) =
      if h : p.1.val + 1 < n + 1 then Finsupp.single (⟨p.1.val + 1, h⟩, p.2 + 1) c else 0 := by
  unfold affKashiwaraE0; rw [Finsupp.sum_single_index]; split_ifs <;> simp

private lemma affKashiwaraF0_single (n : ℕ) (p : Fin (n + 1) × ℤ) (c : LaurentPolynomial ℚ) :
    affKashiwaraF0 n (Finsupp.single p c) =
      if 0 < p.1.val then
        Finsupp.single (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1) c
      else 0 := by
  unfold affKashiwaraF0; rw [Finsupp.sum_single_index]; split_ifs <;> simp

private lemma inAffLattice_zero (n : ℕ) : InAffLattice n 0 :=
  fun _ => isRegularAtZero_zero

private lemma inAffLattice_add {n : ℕ} {x y : AffMod n}
    (hx : InAffLattice n x) (hy : InAffLattice n y) : InAffLattice n (x + y) :=
  fun p => isRegularAtZero_add (hx p) (hy p)

private lemma inAffLattice_single {n : ℕ} (p : Fin (n + 1) × ℤ) {c : LaurentPolynomial ℚ}
    (hc : IsRegularAtZero c) : InAffLattice n (Finsupp.single p c) := fun r => by
  rw [Finsupp.single_apply]; split_ifs
  · exact hc
  · exact isRegularAtZero_zero

private lemma aff_sum_preserves_lattice {n : ℕ}
    (f : Fin (n + 1) × ℤ → LaurentPolynomial ℚ → AffMod n)
    (hf0 : ∀ p, f p 0 = 0)
    (hfadd : ∀ p a b, f p (a + b) = f p a + f p b)
    (hflat : ∀ p c, IsRegularAtZero c → InAffLattice n (f p c))
    (v : AffMod n) (hv : InAffLattice n v) : InAffLattice n (v.sum f) := by
  induction v using Finsupp.induction with
  | zero => simp [Finsupp.sum_zero_index, inAffLattice_zero]
  | single_add p a w hp ha ih =>
    rw [Finsupp.sum_add_index' hf0 hfadd, Finsupp.sum_single_index (hf0 p)]
    have ha_reg : IsRegularAtZero a := by
      have h := hv p
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hp, add_zero] at h
      exact h
    have hw_lat : InAffLattice n w := fun r => by
      by_cases hr : r = p
      · subst hr; rw [Finsupp.notMem_support_iff.mp hp]; exact isRegularAtZero_zero
      · have h := hv r
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hr, zero_add] at h
        exact h
    exact inAffLattice_add (hflat p a ha_reg) (ih hw_lat)

private lemma aff_modQ_single (n : ℕ) (p : Fin (n + 1) × ℤ) :
    affModQ n (Finsupp.single p (1 : LaurentPolynomial ℚ)) = affCrystalBasis n p := by
  funext r
  simp only [affModQ, affCrystalBasis, Finsupp.single_apply]
  by_cases h : p = r
  · subst h; simp [evalZero_one]
  · simp [h, Ne.symm h, evalZero_zero]

private lemma aff_part4 (n : ℕ) :
    (∀ v : AffMod n, InAffLattice n v →
      InAffLattice n (affKashiwaraE1 n v) ∧
      InAffLattice n (affKashiwaraF1 n v) ∧
      InAffLattice n (affKashiwaraE0 n v) ∧
      InAffLattice n (affKashiwaraF0 n v)) ∧
    (∀ p : Fin (n + 1) × ℤ,
      InAffLattice n (affBasis n p.1 p.2) ∧
      affModQ n (affBasis n p.1 p.2) = affCrystalBasis n p ∧
      affModQ n (affKashiwaraE1 n (affBasis n p.1 p.2)) =
        (affCrystalE n true p).elim 0 (affCrystalBasis n) ∧
      affModQ n (affKashiwaraF1 n (affBasis n p.1 p.2)) =
        (affCrystalF n true p).elim 0 (affCrystalBasis n) ∧
      affModQ n (affKashiwaraE0 n (affBasis n p.1 p.2)) =
        (affCrystalE n false p).elim 0 (affCrystalBasis n) ∧
      affModQ n (affKashiwaraF0 n (affBasis n p.1 p.2)) =
        (affCrystalF n false p).elim 0 (affCrystalBasis n)) ∧
    (∀ (i : Bool) (p r : Fin (n + 1) × ℤ),
      affCrystalF n i p = some r ↔ affCrystalE n i r = some p) ∧
    (∀ (p r : Fin (n + 1) × ℤ),
      affCrystalF n true p = some r →
        affWt n r = ((affWt n p).1 - 2, (affWt n p).2)) ∧
    (∀ (p r : Fin (n + 1) × ℤ),
      affCrystalF n false p = some r →
        affWt n r = ((affWt n p).1 + 2, (affWt n p).2 - 1)) ∧
    (∀ (i : Bool) (p : Fin (n + 1) × ℤ),
      (affCrystalF n i p).map Prod.fst = evalCrystalF n i p.1 ∧
      (affCrystalE n i p).map Prod.fst = evalCrystalE n i p.1) ∧
    ((∀ p r : Fin (n + 1) × ℤ, Relation.ReflTransGen (AffCrystalAdj n) p r) ↔ 1 ≤ n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact aff_sum_preserves_lattice _ (fun _ => by split_ifs <;> simp)
        (fun _ _ _ => by split_ifs <;> simp [Finsupp.single_add])
        (fun _ _ hc => by split_ifs; exact inAffLattice_single _ hc; exact inAffLattice_zero n)
        v hv
    · exact aff_sum_preserves_lattice _ (fun _ => by split_ifs <;> simp)
        (fun _ _ _ => by split_ifs <;> simp [Finsupp.single_add])
        (fun _ _ hc => by split_ifs; exact inAffLattice_single _ hc; exact inAffLattice_zero n)
        v hv
    · exact aff_sum_preserves_lattice _ (fun _ => by split_ifs <;> simp)
        (fun _ _ _ => by split_ifs <;> simp [Finsupp.single_add])
        (fun _ _ hc => by split_ifs; exact inAffLattice_single _ hc; exact inAffLattice_zero n)
        v hv
    · exact aff_sum_preserves_lattice _ (fun _ => by split_ifs <;> simp)
        (fun _ _ _ => by split_ifs <;> simp [Finsupp.single_add])
        (fun _ _ hc => by split_ifs; exact inAffLattice_single _ hc; exact inAffLattice_zero n)
        v hv
  · intro p
    refine ⟨inAffLattice_single (p.1, p.2) isRegularAtZero_one, aff_modQ_single n p, ?_, ?_, ?_, ?_⟩
    · unfold affBasis; rw [affKashiwaraE1_single]
      simp only [affCrystalE, ↓reduceIte]
      split_ifs
      · exact aff_modQ_single n _
      · funext r; simp [affModQ, evalZero_zero]
    · unfold affBasis; rw [affKashiwaraF1_single]
      simp only [affCrystalF, ↓reduceIte]
      split_ifs
      · exact aff_modQ_single n _
      · funext r; simp [affModQ, evalZero_zero]
    · unfold affBasis; rw [affKashiwaraE0_single]
      simp only [affCrystalE, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact aff_modQ_single n _
      · funext r; simp [affModQ, evalZero_zero]
    · unfold affBasis; rw [affKashiwaraF0_single]
      simp only [affCrystalF, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact aff_modQ_single n _
      · funext r; simp [affModQ, evalZero_zero]
  · intro i p r
    cases i <;> simp only [affCrystalF, affCrystalE, Bool.false_eq_true, ↓reduceIte]
    · constructor <;> intro h
      · split_ifs at h with hp
        cases h
        have hr : p.1.val - 1 + 1 < n + 1 := by have := p.1.isLt; omega
        simp only [hr, ↓reduceDIte, Option.some.injEq]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
      · split_ifs at h with hr
        cases h
        have hp : 0 < r.1.val + 1 := Nat.succ_pos _
        simp only [hp, ↓reduceIte, Option.some.injEq]
        exact Prod.ext (Fin.ext rfl) (by dsimp; omega)
    · constructor <;> intro h
      · split_ifs at h with hp
        cases h
        have hr : 0 < p.1.val + 1 := Nat.succ_pos _
        simp only [hr, ↓reduceIte, Option.some.injEq]
        exact Prod.ext (Fin.ext rfl) rfl
      · split_ifs at h with hr
        cases h
        have hp : r.1.val - 1 + 1 < n + 1 := by have := r.1.isLt; omega
        simp only [hp, ↓reduceDIte, Option.some.injEq]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · intro p r h
    simp only [affCrystalF, ↓reduceIte] at h
    split_ifs at h with hp
    cases h
    simp only [affWt, Prod.mk.injEq, and_true]
    push_cast; ring
  · intro p r h
    simp only [affCrystalF, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hp
    cases h
    simp only [affWt, Prod.mk.injEq, and_true]
    rw [Nat.cast_sub hp]; push_cast; ring
  · intro i p
    cases i <;> simp only [affCrystalF, affCrystalE, evalCrystalF, evalCrystalE,
      Bool.false_eq_true, ↓reduceIte] <;> constructor <;> split_ifs <;> rfl
  · constructor
    · intro hconn
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      have hno : ∀ a b : Fin 1 × ℤ, ¬ AffCrystalAdj 0 a b := by
        rintro a b ⟨i, hi | hi⟩ <;> cases i <;>
          simp only [affCrystalF, Bool.false_eq_true, ↓reduceIte] at hi
        · split_ifs at hi with ha
          have := a.1.isLt; omega
        · split_ifs at hi with hb
          have := b.1.isLt; omega
        · split_ifs at hi with ha
          have := a.1.isLt; omega
        · split_ifs at hi with hb
          have := b.1.isLt; omega
      have hreach := hconn (⟨0, Nat.zero_lt_succ 0⟩, 0) (⟨0, Nat.zero_lt_succ 0⟩, 1)
      cases hreach with
      | tail _ hstep => exact hno _ _ hstep
    · intro hn p r
      have hsymm : ∀ a b, AffCrystalAdj n a b → AffCrystalAdj n b a := by
        rintro a b ⟨i, h | h⟩
        · exact ⟨i, Or.inr h⟩
        · exact ⟨i, Or.inl h⟩
      have hrt_symm : ∀ a b,
          Relation.ReflTransGen (AffCrystalAdj n) a b →
          Relation.ReflTransGen (AffCrystalAdj n) b a := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsymm _ _ hstep)).trans ih
      -- Step 1: every (k, m) is connected to (0, m) via k applications of f₁
      have hto0 : ∀ (k : ℕ) (hk : k < n + 1) (m : ℤ),
          Relation.ReflTransGen (AffCrystalAdj n) (⟨0, Nat.zero_lt_succ n⟩, m) (⟨k, hk⟩, m) := by
        intro k
        induction k with
        | zero => intro _ m; exact .refl
        | succ k ih =>
          intro hk m
          have hk' : k < n + 1 := by omega
          refine (ih hk' m).tail ⟨true, Or.inl ?_⟩
          simp only [affCrystalF, ↓reduceIte, hk, ↓reduceDIte]
      -- Step 2: (0, m) is connected to (0, m - 1) in 2 steps: (0, m) -f₁-> (1, m) -f₀-> (0, m - 1)
      have hstep_dec : ∀ m : ℤ,
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, m) (⟨0, Nat.zero_lt_succ n⟩, m - 1) := by
        intro m
        have h1lt : 1 < n + 1 := by omega
        have s1 : AffCrystalAdj n (⟨0, Nat.zero_lt_succ n⟩, m) (⟨1, h1lt⟩, m) := by
          refine ⟨true, Or.inl ?_⟩
          simp only [affCrystalF, ↓reduceIte, h1lt, ↓reduceDIte]
        have s2 : AffCrystalAdj n (⟨1, h1lt⟩, m) (⟨0, Nat.zero_lt_succ n⟩, m - 1) := by
          refine ⟨false, Or.inl ?_⟩
          simp only [affCrystalF, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_one]
        exact (Relation.ReflTransGen.single s1).tail s2
      have hstep_inc : ∀ m : ℤ,
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, m) (⟨0, Nat.zero_lt_succ n⟩, m + 1) := fun m => by
        have h := hrt_symm _ _ (hstep_dec (m + 1))
        simpa using h
      -- Step 3: (0, m₁) is connected to (0, m₂) for all m₁, m₂ : ℤ
      have hshift : ∀ (m₁ m₂ : ℤ),
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, m₁) (⟨0, Nat.zero_lt_succ n⟩, m₂) := by
        have hnat : ∀ (d : ℕ) (m : ℤ),
            Relation.ReflTransGen (AffCrystalAdj n)
              (⟨0, Nat.zero_lt_succ n⟩, m) (⟨0, Nat.zero_lt_succ n⟩, m + (d : ℤ)) := by
          intro d
          induction d with
          | zero => intro m; simpa using Relation.ReflTransGen.refl
          | succ d ih =>
            intro m
            have h := (ih m).trans (hstep_inc (m + (d : ℤ)))
            have heq : m + (d : ℤ) + 1 = m + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
            rwa [heq] at h
        intro m₁ m₂
        by_cases hle : m₁ ≤ m₂
        · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
          have heq : m₂ = m₁ + (d : ℤ) := by omega
          rw [heq]; exact hnat d m₁
        · have hle' : m₂ ≤ m₁ := by omega
          obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle')
          have heq : m₁ = m₂ + (d : ℤ) := by omega
          rw [heq]; exact hrt_symm _ _ (hnat d m₂)
      exact ((hrt_symm _ _ (hto0 p.1.val p.1.isLt p.2)).trans (hshift p.2 r.2)).trans
        (hto0 r.1.val r.1.isLt r.2)

/-! ### Section 6: `theorem main` -/

private theorem main :
    (∀ (n : ℕ) (v : EvalMod n),
      evalT0 n (evalT1 n v) = v ∧
      evalT1 n (evalT0 n v) = v ∧
      evalT1 n (evalE1 n v) = (T 2 : LaurentPolynomial ℚ) • evalE1 n (evalT1 n v) ∧
      evalT1 n (evalF1 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF1 n (evalT1 n v) ∧
      evalT0 n (evalE0 n v) = (T 2 : LaurentPolynomial ℚ) • evalE0 n (evalT0 n v) ∧
      evalT0 n (evalF0 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF0 n (evalT0 n v) ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) =
        evalT1 n v - evalT0 n v ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v)) =
        evalT0 n v - evalT1 n v ∧
      evalE0 n (evalF1 n v) = evalF1 n (evalE0 n v) ∧
      evalE1 n (evalF0 n v) = evalF0 n (evalE1 n v) ∧
      evalE1 n (evalE1 n (evalE1 n (evalE0 n v)))
        - qInt 3 • evalE1 n (evalE1 n (evalE0 n (evalE1 n v)))
        + qInt 3 • evalE1 n (evalE0 n (evalE1 n (evalE1 n v)))
        - evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) = 0 ∧
      evalE0 n (evalE0 n (evalE0 n (evalE1 n v)))
        - qInt 3 • evalE0 n (evalE0 n (evalE1 n (evalE0 n v)))
        + qInt 3 • evalE0 n (evalE1 n (evalE0 n (evalE0 n v)))
        - evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) = 0) ∧
    (∀ (n : ℕ),
      (∀ v : EvalMod n, InEvalLattice n v →
        InEvalLattice n (evalKashiwaraE1 n v) ∧
        InEvalLattice n (evalKashiwaraF1 n v) ∧
        InEvalLattice n (evalKashiwaraE0 n v) ∧
        InEvalLattice n (evalKashiwaraF0 n v)) ∧
      (∀ k : Fin (n + 1),
        InEvalLattice n (evalBasis n k) ∧
        evalModQ n (evalBasis n k) = evalCrystalBasis n k ∧
        evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
          (evalCrystalE n true k).elim 0 (evalCrystalBasis n) ∧
        evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
          (evalCrystalF n true k).elim 0 (evalCrystalBasis n) ∧
        evalModQ n (evalKashiwaraE0 n (evalBasis n k)) =
          (evalCrystalE n false k).elim 0 (evalCrystalBasis n) ∧
        evalModQ n (evalKashiwaraF0 n (evalBasis n k)) =
          (evalCrystalF n false k).elim 0 (evalCrystalBasis n)) ∧
      (∀ (i : Bool) (b b' : Fin (n + 1)),
        evalCrystalF n i b = some b' ↔ evalCrystalE n i b' = some b) ∧
      (∀ (b b' : Fin (n + 1)),
        evalCrystalF n false b = some b' ↔ evalCrystalF n true b' = some b) ∧
      (∀ (i : Bool) (b : Fin (n + 1)),
        (evalPhi n i b : ℤ) - (evalEps n i b : ℤ) = evalWt n i b) ∧
      (∀ b : Fin (n + 1),
        evalEps n false b + evalEps n true b = n ∧
        evalPhi n false b + evalPhi n true b = n) ∧
      (∀ a : Fin (n + 1),
        ∃! b : Fin (n + 1), evalEps n false b = n - a.val ∧ evalEps n true b = a.val)) ∧
    (∀ (n : ℕ),
      (∀ v : AffMod n,
        affT0 n (affT1 n v) = v ∧
        affT1 n (affT0 n v) = v ∧
        affD n (affE1 n v) = affE1 n (affD n v) ∧
        affD n (affF1 n v) = affF1 n (affD n v) ∧
        affD n (affE0 n v) = (T 1 : LaurentPolynomial ℚ) • affE0 n (affD n v) ∧
        affD n (affF0 n v) = (T (-1) : LaurentPolynomial ℚ) • affF0 n (affD n v) ∧
        (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affF1 n v) - affF1 n (affE1 n v)) =
          affT1 n v - affT0 n v ∧
        (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE0 n (affF0 n v) - affF0 n (affE0 n v)) =
          affT0 n v - affT1 n v ∧
        affE0 n (affF1 n v) = affF1 n (affE0 n v) ∧
        affE1 n (affF0 n v) = affF0 n (affE1 n v) ∧
        affE1 n (affE1 n (affE1 n (affE0 n v)))
          - qInt 3 • affE1 n (affE1 n (affE0 n (affE1 n v)))
          + qInt 3 • affE1 n (affE0 n (affE1 n (affE1 n v)))
          - affE0 n (affE1 n (affE1 n (affE1 n v))) = 0 ∧
        affE0 n (affE0 n (affE0 n (affE1 n v)))
          - qInt 3 • affE0 n (affE0 n (affE1 n (affE0 n v)))
          + qInt 3 • affE0 n (affE1 n (affE0 n (affE0 n v)))
          - affE1 n (affE0 n (affE0 n (affE0 n v))) = 0) ∧
      (∀ S : Finset (AffMod n), ∃ w : AffMod n,
        ∀ c : S → LaurentPolynomial ℚ, ∑ s : S, c s • (s : AffMod n) ≠ w) ∧
      (∀ (μ m : ℤ) (v : AffMod n),
        affT1 n v = (T μ : LaurentPolynomial ℚ) • v → affD n v = (T m : LaurentPolynomial ℚ) • v →
        (∃ k : Fin (n + 1), (n : ℤ) - 2 * (k.val : ℤ) = μ ∧
          v = (v (k, m)) • affBasis n k m) ∨ v = 0)) ∧
    (∀ (n : ℕ),
      (∀ v : AffMod n, InAffLattice n v →
        InAffLattice n (affKashiwaraE1 n v) ∧
        InAffLattice n (affKashiwaraF1 n v) ∧
        InAffLattice n (affKashiwaraE0 n v) ∧
        InAffLattice n (affKashiwaraF0 n v)) ∧
      (∀ p : Fin (n + 1) × ℤ,
        InAffLattice n (affBasis n p.1 p.2) ∧
        affModQ n (affBasis n p.1 p.2) = affCrystalBasis n p ∧
        affModQ n (affKashiwaraE1 n (affBasis n p.1 p.2)) =
          (affCrystalE n true p).elim 0 (affCrystalBasis n) ∧
        affModQ n (affKashiwaraF1 n (affBasis n p.1 p.2)) =
          (affCrystalF n true p).elim 0 (affCrystalBasis n) ∧
        affModQ n (affKashiwaraE0 n (affBasis n p.1 p.2)) =
          (affCrystalE n false p).elim 0 (affCrystalBasis n) ∧
        affModQ n (affKashiwaraF0 n (affBasis n p.1 p.2)) =
          (affCrystalF n false p).elim 0 (affCrystalBasis n)) ∧
      (∀ (i : Bool) (p r : Fin (n + 1) × ℤ),
        affCrystalF n i p = some r ↔ affCrystalE n i r = some p) ∧
      (∀ (p r : Fin (n + 1) × ℤ),
        affCrystalF n true p = some r →
          affWt n r = ((affWt n p).1 - 2, (affWt n p).2)) ∧
      (∀ (p r : Fin (n + 1) × ℤ),
        affCrystalF n false p = some r →
          affWt n r = ((affWt n p).1 + 2, (affWt n p).2 - 1)) ∧
      (∀ (i : Bool) (p : Fin (n + 1) × ℤ),
        (affCrystalF n i p).map Prod.fst = evalCrystalF n i p.1 ∧
        (affCrystalE n i p).map Prod.fst = evalCrystalE n i p.1) ∧
      ((∀ p r : Fin (n + 1) × ℤ, Relation.ReflTransGen (AffCrystalAdj n) p r) ↔ 1 ≤ n)) :=
  ⟨eval_part1, eval_part2, aff_part3, aff_part4⟩

end OMA.P_mo_145101

theorem OMA.solution : type_of% @OMA.S_mo_145101.main := OMA.P_mo_145101.main
