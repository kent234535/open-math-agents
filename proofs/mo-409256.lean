import OMAStatements.S_mo_409256

/-!
# Proof of mo-409256: Drinfel'd polynomials for evaluation representations of U_q(L g)

Purely constructive proof (axioms `[propext, Quot.sound]`, zero custom structures) of
the main theorem for mo-409256.
-/

namespace OMA.P_mo_409256

open OMA.S_mo_409256

section RingAndSumLemmas

variable {R : Type*} [CommRing R]

private lemma neg_mul_r (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← add_mul, neg_add_cancel, zero_mul]
  calc (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

private lemma mul_neg_r (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private lemma neg_add_r (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private lemma sub_eq_add_neg_r (a b : R) : a - b = a + -b :=
  sub_eq_add_neg a b

private lemma sumNat_congr {n : ℕ} {f g : ℕ → R} (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private lemma sumNat_zero (n : ℕ) : sumNat n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih, add_zero]

private lemma sumNat_add (n : ℕ) (f g : ℕ → R) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => simp only [sumNat, add_zero]
  | succ m ih =>
    simp only [sumNat, ih]
    rw [add_assoc, ← add_assoc (sumNat m g) (f m), add_comm (sumNat m g) (f m),
      add_assoc (f m), ← add_assoc]

private lemma sumNat_mul_left (n : ℕ) (c : R) (f : ℕ → R) :
    c * sumNat n f = sumNat n (fun k => c * f k) := by
  induction n with
  | zero => simp only [sumNat, mul_zero]
  | succ m ih => simp only [sumNat, mul_add, ih]

private lemma sumNat_mul_right (n : ℕ) (f : ℕ → R) (c : R) :
    sumNat n f * c = sumNat n (fun k => f k * c) := by
  induction n with
  | zero => simp only [sumNat, zero_mul]
  | succ m ih => simp only [sumNat, add_mul, ih]

private lemma sumNat_succ_shift (n : ℕ) (f : ℕ → R) :
    sumNat (n + 1) f = f 0 + sumNat n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp only [sumNat, zero_add, add_zero]
  | succ m ih =>
    change sumNat (m + 1) f + f (m + 1) = f 0 + (sumNat m (fun k => f (k + 1)) + f (m + 1))
    rw [ih, add_assoc]

private lemma sumNat_rev (k : ℕ) (f : ℕ → R) :
    sumNat (k + 1) f = sumNat (k + 1) (fun j => f (k - j)) := by
  induction k generalizing f with
  | zero => simp only [sumNat, Nat.sub_zero]
  | succ m ih =>
    rw [sumNat_succ_shift (m + 1) (fun j => f (m + 1 - j))]
    simp only [Nat.sub_zero]
    have hstep : sumNat (m + 1) (fun j => f (m + 1 - (j + 1))) =
        sumNat (m + 1) (fun j => f (m - j)) :=
      sumNat_congr (fun j _ => by simp only [Nat.succ_sub_succ_eq_sub])
    rw [hstep, ← ih f, add_comm]
    rfl

private lemma sumNat_single {n : ℕ} (j₀ : ℕ) (hj₀ : j₀ < n) (f : ℕ → R)
    (hzero : ∀ j, j < n → j ≠ j₀ → f j = 0) :
    sumNat n f = f j₀ := by
  induction n with
  | zero => exact absurd hj₀ (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [sumNat]
    by_cases h : j₀ = m
    · subst h
      have hz : sumNat j₀ f = 0 := by
        rw [sumNat_congr (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)),
          sumNat_zero]
      rw [hz, zero_add]
    · have hjlt : j₀ < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₀) h
      have hfm : f m = 0 := hzero m (Nat.lt_succ_self m) (fun hm => h hm.symm)
      rw [hfm, add_zero]
      exact ih hjlt (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)

private lemma sumNat_triangle_swap (k : ℕ) (F : ℕ → ℕ → R) :
    sumNat (k + 1) (fun j => sumNat (j + 1) (fun i => F i j)) =
    sumNat (k + 1) (fun i => sumNat (k - i + 1) (fun r => F i (i + r))) := by
  induction k with
  | zero =>
    simp only [sumNat, Nat.sub_zero, Nat.add_zero]
  | succ m ih =>
    change sumNat (m + 1) (fun j => sumNat (j + 1) (fun i => F i j)) +
        (sumNat (m + 1) (fun i => F i (m + 1)) + F (m + 1) (m + 1)) =
      sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun r => F i (i + r))) +
        sumNat (m + 1 - (m + 1) + 1) (fun r => F (m + 1) (m + 1 + r))
    rw [ih]
    have hsplit :
        sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun r => F i (i + r))) =
        sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun r => F i (i + r)) + F i (m + 1)) := by
      refine sumNat_congr (fun i hi => ?_)
      have hle : i ≤ m := Nat.lt_succ_iff.mp hi
      have hsub : m + 1 - i = (m - i) + 1 := Nat.succ_sub hle
      rw [hsub]
      change sumNat (m - i + 1) (fun r => F i (i + r)) + F i (i + (m - i + 1)) = _
      have hadd : i + (m - i + 1) = m + 1 := by omega
      rw [hadd]
    rw [hsplit, sumNat_add]
    have hlast : sumNat (m + 1 - (m + 1) + 1) (fun r => F (m + 1) (m + 1 + r)) =
        F (m + 1) (m + 1) := by
      rw [Nat.sub_self]
      simp only [sumNat, zero_add, Nat.add_zero]
    rw [hlast, add_assoc]

private lemma powNat_add (x : R) (a b : ℕ) :
    powNat x (a + b) = powNat x a * powNat x b := by
  induction b with
  | zero => simp only [Nat.add_zero, powNat, mul_one]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [powNat, ih, mul_assoc]

private lemma zpowR_zero (q qInv : R) : zpowR q qInv 0 = 1 := rfl

private lemma zpowR_ofNat (q qInv : R) (n : ℕ) :
    zpowR q qInv (Int.ofNat n) = powNat q n := rfl

private lemma zpowR_succ {q qInv : R} (hq : q * qInv = 1) (z : ℤ) :
    zpowR q qInv (z + 1) = zpowR q qInv z * q := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change zpowR q qInv 0 = powNat qInv 1 * q
      simp only [zpowR_zero, powNat, one_mul, mul_comm qInv q, hq]
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      simp only [zpowR, powNat]
      rw [mul_assoc, mul_comm qInv q, hq, mul_one]

private lemma zpowR_pred {q qInv : R} (hq : q * qInv = 1) (z : ℤ) :
    zpowR q qInv (z - 1) = zpowR q qInv z * qInv := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change powNat qInv 1 = 1 * qInv
      simp only [powNat, one_mul]
    | succ m =>
      have h1 : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
      rw [h1]
      simp only [zpowR, powNat]
      rw [mul_assoc, hq, mul_one]
  | negSucc n =>
    have h1 : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [h1]
    rfl

private lemma zpowR_add_ofNat {q qInv : R} (hq : q * qInv = 1) (a : ℤ) (n : ℕ) :
    zpowR q qInv (a + Int.ofNat n) = zpowR q qInv a * powNat q n := by
  induction n with
  | zero =>
    change zpowR q qInv (a + 0) = zpowR q qInv a * 1
    rw [Int.add_zero, mul_one]
  | succ m ih =>
    have h1 : a + Int.ofNat (m + 1) = (a + Int.ofNat m) + 1 := by simp only [Int.ofNat_eq_natCast]; omega
    rw [h1, zpowR_succ hq, ih]
    simp only [powNat, mul_assoc]

private lemma zpowR_sub_ofNat {q qInv : R} (hq : q * qInv = 1) (a : ℤ) (n : ℕ) :
    zpowR q qInv (a - Int.ofNat n) = zpowR q qInv a * powNat qInv n := by
  induction n with
  | zero =>
    change zpowR q qInv (a - 0) = zpowR q qInv a * 1
    rw [Int.sub_zero, mul_one]
  | succ m ih =>
    have h1 : a - Int.ofNat (m + 1) = (a - Int.ofNat m) - 1 := by simp only [Int.ofNat_eq_natCast]; omega
    rw [h1, zpowR_pred hq, ih]
    simp only [powNat, mul_assoc]

private lemma zpowR_add {q qInv : R} (hq : q * qInv = 1) (a b : ℤ) :
    zpowR q qInv (a + b) = zpowR q qInv a * zpowR q qInv b := by
  cases b with
  | ofNat n => exact zpowR_add_ofNat hq a n
  | negSucc n =>
    have h1 : a + Int.negSucc n = a - Int.ofNat (n + 1) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [h1]
    exact zpowR_sub_ofNat hq a (n + 1)

end RingAndSumLemmas

section PolyRingLemmas

variable {R : Type*} [CommRing R]

private lemma polyMul_comm (f g : ℕ → R) : polyMul f g = polyMul g f := by
  funext k
  simp only [polyMul]
  rw [sumNat_rev k (fun j => f j * g (k - j))]
  refine sumNat_congr (fun j hj => ?_)
  have hle : j ≤ k := Nat.lt_succ_iff.mp hj
  rw [Nat.sub_sub_self hle, mul_comm]

private lemma polyMul_assoc (f g h : ℕ → R) :
    polyMul (polyMul f g) h = polyMul f (polyMul g h) := by
  funext k
  simp only [polyMul]
  have hL :
      sumNat (k + 1) (fun j => sumNat (j + 1) (fun i => f i * g (j - i)) * h (k - j)) =
      sumNat (k + 1) (fun j => sumNat (j + 1) (fun i => f i * (g (j - i) * h (k - j)))) := by
    refine sumNat_congr (fun j _ => ?_)
    rw [sumNat_mul_right]
    refine sumNat_congr (fun i _ => mul_assoc _ _ _)
  rw [hL, sumNat_triangle_swap k (fun i j => f i * (g (j - i) * h (k - j)))]
  refine sumNat_congr (fun i _ => ?_)
  rw [← sumNat_mul_left]
  congr 1
  refine sumNat_congr (fun r _ => ?_)
  have h1 : i + r - i = r := Nat.add_sub_cancel_left i r
  have h2 : k - (i + r) = k - i - r := (Nat.sub_sub k i r).symm
  rw [h1, h2]

private lemma polyMul_one_left (f : ℕ → R) : polyMul polyOne f = f := by
  funext k
  simp only [polyMul]
  rw [sumNat_single 0 (Nat.zero_lt_succ k) _ (fun j _ hj => by
    simp only [polyOne, if_neg hj, zero_mul])]
  simp only [polyOne, ↓reduceIte, one_mul, Nat.sub_zero]

private lemma polyMul_one_right (f : ℕ → R) : polyMul f polyOne = f := by
  rw [polyMul_comm, polyMul_one_left]

private lemma polyMul_zero_left (f : ℕ → R) : polyMul polyZero f = polyZero := by
  funext k
  simp only [polyMul, polyZero, zero_mul, sumNat_zero]

private lemma polyMul_add_left (f g h : ℕ → R) :
    polyMul f (polyAdd g h) = polyAdd (polyMul f g) (polyMul f h) := by
  funext k
  simp only [polyMul, polyAdd]
  rw [sumNat_congr (fun j _ => mul_add (f j) (g (k - j)) (h (k - j))), sumNat_add]

private lemma polyDilate_one (c : R) : polyDilate c (polyOne : ℕ → R) = polyOne := by
  funext k
  cases k with
  | zero => simp only [polyDilate, polyOne, powNat, ↓reduceIte, mul_one]
  | succ m => simp only [polyDilate, polyOne, Nat.succ_ne_zero, ↓reduceIte, mul_zero]

private lemma polyDilate_mul (c : R) (f g : ℕ → R) :
    polyDilate c (polyMul f g) = polyMul (polyDilate c f) (polyDilate c g) := by
  funext k
  simp only [polyDilate, polyMul]
  rw [sumNat_mul_left]
  refine sumNat_congr (fun j hj => ?_)
  have hle : j ≤ k := Nat.lt_succ_iff.mp hj
  have hpow : powNat c k = powNat c j * powNat c (k - j) := by
    rw [← powNat_add, Nat.add_sub_of_le hle]
  rw [hpow]
  calc (powNat c j * powNat c (k - j)) * (f j * g (k - j))
      = (powNat c j * f j) * (powNat c (k - j) * g (k - j)) := by
        rw [mul_assoc, ← mul_assoc (powNat c (k - j)), mul_comm (powNat c (k - j)) (f j),
          mul_assoc (f j), ← mul_assoc]

private lemma drinfeldProd_append (l₁ l₂ : List R) :
    drinfeldProd (l₁ ++ l₂) = polyMul (drinfeldProd l₁) (drinfeldProd l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, drinfeldProd, polyMul_one_left]
  | cons x xs ih =>
    simp only [List.cons_append, drinfeldProd, ih, polyMul_assoc]

private lemma polySmul_mul_left (s : R) (f g : ℕ → R) :
    polySmul s (polyMul f g) = polyMul (polySmul s f) g := by
  funext k
  simp only [polySmul, polyMul]
  rw [sumNat_mul_left]
  refine sumNat_congr (fun j _ => (mul_assoc _ _ _).symm)

private lemma polySmul_mul_right (s : R) (f g : ℕ → R) :
    polySmul s (polyMul f g) = polyMul f (polySmul s g) := by
  rw [polyMul_comm, polySmul_mul_left, polyMul_comm]

private lemma polySmul_smul (s t : R) (f : ℕ → R) :
    polySmul s (polySmul t f) = polySmul (s * t) f := by
  funext k
  simp only [polySmul, mul_assoc]

private lemma polySmul_one_scalar (f : ℕ → R) : polySmul (1 : R) f = f := by
  funext k
  simp only [polySmul, one_mul]

private lemma polySmul_polyLinearAB (s a b : R) :
    polySmul s (polyLinearAB a b) = polyLinearAB (s * a) (s * b) := by
  funext k
  cases k with
  | zero => simp only [polySmul, polyLinearAB, ↓reduceIte, mul_neg_r]
  | succ m =>
    cases m with
    | zero =>
      have h10 : (0 + 1 : ℕ) ≠ 0 := by omega
      simp only [polySmul, polyLinearAB, if_neg h10, ↓reduceIte]
    | succ r =>
      have h0 : r + 1 + 1 ≠ 0 := by omega
      have h1 : r + 1 + 1 ≠ 1 := by omega
      simp only [polySmul, polyLinearAB, if_neg h0, if_neg h1, mul_zero]

private lemma polyLinear_eq_linearAB (x : R) :
    polyLinear x = polyLinearAB (1 : R) x := by
  funext k
  cases k with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ r => rfl

private lemma polyDilate_polyLinear (c x : R) :
    polyDilate c (polyLinear x) = polyLinearAB c x := by
  funext k
  cases k with
  | zero => simp only [polyDilate, polyLinear, polyLinearAB, powNat, ↓reduceIte, one_mul]
  | succ m =>
    cases m with
    | zero =>
      have h10 : (0 + 1 : ℕ) ≠ 0 := by omega
      simp only [polyDilate, polyLinear, polyLinearAB, powNat, if_neg h10, ↓reduceIte,
        one_mul, mul_one]
    | succ r =>
      have h0 : r + 1 + 1 ≠ 0 := by omega
      have h1 : r + 1 + 1 ≠ 1 := by omega
      simp only [polyDilate, polyLinear, polyLinearAB, if_neg h0, if_neg h1, mul_zero]

private lemma polySmul_polyDilate_polyLinear {q qInv : R} (hq : q * qInv = 1) (x : R) :
    polySmul q (polyDilate qInv (polyLinear x)) = polyLinear (q * x) := by
  rw [polyDilate_polyLinear, polySmul_polyLinearAB, hq, ← polyLinear_eq_linearAB]

private lemma polyDilate_q_polyLinear {q qInv : R} (hq : q * qInv = 1) (x : R) :
    polyDilate q (polyLinear x) = polySmul q (polyLinear (qInv * x)) := by
  rw [polyDilate_polyLinear, polyLinear_eq_linearAB, polySmul_polyLinearAB, mul_one,
    ← mul_assoc, hq, one_mul]

private lemma polyMul_polyLinear_coeff (x : R) (p : ℕ → R) (k : ℕ) :
    polyMul (polyLinear x) p k =
      if k = 0 then -x * p 0 else p (k - 1) + -x * p k := by
  cases k with
  | zero =>
    simp only [polyMul, sumNat, polyLinear, ↓reduceIte, Nat.sub_zero, zero_add]
  | succ m =>
    simp only [polyMul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [sumNat_succ_shift (m + 1), sumNat_succ_shift m]
    have hrest : sumNat m (fun j => polyLinear x (j + 1 + 1) * p (m + 1 - (j + 1 + 1))) = 0 := by
      rw [sumNat_congr (g := fun _ => (0 : R)) (fun j _ => by
        have h0 : j + 1 + 1 ≠ 0 := by omega
        have h1 : j + 1 + 1 ≠ 1 := by omega
        simp only [polyLinear, if_neg h0, if_neg h1, zero_mul]),
        sumNat_zero]
    rw [hrest, add_zero]
    have h10 : (0 + 1 : ℕ) ≠ 0 := by omega
    simp only [polyLinear, ↓reduceIte, if_neg h10, one_mul, Nat.sub_zero,
      Nat.add_sub_cancel, add_comm]

end PolyRingLemmas

section DrinfeldEquation

variable {R : Type*} [CommRing R]

private lemma qString_succ (q qInv x0 : R) (m : ℕ) :
    qString q qInv x0 (m + 1) =
      qString q qInv x0 m ++ [x0 * zpowR q qInv (-2 * Int.ofNat m)] := by
  simp only [qString, List.range_succ, List.map_append, List.map_cons, List.map_nil]

private lemma qString_telescoping {q qInv : R} (hq : q * qInv = 1) (x0 : R) (m : ℕ) :
    polyMul
      (polyLinearAB (powNat q m)
        (powNat q m * (x0 * zpowR q qInv (1 - 2 * Int.ofNat m))))
      (polySmul (powNat q m) (polyDilate qInv (drinfeldProd (qString q qInv x0 m)))) =
    polyMul
      (polyLinear (x0 * q))
      (polyDilate q (drinfeldProd (qString q qInv x0 m))) := by
  induction m with
  | zero =>
    have h1 : (1 - 2 * Int.ofNat 0 : ℤ) = 1 := rfl
    rw [h1]
    simp only [qString, List.range_zero, List.map_nil, drinfeldProd, powNat, zpowR, one_mul,
      polySmul_one_scalar, polyDilate_one, polyMul_one_right, polyLinear_eq_linearAB]
  | succ m ih =>
    let y : R := x0 * zpowR q qInv (-2 * Int.ofNat m)
    let Pm : ℕ → R := drinfeldProd (qString q qInv x0 m)
    have hPsucc : drinfeldProd (qString q qInv x0 (m + 1)) =
        polyMul Pm (polyLinear y) := by
      rw [qString_succ, drinfeldProd_append]
      simp only [drinfeldProd, polyMul_one_right]
      rfl
    have hqy : q * y = x0 * zpowR q qInv (1 - 2 * Int.ofNat m) := by
      have hexp : 1 - 2 * Int.ofNat m = -2 * Int.ofNat m + 1 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [hexp, zpowR_succ hq]
      dsimp only [y]
      rw [mul_comm q, mul_assoc]
    have hqInvy : qInv * y = x0 * zpowR q qInv (1 - 2 * Int.ofNat (m + 1)) := by
      have hexp : 1 - 2 * Int.ofNat (m + 1) = -2 * Int.ofNat m - 1 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [hexp, zpowR_pred hq]
      dsimp only [y]
      rw [mul_comm qInv, mul_assoc]
    have hLHS_dil :
        polySmul (powNat q (m + 1)) (polyDilate qInv (polyMul Pm (polyLinear y))) =
        polyMul (polySmul (powNat q m) (polyDilate qInv Pm)) (polyLinear (q * y)) := by
      rw [polyDilate_mul]
      simp only [powNat]
      rw [← polySmul_smul, polySmul_mul_right, polySmul_mul_left,
        polySmul_polyDilate_polyLinear hq]
    have hRHS_dil :
        polyDilate q (polyMul Pm (polyLinear y)) =
        polyMul (polyDilate q Pm) (polySmul q (polyLinear (qInv * y))) := by
      rw [polyDilate_mul, polyDilate_q_polyLinear hq]
    have hLinFactor :
        polyLinearAB (powNat q (m + 1))
          (powNat q (m + 1) * (x0 * zpowR q qInv (1 - 2 * Int.ofNat (m + 1)))) =
        polySmul (powNat q m) (polySmul q (polyLinear (qInv * y))) := by
      rw [← hqInvy, polyLinear_eq_linearAB, polySmul_polyLinearAB, polySmul_polyLinearAB,
        mul_one]
      simp only [powNat, mul_assoc]
    rw [hPsucc, hLHS_dil, hRHS_dil, hLinFactor]
    calc polyMul (polySmul (powNat q m) (polySmul q (polyLinear (qInv * y))))
          (polyMul (polySmul (powNat q m) (polyDilate qInv Pm)) (polyLinear (q * y)))
        = polyMul (polySmul q (polyLinear (qInv * y)))
            (polyMul (polySmul (powNat q m) (polyLinear (q * y)))
              (polySmul (powNat q m) (polyDilate qInv Pm))) := by
          rw [← polySmul_mul_left, polySmul_mul_right,
            polyMul_comm (polySmul (powNat q m) (polyDilate qInv Pm)),
            polySmul_mul_left]
      _ = polyMul (polySmul q (polyLinear (qInv * y)))
            (polyMul (polyLinearAB (powNat q m) (powNat q m * (x0 * zpowR q qInv (1 - 2 * Int.ofNat m))))
              (polySmul (powNat q m) (polyDilate qInv Pm))) := by
          congr 2
          rw [hqy, polyLinear_eq_linearAB, polySmul_polyLinearAB, mul_one]
      _ = polyMul (polySmul q (polyLinear (qInv * y)))
            (polyMul (polyLinear (x0 * q)) (polyDilate q Pm)) := by
          rw [ih]
      _ = polyMul (polyLinear (x0 * q))
            (polyMul (polyDilate q Pm) (polySmul q (polyLinear (qInv * y)))) := by
          rw [polyMul_comm (polySmul q (polyLinear (qInv * y))), polyMul_assoc]

private lemma evalDrinfeld_equation {q qInv aInv : R} (hq : q * qInv = 1)
    (n : ℕ) (lam : Fin (n + 1) → ℤ)
    (hdom : ∀ i : Fin n, lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    (c : Fin n → ℤ) (i : Fin n) :
    polyMul
      (polyLinearAB
        (zpowR q qInv (c i - lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
        (aInv * zpowR q qInv (lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))
      (polySmul (powNat q (dynkinLabel n lam i))
        (polyDilate qInv (evalDrinfeldPoly q qInv aInv n lam c i))) =
    polyMul
      (polyLinearAB
        (zpowR q qInv (c i - lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (aInv * zpowR q qInv (lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
      (polyDilate q (evalDrinfeldPoly q qInv aInv n lam c i)) := by
  let li : ℤ := lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let li1 : ℤ := lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  let m : ℕ := dynkinLabel n lam i
  have hm_int : Int.ofNat m = li - li1 := by
    have hle : li1 ≤ li := hdom i
    dsimp only [m, dynkinLabel, li, li1]
    simp only [Int.ofNat_eq_natCast]
    omega
  let x0 : R := aInv * zpowR q qInv (2 * li - c i - 1)
  have htel := qString_telescoping hq x0 m
  have hscaled := congrArg (polySmul (zpowR q qInv (c i - li))) htel
  rw [polySmul_mul_left, polySmul_mul_left, polySmul_polyLinearAB,
    polyLinear_eq_linearAB, polySmul_polyLinearAB, mul_one] at hscaled
  have hLa : zpowR q qInv (c i - li) * powNat q m = zpowR q qInv (c i - li1) := by
    rw [← zpowR_ofNat q qInv m, ← zpowR_add hq, hm_int]
    have hexp : c i - li + (li - li1) = c i - li1 := by omega
    rw [hexp]
  have hLb :
      zpowR q qInv (c i - li) *
        (powNat q m * (x0 * zpowR q qInv (1 - 2 * Int.ofNat m))) =
      aInv * zpowR q qInv li1 := by
    rw [← mul_assoc, hLa]
    dsimp only [x0]
    rw [← mul_assoc, ← mul_assoc, mul_comm (zpowR q qInv (c i - li1)) aInv, mul_assoc aInv,
      mul_assoc aInv, ← zpowR_add hq, ← zpowR_add hq, hm_int]
    have hexp : c i - li1 + (2 * li - c i - 1) + (1 - 2 * (li - li1)) = li1 := by omega
    rw [hexp]
  have hRb : zpowR q qInv (c i - li) * (x0 * q) = aInv * zpowR q qInv li := by
    dsimp only [x0]
    rw [mul_assoc aInv, ← mul_assoc, mul_comm (zpowR q qInv (c i - li)) aInv,
      mul_assoc aInv, ← zpowR_succ hq, ← zpowR_add hq]
    have hexp : c i - li + (2 * li - c i - 1 + 1) = li := by omega
    rw [hexp]
  rw [hLa, hLb, hRb] at hscaled
  exact hscaled

private lemma evalDrinfeldRoots_lattice {q qInv aInv : R} (hq : q * qInv = 1)
    (n : ℕ) (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n)
    (x : R) (hx : x ∈ evalDrinfeldRoots q qInv aInv n lam c i) :
    ∃ e : ℤ, x = aInv * zpowR q qInv e := by
  simp only [evalDrinfeldRoots, qString, List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  refine ⟨2 * lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - c i - 1 + -2 * Int.ofNat k, ?_⟩
  rw [mul_assoc, ← zpowR_add hq]

end DrinfeldEquation

section SpecializationsAndKR

variable {R : Type*} [CommRing R]

private lemma sl2_roots {q qInv aInv : R} (hq : q * qInv = 1) (d : ℕ) :
    evalDrinfeldRoots q qInv aInv 1
      (fun j => if j.1 = 0 then (d : ℤ) else 0)
      (fun _ => (d : ℤ))
      ⟨0, Nat.zero_lt_one⟩ =
    (List.range d).map (fun (k : ℕ) => aInv * zpowR q qInv (Int.ofNat d - 1 - 2 * Int.ofNat k)) := by
  have hlabel : dynkinLabel 1 (fun j => if j.1 = 0 then (d : ℤ) else 0) ⟨0, Nat.zero_lt_one⟩ = d := by
    simp only [dynkinLabel, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      Int.sub_zero]
    rfl
  simp only [evalDrinfeldRoots, qString, hlabel, ↓reduceIte]
  refine List.map_congr_left (fun k _ => ?_)
  rw [mul_assoc, ← zpowR_add hq]
  have hexp : 2 * (d : ℤ) - (d : ℤ) - 1 + -2 * Int.ofNat k =
      Int.ofNat d - 1 - 2 * Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hexp]

private lemma kr_off_diag (q qInv aInv : R) (n : ℕ) (i j : Fin n) (m : ℕ)
    (c : Fin n → ℤ) (hne : j ≠ i) :
    krDrinfeldPoly q qInv aInv n i m c j = polyOne := by
  have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
  have hlabel : dynkinLabel n (krPartition n i m) j = 0 := by
    simp only [dynkinLabel, krPartition]
    by_cases hlt : j.1 < i.1
    · have h1 : j.1 ≤ i.1 := Nat.le_of_lt hlt
      have h2 : j.1 + 1 ≤ i.1 := hlt
      simp only [h1, h2, ↓reduceIte, Int.sub_self]
      rfl
    · have hgt : i.1 < j.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne_val.symm
      have h1 : ¬ j.1 ≤ i.1 := Nat.not_le_of_gt hgt
      have h2 : ¬ j.1 + 1 ≤ i.1 := Nat.not_le_of_gt (Nat.lt_succ_of_lt hgt)
      simp only [h1, h2, ↓reduceIte, Int.sub_self]
      rfl
  simp only [krDrinfeldPoly, evalDrinfeldPoly, evalDrinfeldRoots, hlabel, qString,
    List.range_zero, List.map_nil, drinfeldProd]

private lemma kr_diag_roots {q qInv aInv : R} (hq : q * qInv = 1) (n : ℕ) (i : Fin n)
    (m : ℕ) (c : Fin n → ℤ) (hc : c i = (m : ℤ)) :
    evalDrinfeldRoots q qInv aInv n (krPartition n i m) c i =
    (List.range m).map (fun (k : ℕ) => aInv * zpowR q qInv (Int.ofNat m - 1 - 2 * Int.ofNat k)) := by
  have hlabel : dynkinLabel n (krPartition n i m) i = m := by
    simp only [dynkinLabel, krPartition, Nat.le_refl, ↓reduceIte, Nat.not_succ_le_self,
      Int.sub_zero]
    rfl
  simp only [evalDrinfeldRoots, qString, hlabel, krPartition, Nat.le_refl, ↓reduceIte, hc]
  refine List.map_congr_left (fun k _ => ?_)
  rw [mul_assoc, ← zpowR_add hq]
  have hexp : 2 * (m : ℤ) - (m : ℤ) - 1 + -2 * Int.ofNat k =
      Int.ofNat m - 1 - 2 * Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hexp]

private lemma polyListProd_all_one {α : Type*} (l : List α) (f : α → (ℕ → R))
    (h : ∀ x ∈ l, f x = polyOne) :
    polyListProd (l.map f) = polyOne := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, polyListProd]
    rw [h a (List.mem_cons_self ..), polyMul_one_left]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma polyListProd_single_mem {α : Type*} [DecidableEq α] (l : List α)
    (hnodup : l.Nodup) (j : α) (hj : j ∈ l) (f : α → (ℕ → R))
    (hoff : ∀ x ∈ l, x ≠ j → f x = polyOne) :
    polyListProd (l.map f) = f j := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not_mem, ht_nodup⟩
    simp only [List.map_cons, polyListProd]
    by_cases haj : a = j
    · subst haj
      rw [polyListProd_all_one t f (fun x hx =>
        hoff x (List.mem_cons_of_mem a hx) (fun h => ha_not_mem (h ▸ hx))),
        polyMul_one_right]
    · have hj_t : j ∈ t := by
        cases List.mem_cons.mp hj with
        | inl h => exact absurd h.symm haj
        | inr h => exact h
      rw [hoff a (List.mem_cons_self ..) haj, polyMul_one_left]
      exact ih ht_nodup hj_t (fun x hx hne => hoff x (List.mem_cons_of_mem a hx) hne)

private lemma kr_factorization {q qInv aInv : R} (hq : q * qInv = 1)
    (n : ℕ) (lam : Fin (n + 1) → ℤ)
    (hdom : ∀ i : Fin n, lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    (c : Fin n → ℤ) (j : Fin n) :
    evalDrinfeldPoly q qInv aInv n lam c j =
      krFactorProduct q qInv aInv n lam c j := by
  unfold krFactorProduct
  rw [polyListProd_single_mem (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)
    (fun i => krDrinfeldPoly q qInv
      (aInv * zpowR q qInv (2 * lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
      n i (dynkinLabel n lam i) c j)
    (fun i _ hne => kr_off_diag q qInv _ n i j (dynkinLabel n lam i) c hne.symm)]
  simp only [krDrinfeldPoly, evalDrinfeldPoly]
  congr 1
  have hlabel : dynkinLabel n (krPartition n j (dynkinLabel n lam j)) j = dynkinLabel n lam j := by
    simp only [dynkinLabel, krPartition, Nat.le_refl, ↓reduceIte, Nat.not_succ_le_self,
      Int.sub_zero]
    rfl
  simp only [evalDrinfeldRoots, hlabel, krPartition, Nat.le_refl, ↓reduceIte]
  have hm_int : Int.ofNat (dynkinLabel n lam j) =
      lam ⟨j.1, Nat.lt_succ_of_lt j.2⟩ - lam ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
    have hle := hdom j
    dsimp only [dynkinLabel]
    simp only [Int.ofNat_eq_natCast]
    omega
  have hx0 :
      aInv * zpowR q qInv (2 * lam ⟨j.1, Nat.lt_succ_of_lt j.2⟩ - c j - 1) =
      (aInv * zpowR q qInv (2 * lam ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) *
        zpowR q qInv (2 * (dynkinLabel n lam j : ℤ) - c j - 1) := by
    rw [mul_assoc, ← zpowR_add hq]
    have hcast : (dynkinLabel n lam j : ℤ) =
        lam ⟨j.1, Nat.lt_succ_of_lt j.2⟩ - lam ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by simpa only [Int.ofNat_eq_natCast] using hm_int
    have hexp : 2 * lam ⟨j.1, Nat.lt_succ_of_lt j.2⟩ - c j - 1 =
        2 * lam ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ + (2 * (dynkinLabel n lam j : ℤ) - c j - 1) := by
      omega
    rw [hexp]
  rw [hx0]

end SpecializationsAndKR

section NakajimaFraming

variable {R : Type*} [CommRing R]

private lemma drinfeldProd_gt (roots : List R) :
    ∀ d : ℕ, roots.length < d → drinfeldProd roots d = 0 := by
  induction roots with
  | nil =>
    intro d hd
    simp only [List.length_nil] at hd
    simp only [drinfeldProd, polyOne, if_neg (Nat.ne_of_gt hd)]
  | cons x xs ih =>
    intro d hd
    simp only [List.length_cons] at hd
    simp only [drinfeldProd]
    rw [polyMul_polyLinear_coeff]
    have hne : d ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) hd)
    rw [if_neg hne]
    have h1 : xs.length < d - 1 := by omega
    have h2 : xs.length < d := by omega
    rw [ih (d - 1) h1, ih d h2, mul_zero, add_zero]

private lemma drinfeldProd_leading (roots : List R) :
    drinfeldProd roots roots.length = 1 := by
  induction roots with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, drinfeldProd]
    rw [polyMul_polyLinear_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih, drinfeldProd_gt xs (xs.length + 1) (Nat.lt_succ_self _), mul_zero, add_zero]

private lemma drinfeldProd_subleading (roots : List R) (h : 1 ≤ roots.length) :
    drinfeldProd roots (roots.length - 1) = -(roots.foldr (· + ·) 0) := by
  induction roots with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.length_cons, Nat.add_sub_cancel, drinfeldProd, List.foldr_cons]
    rw [polyMul_polyLinear_coeff]
    cases xs with
    | nil =>
      simp only [List.length_nil, ↓reduceIte, drinfeldProd, polyOne, mul_one,
        List.foldr_nil, add_zero]
    | cons y ys =>
      have hlen : (y :: ys).length ≠ 0 := Nat.succ_ne_zero _
      rw [if_neg hlen]
      have hsub := ih (Nat.succ_le_succ (Nat.zero_le _))
      have hlead := drinfeldProd_leading (y :: ys)
      rw [hsub, hlead, mul_one, neg_add_r, add_comm]

private lemma polyEval_polyLinear_mul (x : R) (p : ℕ → R) (d : ℕ)
    (hp : ∀ k, d < k → p k = 0) (u : R) :
    polyEval (polyMul (polyLinear x) p) (d + 1) u = (u - x) * polyEval p d u := by
  simp only [polyEval]
  rw [sumNat_succ_shift (d + 1)]
  have h0 : polyMul (polyLinear x) p 0 * powNat u 0 = -x * (p 0 * powNat u 0) := by
    rw [polyMul_polyLinear_coeff]
    simp only [↓reduceIte, powNat, mul_one]
  have htail :
      sumNat (d + 1) (fun k => polyMul (polyLinear x) p (k + 1) * powNat u (k + 1)) =
      sumNat (d + 1) (fun k => p k * (powNat u k * u) + (-x) * (p (k + 1) * powNat u (k + 1))) := by
    refine sumNat_congr (fun k _ => ?_)
    rw [polyMul_polyLinear_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_mul]
    simp only [powNat, mul_assoc]
  rw [h0, htail, sumNat_add]
  have hu : sumNat (d + 1) (fun k => p k * (powNat u k * u)) =
      u * sumNat (d + 1) (fun k => p k * powNat u k) := by
    rw [sumNat_mul_left]
    refine sumNat_congr (fun k _ => ?_)
    rw [mul_comm u, mul_assoc]
  have hx :
      -x * (p 0 * powNat u 0) + sumNat (d + 1) (fun k => -x * (p (k + 1) * powNat u (k + 1))) =
      -x * sumNat (d + 1) (fun k => p k * powNat u k) := by
    have hlast : -x * (p (d + 1) * powNat u (d + 1)) = 0 := by
      rw [hp (d + 1) (Nat.lt_succ_self d), zero_mul, mul_zero]
    rw [sumNat_mul_left (d + 1) (-x), sumNat_succ_shift d (fun k => -x * (p k * powNat u k))]
    simp only [sumNat]
    rw [hlast, add_zero]
  rw [hu, ← add_assoc, add_comm (-x * (p 0 * powNat u 0)), add_assoc, hx,
    ← add_mul, ← sub_eq_add_neg_r]

private lemma drinfeldProd_eval (roots : List R) (u : R) :
    polyEval (drinfeldProd roots) roots.length u =
      roots.foldr (fun x acc => (u - x) * acc) 1 := by
  induction roots with
  | nil =>
    simp only [List.length_nil, drinfeldProd, polyEval, sumNat, polyOne, ↓reduceIte, powNat,
      zero_add, mul_one, List.foldr_nil]
  | cons x xs ih =>
    simp only [List.length_cons, drinfeldProd, List.foldr_cons]
    rw [polyEval_polyLinear_mul x (drinfeldProd xs) xs.length (drinfeldProd_gt xs) u, ih]

private lemma foldr_mul_range_map (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).foldr (fun x acc => x * acc) 1 = prodNat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, mul_one]
    have hpull : ∀ (l : List R) (c : R),
        l.foldr (fun x acc => x * acc) c = l.foldr (fun x acc => x * acc) 1 * c := by
      intro l c
      induction l with
      | nil => simp only [List.foldr_nil, one_mul]
      | cons a t iht => simp only [List.foldr_cons, iht, mul_assoc]
    rw [hpull, ih]
    rfl

private lemma foldr_add_range_map (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).foldr (· + ·) 0 = sumNat n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, add_zero]
    have hpull : ∀ (l : List R) (c : R),
        l.foldr (· + ·) c = l.foldr (· + ·) 0 + c := by
      intro l c
      induction l with
      | nil => simp only [List.foldr_nil, zero_add]
      | cons a t iht => simp only [List.foldr_cons, iht, add_assoc]
    rw [hpull, ih]
    rfl

private lemma evalDrinfeldRoots_eq_nakajima {q qInv aInv : R} (hq : q * qInv = 1)
    (n : ℕ) (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n) :
    evalDrinfeldRoots q qInv aInv n lam c i =
      (List.range (dynkinLabel n lam i)).map
        (fun k => nakajimaFramingWeight q qInv aInv n lam c i k) := by
  simp only [evalDrinfeldRoots, qString, nakajimaFramingWeight]
  refine List.map_congr_left (fun k _ => ?_)
  rw [mul_assoc, ← zpowR_add hq]
  have hexp :
      2 * lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - c i - 1 + -2 * Int.ofNat k =
      2 * lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - c i - 1 - 2 * Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hexp]

private lemma nakajima_reading {q qInv aInv : R} (hq : q * qInv = 1)
    (n : ℕ) (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n) :
    let w := dynkinLabel n lam i
    let P := evalDrinfeldPoly q qInv aInv n lam c i
    P w = 1 ∧
    (∀ d : ℕ, w < d → P d = 0) ∧
    (∀ u : R, polyEval P w u =
      prodNat w (fun k => u - nakajimaFramingWeight q qInv aInv n lam c i k)) ∧
    (1 ≤ w → P (w - 1) =
      -(sumNat w (fun k => nakajimaFramingWeight q qInv aInv n lam c i k))) := by
  dsimp only
  let w := dynkinLabel n lam i
  let roots := evalDrinfeldRoots q qInv aInv n lam c i
  have hlen : roots.length = w := by
    simp only [roots, evalDrinfeldRoots, qString, List.length_map, List.length_range, w]
  have hroots : roots = (List.range w).map (nakajimaFramingWeight q qInv aInv n lam c i) :=
    evalDrinfeldRoots_eq_nakajima hq n lam c i
  refine ⟨?_, ?_, ?_, ?_⟩
  · change drinfeldProd roots w = 1
    rw [← hlen]
    exact drinfeldProd_leading roots
  · intro d hd
    change w < d at hd
    change drinfeldProd roots d = 0
    rw [← hlen] at hd
    exact drinfeldProd_gt roots d hd
  · intro u
    change polyEval (drinfeldProd roots) w u = _
    rw [← hlen, drinfeldProd_eval, hroots]
    have hfold :
        ((List.range w).map (nakajimaFramingWeight q qInv aInv n lam c i)).foldr
          (fun x acc => (u - x) * acc) 1 =
        ((List.range w).map (fun k => u - nakajimaFramingWeight q qInv aInv n lam c i k)).foldr
          (fun x acc => x * acc) 1 := by
      rw [List.foldr_map, List.foldr_map]
    rw [hfold, foldr_mul_range_map]
  · intro hw
    change 1 ≤ w at hw
    change drinfeldProd roots (w - 1) = _
    rw [← hlen] at hw ⊢
    rw [drinfeldProd_subleading roots hw, hroots, foldr_add_range_map]

end NakajimaFraming

end OMA.P_mo_409256

theorem OMA.solution : type_of% @OMA.S_mo_409256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ f g h c l₁ l₂
    exact ⟨OMA.P_mo_409256.polyMul_comm f g,
      OMA.P_mo_409256.polyMul_assoc f g h,
      OMA.P_mo_409256.polyMul_one_left f,
      OMA.P_mo_409256.polyMul_zero_left f,
      OMA.P_mo_409256.polyMul_add_left f g h,
      OMA.P_mo_409256.polyDilate_one c,
      OMA.P_mo_409256.polyDilate_mul c f g,
      OMA.P_mo_409256.drinfeldProd_append l₁ l₂⟩
  · intro R _ q qInv aInv hq n lam hdom c i
    exact ⟨OMA.P_mo_409256.evalDrinfeld_equation hq n lam hdom c i,
      OMA.P_mo_409256.evalDrinfeldRoots_lattice hq n lam c i⟩
  · intro R _ q qInv aInv hq
    refine ⟨?_, ?_, ?_⟩
    · intro d
      exact OMA.P_mo_409256.sl2_roots hq d
    · intro n i j m c
      exact ⟨OMA.P_mo_409256.kr_off_diag q qInv aInv n i j m c,
        OMA.P_mo_409256.kr_diag_roots hq n i m c⟩
    · intro n lam hdom c j
      exact OMA.P_mo_409256.kr_factorization hq n lam hdom c j
  · intro R _ q qInv aInv hq n lam c i
    exact OMA.P_mo_409256.nakajima_reading hq n lam c i

