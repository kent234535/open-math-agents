import OMAStatements.S_mo_392180

open OMA.S_mo_392180


private theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih]; ring

private theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih]; ring

private theorem sumInt_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih]; ring

private theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih, Nat.cast_add, Nat.cast_one]; ring

private theorem sumInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumInt_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumInt_dvd {n : Nat} {d : Int} {f : Nat → Int} (h : ∀ i, i < n → d ∣ f i) :
    d ∣ sumInt n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumInt]⟩
  | succ k ih =>
    simp only [sumInt]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    symm
    induction n with
    | zero => rfl
    | succ k ih => simp [sumInt, ih]
  | succ k ih =>
    simp only [sumInt, ih, ← sumInt_add]

private theorem sumInt_cauchy_schwarz (n : Nat) (x a : Nat → Int)
    (hx : ∀ i, i < n → 0 ≤ x i) :
    (sumInt n (fun i => x i * a i)) ^ 2 ≤
      sumInt n x * sumInt n (fun i => x i * (a i) ^ 2) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    have hx' : ∀ i, i < k → 0 ≤ x i := fun i hi => hx i (Nat.lt_succ_of_lt hi)
    have hxk : 0 ≤ x k := hx k (Nat.lt_succ_self k)
    have hih := ih hx'
    have hsq : 0 ≤ sumInt k (fun i => x i * (a k - a i) ^ 2) :=
      sumInt_nonneg (fun i hi => by
        have hnn : 0 ≤ (a k - a i) ^ 2 := by
          by_cases hd : 0 ≤ a k - a i
          · have hs : (a k - a i) ^ 2 = (a k - a i) * (a k - a i) := by ring
            rw [hs]
            exact Int.mul_nonneg hd hd
          · have hs : (a k - a i) ^ 2 = (-(a k - a i)) * (-(a k - a i)) := by ring
            rw [hs]
            exact Int.mul_nonneg (by omega) (by omega)
        exact Int.mul_nonneg (hx' i hi) hnn)
    have hexp :
        sumInt k (fun i => x i * (a k - a i) ^ 2) =
        sumInt k x * (a k) ^ 2 - 2 * sumInt k (fun i => x i * a i) * a k +
          sumInt k (fun i => x i * (a i) ^ 2) := by
      have h1 : sumInt k (fun i => x i * (a k - a i) ^ 2) =
          sumInt k (fun i => ((a k) ^ 2 * x i - (2 * a k) * (x i * a i)) + x i * (a i) ^ 2) :=
        sumInt_congr (fun i _ => by ring)
      rw [h1, sumInt_add, sumInt_sub, sumInt_const_mul, sumInt_const_mul]
      ring
    have hmul : 0 ≤ x k * (sumInt k x * (a k) ^ 2 - 2 * sumInt k (fun i => x i * a i) * a k +
        sumInt k (fun i => x i * (a i) ^ 2)) :=
      Int.mul_nonneg hxk (hexp ▸ hsq)
    simp only [sumInt]
    have hdiff :
        (sumInt k x + x k) * (sumInt k (fun i => x i * (a i) ^ 2) + x k * (a k) ^ 2) -
          (sumInt k (fun i => x i * a i) + x k * a k) ^ 2 =
        (sumInt k x * sumInt k (fun i => x i * (a i) ^ 2) -
          (sumInt k (fun i => x i * a i)) ^ 2) +
        x k * (sumInt k x * (a k) ^ 2 - 2 * sumInt k (fun i => x i * a i) * a k +
          sumInt k (fun i => x i * (a i) ^ 2)) := by
      ring
    omega

private theorem mul_succ_nonneg (t : Int) : 0 ≤ t * (t + 1) := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h (by omega)
  · have h1 : t ≤ -1 := by omega
    have h2 : 0 ≤ -t := by omega
    have h3 : 0 ≤ -(t + 1) := by omega
    have heq : t * (t + 1) = (-t) * (-(t + 1)) := by ring
    rw [heq]
    exact Int.mul_nonneg h2 h3

private theorem two_dvd_mul_succ (t : Int) : (2 : Int) ∣ t * (t + 1) := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases h with h0 | h1
  · refine ⟨(t / 2) * (t + 1), ?_⟩
    have ht : t = 2 * (t / 2) := by omega
    calc t * (t + 1) = (2 * (t / 2)) * (t + 1) := by rw [← ht]
      _ = 2 * (t / 2 * (t + 1)) := by ring
  · refine ⟨t * ((t + 1) / 2), ?_⟩
    have ht : t + 1 = 2 * ((t + 1) / 2) := by omega
    calc t * (t + 1) = t * (2 * ((t + 1) / 2)) := by rw [← ht]
      _ = 2 * (t * ((t + 1) / 2)) := by ring

private theorem twiceCoreSize_eq_beta (p : Nat) (b : Nat → Int) :
    twiceCoreSize p b = betaTwiceCoreSize p b := by
  induction p with
  | zero => simp [twiceCoreSize, betaTwiceCoreSize, sumInt]
  | succ k ih =>
    simp only [twiceCoreSize, betaTwiceCoreSize, sumInt] at ih ⊢
    rw [ih]
    have hstep :
        sumInt k (fun i => (b k - b i) * (b k - b i + 1)) =
        (k : Int) * (b k * (b k + 1)) - (2 * b k) * sumInt k b +
          sumInt k (fun i => b i * (b i - 1)) := by
      have h1 : sumInt k (fun i => (b k - b i) * (b k - b i + 1)) =
          sumInt k (fun i => (b k * (b k + 1) - (2 * b k) * b i) + b i * (b i - 1)) :=
        sumInt_congr (fun i _ => by ring)
      rw [h1, sumInt_add, sumInt_sub, sumInt_const, sumInt_const_mul]
    have hsplit_k :
        sumInt k (fun i => 2 * (i : Int) * b i + (k : Int) * b i * (b i - 1)) =
        sumInt k (fun i => 2 * (i : Int) * b i) +
          (k : Int) * sumInt k (fun i => b i * (b i - 1)) := by
      have h1 : sumInt k (fun i => 2 * (i : Int) * b i + (k : Int) * b i * (b i - 1)) =
          sumInt k (fun i => 2 * (i : Int) * b i + (k : Int) * (b i * (b i - 1))) :=
        sumInt_congr (fun i _ => by ring)
      rw [h1, sumInt_add, sumInt_const_mul]
    have hsplit_k1 :
        sumInt k (fun i => 2 * (i : Int) * b i + ((k + 1 : Nat) : Int) * b i * (b i - 1)) =
        sumInt k (fun i => 2 * (i : Int) * b i) +
          ((k + 1 : Nat) : Int) * sumInt k (fun i => b i * (b i - 1)) := by
      have h1 : sumInt k (fun i => 2 * (i : Int) * b i + ((k + 1 : Nat) : Int) * b i * (b i - 1)) =
          sumInt k (fun i => 2 * (i : Int) * b i + ((k + 1 : Nat) : Int) * (b i * (b i - 1))) :=
        sumInt_congr (fun i _ => by ring)
      rw [h1, sumInt_add, sumInt_const_mul]
    rw [hstep, hsplit_k, hsplit_k1]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem twiceCoreSize_nonneg (p : Nat) (b : Nat → Int) :
    0 ≤ twiceCoreSize p b :=
  sumInt_nonneg (fun _ _ => sumInt_nonneg (fun _ _ => mul_succ_nonneg _))

private theorem two_dvd_twiceCoreSize (p : Nat) (b : Nat → Int) :
    (2 : Int) ∣ twiceCoreSize p b :=
  sumInt_dvd (fun _ _ => sumInt_dvd (fun _ _ => two_dvd_mul_succ _))

private theorem two_mul_coreSize (p : Nat) (b : Nat → Int) :
    2 * (coreSize p b : Int) = twiceCoreSize p b := by
  have hnn := twiceCoreSize_nonneg p b
  rcases two_dvd_twiceCoreSize p b with ⟨q, hq⟩
  simp only [coreSize, hq]
  omega

private theorem sumInt_succ_shift (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    calc sumInt (k + 2) f = sumInt (k + 1) f + f (k + 1) := rfl
      _ = (f 0 + sumInt k (fun i => f (i + 1))) + f (k + 1) := by rw [ih]
      _ = f 0 + (sumInt k (fun i => f (i + 1)) + f (k + 1)) := by ring

private theorem twiceCoreSize_cyclicShift (p : Nat) (b : Nat → Int) (hp : 1 ≤ p) :
    twiceCoreSize p (cyclicShift p b) = twiceCoreSize p b := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨m, rfl⟩
  rw [twiceCoreSize_eq_beta, twiceCoreSize_eq_beta]
  simp only [betaTwiceCoreSize]
  have hN : sumInt (m + 1) (cyclicShift (m + 1) b) = sumInt (m + 1) b + 1 := by
    rw [sumInt_succ_shift]
    simp only [cyclicShift, Nat.add_sub_cancel, sumInt]
    ring
  have hlin :
      sumInt (m + 1) (fun i => 2 * (i : Int) * cyclicShift (m + 1) b i) =
      sumInt (m + 1) (fun i => 2 * (i : Int) * b i) + 2 * sumInt (m + 1) b -
        2 * ((m + 1 : Nat) : Int) * b m := by
    rw [sumInt_succ_shift]
    simp only [cyclicShift, Nat.cast_zero, Int.mul_zero, Int.zero_mul, Int.zero_add]
    have h1 : sumInt m (fun i => 2 * ((i + 1 : Nat) : Int) * b i) =
        sumInt m (fun i => 2 * (i : Int) * b i + 2 * b i) :=
      sumInt_congr (fun i _ => by simp only [Nat.cast_add, Nat.cast_one]; ring)
    rw [h1, sumInt_add, sumInt_const_mul]
    simp only [sumInt, Nat.cast_add, Nat.cast_one]
    ring
  have hquad :
      sumInt (m + 1) (fun i => cyclicShift (m + 1) b i * (cyclicShift (m + 1) b i - 1)) =
      sumInt (m + 1) (fun i => b i * (b i - 1)) + 2 * b m := by
    rw [sumInt_succ_shift]
    simp only [cyclicShift, Nat.add_sub_cancel, sumInt]
    ring
  have hsplit1 :
      sumInt (m + 1) (fun i => 2 * (i : Int) * cyclicShift (m + 1) b i +
        ((m + 1 : Nat) : Int) * cyclicShift (m + 1) b i * (cyclicShift (m + 1) b i - 1)) =
      sumInt (m + 1) (fun i => 2 * (i : Int) * cyclicShift (m + 1) b i) +
        ((m + 1 : Nat) : Int) *
          sumInt (m + 1) (fun i => cyclicShift (m + 1) b i * (cyclicShift (m + 1) b i - 1)) := by
    have h1 :
        sumInt (m + 1) (fun i => 2 * (i : Int) * cyclicShift (m + 1) b i +
          ((m + 1 : Nat) : Int) * cyclicShift (m + 1) b i * (cyclicShift (m + 1) b i - 1)) =
        sumInt (m + 1) (fun i => 2 * (i : Int) * cyclicShift (m + 1) b i +
          ((m + 1 : Nat) : Int) * (cyclicShift (m + 1) b i * (cyclicShift (m + 1) b i - 1))) :=
      sumInt_congr (fun i _ => by ring)
    rw [h1, sumInt_add, sumInt_const_mul]
  have hsplit2 :
      sumInt (m + 1) (fun i => 2 * (i : Int) * b i + ((m + 1 : Nat) : Int) * b i * (b i - 1)) =
      sumInt (m + 1) (fun i => 2 * (i : Int) * b i) +
        ((m + 1 : Nat) : Int) * sumInt (m + 1) (fun i => b i * (b i - 1)) := by
    have h1 :
        sumInt (m + 1) (fun i => 2 * (i : Int) * b i + ((m + 1 : Nat) : Int) * b i * (b i - 1)) =
        sumInt (m + 1) (fun i => 2 * (i : Int) * b i + ((m + 1 : Nat) : Int) * (b i * (b i - 1))) :=
      sumInt_congr (fun i _ => by ring)
    rw [h1, sumInt_add, sumInt_const_mul]
  rw [hsplit1, hsplit2, hN, hlin, hquad]
  ring

private theorem coreSize_cyclicShift (p : Nat) (b : Nat → Int) (hp : 1 ≤ p) :
    coreSize p (cyclicShift p b) = coreSize p b := by
  simp only [coreSize, twiceCoreSize_cyclicShift p b hp]

private theorem sumInt_swapAdj_sym (p k : Nat) (hk : k + 1 < p) (b : Nat → Int) (g : Int → Int) :
    sumInt p (fun i => g (swapAdj k b i)) = sumInt p (fun i => g (b i)) := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k + 1 < n
    · simp only [sumInt]
      rw [ih hkn]
      have hne1 : n ≠ k := by omega
      have hne2 : n ≠ k + 1 := by omega
      simp [swapAdj, hne1, hne2]
    · have hEq : n = k + 1 := by omega
      subst hEq
      simp only [sumInt]
      have hpref : sumInt k (fun i => g (swapAdj k b i)) = sumInt k (fun i => g (b i)) :=
        sumInt_congr (fun i hi => by
          have h1 : i ≠ k := by omega
          have h2 : i ≠ k + 1 := by omega
          simp [swapAdj, h1, h2])
      rw [hpref]
      have hne : k + 1 ≠ k := by omega
      simp only [swapAdj, ite_true, hne, ite_false]
      ring

private theorem sumInt_swapAdj_lin (p k : Nat) (hk : k + 1 < p) (b : Nat → Int) :
    sumInt p (fun i => 2 * (i : Int) * swapAdj k b i) =
    sumInt p (fun i => 2 * (i : Int) * b i) - 2 * (b (k + 1) - b k) := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k + 1 < n
    · simp only [sumInt]
      rw [ih hkn]
      have hne1 : n ≠ k := by omega
      have hne2 : n ≠ k + 1 := by omega
      simp only [swapAdj, hne1, hne2, ite_false]
      ring
    · have hEq : n = k + 1 := by omega
      subst hEq
      simp only [sumInt]
      have hpref : sumInt k (fun i => 2 * (i : Int) * swapAdj k b i) =
          sumInt k (fun i => 2 * (i : Int) * b i) :=
        sumInt_congr (fun i hi => by
          have h1 : i ≠ k := by omega
          have h2 : i ≠ k + 1 := by omega
          simp [swapAdj, h1, h2])
      rw [hpref]
      have hne : k + 1 ≠ k := by omega
      simp only [swapAdj, ite_true, hne, ite_false, Nat.cast_add, Nat.cast_one]
      ring

private theorem twiceCoreSize_swapAdj (p k : Nat) (b : Nat → Int) (hk : k + 1 < p) :
    twiceCoreSize p (swapAdj k b) = twiceCoreSize p b - 2 * (b (k + 1) - b k) := by
  rw [twiceCoreSize_eq_beta, twiceCoreSize_eq_beta]
  simp only [betaTwiceCoreSize]
  have hN : sumInt p (swapAdj k b) = sumInt p b :=
    sumInt_swapAdj_sym p k hk b (fun t => t)
  have hQ : sumInt p (fun i => swapAdj k b i * (swapAdj k b i - 1)) =
      sumInt p (fun i => b i * (b i - 1)) :=
    sumInt_swapAdj_sym p k hk b (fun t => t * (t - 1))
  have hL : sumInt p (fun i => 2 * (i : Int) * swapAdj k b i) =
      sumInt p (fun i => 2 * (i : Int) * b i) - 2 * (b (k + 1) - b k) :=
    sumInt_swapAdj_lin p k hk b
  have hsplit1 :
      sumInt p (fun i => 2 * (i : Int) * swapAdj k b i +
        (p : Int) * swapAdj k b i * (swapAdj k b i - 1)) =
      sumInt p (fun i => 2 * (i : Int) * swapAdj k b i) +
        (p : Int) * sumInt p (fun i => swapAdj k b i * (swapAdj k b i - 1)) := by
    have h1 : sumInt p (fun i => 2 * (i : Int) * swapAdj k b i +
          (p : Int) * swapAdj k b i * (swapAdj k b i - 1)) =
        sumInt p (fun i => 2 * (i : Int) * swapAdj k b i +
          (p : Int) * (swapAdj k b i * (swapAdj k b i - 1))) :=
      sumInt_congr (fun i _ => by ring)
    rw [h1, sumInt_add, sumInt_const_mul]
  have hsplit2 :
      sumInt p (fun i => 2 * (i : Int) * b i + (p : Int) * b i * (b i - 1)) =
      sumInt p (fun i => 2 * (i : Int) * b i) +
        (p : Int) * sumInt p (fun i => b i * (b i - 1)) := by
    have h1 : sumInt p (fun i => 2 * (i : Int) * b i + (p : Int) * b i * (b i - 1)) =
        sumInt p (fun i => 2 * (i : Int) * b i + (p : Int) * (b i * (b i - 1))) :=
      sumInt_congr (fun i _ => by ring)
    rw [h1, sumInt_add, sumInt_const_mul]
  rw [hsplit1, hsplit2, hN, hQ, hL]
  ring

private theorem twiceCoreSize_add_const (p : Nat) (b : Nat → Int) (c : Int) :
    twiceCoreSize p (fun i => b i + c) = twiceCoreSize p b :=
  sumInt_congr (fun _ _ => sumInt_congr (fun _ _ => by ring))

private theorem sumInt_id (p : Nat) :
    2 * sumInt p (fun i => (i : Int)) = (p : Int) * ((p : Int) - 1) := by
  induction p with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, Nat.cast_add, Nat.cast_one]
    calc 2 * (sumInt k (fun i => (i : Int)) + (k : Int))
        = 2 * sumInt k (fun i => (i : Int)) + 2 * (k : Int) := by ring
      _ = (k : Int) * ((k : Int) - 1) + 2 * (k : Int) := by rw [ih]
      _ = ((k : Int) + 1) * ((k : Int) + 1 - 1) := by ring

private theorem sumInt_sq (p : Nat) :
    6 * sumInt p (fun i => (i : Int) ^ 2) =
    (p : Int) * ((p : Int) - 1) * (2 * (p : Int) - 1) := by
  induction p with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, Nat.cast_add, Nat.cast_one]
    have h : 6 * (sumInt k (fun i => (i : Int) ^ 2) + ((k : Int) + 1 - 1) ^ 2) =
        6 * sumInt k (fun i => (i : Int) ^ 2) + 6 * (k : Int) ^ 2 := by ring
    calc 6 * (sumInt k (fun i => (i : Int) ^ 2) + (k : Int) ^ 2)
        = 6 * sumInt k (fun i => (i : Int) ^ 2) + 6 * (k : Int) ^ 2 := by ring
      _ = (k : Int) * ((k : Int) - 1) * (2 * (k : Int) - 1) + 6 * (k : Int) ^ 2 := by rw [ih]
      _ = ((k : Int) + 1) * ((k : Int) + 1 - 1) * (2 * ((k : Int) + 1) - 1) := by ring

private theorem twiceCoreSize_maxScopesCore (p w : Nat) :
    12 * twiceCoreSize p (maxScopesCore w) =
    (p : Int) * ((p : Int) ^ 2 - 1) * ((w - 1 : Nat) : Int) *
      ((p : Int) * ((w - 1 : Nat) : Int) + 2) := by
  set m : Int := ((w - 1 : Nat) : Int)
  induction p with
  | zero => simp [twiceCoreSize, sumInt]
  | succ k ih =>
    simp only [twiceCoreSize, sumInt] at ih ⊢
    have hstep :
        12 * sumInt k (fun i => (maxScopesCore w k - maxScopesCore w i) *
          (maxScopesCore w k - maxScopesCore w i + 1)) =
        12 * ((k : Int) * ((k : Int) * m * ((k : Int) * m + 1))) -
          6 * (2 * (k : Int) * m ^ 2 + m) * (2 * sumInt k (fun i => (i : Int))) +
          2 * m ^ 2 * (6 * sumInt k (fun i => (i : Int) ^ 2)) := by
      have h1 :
          sumInt k (fun i => (maxScopesCore w k - maxScopesCore w i) *
            (maxScopesCore w k - maxScopesCore w i + 1)) =
          sumInt k (fun i => (((k : Int) * m * ((k : Int) * m + 1)) -
            (2 * (k : Int) * m ^ 2 + m) * (i : Int)) + m ^ 2 * (i : Int) ^ 2) :=
        sumInt_congr (fun i _ => by simp only [maxScopesCore]; ring)
      rw [h1, sumInt_add, sumInt_sub, sumInt_const, sumInt_const_mul, sumInt_const_mul]
      ring
    rw [Int.mul_add, ih, hstep, sumInt_id, sumInt_sq]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem isScopesReduced_maxScopesCore (p w : Nat) (hw : 1 ≤ w) :
    IsScopesReduced p w (maxScopesCore w) := by
  constructor
  · intro k _
    simp only [maxScopesCore, Nat.cast_add, Nat.cast_one]
    have hdiff : ((k : Int) + 1) * ((w - 1 : Nat) : Int) - (k : Int) * ((w - 1 : Nat) : Int) =
        ((w - 1 : Nat) : Int) := by ring
    rw [hdiff]
    omega
  · simp only [maxScopesCore, Nat.cast_zero, Int.zero_mul]
    have hnn : 0 ≤ ((p - 1 : Nat) : Int) * ((w - 1 : Nat) : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega

private def vertexCore (p w k i : Nat) : Int :=
  (i : Int) * ((w - 1 : Nat) : Int) -
    (if k ≤ i then (p : Int) * ((w - 1 : Nat) : Int) + 1 else 0)

private theorem twiceCoreSize_vertexCore (p w k : Nat) (hp : 1 ≤ p) (hk : k < p) :
    twiceCoreSize p (vertexCore p w k) = twiceCoreSize p (maxScopesCore w) := by
  set m : Int := ((w - 1 : Nat) : Int)
  set M : Int := (p : Int) * m + 1
  induction k with
  | zero =>
    have hEq : vertexCore p w 0 = fun i => maxScopesCore w i + (-M) := by
      funext i
      simp [vertexCore, maxScopesCore, m, M]
      ring
    rw [hEq, twiceCoreSize_add_const]
  | succ r ih =>
    have hr : r < p := by omega
    have hshift :
        ∀ i, i < p → cyclicShift p (vertexCore p w r) i = vertexCore p w (r + 1) i + (-m) := by
      intro i hi
      cases i with
      | zero =>
        have hrp : r ≤ p - 1 := by omega
        have hnot0 : ¬ (r + 1 ≤ 0) := by omega
        have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
        simp only [cyclicShift, vertexCore, hrp, hnot0, ite_true, ite_false,
          Nat.cast_zero, Int.zero_mul, hp1]
        dsimp only [m]
        ring
      | succ j =>
        have hiff : r ≤ j ↔ r + 1 ≤ j + 1 := by omega
        simp only [cyclicShift, vertexCore, hiff, Nat.cast_add, Nat.cast_one]
        by_cases hle : r + 1 ≤ j + 1 <;> simp [hle, m] <;> ring
    have hcongr : twiceCoreSize p (cyclicShift p (vertexCore p w r)) =
        twiceCoreSize p (fun i => vertexCore p w (r + 1) i + (-m)) :=
      sumInt_congr (fun j hj => sumInt_congr (fun i hi => by
        rw [hshift j hj, hshift i (Nat.lt_trans hi hj)]))
    rw [← ih hr, ← twiceCoreSize_cyclicShift p (vertexCore p w r) hp, hcongr,
      twiceCoreSize_add_const]

private theorem sumInt_telescoping (n : Nat) (b : Nat → Int) :
    sumInt n (fun k => b (k + 1) - b k) = b n - b 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    ring

private theorem sumInt_sub_interval (i j : Nat) (hij : i ≤ j) (f : Nat → Int) :
    sumInt j f - sumInt i f = sumInt j (fun k => if i ≤ k then f k else 0) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [sumInt]
  | succ m ih =>
    by_cases him : i ≤ m
    · simp only [sumInt, him, ite_true]
      have h := ih him
      have heq : sumInt m (fun k => if i ≤ k then f k else 0) =
          sumInt m f - sumInt i f := h.symm
      omega
    · have hiEq : i = m + 1 := by omega
      subst hiEq
      have hzero : sumInt (m + 1) (fun k => if m + 1 ≤ k then f k else 0) = 0 := by
        trans (sumInt (m + 1) (fun _ => 0))
        · exact sumInt_congr (fun k hk => by
            have hlt : ¬ (m + 1 ≤ k) := by omega
            rw [if_neg hlt])
        · rw [sumInt_const]; ring
      rw [hzero]
      omega

private theorem sumInt_indicator_interval (p i j : Nat) (hij : i < j) (hjp : j < p)
    (x : Nat → Int) :
    sumInt p (fun k => if i < k ∧ k ≤ j then x k else 0) =
    sumInt j (fun r => x (r + 1)) - sumInt i (fun r => x (r + 1)) := by
  have h1 : sumInt p (fun k => if i < k ∧ k ≤ j then x k else 0) =
      sumInt (j + 1) (fun k => if i < k ∧ k ≤ j then x k else 0) := by
    induction p with
    | zero => omega
    | succ n ih =>
      by_cases hjn : j < n
      · have hnot : ¬ (i < n ∧ n ≤ j) := by omega
        calc sumInt (n + 1) (fun k => if i < k ∧ k ≤ j then x k else 0)
            = sumInt n (fun k => if i < k ∧ k ≤ j then x k else 0) +
                (if i < n ∧ n ≤ j then x n else 0) := rfl
          _ = sumInt n (fun k => if i < k ∧ k ≤ j then x k else 0) := by
                rw [if_neg hnot, Int.add_zero]
          _ = sumInt (j + 1) (fun k => if i < k ∧ k ≤ j then x k else 0) := ih hjn
      · have hEq : n = j := by omega
        subst hEq
        rfl
  rw [h1, sumInt_succ_shift]
  have h0 : ¬ (i < 0 ∧ 0 ≤ j) := by omega
  simp only [h0, ite_false, Int.zero_add]
  have h2 : sumInt j (fun r => if i < r + 1 ∧ r + 1 ≤ j then x (r + 1) else 0) =
      sumInt j (fun r => if i ≤ r then x (r + 1) else 0) :=
    sumInt_congr (fun r hr => by
      have hiff : (i < r + 1 ∧ r + 1 ≤ j) ↔ i ≤ r := by omega
      simp [hiff])
  rw [h2, ← sumInt_sub_interval i j (Nat.le_of_lt hij) (fun r => x (r + 1))]

private theorem twiceCoreSize_le_maxScopesCore (p w : Nat) (b : Nat → Int)
    (hp : 1 ≤ p) (hw : 1 ≤ w) (hred : IsScopesReduced p w b) :
    twiceCoreSize p b ≤ twiceCoreSize p (maxScopesCore w) := by
  set m : Int := ((w - 1 : Nat) : Int)
  set M : Int := (p : Int) * m + 1
  set x : Nat → Int := fun k =>
    if k = 0 then m - (b 0 - (b (p - 1) + 1)) else m - (b k - b (k - 1))
  have hm_eq : m = (w : Int) - 1 := by omega
  have hx_nonneg : ∀ k, k < p → 0 ≤ x k := by
    intro k hk
    by_cases hk0 : k = 0
    · simp only [x, hk0, ite_true]
      have h := hred.2
      omega
    · simp only [x, hk0, ite_false]
      have hk1 : (k - 1) + 1 < p := by omega
      have h := hred.1 (k - 1) hk1
      have hkeq : k - 1 + 1 = k := by omega
      rw [hkeq] at h
      omega
  have hsum_x : sumInt p x = M := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨q, rfl⟩
    rw [sumInt_succ_shift]
    have h0 : x 0 = m - (b 0 - (b q + 1)) := by simp [x]
    have hrest : sumInt q (fun r => x (r + 1)) = (q : Int) * m - (b q - b 0) := by
      have h1 : sumInt q (fun r => x (r + 1)) =
          sumInt q (fun r => m - (b (r + 1) - b r)) :=
        sumInt_congr (fun r _ => by simp [x])
      rw [h1, sumInt_sub, sumInt_const, sumInt_telescoping]
    rw [h0, hrest]
    simp only [M, Nat.cast_succ]
    ring
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ (p : Int) * m := Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg _)
    omega
  have havg : ∀ j i, j < p → i < j →
      sumInt p (fun k => x k * (vertexCore p w k j - vertexCore p w k i)) = M * (b j - b i) := by
    intro j i hj hij
    have hdiff : ∀ k, vertexCore p w k j - vertexCore p w k i =
        ((j : Int) - (i : Int)) * m - (if i < k ∧ k ≤ j then M else 0) := by
      intro k
      simp only [vertexCore, m, M]
      by_cases h1 : k ≤ i
      · have h2 : k ≤ j := by omega
        have hnot : ¬ (i < k ∧ k ≤ j) := by omega
        rw [if_pos h2, if_pos h1, if_neg hnot]
        ring
      · by_cases h2 : k ≤ j
        · have hboth : i < k ∧ k ≤ j := by omega
          rw [if_pos h2, if_neg h1, if_pos hboth]
          ring
        · have hnot : ¬ (i < k ∧ k ≤ j) := by omega
          rw [if_neg h2, if_neg h1, if_neg hnot]
          ring
    have h1 : sumInt p (fun k => x k * (vertexCore p w k j - vertexCore p w k i)) =
        sumInt p (fun k => (((j : Int) - (i : Int)) * m) * x k -
          M * (if i < k ∧ k ≤ j then x k else 0)) :=
      sumInt_congr (fun k _ => by
        rw [hdiff k]
        by_cases h : i < k ∧ k ≤ j <;> simp [h] <;> ring)
    rw [h1, sumInt_sub, sumInt_const_mul, sumInt_const_mul, hsum_x,
      sumInt_indicator_interval p i j hij hj x]
    have htel : ∀ n, sumInt n (fun r => x (r + 1)) = (n : Int) * m - (b n - b 0) := by
      intro n
      have h2 : sumInt n (fun r => x (r + 1)) = sumInt n (fun r => m - (b (r + 1) - b r)) :=
        sumInt_congr (fun r _ => by simp [x])
      rw [h2, sumInt_sub, sumInt_const, sumInt_telescoping]
    rw [htel j, htel i]
    ring
  have hpair : ∀ j i, j < p → i < j →
      M * ((b j - b i) * (b j - b i + 1)) ≤
      sumInt p (fun k => x k *
        ((vertexCore p w k j - vertexCore p w k i) *
          (vertexCore p w k j - vertexCore p w k i + 1))) := by
    intro j i hj hij
    set a : Nat → Int := fun k => vertexCore p w k j - vertexCore p w k i
    have hcs := sumInt_cauchy_schwarz p x a hx_nonneg
    rw [hsum_x, havg j i hj hij] at hcs
    have hsq : M * (b j - b i) ^ 2 ≤ sumInt p (fun k => x k * (a k) ^ 2) := by
      have hmul : M * (M * (b j - b i) ^ 2) ≤ M * sumInt p (fun k => x k * (a k) ^ 2) := by
        have hrew : M * (M * (b j - b i) ^ 2) = (M * (b j - b i)) ^ 2 := by ring
        rw [hrew]
        exact hcs
      exact Int.le_of_mul_le_mul_left hmul hM_pos
    have hlin : M * (b j - b i) = sumInt p (fun k => x k * a k) := (havg j i hj hij).symm
    have hsum_eq : sumInt p (fun k => x k * (a k * (a k + 1))) =
        sumInt p (fun k => x k * (a k) ^ 2) + sumInt p (fun k => x k * a k) := by
      rw [← sumInt_add]
      exact sumInt_congr (fun k _ => by ring)
    have hlhs : M * ((b j - b i) * (b j - b i + 1)) =
        M * (b j - b i) ^ 2 + M * (b j - b i) := by ring
    rw [hsum_eq, hlhs]
    omega
  have htot :
      M * twiceCoreSize p b ≤
      sumInt p (fun j => sumInt j (fun i =>
        sumInt p (fun k => x k *
          ((vertexCore p w k j - vertexCore p w k i) *
            (vertexCore p w k j - vertexCore p w k i + 1))))) := by
    simp only [twiceCoreSize, ← sumInt_const_mul]
    exact sumInt_le (fun j hj => sumInt_le (fun i hi => hpair j i hj hi))
  have hswap :
      sumInt p (fun j => sumInt j (fun i =>
        sumInt p (fun k => x k *
          ((vertexCore p w k j - vertexCore p w k i) *
            (vertexCore p w k j - vertexCore p w k i + 1))))) =
      sumInt p (fun k => x k * twiceCoreSize p (vertexCore p w k)) := by
    have h1 :
        sumInt p (fun j => sumInt j (fun i =>
          sumInt p (fun k => x k *
            ((vertexCore p w k j - vertexCore p w k i) *
              (vertexCore p w k j - vertexCore p w k i + 1))))) =
        sumInt p (fun j => sumInt p (fun k =>
          sumInt j (fun i => x k *
            ((vertexCore p w k j - vertexCore p w k i) *
              (vertexCore p w k j - vertexCore p w k i + 1))))) :=
      sumInt_congr (fun j _ => sumInt_swap j p _)
    rw [h1, sumInt_swap]
    refine sumInt_congr (fun k _ => ?_)
    have h2 :
        sumInt p (fun j => sumInt j (fun i => x k *
          ((vertexCore p w k j - vertexCore p w k i) *
            (vertexCore p w k j - vertexCore p w k i + 1)))) =
        sumInt p (fun j => x k * sumInt j (fun i =>
          (vertexCore p w k j - vertexCore p w k i) *
            (vertexCore p w k j - vertexCore p w k i + 1))) :=
      sumInt_congr (fun j _ => sumInt_const_mul j (x k) _)
    rw [h2, sumInt_const_mul]
    rfl
  rw [hswap] at htot
  have hconst :
      sumInt p (fun k => x k * twiceCoreSize p (vertexCore p w k)) =
      M * twiceCoreSize p (maxScopesCore w) := by
    have h1 :
        sumInt p (fun k => x k * twiceCoreSize p (vertexCore p w k)) =
        sumInt p (fun k => twiceCoreSize p (maxScopesCore w) * x k) :=
      sumInt_congr (fun k hk => by rw [twiceCoreSize_vertexCore p w k hp hk]; ring)
    rw [h1, sumInt_const_mul, hsum_x]
    ring
  rw [hconst] at htot
  exact Int.le_of_mul_le_mul_left htot hM_pos

private theorem find_adj_gap (n w : Nat) (b : Nat → Int) :
    (∀ k, k < n → b (k + 1) - b k < (w : Int)) ∨
    (∃ k, k < n ∧ (w : Int) ≤ b (k + 1) - b k) := by
  induction n with
  | zero => exact Or.inl (fun _ hk => by omega)
  | succ m ih =>
    rcases ih with hall | ⟨k, hk, hgap⟩
    · by_cases hm : b (m + 1) - b m < (w : Int)
      · left
        intro k hk
        by_cases hkm : k < m
        · exact hall k hkm
        · have heq : k = m := by omega
          subst heq
          exact hm
      · right
        exact ⟨m, Nat.lt_succ_self m, by omega⟩
    · right
      exact ⟨k, Nat.lt_succ_of_lt hk, hgap⟩

private theorem scopes_termination (p w : Nat) (hp : 1 ≤ p) (hw : 1 ≤ w) :
    ∀ (N : Nat) (b : Nat → Int), coreSize p b = N →
      ∃ b', ScopesReduces p w b b' ∧ IsScopesReduced p w b' ∧ coreSize p b' ≤ coreSize p b := by
  intro N
  refine Nat.strongRecOn N (fun n ih b hN => ?_)
  rcases find_adj_gap (p - 1) w b with hall | ⟨k, hk, hgap⟩
  · by_cases hwrap : b 0 - (b (p - 1) + 1) < (w : Int)
    · refine ⟨b, ScopesReduces.refl b, ⟨?_, hwrap⟩, Nat.le_refl _⟩
      intro k hk
      exact hall k (by omega)
    · have hp2 : 2 ≤ p := by
        by_contra hlt
        have hp1 : p = 1 := by omega
        subst hp1
        simp only [Nat.sub_self] at hwrap
        omega
      let b1 := cyclicShift p b
      have hgap1 : (w : Int) ≤ b1 1 - b1 0 := by
        simp only [b1, cyclicShift]
        omega
      let b2 := swapAdj 0 b1
      have hred02 : ScopesReduces p w b b2 :=
        ScopesReduces.trans (ScopesReduces.shift b)
          (ScopesReduces.swap b1 0 (by omega) hgap1)
      have hdec : coreSize p b2 < n := by
        have h1 := two_mul_coreSize p b2
        have h2 := twiceCoreSize_swapAdj p 0 b1 (by omega)
        have h3 := twiceCoreSize_cyclicShift p b hp
        have h4 := two_mul_coreSize p b
        rw [hN] at h4
        change 2 * (coreSize p b2 : Int) = twiceCoreSize p (swapAdj 0 b1) at h1
        rw [h2] at h1
        change 2 * (coreSize p b2 : Int) =
          twiceCoreSize p (cyclicShift p b) - 2 * (b1 1 - b1 0) at h1
        rw [h3, ← h4] at h1
        omega
      rcases ih (coreSize p b2) hdec b2 rfl with ⟨b', hred2, his, hle⟩
      exact ⟨b', ScopesReduces.trans hred02 hred2, his, by omega⟩
  · have hkp : k + 1 < p := by omega
    let b1 := swapAdj k b
    have hdec : coreSize p b1 < n := by
      have h1 := two_mul_coreSize p b1
      have h2 := twiceCoreSize_swapAdj p k b hkp
      have h3 := two_mul_coreSize p b
      rw [hN] at h3
      change 2 * (coreSize p b1 : Int) = twiceCoreSize p (swapAdj k b) at h1
      rw [h2, ← h3] at h1
      omega
    rcases ih (coreSize p b1) hdec b1 rfl with ⟨b', hred1, his, hle⟩
    exact ⟨b', ScopesReduces.trans (ScopesReduces.swap b k hkp hgap) hred1, his, by omega⟩

private theorem le_sumNat_of_lt (n : Nat) (f : Nat → Nat) (j : Nat) (hj : j < n) :
    f j ≤ sumNat n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases hjk : j < k
    · exact Nat.le_trans (ih hjk) (Nat.le_add_right _ _)
    · have heq : j = k := by omega
      subst heq
      exact Nat.le_add_left _ _

private theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [fact]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))

private theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumNat, ih]

private theorem sumNat_single (n idx : Nat) (f : Nat → Nat) (hidx : idx < n) :
    sumNat n (fun j => if j = idx then f j else 0) = f idx := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases hlt : idx < k
    · have hne : k ≠ idx := by omega
      simp [hne, ih hlt]
    · have heq : idx = k := by omega
      subst heq
      have hz : sumNat idx (fun j => if j = idx then f j else 0) = 0 := by
        trans (sumNat idx (fun _ => 0))
        · exact sumNat_congr (fun j hj => by
            have hne : j ≠ idx := by omega
            rw [if_neg hne])
        · exact sumNat_zero idx
      simp [hz]

private theorem sumNat_two_points (n a b : Nat) (f : Nat → Nat) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) :
    sumNat n (fun j => if j = a ∨ j = b then f j else 0) = f a + f b := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases hak : a < k
    · by_cases hbk : b < k
      · have hne : ¬ (k = a ∨ k = b) := by omega
        simp [hne, ih hak hbk]
      · have heq : b = k := by omega
        subst heq
        have h1 : sumNat b (fun j => if j = a ∨ j = b then f j else 0) =
            sumNat b (fun j => if j = a then f j else 0) :=
          sumNat_congr (fun j hj => by
            have hne : j ≠ b := by omega
            simp only [hne, or_false])
        rw [h1, sumNat_single b a f hak]
        simp
    · have heq : a = k := by omega
      subst heq
      have hbk : b < a := by omega
      have h1 : sumNat a (fun j => if j = a ∨ j = b then f j else 0) =
          sumNat a (fun j => if j = b then f j else 0) :=
        sumNat_congr (fun j hj => by
          have hne : j ≠ a := by omega
          simp only [hne, false_or])
      rw [h1, sumNat_single a b f hbk]
      simp [Nat.add_comm]

private theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_gt_zero (Nat.lt_succ_self m)]

private theorem binom_pos {n k : Nat} (h : k ≤ n) : 1 ≤ binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact Nat.le_refl 1
  | succ m ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ r =>
      simp only [binom]
      have h1 := ih (by omega : r ≤ m)
      omega

private theorem binom_symm (n k : Nat) (h : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ m ih =>
    cases k with
    | zero => simp [binom, binom_self]
    | succ r =>
      by_cases hrm : r = m
      · subst hrm
        simp [binom_self]; rfl
      · have hle : r ≤ m := by omega
        have hsub : m + 1 - (r + 1) = (m - r - 1) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have heq1 : m - r - 1 = m - (r + 1) := by omega
        have heq2 : m - r - 1 + 1 = m - r := by omega
        rw [heq2, heq1, ih (r + 1) (by omega), ih r hle]
        omega

private theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

private theorem sumNat_succ_shift (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    calc sumNat (k + 2) f = sumNat (k + 1) f + f (k + 1) := rfl
      _ = (f 0 + sumNat k (fun i => f (i + 1))) + f (k + 1) := by rw [ih]
      _ = f 0 + (sumNat k (fun i => f (i + 1)) + f (k + 1)) := by omega

private theorem vandermonde (a b k : Nat) :
    sumNat (k + 1) (fun r => binom a r * binom b (k - r)) = binom (a + b) k := by
  induction a generalizing k with
  | zero =>
    rw [sumNat_succ_shift]
    have hz : sumNat k (fun i => binom 0 (i + 1) * binom b (k - (i + 1))) = 0 := by
      trans (sumNat k (fun _ => 0))
      · exact sumNat_congr (fun i _ => by simp only [binom, Nat.zero_mul])
      · exact sumNat_zero k
    rw [hz]
    simp [binom]
  | succ m ih =>
    cases k with
    | zero => simp [sumNat, binom]
    | succ r =>
      rw [sumNat_succ_shift]
      have h1 :
          sumNat (r + 1) (fun i => binom (m + 1) (i + 1) * binom b (r + 1 - (i + 1))) =
          sumNat (r + 1) (fun i => binom m i * binom b (r - i) +
            binom m (i + 1) * binom b (r - i)) :=
        sumNat_congr (fun i _ => by
          have hsub : r + 1 - (i + 1) = r - i := by omega
          rw [hsub, binom, Nat.add_mul])
      rw [h1, sumNat_add, ih r]
      have h2 :
          binom (m + 1) 0 * binom b (r + 1 - 0) +
            sumNat (r + 1) (fun i => binom m (i + 1) * binom b (r - i)) =
          sumNat (r + 2) (fun j => binom m j * binom b (r + 1 - j)) := by
        conv_rhs => rw [sumNat_succ_shift]
        have hcongr :
            sumNat (r + 1) (fun i => binom m (i + 1) * binom b (r - i)) =
            sumNat (r + 1) (fun i => binom m (i + 1) * binom b (r + 1 - (i + 1))) :=
          sumNat_congr (fun i _ => by
            have hsub : r + 1 - (i + 1) = r - i := by omega
            rw [hsub])
        rw [hcongr]
        simp only [binom]
      have hadd : m + 1 + b = (m + b) + 1 := by omega
      rw [hadd, binom]
      have hih2 : sumNat (r + 2) (fun j => binom m j * binom b (r + 1 - j)) =
          binom (m + b) (r + 1) := ih (r + 1)
      rw [← h2] at hih2
      simp only [binom, Nat.one_mul] at hih2 ⊢
      omega

private theorem binom_mul_fact (n k : Nat) (h : k ≤ n) :
    fact k * fact (n - k) * binom n k = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp [fact, binom]
    | succ r =>
      by_cases hrm : r = m
      · subst hrm
        simp [fact, binom_self]
      · have hr1 : r + 1 ≤ m := by omega
        have hr0 : r ≤ m := by omega
        have h1 := ih r hr0
        have h2 := ih (r + 1) hr1
        have hsub1 : m + 1 - (r + 1) = m - r := by omega
        have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
        rw [hsub1, binom, Nat.mul_add]
        have ht1 : fact (r + 1) * fact (m - r) * binom m r = (r + 1) * fact m := by
          calc fact (r + 1) * fact (m - r) * binom m r
              = (r + 1) * (fact r * fact (m - r) * binom m r) := by simp [fact]; ring
            _ = (r + 1) * fact m := by rw [h1]
        have ht2 : fact (r + 1) * fact (m - r) * binom m (r + 1) = (m - r) * fact m := by
          calc fact (r + 1) * fact (m - r) * binom m (r + 1)
              = (m - r) * (fact (r + 1) * fact (m - (r + 1)) * binom m (r + 1)) := by
                  rw [hsub2]; simp only [fact]; ring
            _ = (m - r) * fact m := by rw [h2]
        rw [ht1, ht2, fact]
        have hsum : (r + 1) + (m - r) = m + 1 := by omega
        calc (r + 1) * fact m + (m - r) * fact m
            = ((r + 1) + (m - r)) * fact m := by rw [← Nat.add_mul]
          _ = (m + 1) * fact m := by rw [hsum]

private theorem binom_central_le_fact (m : Nat) : binom (2 * m) m ≤ fact (m + 1) := by
  induction m with
  | zero => simp [binom, fact]
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      have hstep : (r + 2) * binom (2 * (r + 2)) (r + 2) =
          2 * (2 * (r + 1) + 1) * binom (2 * (r + 1)) (r + 1) := by
        have h1 := binom_mul_fact (2 * (r + 2)) (r + 2) (by omega)
        have h2 := binom_mul_fact (2 * (r + 1)) (r + 1) (by omega)
        have hsub1 : 2 * (r + 2) - (r + 2) = r + 2 := by omega
        have hsub2 : 2 * (r + 1) - (r + 1) = r + 1 := by omega
        rw [hsub1] at h1
        rw [hsub2] at h2
        have hpos : 0 < fact (r + 1) * fact (r + 2) := by
          have hf : ∀ n, 0 < fact n := by
            intro n; induction n with
            | zero => exact Nat.zero_lt_one
            | succ n ihn => exact Nat.mul_pos (Nat.succ_pos n) ihn
          exact Nat.mul_pos (hf _) (hf _)
        have hmul : fact (r + 1) * fact (r + 2) * ((r + 2) * binom (2 * (r + 2)) (r + 2)) =
            fact (r + 1) * fact (r + 2) *
              (2 * (2 * (r + 1) + 1) * binom (2 * (r + 1)) (r + 1)) := by
          have hlhs : fact (r + 1) * fact (r + 2) * ((r + 2) * binom (2 * (r + 2)) (r + 2)) =
              fact (2 * (r + 2)) := by
            rw [← h1]
            have hfr : fact (r + 2) = (r + 2) * fact (r + 1) := rfl
            rw [hfr]; ring
          have hrhs : fact (r + 1) * fact (r + 2) *
              (2 * (2 * (r + 1) + 1) * binom (2 * (r + 1)) (r + 1)) =
              fact (2 * (r + 2)) := by
            have hfr : fact (r + 2) = (r + 2) * fact (r + 1) := rfl
            have hf2 : fact (2 * (r + 2)) =
                (2 * (r + 2)) * ((2 * (r + 1) + 1) * fact (2 * (r + 1))) := by
              have heq1 : 2 * (r + 2) = (2 * (r + 1) + 1) + 1 := by omega
              rw [heq1, fact, fact]
            rw [hf2, ← h2, hfr]
            ring
          rw [hlhs, hrhs]
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      have hineq : 2 * (2 * (r + 1) + 1) ≤ (r + 2) * (r + 3) := by
        have hexp : (r + 2) * (r + 3) = r * r + r + 2 * (2 * (r + 1) + 1) := by ring
        omega
      have hmul2 : (r + 2) * binom (2 * (r + 2)) (r + 2) ≤ (r + 2) * fact (r + 3) := by
        rw [hstep]
        calc 2 * (2 * (r + 1) + 1) * binom (2 * (r + 1)) (r + 1)
            ≤ (r + 2) * (r + 3) * binom (2 * (r + 1)) (r + 1) := Nat.mul_le_mul_right _ hineq
          _ = (r + 2) * ((r + 3) * binom (2 * (r + 1)) (r + 1)) := by ring
          _ ≤ (r + 2) * ((r + 3) * fact (r + 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = (r + 2) * fact (r + 3) := rfl
      exact Nat.le_of_mul_le_mul_left hmul2 (Nat.succ_pos _)

private theorem weightOne_dim_eq (p r : Nat) (hp : 2 ≤ p) (hr : r < p) :
    binom (p - 1) r = sumNat (p - 1) (fun s => weightOneDecomp r s * binom (p - 2) s) := by
  have hp1 : p - 1 = (p - 2) + 1 := by omega
  cases r with
  | zero =>
    have h1 : sumNat (p - 1) (fun s => weightOneDecomp 0 s * binom (p - 2) s) =
        sumNat (p - 1) (fun s => if s = 0 then binom (p - 2) s else 0) :=
      sumNat_congr (fun s _ => by
        simp only [weightOneDecomp]
        by_cases hs : s = 0
        · rw [if_pos (Or.inl hs.symm), if_pos hs, Nat.one_mul]
        · have hc : ¬ (0 = s ∨ 0 = s + 1) := by omega
          rw [if_neg hc, if_neg hs, Nat.zero_mul])
    rw [h1, sumNat_single (p - 1) 0 (fun s => binom (p - 2) s) (by omega)]
    simp [binom]
  | succ k =>
    by_cases hlast : k + 1 = p - 1
    · rw [hlast]
      have h1 : sumNat (p - 1) (fun s => weightOneDecomp (p - 1) s * binom (p - 2) s) =
          sumNat (p - 1) (fun s => if s = p - 2 then binom (p - 2) s else 0) :=
        sumNat_congr (fun s hs => by
          simp only [weightOneDecomp]
          by_cases hse : s = p - 2
          · have hcond : p - 1 = s ∨ p - 1 = s + 1 := Or.inr (by omega)
            rw [if_pos hcond, if_pos hse, Nat.one_mul]
          · have hcond : ¬ (p - 1 = s ∨ p - 1 = s + 1) := by omega
            rw [if_neg hcond, if_neg hse, Nat.zero_mul])
      rw [h1, sumNat_single (p - 1) (p - 2) (fun s => binom (p - 2) s) (by omega),
        binom_self, binom_self]
    · have h1 : sumNat (p - 1) (fun s => weightOneDecomp (k + 1) s * binom (p - 2) s) =
          sumNat (p - 1) (fun s => if s = k ∨ s = k + 1 then binom (p - 2) s else 0) :=
        sumNat_congr (fun s _ => by
          simp only [weightOneDecomp]
          by_cases hs : s = k ∨ s = k + 1
          · have hc : k + 1 = s ∨ k + 1 = s + 1 := by omega
            rw [if_pos hc, if_pos hs, Nat.one_mul]
          · have hc : ¬ (k + 1 = s ∨ k + 1 = s + 1) := by omega
            rw [if_neg hc, if_neg hs, Nat.zero_mul])
      rw [h1, sumNat_two_points (p - 1) k (k + 1) (fun s => binom (p - 2) s)
        (by omega) (by omega) (by omega), hp1, binom]

private theorem weightOne_sum_sq_le (p : Nat) (hp : 2 ≤ p) :
    sumNat p (fun r => binom (p - 1) r * binom (p - 1) r) ≤ fact p := by
  have hp1 : p = (p - 1) + 1 := by omega
  have h0 : sumNat p (fun r => binom (p - 1) r * binom (p - 1) r) =
      sumNat ((p - 1) + 1) (fun r => binom (p - 1) r * binom (p - 1) r) := by
    generalize hq : p - 1 = q at hp1 ⊢
    rw [hp1]
  have h1 : sumNat p (fun r => binom (p - 1) r * binom (p - 1) r) =
      sumNat ((p - 1) + 1) (fun r => binom (p - 1) r * binom (p - 1) ((p - 1) - r)) := by
    rw [h0]
    exact sumNat_congr (fun r hr => by rw [binom_symm (p - 1) r (by omega)])
  rw [h1, vandermonde]
  have h2 : (p - 1) + (p - 1) = 2 * (p - 1) := by omega
  rw [h2]
  have h3 := binom_central_le_fact (p - 1)
  have h4 : (p - 1) + 1 = p := by omega
  rw [h4] at h3
  exact h3

private def s4Model : BlockDecompModel 4 where
  numSpecht := 5
  numSimple := 2
  spechtDim := s4SpechtDim
  simpleDim := s4SimpleDim
  decompMat := s4Decomp
  simpleDim_pos := fun j hj => by
    match j with
    | 0 => decide
    | 1 => decide
    | n + 2 => omega
  dim_eq := fun i hi => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 5 => omega
  sum_sq_le := by decide

private def s5Model : BlockDecompModel 5 where
  numSpecht := 5
  numSimple := 2
  spechtDim := s5SpechtDim
  simpleDim := s5SimpleDim
  decompMat := s5Decomp
  simpleDim_pos := fun j hj => by
    match j with
    | 0 => decide
    | 1 => decide
    | n + 2 => omega
  dim_eq := fun i hi => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 5 => omega
  sum_sq_le := by decide

theorem OMA.solution : type_of% @OMA.S_mo_392180.main := by
  have h1 : ∀ (p : Nat) (b : Nat → Int),
      twiceCoreSize p b = betaTwiceCoreSize p b ∧
      0 ≤ twiceCoreSize p b ∧
      2 * (coreSize p b : Int) = twiceCoreSize p b :=
    fun p b => ⟨twiceCoreSize_eq_beta p b, twiceCoreSize_nonneg p b, two_mul_coreSize p b⟩
  have h2 : ∀ (p : Nat) (b : Nat → Int), 1 ≤ p →
      coreSize p (cyclicShift p b) = coreSize p b :=
    fun p b hp => coreSize_cyclicShift p b hp
  have h3 : ∀ (p k : Nat) (b : Nat → Int), k + 1 < p →
      twiceCoreSize p (swapAdj k b) = twiceCoreSize p b - 2 * (b (k + 1) - b k) :=
    fun p k b hk => twiceCoreSize_swapAdj p k b hk
  have h5 : ∀ (p w : Nat), 1 ≤ p → 1 ≤ w →
      IsScopesReduced p w (maxScopesCore w) ∧
      24 * (coreSize p (maxScopesCore w) : Int) =
        (p : Int) * ((p : Int) ^ 2 - 1) * ((w - 1 : Nat) : Int) *
          ((p : Int) * ((w - 1 : Nat) : Int) + 2) := by
    intro p w _ hw
    refine ⟨isScopesReduced_maxScopesCore p w hw, ?_⟩
    have htw := two_mul_coreSize p (maxScopesCore w)
    have hm := twiceCoreSize_maxScopesCore p w
    omega
  have h4 : ∀ (p w : Nat) (b : Nat → Int), 1 ≤ p → 1 ≤ w →
      ∃ b', ScopesReduces p w b b' ∧ IsScopesReduced p w b' ∧
        coreSize p b' ≤ coreSize p b ∧
        24 * (coreSize p b' : Int) ≤
          (p : Int) * ((p : Int) ^ 2 - 1) * ((w - 1 : Nat) : Int) *
            ((p : Int) * ((w - 1 : Nat) : Int) + 2) ∧
        coreSize p b' + p * w ≤ scopesBlockBound p w := by
    intro p w b hp hw
    rcases scopes_termination p w hp hw (coreSize p b) b rfl with ⟨b', hred, his, hle⟩
    have htw_le := twiceCoreSize_le_maxScopesCore p w b' hp hw his
    have hc1 := two_mul_coreSize p b'
    have hc2 := two_mul_coreSize p (maxScopesCore w)
    have hmax := (h5 p w hp hw).2
    refine ⟨b', hred, his, hle, ?_, ?_⟩
    · omega
    · simp only [scopesBlockBound]
      omega
  have h6 : ∀ (n : Nat) (M : BlockDecompModel n) (i j : Nat),
      i < M.numSpecht → j < M.numSimple →
        M.decompMat i j ≤ M.spechtDim i ∧
        M.decompMat i j * M.decompMat i j ≤ fact n := by
    intro n M i j hi hj
    have hdle : M.decompMat i j ≤ M.spechtDim i := by
      have hpos := M.simpleDim_pos j hj
      have hmul : M.decompMat i j ≤ M.decompMat i j * M.simpleDim j :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hsum := le_sumNat_of_lt M.numSimple (fun s => M.decompMat i s * M.simpleDim s) j hj
      rw [← M.dim_eq i hi] at hsum
      exact Nat.le_trans hmul hsum
    have hsq : M.decompMat i j * M.decompMat i j ≤ fact n := by
      have h1 : M.decompMat i j * M.decompMat i j ≤ M.spechtDim i * M.spechtDim i :=
        Nat.mul_le_mul hdle hdle
      have h2 := le_sumNat_of_lt M.numSpecht (fun r => M.spechtDim r * M.spechtDim r) i hi
      exact Nat.le_trans (Nat.le_trans h1 h2) M.sum_sq_le
    exact ⟨hdle, hsq⟩
  have h7 : ∀ (p w n' : Nat) (b : Nat → Int) (M : BlockDecompModel n'),
      1 ≤ p → 1 ≤ w → IsScopesReduced p w b → n' = coreSize p b + p * w →
        ∀ i j, i < M.numSpecht → j < M.numSimple →
          M.decompMat i j * M.decompMat i j ≤ fact (scopesBlockBound p w) := by
    intro p w n' b M hp hw hred hn' i j hi hj
    have htw := twiceCoreSize_le_maxScopesCore p w b hp hw hred
    have hc1 := two_mul_coreSize p b
    have hc2 := two_mul_coreSize p (maxScopesCore w)
    have hle : n' ≤ scopesBlockBound p w := by
      simp only [scopesBlockBound]
      omega
    exact Nat.le_trans (h6 n' M i j hi hj).2 (fact_mono hle)
  have h8 : weightZeroModel.decompMat 0 0 = 1 := rfl
  have h9 : ∀ (p : Nat), 2 ≤ p →
      scopesBlockBound p 1 = p ∧
      (∃ M : BlockDecompModel p,
        M.numSpecht = p ∧ M.numSimple = p - 1 ∧
        (∀ r, r < p → M.spechtDim r = binom (p - 1) r) ∧
        (∀ s, s < p - 1 → M.simpleDim s = binom (p - 2) s) ∧
        (∀ r s, M.decompMat r s = weightOneDecomp r s) ∧
        (∀ r s, M.decompMat r s ≤ 1) ∧
        M.decompMat 0 0 = 1) := by
    intro p hp
    have hb : scopesBlockBound p 1 = p := by
      have hmax := (h5 p 1 (by omega) (Nat.le_refl 1)).2
      simp only [scopesBlockBound]
      omega
    let M : BlockDecompModel p := {
      numSpecht := p
      numSimple := p - 1
      spechtDim := fun r => binom (p - 1) r
      simpleDim := fun s => binom (p - 2) s
      decompMat := weightOneDecomp
      simpleDim_pos := fun s hs => binom_pos (by omega)
      dim_eq := fun r hr => weightOne_dim_eq p r hp hr
      sum_sq_le := weightOne_sum_sq_le p hp
    }
    refine ⟨hb, M, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro r s
      by_cases h : r = s ∨ r = s + 1 <;> simp [M, weightOneDecomp, h]
    · simp [M, weightOneDecomp]
  have h10 :
      scopesBlockBound 2 2 = 5 ∧
      (∀ b : Nat → Int, IsScopesReduced 2 2 b → coreSize 2 b ≤ 1) ∧
      (∃ M4 : BlockDecompModel 4,
        M4.numSpecht = 5 ∧ M4.numSimple = 2 ∧
        M4.spechtDim = s4SpechtDim ∧ M4.simpleDim = s4SimpleDim ∧ M4.decompMat = s4Decomp ∧
        (∀ i j, i < 5 → j < 2 → M4.decompMat i j ≤ 1)) ∧
      (∃ M5 : BlockDecompModel 5,
        M5.numSpecht = 5 ∧ M5.numSimple = 2 ∧
        M5.spechtDim = s5SpechtDim ∧ M5.simpleDim = s5SimpleDim ∧ M5.decompMat = s5Decomp ∧
        (∀ i j, i < 5 → j < 2 → M5.decompMat i j ≤ 2) ∧
        M5.decompMat 2 0 = 2) := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro b hred
      have htw := twiceCoreSize_le_maxScopesCore 2 2 b (by omega) (by omega) hred
      have hc1 := two_mul_coreSize 2 b
      have hc2 := two_mul_coreSize 2 (maxScopesCore 2)
      have hm := (h5 2 2 (by omega) (by omega)).2
      omega
    · refine ⟨s4Model, rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro i j hi hj
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 4, 0 | 4, 1 => decide
      | n + 5, _ => omega
      | _, m + 2 => omega
    · refine ⟨s5Model, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      intro i j hi hj
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 4, 0 | 4, 1 => decide
      | n + 5, _ => omega
      | _, m + 2 => omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

