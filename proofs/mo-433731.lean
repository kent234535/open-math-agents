import OMAStatements.S_mo_433731

/-!
# Proof of mo-433731: Evaluations of Kazhdan-Lusztig polynomials at q = -1 and q = 1

Constructive proof (zero `Classical.choice` needed) of both parts of `OMA.S_mo_433731.main`:
1. General Coxeter-Bruhat Kazhdan-Lusztig uniqueness, exact q = -1 recurrence and
   even/odd-length dichotomy, parity congruence, and nonnegative-coefficient criteria.
2. Complete constructive realization of Coxeter length, rank-matrix Bruhat order,
   Kazhdan-Lusztig R-polynomials (via Hecke operators L_k and braid/commutation relations),
   R-palindromy, R(1) = δ, R-inversion, Kazhdan-Lusztig P-polynomials, longest-element
   theorem P_{x,w_0} = 1 for all n : ℕ, and explicit sign-trichotomy witnesses in S_4 and S_5.
-/

namespace OMA.P_mo_433731

/-! ### Section 1: Polynomial convolution and evaluation helpers on `ℕ → ℤ` -/

private def polyMul (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

private def mulQ (f : ℕ → ℤ) (d : ℕ) : ℤ :=
  if d = 0 then 0 else f (d - 1)

private lemma neg_one_pow_add (a b : ℕ) :
    (-1 : ℤ) ^ (a + b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := pow_add (-1) a b

private lemma neg_one_pow_sq (a : ℕ) :
    (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc ((-1 : ℤ) ^ n * -1) * ((-1 : ℤ) ^ n * -1)
        = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * ((-1 : ℤ) * -1) := by
          rw [mul_assoc, ← mul_assoc (-1 : ℤ), mul_comm (-1 : ℤ) ((-1 : ℤ) ^ n),
            mul_assoc ((-1 : ℤ) ^ n), ← mul_assoc]
      _ = 1 * 1 := by rw [ih]; rfl
      _ = 1 := one_mul 1

private lemma neg_one_pow_sub_eq {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  have hab : a - b + b = a := Nat.sub_add_cancel h
  calc (-1 : ℤ) ^ (a - b)
      = (-1 : ℤ) ^ (a - b) * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by rw [neg_one_pow_sq, mul_one]
    _ = ((-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := (mul_assoc _ _ _).symm
    _ = (-1 : ℤ) ^ (a - b + b) * (-1 : ℤ) ^ b := by rw [← pow_add]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by rw [hab]

private lemma sum_comm_int {α β : Type} [DecidableEq α] (s : Finset α) (t : Finset β) (f : α → β → ℤ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => (Finset.sum_insert (f := fun x => f x b) ha).symm)

private lemma sum_nonneg_int {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    omega

private lemma sum_eq_zero_of_nonneg_int {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (h0 : (∑ a ∈ s, f a) = 0) : ∀ a ∈ s, f a = 0 := by
  induction s using Finset.induction_on with
  | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha] at h0
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := sum_nonneg_int s' f (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have ha0 : f a = 0 := by omega
    have hs0 : (∑ b ∈ s', f b) = 0 := by omega
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ha0
    · exact ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)) hs0 b hb'

private lemma sum_range_eq_of_zero_above {f : ℕ → ℤ} {d D : ℕ} (hdD : d ≤ D)
    (hzero : ∀ k, d < k → f k = 0) :
    (∑ k ∈ Finset.range (D + 1), f k) = ∑ k ∈ Finset.range (d + 1), f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdD
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show d + (m + 1) + 1 = d + m + 1 + 1 by omega, Finset.sum_range_succ,
      hzero (d + m + 1) (by omega), add_zero]
    exact ih (by omega)

private lemma polyEval_rev_neg_one (f : ℕ → ℤ) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), f (d - k) * (-1 : ℤ) ^ k) =
      (-1 : ℤ) ^ d * ∑ k ∈ Finset.range (d + 1), f k * (-1 : ℤ) ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
  · intro k hk; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂); omega
  · intro j hj
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [neg_one_pow_sub_eq hkd]
    calc f (d - k) * (-1 : ℤ) ^ k
        = f (d - k) * ((-1 : ℤ) ^ k * ((-1 : ℤ) ^ d * (-1 : ℤ) ^ d)) := by rw [neg_one_pow_sq, mul_one]
      _ = (-1 : ℤ) ^ d * (f (d - k) * ((-1 : ℤ) ^ d * (-1 : ℤ) ^ k)) := by
          rw [mul_comm ((-1 : ℤ) ^ d) (f (d - k) * _), mul_assoc (f (d - k)),
            mul_comm ((-1 : ℤ) ^ d) ((-1 : ℤ) ^ k), mul_assoc ((-1 : ℤ) ^ k),
            ← mul_assoc (f (d - k)), mul_assoc]

private lemma sum_range_triangle (F : ℕ → ℕ → ℤ) (D : ℕ) :
    (∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1), F i (k - i)) =
      ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D - i + 1), F i j := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    have hR : (∑ i ∈ Finset.range (D + 1 + 1), ∑ j ∈ Finset.range (D + 1 - i + 1), F i j) =
        (∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1 - i + 1), F i j) +
        F (D + 1) 0 := by
      rw [Finset.sum_range_succ]
      simp
    rw [hR]
    have hsplit : (∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1 - i + 1), F i j) =
        (∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D - i + 1), F i j) +
        ∑ i ∈ Finset.range (D + 1), F i (D + 1 - i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show D + 1 - i + 1 = (D - i + 1) + 1 by omega, Finset.sum_range_succ,
        show D - i + 1 = D + 1 - i by omega]
    rw [hsplit, add_assoc, show D + (1 + 1) = D + 1 + 1 by omega,
      Finset.sum_range_succ (fun i => F i (D + 1 - i)) (D + 1), Nat.sub_self, add_assoc]

private lemma polyEval_mul (f g : ℕ → ℤ) {df dg D : ℕ} (hD : df + dg ≤ D)
    (hf : ∀ k, df < k → f k = 0) (hg : ∀ k, dg < k → g k = 0) (q : ℤ) :
    (∑ k ∈ Finset.range (D + 1), polyMul f g k * q ^ k) =
      (∑ i ∈ Finset.range (df + 1), f i * q ^ i) *
      (∑ j ∈ Finset.range (dg + 1), g j * q ^ j) := by
  have h1 : (∑ k ∈ Finset.range (D + 1), polyMul f g k * q ^ k) =
      ∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1), (f i * q ^ i) * (g (k - i) * q ^ (k - i)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold polyMul
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : q ^ k = q ^ i * q ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    rw [hpow]
    calc f i * g (k - i) * (q ^ i * q ^ (k - i))
        = (f i * (g (k - i) * q ^ i)) * q ^ (k - i) := by rw [← mul_assoc, mul_assoc (f i)]
      _ = (f i * (q ^ i * g (k - i))) * q ^ (k - i) := by rw [mul_comm (g (k - i)) (q ^ i)]
      _ = (f i * q ^ i) * (g (k - i) * q ^ (k - i)) := by rw [← mul_assoc (f i), mul_assoc (f i * q ^ i)]
  rw [h1, sum_range_triangle (fun i j => (f i * q ^ i) * (g j * q ^ j)) D]
  rw [sum_range_eq_of_zero_above (d := df) (by omega) (fun i hi => by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [hf i hi, zero_mul, zero_mul])]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hidf : i ≤ df := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum]
  exact sum_range_eq_of_zero_above (d := dg) (by omega) (fun j hj => by
    rw [hg j hj, zero_mul, mul_zero])

private lemma polyMul_mulQ_left (f g : ℕ → ℤ) (d : ℕ) :
    polyMul (mulQ f) g d = mulQ (polyMul f g) d := by
  unfold polyMul mulQ
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp

private lemma polyMul_mulQ_right (f g : ℕ → ℤ) (d : ℕ) :
    polyMul f (mulQ g) d = mulQ (polyMul f g) d := by
  unfold polyMul mulQ
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : d + 1 - i ≠ 0 := by omega
    have hsub : d + 1 - i - 1 = d - i := by omega
    simp [hne, hsub]

private lemma polyMul_add_left (f₁ f₂ g : ℕ → ℤ) (d : ℕ) :
    polyMul (fun k => f₁ k + f₂ k) g d = polyMul f₁ g d + polyMul f₂ g d := by
  unfold polyMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => add_mul _ _ _)

private lemma polyMul_sub_left (f₁ f₂ g : ℕ → ℤ) (d : ℕ) :
    polyMul (fun k => f₁ k - f₂ k) g d = polyMul f₁ g d - polyMul f₂ g d := by
  unfold polyMul
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => sub_mul _ _ _)

private lemma polyMul_add_right (f g₁ g₂ : ℕ → ℤ) (d : ℕ) :
    polyMul f (fun k => g₁ k + g₂ k) d = polyMul f g₁ d + polyMul f g₂ d := by
  unfold polyMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => mul_add _ _ _)

private lemma polyMul_sub_right (f g₁ g₂ : ℕ → ℤ) (d : ℕ) :
    polyMul f (fun k => g₁ k - g₂ k) d = polyMul f g₁ d - polyMul f g₂ d := by
  unfold polyMul
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => mul_sub _ _ _)

private lemma polyMul_zero_left (g : ℕ → ℤ) (d : ℕ) : polyMul (fun _ => 0) g d = 0 := by
  unfold polyMul; simp

private lemma polyMul_zero_right (f : ℕ → ℤ) (d : ℕ) : polyMul f (fun _ => 0) d = 0 := by
  unfold polyMul; simp

private lemma polyMul_one_left (g : ℕ → ℤ) (d : ℕ) :
    polyMul (fun k => if k = 0 then 1 else 0) g d = g d := by
  unfold polyMul
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h

private lemma polyMul_one_right (f : ℕ → ℤ) (d : ℕ) :
    polyMul f (fun k => if k = 0 then 1 else 0) d = f d := by
  unfold polyMul
  rw [Finset.sum_eq_single d]
  · simp
  · intro i hi hne
    have : d - i ≠ 0 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

private lemma polyMul_assoc (f g h : ℕ → ℤ) (d : ℕ) :
    polyMul (polyMul f g) h d = polyMul f (polyMul g h) d := by
  unfold polyMul
  calc (∑ k ∈ Finset.range (d + 1), (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * h (d - k))
      = ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1), f i * (g (k - i) * h (d - k)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
    _ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1), f i * (g j * h (d - (i + j))) := by
        have htri := sum_range_triangle (fun i j => f i * (g j * h (d - (i + j)))) d
        rw [← htri]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i hi => ?_))
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.add_sub_of_le hik]
    _ = ∑ i ∈ Finset.range (d + 1), f i * ∑ j ∈ Finset.range (d - i + 1), g j * h (d - i - j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [Nat.sub_add_eq])

private lemma polyMul_rev (f g : ℕ → ℤ) {df dg : ℕ}
    (hf : ∀ k, df < k → f k = 0) (hg : ∀ k, dg < k → g k = 0)
    {d : ℕ} (hd : d ≤ df + dg) :
    polyMul (fun k => if k ≤ df then f (df - k) else 0)
            (fun k => if k ≤ dg then g (dg - k) else 0) d =
      polyMul f g (df + dg - d) := by
  unfold polyMul
  have hL : (∑ i ∈ Finset.range (d + 1),
      (if i ≤ df then f (df - i) else 0) * (if d - i ≤ dg then g (dg - (d - i)) else 0)) =
      ∑ i ∈ (Finset.range (df + 1)).filter (fun i => i ≤ d ∧ d - i ≤ dg),
        f (df - i) * g (dg - (d - i)) := by
    rw [Finset.sum_filter]
    have hsub : (∑ i ∈ Finset.range (d + 1),
        (if i ≤ df then f (df - i) else 0) * (if d - i ≤ dg then g (dg - (d - i)) else 0)) =
        ∑ i ∈ Finset.range (df + dg + 1),
          if i ≤ df ∧ i ≤ d ∧ d - i ≤ dg then f (df - i) * g (dg - (d - i)) else 0 := by
      rw [sum_range_eq_of_zero_above (d := d) hd (fun i hi => by
        have : ¬ (i ≤ d) := by omega
        simp [this])]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i ≤ df <;> by_cases h2 : d - i ≤ dg <;> simp [h1, h2, hid]
    rw [hsub]
    rw [sum_range_eq_of_zero_above (d := df) (by omega) (fun i hi => by
      have : ¬ (i ≤ df) := by omega
      simp [this])]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h1 : i ≤ df := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [h1]
  have hR : (∑ j ∈ Finset.range (df + dg - d + 1), f j * g (df + dg - d - j)) =
      ∑ j ∈ (Finset.range (df + 1)).filter (fun j => j ≤ df + dg - d ∧ df + dg - d - j ≤ dg),
        f j * g (df + dg - d - j) := by
    rw [Finset.sum_filter]
    have hsub : (∑ j ∈ Finset.range (df + dg - d + 1), f j * g (df + dg - d - j)) =
        ∑ j ∈ Finset.range (df + dg + 1),
          if j ≤ df ∧ j ≤ df + dg - d ∧ df + dg - d - j ≤ dg then f j * g (df + dg - d - j) else 0 := by
      rw [sum_range_eq_of_zero_above (f := fun j => if j ≤ df ∧ j ≤ df + dg - d ∧ df + dg - d - j ≤ dg then f j * g (df + dg - d - j) else 0)
        (d := df + dg - d) (D := df + dg) (by omega) (fun j hj => by
        have : ¬ (j ≤ df + dg - d) := by omega
        simp [this])]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 : j ≤ df + dg - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases h1 : j ≤ df
      · by_cases h2 : df + dg - d - j ≤ dg
        · simp [h1, h2, hj1]
        · rw [hg _ (by omega), mul_zero]; simp [h2]
      · rw [hf _ (by omega), zero_mul]; simp [h1]
    rw [hsub]
    rw [sum_range_eq_of_zero_above (d := df) (by omega) (fun j hj => by
      have : ¬ (j ≤ df) := by omega
      simp [this])]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have h1 : j ≤ df := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [h1]
  rw [hL, hR]
  refine Finset.sum_bij (fun i _ => df - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨df - j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hsub : df + dg - d - (df - i) = dg - (d - i) := by omega
    rw [hsub]

/-! ### Section 2: Proof of Part 1 (General Coxeter-Bruhat KL evaluations) -/

private theorem part1
    (W : Type) [Fintype W] [DecidableEq W]
    (le : W → W → Prop) [DecidableRel le] (len : W → ℕ)
    (hle_refl : ∀ x, le x x)
    (hlen_lt : ∀ x y, le x y → x ≠ y → len x < len y)
    (R P : W → W → ℕ → ℤ)
    (hR_diag : ∀ x k, R x x k = if k = 0 then 1 else 0)
    (hR_deg : ∀ x y, le x y → ∀ k, len y - len x < k → R x y k = 0)
    (hP_diag : ∀ x k, P x x k = if k = 0 then 1 else 0)
    (hP_zero : ∀ x y, ¬ le x y → ∀ k, P x y k = 0)
    (hP_deg : ∀ x y, le x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P x y k = 0)
    (hP_kl : ∀ x y, le x y → ∀ k, k ≤ len y - len x →
      P x y (len y - len x - k) =
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
          ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) :
    (∀ P' : W → W → ℕ → ℤ,
      (∀ x k, P' x x k = if k = 0 then 1 else 0) →
      (∀ x y, ¬ le x y → ∀ k, P' x y k = 0) →
      (∀ x y, le x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P' x y k = 0) →
      (∀ x y, le x y → ∀ k, k ≤ len y - len x →
        P' x y (len y - len x - k) =
          ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
            ∑ i ∈ Finset.range (k + 1), R x z i * P' z y (k - i)) →
      P' = P) ∧
    (∀ x y, le x y →
      let d := len y - len x
      let evalP := fun u v (q : ℤ) => ∑ k ∈ Finset.range (len v - len u + 1), P u v k * q ^ k
      let evalR := fun u v (q : ℤ) => ∑ k ∈ Finset.range (len v - len u + 1), R u v k * q ^ k
      ((-1 : ℤ) ^ d - 1) * evalP x y (-1) =
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y ∧ z ≠ x),
          evalR x z (-1) * evalP z y (-1)) ∧
    (∀ x y, le x y →
      let d := len y - len x
      let P1 := ∑ k ∈ Finset.range (d + 1), P x y k
      let Pm1 := ∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k
      P1 - Pm1 = 2 * ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k ∧
      (P x y 0 = 1 → (∀ k, 0 ≤ P x y k) →
        1 ≤ P1 ∧
        (P1 = 1 ↔ ∀ k, 0 < k → P x y k = 0) ∧
        -P1 ≤ Pm1 ∧ Pm1 ≤ P1 ∧
        (Pm1 = P1 ↔ ∀ k, k % 2 = 1 → P x y k = 0))) := by
  have hP_deg_all : ∀ x y, le x y → ∀ k, len y - len x < k → P x y k = 0 := by
    intro x y hxy k hk
    by_cases heq : x = y
    · subst heq; rw [hP_diag]; simp [show k ≠ 0 by omega]
    · exact hP_deg x y hxy heq k (by omega)
  refine ⟨?_, ?_, ?_⟩
  -- 1a. Uniqueness
  · intro P' hP'_diag hP'_zero hP'_deg hP'_kl
    have hmain : ∀ m : ℕ, ∀ x y : W, len y - len x = m → ∀ k, P' x y k = P x y k := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro x y hm k
        by_cases hle : le x y
        · by_cases heq : x = y
          · subst heq; rw [hP'_diag, hP_diag]
          · by_cases hk : len y - len x ≤ 2 * k
            · rw [hP'_deg x y hle heq k hk, hP_deg x y hle heq k hk]
            · have hk_lt : 2 * k < len y - len x := by omega
              have hrev_deg : len y - len x ≤ 2 * (len y - len x - k) := by omega
              have h1 := hP'_kl x y hle k (by omega)
              have h2 := hP_kl x y hle k (by omega)
              rw [hP'_deg x y hle heq _ hrev_deg] at h1
              rw [hP_deg x y hle heq _ hrev_deg] at h2
              have hmem : x ∈ Finset.univ.filter (fun z => le x z ∧ le z y) := by
                simp [hle_refl x, hle]
              rw [← Finset.add_sum_erase _ _ hmem] at h1 h2
              have hRxx : ∀ g : ℕ → ℤ, (∑ i ∈ Finset.range (k + 1), R x x i * g (k - i)) = g k := by
                intro g
                have := polyMul_one_left g k
                unfold polyMul at this
                rw [← this]
                exact Finset.sum_congr rfl (fun i _ => by rw [hR_diag])
              rw [hRxx (P' x y)] at h1
              rw [hRxx (P x y)] at h2
              have hrest : (∑ z ∈ (Finset.univ.filter (fun z => le x z ∧ le z y)).erase x,
                  ∑ i ∈ Finset.range (k + 1), R x z i * P' z y (k - i)) =
                ∑ z ∈ (Finset.univ.filter (fun z => le x z ∧ le z y)).erase x,
                  ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i) := by
                refine Finset.sum_congr rfl (fun z hz => ?_)
                have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
                have hxz : le x z := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2.1
                have hzy : le z y := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2.2
                have hlt1 : len x < len z := hlen_lt x z hxz hzx.symm
                have hle2 : len z ≤ len y := by
                  by_cases hzy_eq : z = y
                  · subst hzy_eq; exact le_rfl
                  · exact le_of_lt (hlen_lt z y hzy hzy_eq)
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [ih (len y - len z) (by omega) z y rfl (k - i)]
              rw [hrest] at h1
              omega
        · rw [hP'_zero x y hle, hP_zero x y hle]
    funext x y k
    exact hmain (len y - len x) x y rfl k
  -- 1b. Exact q = -1 recurrence
  · intro x y hxy
    dsimp only
    set d := len y - len x
    have hL : (∑ k ∈ Finset.range (d + 1), P x y (d - k) * (-1 : ℤ) ^ k) =
        (-1 : ℤ) ^ d * ∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k :=
      polyEval_rev_neg_one (P x y) d
    have hR : (∑ k ∈ Finset.range (d + 1), P x y (d - k) * (-1 : ℤ) ^ k) =
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
          (∑ k ∈ Finset.range (len z - len x + 1), R x z k * (-1 : ℤ) ^ k) *
          (∑ k ∈ Finset.range (len y - len z + 1), P z y k * (-1 : ℤ) ^ k) := by
      have h1 : (∑ k ∈ Finset.range (d + 1), P x y (d - k) * (-1 : ℤ) ^ k) =
          ∑ k ∈ Finset.range (d + 1),
            ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
              polyMul (R x z) (P z y) k * (-1 : ℤ) ^ k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hP_kl x y hxy k hkd, Finset.sum_mul]
        rfl
      rw [h1, sum_comm_int]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      have hxz : le x z := (Finset.mem_filter.mp hz).2.1
      have hzy : le z y := (Finset.mem_filter.mp hz).2.2
      have hlen1 : len x ≤ len z := by
        by_cases h : x = z
        · subst h; exact le_rfl
        · exact le_of_lt (hlen_lt x z hxz h)
      have hlen2 : len z ≤ len y := by
        by_cases h : z = y
        · subst h; exact le_rfl
        · exact le_of_lt (hlen_lt z y hzy h)
      exact polyEval_mul (R x z) (P z y) (df := len z - len x) (dg := len y - len z)
        (by omega) (hR_deg x z hxz) (hP_deg_all z y hzy) (-1)
    have hmem : x ∈ Finset.univ.filter (fun z => le x z ∧ le z y) := by
      simp [hle_refl x, hxy]
    rw [← Finset.add_sum_erase _ _ hmem] at hR
    have hRxx : (∑ k ∈ Finset.range (len x - len x + 1), R x x k * (-1 : ℤ) ^ k) = 1 := by
      simp [hR_diag]
    rw [hRxx, one_mul] at hR
    have herase : (Finset.univ.filter (fun z => le x z ∧ le z y)).erase x =
        Finset.univ.filter (fun z => le x z ∧ le z y ∧ z ≠ x) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [herase] at hR
    rw [hL] at hR
    rw [sub_mul, one_mul]
    have hR' : (-1 : ℤ) ^ d * (∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k) =
        (∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k) +
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y ∧ z ≠ x),
          (∑ k ∈ Finset.range (len z - len x + 1), R x z k * (-1 : ℤ) ^ k) *
          (∑ k ∈ Finset.range (len y - len z + 1), P z y k * (-1 : ℤ) ^ k) := hR
    change (-1 : ℤ) ^ d * (∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k) -
      (∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k) = _
    omega
  -- 1c. Parity congruence and nonnegative-coefficient criteria
  · intro x y hxy
    dsimp only
    set d := len y - len x
    set P1 := ∑ k ∈ Finset.range (d + 1), P x y k
    set Pm1 := ∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k
    have hpar : P1 - Pm1 =
        2 * ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : k % 2 ≠ 1 := by omega
        have hpow : (-1 : ℤ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; have : (-1 : ℤ) ^ 2 = 1 := rfl; rw [this, one_pow]
        simp [hmod, hpow]
      · have hmod : k % 2 = 1 := by omega
        have hpow : (-1 : ℤ) ^ k = -1 := by
          rw [hm, pow_succ, pow_mul]; have : (-1 : ℤ) ^ 2 = 1 := rfl; rw [this, one_pow, one_mul]
        simp [hmod, hpow]; omega
    refine ⟨hpar, ?_⟩
    intro hP0 hPnn
    have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
    have hP1_split : P1 = 1 + ∑ k ∈ (Finset.range (d + 1)).erase 0, P x y k := by
      show (∑ k ∈ Finset.range (d + 1), P x y k) = _
      rw [← Finset.add_sum_erase _ _ h0_mem, hP0]
    have hrest_nn : 0 ≤ ∑ k ∈ (Finset.range (d + 1)).erase 0, P x y k :=
      sum_nonneg_int _ _ (fun k _ => hPnn k)
    have h1_le : 1 ≤ P1 := by omega
    have hP1_eq1 : P1 = 1 ↔ ∀ k, 0 < k → P x y k = 0 := by
      constructor
      · intro h1 k hk
        by_cases hkd : k ≤ d
        · have hsum0 : (∑ j ∈ (Finset.range (d + 1)).erase 0, P x y j) = 0 := by omega
          have hk_mem : k ∈ (Finset.range (d + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          exact sum_eq_zero_of_nonneg_int _ _ (fun j _ => hPnn j) hsum0 k hk_mem
        · exact hP_deg_all x y hxy k (by omega)
      · intro hall
        rw [hP1_split]
        have h0 : (∑ k ∈ (Finset.range (d + 1)).erase 0, P x y k) = 0 :=
          Finset.sum_eq_zero (fun k hk => hall k (Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1))
        omega
    have hPm1_le : Pm1 ≤ P1 := by
      have hodd_nn : 0 ≤ ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k :=
        sum_nonneg_int _ _ (fun k _ => hPnn k)
      omega
    have hneg_le : -P1 ≤ Pm1 := by
      have hadd : 0 ≤ P1 + Pm1 := by
        show 0 ≤ (∑ k ∈ Finset.range (d + 1), P x y k) +
          ∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k
        rw [← Finset.sum_add_distrib]
        refine sum_nonneg_int _ _ (fun k _ => ?_)
        have hk_nn := hPnn k
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hpow : (-1 : ℤ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; have : (-1 : ℤ) ^ 2 = 1 := rfl; rw [this, one_pow]
          rw [hpow]; omega
        · have hpow : (-1 : ℤ) ^ k = -1 := by rw [hm, pow_succ, pow_mul]; have : (-1 : ℤ) ^ 2 = 1 := rfl; rw [this, one_pow, one_mul]
          rw [hpow]; omega
      omega
    have hPm1_eq : Pm1 = P1 ↔ ∀ k, k % 2 = 1 → P x y k = 0 := by
      constructor
      · intro heq k hk
        by_cases hkd : k ≤ d
        · have hsum0 : (∑ j ∈ (Finset.range (d + 1)).filter (fun j => j % 2 = 1), P x y j) = 0 := by
            omega
          have hk_mem : k ∈ (Finset.range (d + 1)).filter (fun j => j % 2 = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
          exact sum_eq_zero_of_nonneg_int _ _ (fun j _ => hPnn j) hsum0 k hk_mem
        · exact hP_deg_all x y hxy k (by omega)
      · intro hall
        have hsum0 : (∑ j ∈ (Finset.range (d + 1)).filter (fun j => j % 2 = 1), P x y j) = 0 :=
          Finset.sum_eq_zero (fun j hj => hall j (Finset.mem_filter.mp hj).2)
        omega
    exact ⟨h1_le, hP1_eq1, hneg_le, hPm1_le, hPm1_eq⟩

/-! ### Section 3: Symmetric group S_n: Coxeter length, adjacent swaps, rank-matrix Bruhat order -/

private def invLen {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

private def rankMat {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ w a)).card

private abbrev bruhat {n : ℕ} (x y : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, rankMat x i j ≤ rankMat y i j

private def adjSwap {n : ℕ} (k : ℕ) (hk : k + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩

private lemma adjSwap_mul_self {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    adjSwap k hk * adjSwap k hk = 1 := Equiv.swap_mul_self _ _

private lemma mul_adjSwap_mul_adjSwap {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n) :
    w * adjSwap k hk * adjSwap k hk = w := by
  rw [mul_assoc, adjSwap_mul_self, mul_one]

private lemma adjSwap_apply_k {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    adjSwap k hk ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Equiv.swap_apply_left _ _

private lemma adjSwap_apply_k1 {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    adjSwap k hk ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := Equiv.swap_apply_right _ _

private lemma adjSwap_apply_other {n : ℕ} (k : ℕ) (hk : k + 1 < n) (a : Fin n)
    (h1 : a.val ≠ k) (h2 : a.val ≠ k + 1) :
    adjSwap k hk a = a :=
  Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))

private lemma invLen_mul_adjSwap_lt {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hdesc : w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩) :
    invLen (w * adjSwap k hk) + 1 = invLen w := by
  unfold invLen
  set s := adjSwap k hk
  set pk : Fin n := ⟨k, by omega⟩
  set pk1 : Fin n := ⟨k + 1, hk⟩
  have hmem : (pk, pk1) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hdesc⟩
    change k < k + 1; omega
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_bij (fun p _ => (s p.1, s p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    have hp_ne : p ≠ (pk, pk1) := by
      intro h; subst h
      have : (w * s) pk1 < (w * s) pk := hp.2
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, pk, pk1,
        adjSwap_apply_k, adjSwap_apply_k1] at this
      exact lt_asymm hdesc this
    have hlt : s p.1 < s p.2 := by
      rcases p with ⟨a, b⟩
      have hab : a.val < b.val := hp.1
      by_cases ha1 : a.val = k
      · have ha : a = pk := Fin.ext ha1
        have hb1 : b.val ≠ k + 1 := fun h => hp_ne (Prod.ext ha (Fin.ext h))
        have hb0 : b.val ≠ k := by omega
        rw [ha, adjSwap_apply_k, adjSwap_apply_other k hk b hb0 hb1]
        change k + 1 < b.val; omega
      · by_cases ha2 : a.val = k + 1
        · have ha : a = pk1 := Fin.ext ha2
          have hb0 : b.val ≠ k := by omega
          have hb1 : b.val ≠ k + 1 := by omega
          rw [ha, adjSwap_apply_k1, adjSwap_apply_other k hk b hb0 hb1]
          change k < b.val; omega
        · rw [adjSwap_apply_other k hk a ha1 ha2]
          by_cases hb1 : b.val = k
          · rw [show b = pk from Fin.ext hb1, adjSwap_apply_k]
            change a.val < k + 1; omega
          · by_cases hb2 : b.val = k + 1
            · rw [show b = pk1 from Fin.ext hb2, adjSwap_apply_k1]
              change a.val < k; omega
            · rw [adjSwap_apply_other k hk b hb1 hb2]; exact hab
    have hne' : (s p.1, s p.2) ≠ (pk, pk1) := by
      intro h
      have h1 : s p.1 = pk := congrArg Prod.fst h
      have h2 : s p.2 = pk1 := congrArg Prod.snd h
      have hp1 : p.1 = pk1 := by
        have := congrArg s h1
        rw [show s (s p.1) = p.1 from Equiv.swap_apply_self _ _ _,
            show s pk = pk1 from adjSwap_apply_k k hk] at this
        exact this
      have hp2 : p.2 = pk := by
        have := congrArg s h2
        rw [show s (s p.2) = p.2 from Equiv.swap_apply_self _ _ _,
            show s pk1 = pk from adjSwap_apply_k1 k hk] at this
        exact this
      have : p.1.val < p.2.val := hp.1
      rw [hp1, hp2] at this; dsimp [pk, pk1] at this; omega
    exact ⟨hne', hlt, hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (s.injective (congrArg Prod.fst h)) (s.injective (congrArg Prod.snd h))
  · intro q hq
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hq
    refine ⟨(s q.1, s q.2), ?_, Prod.ext (Equiv.swap_apply_self _ _ _) (Equiv.swap_apply_self _ _ _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : s q.1 < s q.2 := by
      rcases q with ⟨a, b⟩
      have hab : a.val < b.val := hq.2.1
      by_cases ha1 : a.val = k
      · have ha : a = pk := Fin.ext ha1
        have hb1 : b.val ≠ k + 1 := fun h => hq.1 (Prod.ext ha (Fin.ext h))
        have hb0 : b.val ≠ k := by omega
        rw [ha, adjSwap_apply_k, adjSwap_apply_other k hk b hb0 hb1]
        change k + 1 < b.val; omega
      · by_cases ha2 : a.val = k + 1
        · have ha : a = pk1 := Fin.ext ha2
          have hb0 : b.val ≠ k := by omega
          have hb1 : b.val ≠ k + 1 := by omega
          rw [ha, adjSwap_apply_k1, adjSwap_apply_other k hk b hb0 hb1]
          change k < b.val; omega
        · rw [adjSwap_apply_other k hk a ha1 ha2]
          by_cases hb1 : b.val = k
          · rw [show b = pk from Fin.ext hb1, adjSwap_apply_k]
            change a.val < k + 1; omega
          · by_cases hb2 : b.val = k + 1
            · rw [show b = pk1 from Fin.ext hb2, adjSwap_apply_k1]
              change a.val < k; omega
            · rw [adjSwap_apply_other k hk b hb1 hb2]; exact hab
    have hval : (w * s) (s q.2) < (w * s) (s q.1) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, s]
      rw [show adjSwap k hk (adjSwap k hk q.2) = q.2 from Equiv.swap_apply_self _ _ _,
          show adjSwap k hk (adjSwap k hk q.1) = q.1 from Equiv.swap_apply_self _ _ _]
      exact hq.2.2
    exact ⟨hlt, hval⟩

private lemma invLen_mul_adjSwap_gt {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hasc : w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩) :
    invLen (w * adjSwap k hk) = invLen w + 1 := by
  have hdesc : (w * adjSwap k hk) ⟨k + 1, hk⟩ < (w * adjSwap k hk) ⟨k, by omega⟩ := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_apply_k, adjSwap_apply_k1]
    exact hasc
  have := invLen_mul_adjSwap_lt (w * adjSwap k hk) k hk hdesc
  rw [mul_adjSwap_mul_adjSwap] at this
  exact this.symm

private lemma invLen_one {n : ℕ} : invLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold invLen
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun p _ => ?_))
  simp only [Equiv.Perm.coe_one, id_eq, not_and, not_lt]
  intro h; exact le_of_lt h

private lemma exists_right_descent {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : w ≠ 1) :
    ∃ k : ℕ, ∃ hk : k + 1 < n, w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩ := by
  by_contra hno
  push Not at hno
  have hmono : ∀ a b : Fin n, a < b → w a < w b := by
    intro a b hab
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hab
    induction m generalizing a b with
    | zero =>
      have hlt : a.val + 1 < n := by omega
      have hb : b = ⟨a.val + 1, hlt⟩ := Fin.ext (by omega)
      rw [hb]
      exact lt_of_le_of_ne (hno a.val hlt) (fun h => by
        have := w.injective h
        have := congrArg Fin.val this; dsimp at this; omega)
    | succ m ih =>
      have hmid_lt : a.val + 1 < n := by omega
      let mid : Fin n := ⟨a.val + 1, hmid_lt⟩
      have h1 : w a < w mid := lt_of_le_of_ne (hno a.val hmid_lt) (fun h => by
        have := congrArg Fin.val (w.injective h); dsimp [mid] at this; omega)
      have h2 : w mid < w b := ih mid b (by change a.val + 1 < b.val; omega) (by dsimp [mid]; omega)
      exact lt_trans h1 h2
  have hge : ∀ i : ℕ, (hi : i < n) → i ≤ (w ⟨i, hi⟩).val := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hlt := hmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by change i < i + 1; omega)
      have := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  have hle : ∀ i : ℕ, (hi : i < n) → (w ⟨i, hi⟩).val ≤ i := by
    intro i hi
    by_contra hgt
    have hgt' : i < (w ⟨i, hi⟩).val := by omega
    have hge_all : ∀ j : ℕ, (hj : j < n) → i ≤ j → j + 1 ≤ (w ⟨j, hj⟩).val := by
      intro j hj hij
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction m with
      | zero =>
        have : (⟨i + 0, hj⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (Nat.add_zero i)
        rw [this]; omega
      | succ m ih =>
        have hlt := hmono ⟨i + m, by omega⟩ ⟨i + (m + 1), hj⟩ (by change i + m < i + (m + 1); omega)
        have := ih (by omega) (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
    have htop := hge_all (n - 1) (by omega) (by omega)
    have hlt_n := (w ⟨n - 1, by omega⟩).isLt
    omega
  apply hw
  apply Equiv.ext; intro i
  exact Fin.ext (le_antisymm (hle i.val i.isLt) (hge i.val i.isLt))

private lemma rankMat_mul_adjSwap_ne {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (i j : Fin n) (hi : i.val ≠ k) :
    rankMat (w * adjSwap k hk) i j = rankMat w i j := by
  unfold rankMat
  set s := adjSwap k hk
  refine Finset.card_bij (fun a _ => s a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨?_, ha.2⟩
    by_cases ha1 : a.val = k
    · rw [show a = ⟨k, by omega⟩ from Fin.ext ha1, adjSwap_apply_k]
      change k + 1 ≤ i.val; have : a.val ≤ i.val := ha.1; omega
    · by_cases ha2 : a.val = k + 1
      · rw [show a = ⟨k + 1, hk⟩ from Fin.ext ha2, adjSwap_apply_k1]
        change k ≤ i.val; have : a.val ≤ i.val := ha.1; omega
      · rw [adjSwap_apply_other k hk a ha1 ha2]; exact ha.1
  · intro a₁ _ a₂ _ h; exact s.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨s b, ?_, Equiv.swap_apply_self _ _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · by_cases hb1 : b.val = k
      · rw [show b = ⟨k, by omega⟩ from Fin.ext hb1, adjSwap_apply_k]
        change k + 1 ≤ i.val; have : b.val ≤ i.val := hb.1; omega
      · by_cases hb2 : b.val = k + 1
        · rw [show b = ⟨k + 1, hk⟩ from Fin.ext hb2, adjSwap_apply_k1]
          change k ≤ i.val; have : b.val ≤ i.val := hb.1; omega
        · rw [adjSwap_apply_other k hk b hb1 hb2]; exact hb.1
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, s]
      rw [show adjSwap k hk (adjSwap k hk b) = b from Equiv.swap_apply_self _ _ _]
      exact hb.2

private lemma rankMat_succ_row {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n) (j : Fin n) :
    rankMat w ⟨k + 1, hk⟩ j = rankMat w ⟨k, by omega⟩ j + if j ≤ w ⟨k + 1, hk⟩ then 1 else 0 := by
  unfold rankMat
  set pk1 : Fin n := ⟨k + 1, hk⟩
  by_cases hj : j ≤ w pk1
  · simp only [if_pos hj]
    have hmem : pk1 ∈ Finset.univ.filter (fun a : Fin n => a ≤ pk1 ∧ j ≤ w a) := by
      simp [pk1, hj]
    rw [← Finset.card_erase_add_one hmem]
    apply congrArg (· + 1)
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.le_def,
      Fin.ext_iff, pk1]
    constructor
    · intro ⟨hne, hle, hw⟩; exact ⟨by omega, hw⟩
    · intro ⟨hle, hw⟩; exact ⟨by omega, by omega, hw⟩
  · simp only [if_neg hj, add_zero]
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, pk1]
    constructor
    · intro ⟨hle, hw⟩
      have hne : a.val ≠ k + 1 := fun h => hj (by rw [show pk1 = a from Fin.ext h.symm]; exact hw)
      exact ⟨by omega, hw⟩
    · intro ⟨hle, hw⟩; exact ⟨by omega, hw⟩

private lemma rankMat_mul_adjSwap_at_k {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (j : Fin n) :
    rankMat (w * adjSwap k hk) ⟨k, by omega⟩ j + (if j ≤ w ⟨k, by omega⟩ then 1 else 0) =
      rankMat w ⟨k, by omega⟩ j + (if j ≤ w ⟨k + 1, hk⟩ then 1 else 0) := by
  unfold rankMat
  set pk : Fin n := ⟨k, by omega⟩
  set pk1 : Fin n := ⟨k + 1, hk⟩
  set s := adjSwap k hk
  have hlt_eq : Finset.univ.filter (fun a : Fin n => a < pk ∧ j ≤ (w * s) a) =
      Finset.univ.filter (fun a : Fin n => a < pk ∧ j ≤ w a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, pk]
    constructor
    · intro ⟨ha, hw⟩
      refine ⟨ha, ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, s] at hw
      rw [adjSwap_apply_other k hk a (by omega) (by omega)] at hw
      exact hw
    · intro ⟨ha, hw⟩
      refine ⟨ha, ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, s]
      rw [adjSwap_apply_other k hk a (by omega) (by omega)]
      exact hw
  have hsplit : ∀ u : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun a : Fin n => a ≤ pk ∧ j ≤ u a)).card =
        (Finset.univ.filter (fun a : Fin n => a < pk ∧ j ≤ u a)).card +
        (if j ≤ u pk then 1 else 0) := by
    intro u
    by_cases hj : j ≤ u pk
    · simp only [if_pos hj]
      have hmem : pk ∈ Finset.univ.filter (fun a : Fin n => a ≤ pk ∧ j ≤ u a) := by simp [hj]
      rw [← Finset.card_erase_add_one hmem]
      apply congrArg (· + 1); apply congrArg Finset.card; ext a
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.le_def, Fin.lt_def, Fin.ext_iff]
      constructor
      · intro ⟨hne, hle, hw⟩; exact ⟨by omega, hw⟩
      · intro ⟨hlt, hw⟩; exact ⟨by omega, by omega, hw⟩
    · simp only [if_neg hj, add_zero]
      apply congrArg Finset.card; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
      constructor
      · intro ⟨hle, hw⟩
        have hne : a ≠ pk := fun h => hj (by rw [← h]; exact hw)
        exact ⟨by have := Fin.ext_iff.not.mp hne; omega, hw⟩
      · intro ⟨hlt, hw⟩; exact ⟨by omega, hw⟩
  rw [hsplit (w * s), hsplit w, hlt_eq]
  have hws_k : (w * s) pk = w pk1 := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, pk, pk1, adjSwap_apply_k]
  rw [hws_k]
  omega

private lemma bruhat_mul_adjSwap_lt {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hdesc : w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩) :
    bruhat (w * adjSwap k hk) w := by
  intro i j
  by_cases hi : i.val = k
  · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi
    rw [hi']
    have h := rankMat_mul_adjSwap_at_k w k hk j
    by_cases h1 : j ≤ w ⟨k, by omega⟩ <;> by_cases h2 : j ≤ w ⟨k + 1, hk⟩
    · simp only [if_pos h1, if_pos h2] at h; omega
    · simp only [if_pos h1, if_neg h2] at h; omega
    · exact absurd (le_trans h2 (le_of_lt hdesc)) h1
    · simp only [if_neg h1, if_neg h2] at h; omega
  · rw [rankMat_mul_adjSwap_ne w k hk i j hi]

private lemma bruhat_lifting_gt {n : ℕ} (x y : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩) (hx : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩) :
    bruhat x y ↔ bruhat x (y * adjSwap k hk) := by
  constructor
  · intro hxy i j
    by_cases hi : i.val = k
    · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi
      rw [hi']
      have h1 := rankMat_mul_adjSwap_at_k y k hk j
      have hle_k : rankMat x ⟨k, by omega⟩ j ≤ rankMat y ⟨k, by omega⟩ j := hxy ⟨k, by omega⟩ j
      by_cases hj1 : j ≤ y ⟨k, by omega⟩
      · by_cases hj2 : j ≤ y ⟨k + 1, hk⟩
        · simp only [if_pos hj1, if_pos hj2] at h1; omega
        · simp only [if_pos hj1, if_neg hj2] at h1
          -- Show rankMat x k j < rankMat y k j
          by_contra hnot
          have heq : rankMat x ⟨k, by omega⟩ j = rankMat y ⟨k, by omega⟩ j := by omega
          have hsucc_x := rankMat_succ_row x k hk j
          have hsucc_y := rankMat_succ_row y k hk j
          have hle_k1 := hxy ⟨k + 1, hk⟩ j
          simp only [if_neg hj2, add_zero] at hsucc_y
          have hxk1_lt : ¬ j ≤ x ⟨k + 1, hk⟩ := by
            intro h; simp only [if_pos h] at hsucc_x; omega
          have hxk_lt : ¬ j ≤ x ⟨k, by omega⟩ := fun h => hxk1_lt (le_trans h (le_of_lt hx))
          by_cases hk0 : k = 0
          · -- k = 0: rankMat x 0 j = if j ≤ x 0 then 1 else 0 = 0, while rankMat y 0 j = 1
            have hrx0 : rankMat x ⟨k, by omega⟩ j = 0 := by
              unfold rankMat
              refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a _ => ?_))
              simp only [not_and, Fin.le_def]
              intro ha
              have ha0 : a = ⟨k, by omega⟩ := Fin.ext (by omega)
              rw [ha0]; exact hxk_lt
            have hry0 : 1 ≤ rankMat y ⟨k, by omega⟩ j := by
              unfold rankMat
              exact Finset.card_pos.mpr ⟨⟨k, by omega⟩, by simp [hj1]⟩
            omega
          · have hkm1_lt : k - 1 + 1 < n := by omega
            have hpred_x := rankMat_succ_row x (k - 1) hkm1_lt j
            have hpred_y := rankMat_succ_row y (k - 1) hkm1_lt j
            have hle_km1 := hxy ⟨k - 1, by omega⟩ j
            have hidx : (⟨k - 1 + 1, hkm1_lt⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at hpred_x hpred_y
            simp only [if_neg hxk_lt, add_zero] at hpred_x
            simp only [if_pos hj1] at hpred_y
            omega
      · simp only [if_neg hj1] at h1
        have hj2 : ¬ j ≤ y ⟨k + 1, hk⟩ := fun h => hj1 (le_trans h (le_of_lt hy))
        simp only [if_neg hj2] at h1
        omega
    · rw [rankMat_mul_adjSwap_ne y k hk i j hi]; exact hxy i j
  · intro h i j
    exact le_trans (h i j) (bruhat_mul_adjSwap_lt y k hk hy i j)

private lemma bruhat_lifting_lt {n : ℕ} (x y : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩) (hx : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩) :
    bruhat x y ↔ bruhat (x * adjSwap k hk) (y * adjSwap k hk) := by
  constructor
  · intro hxy i j
    by_cases hi : i.val = k
    · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi
      rw [hi']
      have h1 := rankMat_mul_adjSwap_at_k x k hk j
      have h2 := rankMat_mul_adjSwap_at_k y k hk j
      have hle_k := hxy ⟨k, by omega⟩ j
      by_cases hjy1 : j ≤ y ⟨k, by omega⟩
      · by_cases hjy2 : j ≤ y ⟨k + 1, hk⟩
        · -- y stays same, x can only decrease or stay same
          simp only [if_pos hjy1, if_pos hjy2] at h2
          by_cases hjx1 : j ≤ x ⟨k, by omega⟩ <;> by_cases hjx2 : j ≤ x ⟨k + 1, hk⟩
          · simp only [if_pos hjx1, if_pos hjx2] at h1; omega
          · simp only [if_pos hjx1, if_neg hjx2] at h1; omega
          · exact absurd (le_trans hjx2 (le_of_lt hx)) hjx1
          · simp only [if_neg hjx1, if_neg hjx2] at h1; omega
        · -- y drops by 1
          simp only [if_pos hjy1, if_neg hjy2] at h2
          by_cases hjx1 : j ≤ x ⟨k, by omega⟩
          · by_cases hjx2 : j ≤ x ⟨k + 1, hk⟩
            · -- x stays same, y drops by 1 -> show rankMat x k j < rankMat y k j using k+1
              simp only [if_pos hjx1, if_pos hjx2] at h1
              have hsucc_x := rankMat_succ_row x k hk j
              have hsucc_y := rankMat_succ_row y k hk j
              have hle_k1 := hxy ⟨k + 1, hk⟩ j
              simp only [if_pos hjx2] at hsucc_x
              simp only [if_neg hjy2, add_zero] at hsucc_y
              omega
            · -- both drop by 1
              simp only [if_pos hjx1, if_neg hjx2] at h1; omega
          · have hjx2 : ¬ j ≤ x ⟨k + 1, hk⟩ := fun h => hjx1 (le_trans h (le_of_lt hx))
            simp only [if_neg hjx1, if_neg hjx2] at h1
            -- x stays same, y drops by 1 -> show rankMat x k j < rankMat y k j using k-1
            by_cases hk0 : k = 0
            · have hrx0 : rankMat x ⟨k, by omega⟩ j = 0 := by
                unfold rankMat
                refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a _ => ?_))
                simp only [not_and, Fin.le_def]; intro ha
                rw [show a = ⟨k, by omega⟩ from Fin.ext (by omega)]; exact hjx1
              have hry0 : 1 ≤ rankMat y ⟨k, by omega⟩ j := by
                unfold rankMat
                exact Finset.card_pos.mpr ⟨⟨k, by omega⟩, by simp [hjy1]⟩
              omega
            · have hkm1_lt : k - 1 + 1 < n := by omega
              have hpred_x := rankMat_succ_row x (k - 1) hkm1_lt j
              have hpred_y := rankMat_succ_row y (k - 1) hkm1_lt j
              have hle_km1 := hxy ⟨k - 1, by omega⟩ j
              have hidx : (⟨k - 1 + 1, hkm1_lt⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at hpred_x hpred_y
              simp only [if_neg hjx1, add_zero] at hpred_x
              simp only [if_pos hjy1] at hpred_y
              omega
      · have hjy2 : ¬ j ≤ y ⟨k + 1, hk⟩ := fun h => hjy1 (le_trans h (le_of_lt hy))
        simp only [if_neg hjy1, if_neg hjy2] at h2
        by_cases hjx1 : j ≤ x ⟨k, by omega⟩ <;> by_cases hjx2 : j ≤ x ⟨k + 1, hk⟩
        · simp only [if_pos hjx1, if_pos hjx2] at h1; omega
        · simp only [if_pos hjx1, if_neg hjx2] at h1; omega
        · exact absurd (le_trans hjx2 (le_of_lt hx)) hjx1
        · simp only [if_neg hjx1, if_neg hjx2] at h1; omega
    · rw [rankMat_mul_adjSwap_ne x k hk i j hi, rankMat_mul_adjSwap_ne y k hk i j hi]
      exact hxy i j
  · intro hxsys i j
    by_cases hi : i.val = k
    · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi
      rw [hi']
      have h1 := rankMat_mul_adjSwap_at_k x k hk j
      have h2 := rankMat_mul_adjSwap_at_k y k hk j
      have hle_k := hxsys ⟨k, by omega⟩ j
      by_cases hjx1 : j ≤ x ⟨k, by omega⟩
      · by_cases hjx2 : j ≤ x ⟨k + 1, hk⟩
        · -- x didn't drop
          simp only [if_pos hjx1, if_pos hjx2] at h1
          by_cases hjy1 : j ≤ y ⟨k, by omega⟩ <;> by_cases hjy2 : j ≤ y ⟨k + 1, hk⟩
          · simp only [if_pos hjy1, if_pos hjy2] at h2; omega
          · simp only [if_pos hjy1, if_neg hjy2] at h2; omega
          · exact absurd (le_trans hjy2 (le_of_lt hy)) hjy1
          · simp only [if_neg hjy1, if_neg hjy2] at h2; omega
        · -- x dropped by 1, so rankMat x k j = rankMat (xs) k j + 1
          simp only [if_pos hjx1, if_neg hjx2] at h1
          by_cases hjy1 : j ≤ y ⟨k, by omega⟩
          · by_cases hjy2 : j ≤ y ⟨k + 1, hk⟩
            · -- y didn't drop, need rankMat (xs) k j < rankMat (ys) k j via k+1
              simp only [if_pos hjy1, if_pos hjy2] at h2
              by_cases hk0 : k = 0
              · have hrx0 : rankMat (x * adjSwap k hk) ⟨k, by omega⟩ j = 0 := by
                  unfold rankMat
                  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a _ => ?_))
                  simp only [not_and]; intro ha
                  have ha0 : a = ⟨k, by omega⟩ := Fin.ext (by have : a.val ≤ k := ha; omega)
                  rw [ha0]; simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_apply_k]; exact hjx2
                have hry0 : 1 ≤ rankMat (y * adjSwap k hk) ⟨k, by omega⟩ j := by
                  unfold rankMat
                  refine Finset.card_pos.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
                  simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_apply_k]; exact hjy2
                omega
              · have hkm1_lt : k - 1 + 1 < n := by omega
                have hle_km1 := hxsys ⟨k - 1, by omega⟩ j
                have hpred_xs := rankMat_succ_row (x * adjSwap k hk) (k - 1) hkm1_lt j
                have hpred_ys := rankMat_succ_row (y * adjSwap k hk) (k - 1) hkm1_lt j
                have hidx : (⟨k - 1 + 1, hkm1_lt⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx] at hpred_xs hpred_ys
                have hxs_k : (x * adjSwap k hk) ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ := by
                  simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_apply_k]
                have hys_k : (y * adjSwap k hk) ⟨k, by omega⟩ = y ⟨k + 1, hk⟩ := by
                  simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_apply_k]
                rw [hxs_k] at hpred_xs; rw [hys_k] at hpred_ys
                simp only [if_neg hjx2, add_zero] at hpred_xs
                simp only [if_pos hjy2] at hpred_ys
                omega
            · simp only [if_pos hjy1, if_neg hjy2] at h2; omega
          · have hjy2 : ¬ j ≤ y ⟨k + 1, hk⟩ := fun h => hjy1 (le_trans h (le_of_lt hy))
            simp only [if_neg hjy1, if_neg hjy2] at h2
            -- x dropped by 1, y didn't, j > y(k) and x(k+1) < j ≤ x(k) -> use k-1!
            by_cases hk0 : k = 0
            · exfalso
              have hle_k1 := hxsys ⟨k + 1, hk⟩ j
              have hx1 := rankMat_mul_adjSwap_ne x k hk ⟨k + 1, hk⟩ j (by dsimp; omega)
              have hy1 := rankMat_mul_adjSwap_ne y k hk ⟨k + 1, hk⟩ j (by dsimp; omega)
              have hle_k1_xy : rankMat x ⟨k + 1, hk⟩ j ≤ rankMat y ⟨k + 1, hk⟩ j := by omega
              have hrx1 : 1 ≤ rankMat x ⟨k + 1, hk⟩ j := by
                unfold rankMat
                exact Finset.card_pos.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k ≤ k + 1; omega, hjx1⟩⟩
              have hry1 : rankMat y ⟨k + 1, hk⟩ j = 0 := by
                unfold rankMat
                refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a _ => ?_))
                simp only [not_and, Fin.le_def]; intro ha
                have ha' : a.val ≤ k + 1 := ha; have : a.val = 0 ∨ a.val = 1 := by omega
                rcases this with h0 | h1'
                · rw [show a = ⟨k, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hjy1
                · rw [show a = ⟨k + 1, hk⟩ from Fin.ext (by dsimp; omega)]; exact hjy2
              omega
            · have hkm1_lt : k - 1 + 1 < n := by omega
              have hle_km1 := hxsys ⟨k - 1, by omega⟩ j
              have hx1 := rankMat_mul_adjSwap_ne x k hk ⟨k - 1, by omega⟩ j (by dsimp; omega)
              have hy1 := rankMat_mul_adjSwap_ne y k hk ⟨k - 1, by omega⟩ j (by dsimp; omega)
              have hle_km1_xy : rankMat x ⟨k - 1, by omega⟩ j ≤ rankMat y ⟨k - 1, by omega⟩ j := by
                omega
              have hpred_x := rankMat_succ_row x (k - 1) hkm1_lt j
              have hpred_y := rankMat_succ_row y (k - 1) hkm1_lt j
              have hidx : (⟨k - 1 + 1, hkm1_lt⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at hpred_x hpred_y
              simp only [if_pos hjx1] at hpred_x
              simp only [if_neg hjy1, add_zero] at hpred_y
              -- Wait: rankMat x k j = rankMat x (k-1) j + 1 and rankMat y k j = rankMat y (k-1) j.
              -- Actually we want rankMat x k j ≤ rankMat y k j, wait: if rankMat x (k-1) j = rankMat y (k-1) j
              -- then rankMat x k j = rankMat y k j + 1, which would give rankMat (xs) k j = rankMat (ys) k j!
              -- Wait: check rankMat x (k+1) j ≤ rankMat y (k+1) j!
              have hle_k1 := hxsys ⟨k + 1, hk⟩ j
              have hx2 := rankMat_mul_adjSwap_ne x k hk ⟨k + 1, hk⟩ j (by dsimp; omega)
              have hy2 := rankMat_mul_adjSwap_ne y k hk ⟨k + 1, hk⟩ j (by dsimp; omega)
              have hsx := rankMat_succ_row x k hk j
              have hsy := rankMat_succ_row y k hk j
              simp only [if_neg hjx2, add_zero] at hsx
              simp only [if_neg hjy2, add_zero] at hsy
              omega
      · have hjx2 : ¬ j ≤ x ⟨k + 1, hk⟩ := fun h => hjx1 (le_trans h (le_of_lt hx))
        simp only [if_neg hjx1, if_neg hjx2] at h1
        by_cases hjy1 : j ≤ y ⟨k, by omega⟩ <;> by_cases hjy2 : j ≤ y ⟨k + 1, hk⟩
        · simp only [if_pos hjy1, if_pos hjy2] at h2; omega
        · simp only [if_pos hjy1, if_neg hjy2] at h2; omega
        · exact absurd (le_trans hjy2 (le_of_lt hy)) hjy1
        · simp only [if_neg hjy1, if_neg hjy2] at h2; omega
    · rw [← rankMat_mul_adjSwap_ne x k hk i j hi, ← rankMat_mul_adjSwap_ne y k hk i j hi]
      exact hxsys i j

private lemma bruhat_refl {n : ℕ} (x : Equiv.Perm (Fin n)) : bruhat x x :=
  fun _ _ => le_rfl

private lemma bruhat_trans {n : ℕ} {x y z : Equiv.Perm (Fin n)}
    (hxy : bruhat x y) (hyz : bruhat y z) : bruhat x z :=
  fun i j => le_trans (hxy i j) (hyz i j)

private lemma bruhat_one_le {n : ℕ} (y : Equiv.Perm (Fin n)) : bruhat 1 y := by
  intro i j
  unfold rankMat
  by_cases hij : j.val ≤ i.val
  · have hcard1 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ (1 : Equiv.Perm (Fin n)) a)).card =
        i.val + 1 - j.val := by
      have heq : Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ (1 : Equiv.Perm (Fin n)) a) =
          (Finset.range (i.val + 1 - j.val)).attach.image (fun a => ⟨j.val + a.1, by
            have := Finset.mem_range.mp a.2; omega⟩) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Finset.mem_attach, Equiv.Perm.coe_one, id_eq]
        constructor
        · intro ⟨h1, h2⟩
          have h1' : a.val ≤ i.val := h1
          have h2' : j.val ≤ a.val := h2
          exact ⟨⟨a.val - j.val, Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨⟨v, hv⟩, hEq⟩
          subst hEq
          have hv' := Finset.mem_range.mp hv
          exact ⟨by change j.val + v ≤ i.val; omega, by change j.val ≤ j.val + v; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)),
        Finset.card_attach, Finset.card_range]
    rw [hcard1]
    have hsplit : (Finset.univ.filter (fun a : Fin n => a ≤ i)).card =
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ y a)).card +
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a < j)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ha
          rcases le_or_gt j (y a) with h | h
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, h⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact not_lt_of_ge h1.2 h2.2
    have hc1 : (Finset.univ.filter (fun a : Fin n => a ≤ i)).card = i.val + 1 := by
      have heq : Finset.univ.filter (fun a : Fin n => a ≤ i) =
          (Finset.range (i.val + 1)).attach.image (fun a => ⟨a.1, by
            have := Finset.mem_range.mp a.2; omega⟩) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Fin.le_def]
        constructor
        · intro h; exact ⟨⟨a.val, Finset.mem_range.mpr (by omega)⟩, Fin.ext rfl⟩
        · rintro ⟨⟨v, hv⟩, hEq⟩; subst hEq; have := Finset.mem_range.mp hv; change v ≤ i.val; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hc2 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a < j)).card ≤ j.val := by
      have hsub : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a < j)).image (fun a => (y a).val) ⊆
          Finset.range j.val := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.2
      have hinj : Set.InjOn (fun a : Fin n => (y a).val)
          (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a < j)) :=
        fun a _ b _ h => y.injective (Fin.ext h)
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
    omega
  · have hcard0 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ (1 : Equiv.Perm (Fin n)) a)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a _ => ?_))
      simp only [Equiv.Perm.coe_one, id_eq, not_and, Fin.le_def]; omega
    rw [hcard0]; exact Nat.zero_le _

private lemma bruhat_le_one_iff {n : ℕ} (x : Equiv.Perm (Fin n)) : bruhat x 1 ↔ x = 1 := by
  constructor
  · intro hx1
    by_contra hne
    obtain ⟨k, hk, hdesc⟩ := exists_right_descent x hne
    -- Since x ≤ 1, at (k, x(k)): rankMat x k (x k) ≤ rankMat 1 k (x k)
    -- Better: use rankMat x i j ≤ rankMat 1 i j at i = k, j = x k?
    -- Actually, induct or show x i ≤ i for all i!
    have hle : ∀ i : Fin n, x i ≤ i := by
      intro i
      by_contra hgt
      have hgt' : i < x i := not_le.mp hgt
      have hcard_x : 1 ≤ rankMat x i (x i) := by
        unfold rankMat; exact Finset.card_pos.mpr ⟨i, by simp⟩
      have hcard_1 : rankMat (1 : Equiv.Perm (Fin n)) i (x i) = 0 := by
        unfold rankMat
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun a _ => ?_))
        simp only [Equiv.Perm.coe_one, id_eq, not_and, Fin.le_def]
        have : i.val < (x i).val := hgt'
        omega
      have := hx1 i (x i)
      omega
    have hsum : ∀ i : Fin n, x i = i := by
      intro i
      by_contra hne_i
      have hlt_i : (x i).val < i.val := lt_of_le_of_ne (hle i) (fun h => hne_i (Fin.ext h))
      have hsum_eq : (∑ a : Fin n, (x a).val) = ∑ a : Fin n, a.val := by
        refine Finset.sum_bij (fun a _ => x a) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => x.injective h)
          (fun b _ => ⟨x.symm b, Finset.mem_univ _, Equiv.apply_symm_apply x b⟩)
          (fun _ _ => rfl)
      have hsum_lt : (∑ a : Fin n, (x a).val) < ∑ a : Fin n, a.val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun a : Fin n => a.val) (Finset.mem_univ i)]
        have hrest : (∑ a ∈ Finset.univ.erase i, (x a).val) ≤ ∑ a ∈ Finset.univ.erase i, a.val := by
          clear hsum_eq hlt_i hne_i hdesc hk k hne hx1
          induction (Finset.univ.erase i) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact Nat.add_le_add (hle a) ih
        omega
      omega
    exact hne (Equiv.ext hsum)
  · intro h; subst h; exact bruhat_refl 1

private lemma bruhat_len_lt {n : ℕ} :
    ∀ m : ℕ, ∀ x y : Equiv.Perm (Fin n), invLen y = m → bruhat x y → x ≠ y → invLen x < invLen y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y hy hxy hne
    by_cases hy1 : y = 1
    · subst hy1; exact absurd ((bruhat_le_one_iff x).mp hxy) hne
    · obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = invLen y := invLen_mul_adjSwap_lt y k hk hdesc_y
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · have hxs_ys : bruhat (x * s) (y * s) := (bruhat_lifting_lt x y k hk hdesc_y hdesc_x).mp hxy
        have hne_s : x * s ≠ y * s := fun h => hne (by
          have := congrArg (· * s) h; simpa [s, mul_adjSwap_mul_adjSwap] using this)
        have hlen_xs : invLen (x * s) + 1 = invLen x := invLen_mul_adjSwap_lt x k hk hdesc_x
        have hlt := ih (invLen (y * s)) (by omega) (x * s) (y * s) rfl hxs_ys hne_s
        omega
      · have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hx_ys : bruhat x (y * s) := (bruhat_lifting_gt x y k hk hdesc_y hasc_x).mp hxy
        by_cases hx_eq : x = y * s
        · subst hx_eq; omega
        · have hlt := ih (invLen (y * s)) (by omega) x (y * s) rfl hx_ys hx_eq
          omega

private lemma bruhat_len_le {n : ℕ} {x y : Equiv.Perm (Fin n)} (hxy : bruhat x y) :
    invLen x ≤ invLen y := by
  by_cases h : x = y
  · subst h; exact le_rfl
  · exact le_of_lt (bruhat_len_lt (invLen y) x y rfl hxy h)

private def w0Perm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

private lemma bruhat_le_w0 {n : ℕ} (x : Equiv.Perm (Fin n)) : bruhat x (w0Perm n) := by
  intro i j
  unfold rankMat
  have h1 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).card ≤ i.val + 1 := by
    have hsub : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).image (fun a => a.val) ⊆
        Finset.range (i.val + 1) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2.1)
    rw [← Finset.card_image_of_injOn (fun a _ b _ h => Fin.ext h)]
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  have h2 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).card ≤ n - j.val := by
    have hsub : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).image (fun a => (x a).val - j.val) ⊆
        Finset.range (n - j.val) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      have hlt := (x a).isLt
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun a : Fin n => (x a).val - j.val)
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)) := by
      intro a ha b hb h
      have hja : j.val ≤ (x a).val := (Finset.mem_filter.mp ha).2.2
      have hjb : j.val ≤ (x b).val := (Finset.mem_filter.mp hb).2.2
      dsimp only at h; exact x.injective (Fin.ext (by omega))
    rw [← Finset.card_image_of_injOn hinj]
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  have hw0 : (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ w0Perm n a)).card =
      min (i.val + 1) (n - j.val) := by
    have heq : Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ w0Perm n a) =
        (Finset.range (min (i.val + 1) (n - j.val))).attach.image (fun a => ⟨a.1, by
          have := Finset.mem_range.mp a.2; omega⟩) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.le_def, w0Perm, Equiv.coe_fn_mk]
      constructor
      · intro ⟨h1', h2'⟩
        exact ⟨⟨a.val, Finset.mem_range.mpr (by omega)⟩, Fin.ext rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩
        have := Finset.mem_range.mp hv; dsimp; omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  rw [hw0]
  exact le_min h1 h2

/-! ### Section 4: Hecke operators L_k and constructive Kazhdan-Lusztig R-polynomials on S_n -/

private def L_op {n : ℕ} (k : ℕ) (hk : k + 1 < n) (f : Equiv.Perm (Fin n) → ℕ → ℤ)
    (x : Equiv.Perm (Fin n)) (d : ℕ) : ℤ :=
  if x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ then
    f (x * adjSwap k hk) d
  else
    mulQ (f (x * adjSwap k hk)) d + mulQ (f x) d - f x d

private lemma L_op_comm {n : ℕ} (k₁ k₂ : ℕ) (hk₁ : k₁ + 1 < n) (hk₂ : k₂ + 1 < n)
    (hdisj : k₁ + 1 < k₂) (f : Equiv.Perm (Fin n) → ℕ → ℤ) :
    L_op k₁ hk₁ (L_op k₂ hk₂ f) = L_op k₂ hk₂ (L_op k₁ hk₁ f) := by
  funext x d
  have hcomm : adjSwap k₁ hk₁ * adjSwap k₂ hk₂ = adjSwap k₂ hk₂ * adjSwap k₁ hk₁ := by
    apply Equiv.ext; intro a
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : a.val = k₁
    · rw [show a = ⟨k₁, by omega⟩ from Fin.ext h1, adjSwap_apply_k,
        adjSwap_apply_other k₂ hk₂ ⟨k₁, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        adjSwap_apply_other k₂ hk₂ ⟨k₁ + 1, hk₁⟩ (by dsimp; omega) (by dsimp; omega),
        adjSwap_apply_k]
    · by_cases h2 : a.val = k₁ + 1
      · rw [show a = ⟨k₁ + 1, hk₁⟩ from Fin.ext h2, adjSwap_apply_k1,
          adjSwap_apply_other k₂ hk₂ ⟨k₁ + 1, hk₁⟩ (by dsimp; omega) (by dsimp; omega),
          adjSwap_apply_other k₂ hk₂ ⟨k₁, by omega⟩ (by dsimp; omega) (by dsimp; omega),
          adjSwap_apply_k1]
      · by_cases h3 : a.val = k₂
        · rw [show a = ⟨k₂, by omega⟩ from Fin.ext h3, adjSwap_apply_k,
            adjSwap_apply_other k₁ hk₁ ⟨k₂, by omega⟩ (by dsimp; omega) (by dsimp; omega),
            adjSwap_apply_other k₁ hk₁ ⟨k₂ + 1, hk₂⟩ (by dsimp; omega) (by dsimp; omega),
            adjSwap_apply_k]
        · by_cases h4 : a.val = k₂ + 1
          · rw [show a = ⟨k₂ + 1, hk₂⟩ from Fin.ext h4, adjSwap_apply_k1,
              adjSwap_apply_other k₁ hk₁ ⟨k₂ + 1, hk₂⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_other k₁ hk₁ ⟨k₂, by omega⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_k1]
          · rw [adjSwap_apply_other k₁ hk₁ a h1 h2, adjSwap_apply_other k₂ hk₂ a h3 h4,
              adjSwap_apply_other k₁ hk₁ a h1 h2]
  have hxs1_2 : (x * adjSwap k₁ hk₁) ⟨k₂, by omega⟩ = x ⟨k₂, by omega⟩ ∧
      (x * adjSwap k₁ hk₁) ⟨k₂ + 1, hk₂⟩ = x ⟨k₂ + 1, hk₂⟩ := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact ⟨by rw [adjSwap_apply_other k₁ hk₁ _ (by dsimp; omega) (by dsimp; omega)],
           by rw [adjSwap_apply_other k₁ hk₁ _ (by dsimp; omega) (by dsimp; omega)]⟩
  have hxs2_1 : (x * adjSwap k₂ hk₂) ⟨k₁, by omega⟩ = x ⟨k₁, by omega⟩ ∧
      (x * adjSwap k₂ hk₂) ⟨k₁ + 1, hk₁⟩ = x ⟨k₁ + 1, hk₁⟩ := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact ⟨by rw [adjSwap_apply_other k₂ hk₂ _ (by dsimp; omega) (by dsimp; omega)],
           by rw [adjSwap_apply_other k₂ hk₂ _ (by dsimp; omega) (by dsimp; omega)]⟩
  have hmul : x * adjSwap k₁ hk₁ * adjSwap k₂ hk₂ = x * adjSwap k₂ hk₂ * adjSwap k₁ hk₁ := by rw [mul_assoc, hcomm, ← mul_assoc]
  unfold L_op
  change (if x ⟨k₁ + 1, hk₁⟩ < x ⟨k₁, by omega⟩ then _ else _) =
    (if x ⟨k₂ + 1, hk₂⟩ < x ⟨k₂, by omega⟩ then _ else _)
  by_cases c1 : x ⟨k₁ + 1, hk₁⟩ < x ⟨k₁, by omega⟩ <;>
  by_cases c2 : x ⟨k₂ + 1, hk₂⟩ < x ⟨k₂, by omega⟩
  · simp only [if_pos c1, if_pos c2, hxs1_2.1, hxs1_2.2, hxs2_1.1, hxs2_1.2, hmul]
  · simp only [if_pos c1, if_neg c2, hxs1_2.1, hxs1_2.2, hxs2_1.1, hxs2_1.2, hmul]
  · simp only [if_neg c1, if_pos c2, hxs1_2.1, hxs1_2.2, hxs2_1.1, hxs2_1.2, hmul]
  · simp only [if_neg c1, if_neg c2, hxs1_2.1, hxs1_2.2, hxs2_1.1, hxs2_1.2, hmul, mulQ]
    cases d with
    | zero => simp
    | succ d =>
      cases d with
      | zero => simp; omega
      | succ d => simp; omega

private lemma L_op_braid {n : ℕ} (k : ℕ) (hk : k + 2 < n) (f : Equiv.Perm (Fin n) → ℕ → ℤ) :
    L_op k (by omega) (L_op (k + 1) hk (L_op k (by omega) f)) =
      L_op (k + 1) hk (L_op k (by omega) (L_op (k + 1) hk f)) := by
  funext x d
  have hk1 : k + 1 < n := by omega
  set p0 : Fin n := ⟨k, by omega⟩
  set p1 : Fin n := ⟨k + 1, hk1⟩
  set p2 : Fin n := ⟨k + 1 + 1, hk⟩
  have hbraid : adjSwap k hk1 * adjSwap (k + 1) hk * adjSwap k hk1 = adjSwap (k + 1) hk * adjSwap k hk1 * adjSwap (k + 1) hk := by
    apply Equiv.ext; intro a
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h0 : a.val = k
    · rw [show a = p0 from Fin.ext h0, adjSwap_apply_k, adjSwap_apply_k,
        adjSwap_apply_other k hk1 p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega),
        adjSwap_apply_other (k + 1) hk p0 (by dsimp [p0]; omega) (by dsimp [p0]; omega),
        adjSwap_apply_k, adjSwap_apply_k]
    · by_cases h1 : a.val = k + 1
      · rw [show a = p1 from Fin.ext h1, adjSwap_apply_k1,
          adjSwap_apply_other (k + 1) hk p0 (by dsimp [p0]; omega) (by dsimp [p0]; omega),
          adjSwap_apply_k, adjSwap_apply_k,
          adjSwap_apply_other k hk1 p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega),
          adjSwap_apply_k1]
      · by_cases h2 : a.val = k + 2
        · rw [show a = p2 from Fin.ext h2,
            adjSwap_apply_other k hk1 p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega),
            adjSwap_apply_k1, adjSwap_apply_k1,
            adjSwap_apply_other (k + 1) hk p0 (by dsimp [p0]; omega) (by dsimp [p0]; omega)]
        · rw [adjSwap_apply_other k hk1 a h0 h1, adjSwap_apply_other (k + 1) hk a h1 h2,
            adjSwap_apply_other k hk1 a h0 h1, adjSwap_apply_other (k + 1) hk a h1 h2]
  have h01 : x p0 ≠ x p1 := fun h => by
    have := congrArg Fin.val (x.injective h); dsimp [p0, p1] at this; omega
  have h12 : x p1 ≠ x p2 := fun h => by
    have := congrArg Fin.val (x.injective h); dsimp [p1, p2] at this; omega
  have h02 : x p0 ≠ x p2 := fun h => by
    have := congrArg Fin.val (x.injective h); dsimp [p0, p2] at this; omega
  -- Evaluate x * adjSwap k hk1, x * adjSwap (k + 1) hk, x * adjSwap k hk1 * adjSwap (k + 1) hk, x * adjSwap (k + 1) hk * adjSwap k hk1 on p0, p1, p2
  have hs0_0 : (x * adjSwap k hk1) p0 = x p1 := by simp [p0, p1, adjSwap_apply_k]
  have hs0_1 : (x * adjSwap k hk1) p1 = x p0 := by simp [p0, p1, adjSwap_apply_k1]
  have hs0_2 : (x * adjSwap k hk1) p2 = x p2 := by
    simp [p2, adjSwap_apply_other k hk1 p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega)]
  have hs1_0 : (x * adjSwap (k + 1) hk) p0 = x p0 := by
    simp [p0, adjSwap_apply_other (k + 1) hk p0 (by dsimp [p0]; omega) (by dsimp [p0]; omega)]
  have hs1_1 : (x * adjSwap (k + 1) hk) p1 = x p2 := by simp [p1, p2, adjSwap_apply_k]
  have hs1_2 : (x * adjSwap (k + 1) hk) p2 = x p1 := by simp [p1, p2, adjSwap_apply_k1]
  have hs01_0 : (x * adjSwap k hk1 * adjSwap (k + 1) hk) p0 = x p1 := by
    rw [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show adjSwap (k + 1) hk p0 = p0 from adjSwap_apply_other (k + 1) hk p0 (by dsimp [p0]; omega) (by dsimp [p0]; omega)]
    exact hs0_0
  have hs01_1 : (x * adjSwap k hk1 * adjSwap (k + 1) hk) p1 = x p2 := by
    rw [Equiv.Perm.coe_mul, Function.comp_apply, show adjSwap (k + 1) hk p1 = p2 from adjSwap_apply_k (k + 1) hk]
    exact hs0_2
  have hs10_1 : (x * adjSwap (k + 1) hk * adjSwap k hk1) p1 = x p0 := by
    rw [Equiv.Perm.coe_mul, Function.comp_apply, show adjSwap k hk1 p1 = p0 from adjSwap_apply_k1 k hk1]
    exact hs1_0
  have hs10_2 : (x * adjSwap (k + 1) hk * adjSwap k hk1) p2 = x p1 := by
    rw [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show adjSwap k hk1 p2 = p2 from adjSwap_apply_other k hk1 p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega)]
    exact hs1_2
  have hx_braid : x * adjSwap k hk1 * adjSwap (k + 1) hk * adjSwap k hk1 = x * adjSwap (k + 1) hk * adjSwap k hk1 * adjSwap (k + 1) hk := by
    rw [mul_assoc x, mul_assoc x, hbraid, ← mul_assoc, ← mul_assoc]
  have hxs00 : x * adjSwap k hk1 * adjSwap k hk1 = x := mul_adjSwap_mul_adjSwap x k hk1
  have hxs11 : x * adjSwap (k + 1) hk * adjSwap (k + 1) hk = x := mul_adjSwap_mul_adjSwap x (k + 1) hk
  -- 6 total orderings of (x p0, x p1, x p2)
  have hord : (x p0 < x p1 ∧ x p1 < x p2) ∨ (x p0 < x p2 ∧ x p2 < x p1) ∨
      (x p1 < x p0 ∧ x p0 < x p2) ∨ (x p1 < x p2 ∧ x p2 < x p0) ∨
      (x p2 < x p0 ∧ x p0 < x p1) ∨ (x p2 < x p1 ∧ x p1 < x p0) := by
    rcases lt_or_gt_of_ne h01 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h12 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h02 with h3 | h3
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (lt_trans h1 h2) (lt_asymm h3)
    · exact Or.inr (Or.inl ⟨h3, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h1⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
    · exact absurd (lt_trans h2 h1) (lt_asymm h3)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
  -- Unfold L_op and check all 6 orderings
  dsimp only [p0, p1, p2] at hs0_0 hs0_1 hs0_2 hs1_0 hs1_1 hs1_2 hs01_0 hs01_1 hs10_1 hs10_2 hord
  rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- x0 < x1 < x2
    have hc := lt_trans ha hb
    unfold L_op
    simp only [hs0_0, hs0_1, hs0_2, hs1_0, hs1_1, hs1_2, hs01_0, hs01_1, hs10_1, hs10_2,
      hx_braid, hxs00, hxs11, ha, hb, not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt hc, ↓reduceIte]
    unfold mulQ
    rcases d with _ | _ | _ | d
    · simp only [↓reduceIte]
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
  · -- x0 < x2 < x1
    have hc := lt_trans ha hb
    unfold L_op
    simp only [hs0_0, hs0_1, hs0_2, hs1_0, hs1_1, hs1_2, hs01_0, hs01_1, hs10_1, hs10_2,
      hx_braid, hxs00, hxs11, hb, hc, not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt hc, ↓reduceIte]
    unfold mulQ
    rcases d with _ | _ | d
    · simp only [↓reduceIte]
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
  · -- x1 < x0 < x2
    have hc := lt_trans ha hb
    unfold L_op
    simp only [hs0_0, hs0_1, hs0_2, hs1_0, hs1_1, hs1_2, hs01_0, hs01_1, hs10_1, hs10_2,
      hx_braid, hxs00, hxs11, ha, hc, not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt hc, ↓reduceIte]
    unfold mulQ
    rcases d with _ | _ | d
    · simp only [↓reduceIte]
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]; omega
  · -- x1 < x2 < x0
    have hc := lt_trans ha hb
    unfold L_op
    simp only [hs0_1, hs0_2, hs1_0, hs1_1, hs01_0, hs01_1, hs10_1, hs10_2,
      hx_braid, hb, hc, not_lt_of_gt ha, ↓reduceIte]
  · -- x2 < x0 < x1
    have hc := lt_trans ha hb
    unfold L_op
    simp only [hs0_1, hs0_2, hs1_0, hs1_1, hs01_0, hs01_1, hs10_1, hs10_2,
      hx_braid, ha, hc, not_lt_of_gt hb, ↓reduceIte]
  · -- x2 < x1 < x0
    have hc := lt_trans ha hb
    unfold L_op
    simp only [hs0_1, hs0_2, hs1_0, hs1_1, hs01_0, hs01_1, hs10_1, hs10_2,
      hx_braid, ha, hb, hc, ↓reduceIte]

-- Canonical smallest right descent (computable, zero Classical.choice)
private def findDescentAux {n : ℕ} (y : Equiv.Perm (Fin n)) : ℕ → Option (Σ' k : ℕ, k + 1 < n)
  | 0 => none
  | m + 1 =>
    match findDescentAux y m with
    | some p => some p
    | none =>
      if h : m + 1 < n then
        if y ⟨m + 1, h⟩ < y ⟨m, by omega⟩ then some ⟨m, h⟩ else none
      else none

private lemma findDescentAux_spec {n : ℕ} (y : Equiv.Perm (Fin n)) (m : ℕ) :
    ∀ p, findDescentAux y m = some p → p.1 < m ∧ y ⟨p.1 + 1, p.2⟩ < y ⟨p.1, Nat.lt_of_succ_lt p.2⟩ := by
  induction m with
  | zero => intro p h; simp [findDescentAux] at h
  | succ m ih =>
    intro p h
    simp only [findDescentAux] at h
    cases hrec : findDescentAux y m with
    | some q =>
      rw [hrec] at h; cases h
      have ⟨h1, h2⟩ := ih p hrec
      exact ⟨by omega, h2⟩
    | none =>
      rw [hrec] at h
      split_ifs at h with h1 h2
      · cases h; exact ⟨Nat.lt_succ_self m, h2⟩

private lemma findDescentAux_none {n : ℕ} (y : Equiv.Perm (Fin n)) (m : ℕ) :
    findDescentAux y m = none → ∀ k, k < m → (hk : k + 1 < n) → ¬ (y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩) := by
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro h k hk hk_lt
    simp only [findDescentAux] at h
    cases hrec : findDescentAux y m with
    | some q => rw [hrec] at h; cases h
    | none =>
      rw [hrec] at h
      by_cases hkm : k < m
      · exact ih hrec k hkm hk_lt
      · have hkeq : k = m := by omega
        subst hkeq
        simp only [dif_pos hk_lt] at h
        split_ifs at h with hdesc
        exact hdesc

private def RpolyAux {n : ℕ} : ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ → ℤ
  | 0, x, y, d => if x = y ∧ d = 0 then 1 else 0
  | m + 1, x, y, d =>
    match findDescentAux y n with
    | none => if x = y ∧ d = 0 then 1 else 0
    | some ⟨k, hk⟩ => L_op k hk (fun u => RpolyAux m u (y * adjSwap k hk)) x d

private def Rpoly (n : ℕ) (x y : Equiv.Perm (Fin n)) (d : ℕ) : ℤ :=
  RpolyAux (invLen y) x y d

private lemma RpolyAux_eq {n : ℕ} :
    ∀ m₁ m₂ : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y ≤ m₁ → invLen y ≤ m₂ →
      ∀ x d, RpolyAux m₁ x y d = RpolyAux m₂ x y d := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ y h1 _ x d
    have hy1 : y = 1 := by
      by_contra hne
      obtain ⟨k, hk, hdesc⟩ := exists_right_descent y hne
      have := invLen_mul_adjSwap_lt y k hk hdesc
      omega
    subst hy1
    cases m₂ with
    | zero => rfl
    | succ m₂ =>
      simp only [RpolyAux]
      cases hfd : findDescentAux (1 : Equiv.Perm (Fin n)) n with
      | none => rfl
      | some p =>
        exfalso
        have ⟨_, hdesc⟩ := findDescentAux_spec (1 : Equiv.Perm (Fin n)) n p hfd
        simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def] at hdesc
        omega
  | succ m₁ ih =>
    intro m₂ y h1 h2 x d
    cases m₂ with
    | zero =>
      have hy1 : y = 1 := by
        by_contra hne
        obtain ⟨k, hk, hdesc⟩ := exists_right_descent y hne
        have := invLen_mul_adjSwap_lt y k hk hdesc
        omega
      subst hy1
      simp only [RpolyAux]
      cases hfd : findDescentAux (1 : Equiv.Perm (Fin n)) n with
      | none => rfl
      | some p =>
        exfalso
        have ⟨_, hdesc⟩ := findDescentAux_spec (1 : Equiv.Perm (Fin n)) n p hfd
        simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def] at hdesc
        omega
    | succ m₂ =>
      simp only [RpolyAux]
      cases hfd : findDescentAux y n with
      | none => rfl
      | some p =>
        rcases p with ⟨k, hk⟩
        dsimp only
        have ⟨_, hdesc⟩ := findDescentAux_spec y n ⟨k, hk⟩ hfd
        have hlen := invLen_mul_adjSwap_lt y k hk hdesc
        have hfun : (fun u => RpolyAux m₁ u (y * adjSwap k hk)) =
            (fun u => RpolyAux m₂ u (y * adjSwap k hk)) := by
          funext u d'
          exact ih m₂ (y * adjSwap k hk) (by omega) (by omega) u d'
        rw [hfun]

private lemma Rpoly_one {n : ℕ} (x : Equiv.Perm (Fin n)) (d : ℕ) :
    Rpoly n x 1 d = if x = 1 ∧ d = 0 then 1 else 0 := by
  unfold Rpoly
  rw [invLen_one]
  rfl

private lemma Rpoly_recurrence_all {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ (k : ℕ) (hk : k + 1 < n), y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩ →
        ∀ x d, Rpoly n x y d = L_op k hk (fun u => Rpoly n u (y * adjSwap k hk)) x d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm k hk hdesc x d
    have hlen_ys : invLen (y * adjSwap k hk) + 1 = m := by
      rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc
    have hpos : 0 < m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    -- Unfold Rpoly at y using canonical descent k0
    have hfd_some : ∃ p, findDescentAux y n = some p := by
      cases h : findDescentAux y n with
      | some p => exact ⟨p, rfl⟩
      | none => exact absurd hdesc (findDescentAux_none y n h k (by omega) hk)
    obtain ⟨⟨k0, hk0⟩, hfd⟩ := hfd_some
    have ⟨_, hdesc0⟩ := findDescentAux_spec y n ⟨k0, hk0⟩ hfd
    have hlen_ys0 : invLen (y * adjSwap k0 hk0) + 1 = m' + 1 := by
      have := invLen_mul_adjSwap_lt y k0 hk0 hdesc0; omega
    have hR0 : ∀ u d', Rpoly n u y d' = L_op k0 hk0 (fun v => Rpoly n v (y * adjSwap k0 hk0)) u d' := by
      intro u d'
      unfold Rpoly
      rw [hm]
      simp only [RpolyAux, hfd]
      have heq : (fun v => RpolyAux m' v (y * adjSwap k0 hk0)) =
          (fun v => RpolyAux (invLen (y * adjSwap k0 hk0)) v (y * adjSwap k0 hk0)) := by
        funext v d''
        exact RpolyAux_eq m' (invLen (y * adjSwap k0 hk0)) (y * adjSwap k0 hk0) (by omega) le_rfl v d''
      rw [heq]
    -- Compare k and k0
    by_cases heq : k = k0
    · subst heq; exact hR0 x d
    · -- Either |k - k0| ≥ 2 or |k - k0| = 1
      by_cases hdisj : k0 + 1 < k ∨ k + 1 < k0
      · -- Commuting case
        have hdesc_k_in_ys0 : (y * adjSwap k0 hk0) ⟨k + 1, hk⟩ < (y * adjSwap k0 hk0) ⟨k, by omega⟩ := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          rw [adjSwap_apply_other k0 hk0 ⟨k + 1, hk⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_other k0 hk0 ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          exact hdesc
        have hdesc_k0_in_ys : (y * adjSwap k hk) ⟨k0 + 1, hk0⟩ < (y * adjSwap k hk) ⟨k0, by omega⟩ := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          rw [adjSwap_apply_other k hk ⟨k0 + 1, hk0⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_other k hk ⟨k0, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          exact hdesc0
        have hswap_comm : y * adjSwap k0 hk0 * adjSwap k hk = y * adjSwap k hk * adjSwap k0 hk0 := by
          apply Equiv.ext; intro a
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          congr 1
          by_cases ha1 : a.val = k0
          · rw [show a = ⟨k0, by omega⟩ from Fin.ext ha1, adjSwap_apply_k,
              adjSwap_apply_other k hk ⟨k0, by omega⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_other k hk ⟨k0 + 1, hk0⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_k]
          · by_cases ha2 : a.val = k0 + 1
            · rw [show a = ⟨k0 + 1, hk0⟩ from Fin.ext ha2, adjSwap_apply_k1,
                adjSwap_apply_other k hk ⟨k0 + 1, hk0⟩ (by dsimp; omega) (by dsimp; omega),
                adjSwap_apply_other k hk ⟨k0, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                adjSwap_apply_k1]
            · by_cases ha3 : a.val = k
              · rw [show a = ⟨k, by omega⟩ from Fin.ext ha3, adjSwap_apply_k,
                  adjSwap_apply_other k0 hk0 ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                  adjSwap_apply_other k0 hk0 ⟨k + 1, hk⟩ (by dsimp; omega) (by dsimp; omega),
                  adjSwap_apply_k]
              · by_cases ha4 : a.val = k + 1
                · rw [show a = ⟨k + 1, hk⟩ from Fin.ext ha4, adjSwap_apply_k1,
                    adjSwap_apply_other k0 hk0 ⟨k + 1, hk⟩ (by dsimp; omega) (by dsimp; omega),
                    adjSwap_apply_other k0 hk0 ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                    adjSwap_apply_k1]
                · rw [adjSwap_apply_other k0 hk0 a ha1 ha2, adjSwap_apply_other k hk a ha3 ha4,
                    adjSwap_apply_other k0 hk0 a ha1 ha2]
        have hstep1 : (fun v => Rpoly n v (y * adjSwap k0 hk0)) =
            L_op k hk (fun v => Rpoly n v (y * adjSwap k0 hk0 * adjSwap k hk)) := by
          funext v d'
          exact ih (invLen (y * adjSwap k0 hk0)) (by omega) (y * adjSwap k0 hk0) rfl k hk hdesc_k_in_ys0 v d'
        have hstep2 : (fun v => Rpoly n v (y * adjSwap k hk)) =
            L_op k0 hk0 (fun v => Rpoly n v (y * adjSwap k hk * adjSwap k0 hk0)) := by
          funext v d'
          exact ih (invLen (y * adjSwap k hk)) (by omega) (y * adjSwap k hk) rfl k0 hk0 hdesc_k0_in_ys v d'
        rw [hR0, hstep1, hstep2, hswap_comm]
        rcases hdisj with hlt | hlt
        · exact congrFun (congrFun (L_op_comm k0 k hk0 hk hlt _) x) d
        · exact congrFun (congrFun (L_op_comm k k0 hk hk0 hlt _).symm x) d
      · -- Adjacent case: either k = k0 + 1 or k0 = k + 1
        have hadj : k = k0 + 1 ∨ k0 = k + 1 := by omega
        -- Handle both symmetrically by setting a = min k0 k
        have hbraid_step : ∀ (a : ℕ) (ha2 : a + 2 < n),
            y ⟨a + 1, by omega⟩ < y ⟨a, by omega⟩ →
            y ⟨a + 2, ha2⟩ < y ⟨a + 1, by omega⟩ →
            L_op a (by omega) (fun v => Rpoly n v (y * adjSwap a (by omega))) =
              L_op (a + 1) ha2 (fun v => Rpoly n v (y * adjSwap (a + 1) ha2)) := by
          intro a ha2 hda0 hda1
          have ha1 : a + 1 < n := by omega
          set sa0 := adjSwap a ha1
          set sa1 := adjSwap (a + 1) ha2
          have hlen_a0 : invLen (y * sa0) + 1 = m' + 1 := by
            dsimp only [sa0]; have := invLen_mul_adjSwap_lt y a ha1 hda0; omega
          have hlen_a1 : invLen (y * sa1) + 1 = m' + 1 := by
            dsimp only [sa1]; have := invLen_mul_adjSwap_lt y (a + 1) ha2 hda1; omega
          have hda0_1 : (y * sa0) ⟨a + 2, ha2⟩ < (y * sa0) ⟨a + 1, ha1⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, sa0,
              adjSwap_apply_other a ha1 ⟨a + 2, ha2⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_k1]
            exact lt_trans hda1 hda0
          have hlen_a01 : invLen (y * sa0 * sa1) + 1 = invLen (y * sa0) :=
            invLen_mul_adjSwap_lt (y * sa0) (a + 1) ha2 hda0_1
          have hda01_0 : (y * sa0 * sa1) ⟨a + 1, ha1⟩ < (y * sa0 * sa1) ⟨a, by omega⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, sa0, sa1,
              adjSwap_apply_k,
              adjSwap_apply_other (a + 1) ha2 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_other a ha1 ⟨a + 2, ha2⟩ (by dsimp; omega) (by dsimp; omega)]
            exact hda1
          have hda1_0 : (y * sa1) ⟨a + 1, ha1⟩ < (y * sa1) ⟨a, by omega⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, sa1,
              adjSwap_apply_k,
              adjSwap_apply_other (a + 1) ha2 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            exact lt_trans hda1 hda0
          have hlen_a10 : invLen (y * sa1 * sa0) + 1 = invLen (y * sa1) :=
            invLen_mul_adjSwap_lt (y * sa1) a ha1 hda1_0
          have hda10_1 : (y * sa1 * sa0) ⟨a + 2, ha2⟩ < (y * sa1 * sa0) ⟨a + 1, ha1⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, sa0, sa1,
              adjSwap_apply_other a ha1 ⟨a + 2, ha2⟩ (by dsimp; omega) (by dsimp; omega),
              adjSwap_apply_k1,
              adjSwap_apply_other (a + 1) ha2 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            exact hda0
          have hu_eq : y * sa0 * sa1 * sa0 = y * sa1 * sa0 * sa1 := by
            apply Equiv.ext; intro b
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, sa0, sa1]
            congr 1
            by_cases hb0 : b.val = a
            · rw [show b = ⟨a, by omega⟩ from Fin.ext hb0, adjSwap_apply_k, adjSwap_apply_k,
                adjSwap_apply_other a ha1 ⟨a + 2, ha2⟩ (by dsimp; omega) (by dsimp; omega),
                adjSwap_apply_other (a + 1) ha2 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                adjSwap_apply_k, adjSwap_apply_k]
            · by_cases hb1 : b.val = a + 1
              · rw [show b = ⟨a + 1, ha1⟩ from Fin.ext hb1, adjSwap_apply_k1,
                  adjSwap_apply_other (a + 1) ha2 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                  adjSwap_apply_k, adjSwap_apply_k,
                  adjSwap_apply_other a ha1 ⟨a + 2, ha2⟩ (by dsimp; omega) (by dsimp; omega),
                  adjSwap_apply_k1]
              · by_cases hb2 : b.val = a + 2
                · rw [show b = ⟨a + 2, ha2⟩ from Fin.ext hb2,
                    adjSwap_apply_other a ha1 ⟨a + 2, ha2⟩ (by dsimp; omega) (by dsimp; omega),
                    adjSwap_apply_k1, adjSwap_apply_k1,
                    adjSwap_apply_other (a + 1) ha2 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
                · rw [adjSwap_apply_other a ha1 b hb0 hb1, adjSwap_apply_other (a + 1) ha2 b hb1 hb2,
                    adjSwap_apply_other a ha1 b hb0 hb1, adjSwap_apply_other (a + 1) ha2 b hb1 hb2]
          have hL1 : (fun v => Rpoly n v (y * sa0)) =
              L_op (a + 1) ha2 (L_op a ha1 (fun v => Rpoly n v (y * sa0 * sa1 * sa0))) := by
            funext v d'
            rw [ih (invLen (y * sa0)) (by omega) (y * sa0) rfl (a + 1) ha2 hda0_1 v d']
            congr 1; funext w d''
            exact ih (invLen (y * sa0 * sa1)) (by omega) (y * sa0 * sa1) rfl a ha1 hda01_0 w d''
          have hR1 : (fun v => Rpoly n v (y * sa1)) =
              L_op a ha1 (L_op (a + 1) ha2 (fun v => Rpoly n v (y * sa1 * sa0 * sa1))) := by
            funext v d'
            rw [ih (invLen (y * sa1)) (by omega) (y * sa1) rfl a ha1 hda1_0 v d']
            congr 1; funext w d''
            exact ih (invLen (y * sa1 * sa0)) (by omega) (y * sa1 * sa0) rfl (a + 1) ha2 hda10_1 w d''
          rw [hL1, hR1, hu_eq]
          exact L_op_braid a ha2 _
        rcases hadj with rfl | rfl
        · rw [hR0]
          exact congrFun (congrFun (hbraid_step k0 hk hdesc0 hdesc) x) d
        · rw [hR0]
          exact congrFun (congrFun (hbraid_step k hk0 hdesc hdesc0).symm x) d

private lemma Rpoly_rec {n : ℕ} (x y : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n)
    (hdesc : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩) (d : ℕ) :
    Rpoly n x y d = L_op k hk (fun u => Rpoly n u (y * adjSwap k hk)) x d :=
  Rpoly_recurrence_all (invLen y) y rfl k hk hdesc x d

private lemma Rpoly_zero_of_not_bruhat {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ x, ¬ bruhat x y → ∀ d, Rpoly n x y d = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm x hnot d
    by_cases hy1 : y = 1
    · subst hy1
      rw [Rpoly_one]
      have hne : x ≠ 1 := fun h => hnot (by rw [h]; exact bruhat_refl 1)
      simp [hne]
    · obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc_y
      rw [Rpoly_rec x y k hk hdesc_y d]
      unfold L_op
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · simp only [if_pos hdesc_x]
        have hnot' : ¬ bruhat (x * s) (y * s) := fun h =>
          hnot ((bruhat_lifting_lt x y k hk hdesc_y hdesc_x).mpr h)
        exact ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hnot' d
      · simp only [if_neg hdesc_x]
        have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hnot1 : ¬ bruhat x (y * s) := fun h =>
          hnot ((bruhat_lifting_gt x y k hk hdesc_y hasc_x).mpr h)
        have hnot2 : ¬ bruhat (x * s) (y * s) := fun h => by
          have hdesc_xs : (x * s) ⟨k + 1, hk⟩ < (x * s) ⟨k, by omega⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
            exact hasc_x
          have hx_le_xs : bruhat x (x * s) := by
            have := bruhat_mul_adjSwap_lt (x * s) k hk hdesc_xs
            rwa [mul_adjSwap_mul_adjSwap] at this
          exact hnot1 (bruhat_trans hx_le_xs h)
        have hz1 : ∀ d', Rpoly n x (y * s) d' = 0 :=
          ih (invLen (y * s)) (by omega) (y * s) rfl x hnot1
        have hz2 : ∀ d', Rpoly n (x * s) (y * s) d' = 0 :=
          ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hnot2
        unfold mulQ
        cases d <;> simp [s, hz1, hz2]

private lemma Rpoly_diag {n : ℕ} :
    ∀ m : ℕ, ∀ x : Equiv.Perm (Fin n), invLen x = m →
      ∀ d, Rpoly n x x d = if d = 0 then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm d
    by_cases hx1 : x = 1
    · subst hx1; rw [Rpoly_one]; simp
    · obtain ⟨k, hk, hdesc⟩ := exists_right_descent x hx1
      have hlen : invLen (x * adjSwap k hk) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt x k hk hdesc
      rw [Rpoly_rec x x k hk hdesc d]
      unfold L_op
      simp only [if_pos hdesc]
      exact ih (invLen (x * adjSwap k hk)) (by omega) (x * adjSwap k hk) rfl d

private lemma Rpoly_deg {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ x, bruhat x y → ∀ d, invLen y - invLen x < d → Rpoly n x y d = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm x hxy d hd
    by_cases hy1 : y = 1
    · subst hy1
      have hx1 : x = 1 := (bruhat_le_one_iff x).mp hxy
      subst hx1; rw [Rpoly_one]
      have : d ≠ 0 := by omega
      simp [this]
    · obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc_y
      rw [Rpoly_rec x y k hk hdesc_y d]
      unfold L_op
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · simp only [if_pos hdesc_x]
        have hlen_xs : invLen (x * s) + 1 = invLen x := invLen_mul_adjSwap_lt x k hk hdesc_x
        have hxs_ys : bruhat (x * s) (y * s) := (bruhat_lifting_lt x y k hk hdesc_y hdesc_x).mp hxy
        exact ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys d (by omega)
      · simp only [if_neg hdesc_x]
        have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hlen_xs : invLen (x * s) = invLen x + 1 := invLen_mul_adjSwap_gt x k hk hasc_x
        have hx_ys : bruhat x (y * s) := (bruhat_lifting_gt x y k hk hdesc_y hasc_x).mp hxy
        have hlen_x_ys : invLen x ≤ invLen (y * s) := bruhat_len_le hx_ys
        have h1 : Rpoly n x (y * s) d = 0 :=
          ih (invLen (y * s)) (by omega) (y * s) rfl x hx_ys d (by omega)
        have h2 : mulQ (Rpoly n x (y * s)) d = 0 := by
          unfold mulQ; split_ifs with hd0
          · rfl
          · exact ih (invLen (y * s)) (by omega) (y * s) rfl x hx_ys (d - 1) (by omega)
        have h3 : mulQ (Rpoly n (x * s) (y * s)) d = 0 := by
          unfold mulQ; split_ifs with hd0
          · rfl
          · by_cases hxs_ys : bruhat (x * s) (y * s)
            · have hlen_xs_ys : invLen (x * s) ≤ invLen (y * s) := bruhat_len_le hxs_ys
              exact ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys (d - 1) (by omega)
            · exact Rpoly_zero_of_not_bruhat (invLen (y * s)) (y * s) rfl (x * s) hxs_ys (d - 1)
        rw [h1, h2, h3]; rfl

private lemma Rpoly_eval_one {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ x, bruhat x y →
        (∑ d ∈ Finset.range (invLen y - invLen x + 1), Rpoly n x y d) = if x = y then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm x hxy
    by_cases heq : x = y
    · subst heq
      simp only [Nat.sub_self, Nat.zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceIte]
      rw [Rpoly_diag (invLen x) x rfl 0]; rfl
    · simp only [if_neg heq]
      have hy1 : y ≠ 1 := fun h => heq ((bruhat_le_one_iff x).mp (h ▸ hxy) |>.trans h.symm)
      obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc_y
      have hlen_lt := bruhat_len_lt (invLen y) x y rfl hxy heq
      have hne_s : x * s ≠ y * s := fun h => heq (by
        have := congrArg (· * s) h; simpa [s, mul_adjSwap_mul_adjSwap] using this)
      have hrew : (∑ d ∈ Finset.range (invLen y - invLen x + 1), Rpoly n x y d) =
          ∑ d ∈ Finset.range (invLen y - invLen x + 1), L_op k hk (fun u => Rpoly n u (y * s)) x d :=
        Finset.sum_congr rfl (fun d _ => Rpoly_rec x y k hk hdesc_y d)
      rw [hrew]
      unfold L_op
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · simp only [if_pos hdesc_x]
        have hlen_xs : invLen (x * s) + 1 = invLen x := invLen_mul_adjSwap_lt x k hk hdesc_x
        have hxs_ys : bruhat (x * s) (y * s) := (bruhat_lifting_lt x y k hk hdesc_y hdesc_x).mp hxy
        rw [show invLen y - invLen x = invLen (y * s) - invLen (x * s) by omega]
        rw [ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys, if_neg hne_s]
      · simp only [if_neg hdesc_x]
        have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hlen_xs : invLen (x * s) = invLen x + 1 := invLen_mul_adjSwap_gt x k hk hasc_x
        have hx_ys : bruhat x (y * s) := (bruhat_lifting_gt x y k hk hdesc_y hasc_x).mp hxy
        -- Notice ∑_{d=0}^D (mulQ f d - f d) = - f D = 0 when D > deg f!
        have hmulQ_sum : ∀ (f : ℕ → ℤ) (D : ℕ), (∑ d ∈ Finset.range (D + 1), mulQ f d) =
            ∑ d ∈ Finset.range D, f d := by
          intro f D
          rw [Finset.sum_range_succ']
          simp [mulQ]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmulQ_sum, hmulQ_sum]
        have hlen_x_ys : invLen x ≤ invLen (y * s) := bruhat_len_le hx_ys
        have hcancel : (∑ d ∈ Finset.range (invLen y - invLen x), Rpoly n x (y * s) d) -
            (∑ d ∈ Finset.range (invLen y - invLen x + 1), Rpoly n x (y * s) d) = 0 := by
          rw [Finset.sum_range_succ,
            Rpoly_deg (invLen (y * s)) (y * s) rfl x hx_ys (invLen y - invLen x) (by omega),
            add_zero, sub_self]
        have hxs_sum : (∑ d ∈ Finset.range (invLen y - invLen x), Rpoly n (x * s) (y * s) d) = 0 := by
          by_cases hxs_ys : bruhat (x * s) (y * s)
          · have hlt_xs : invLen (x * s) ≤ invLen (y * s) := bruhat_len_le hxs_ys
            rw [show invLen y - invLen x = (invLen (y * s) - invLen (x * s) + 1) + 1 by omega]
            rw [Finset.sum_range_succ,
              Rpoly_deg (invLen (y * s)) (y * s) rfl (x * s) hxs_ys _ (by omega), add_zero]
            rw [ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys, if_neg hne_s]
          · exact Finset.sum_eq_zero (fun d _ =>
              Rpoly_zero_of_not_bruhat (invLen (y * s)) (y * s) rfl (x * s) hxs_ys d)
        dsimp only [s] at *; omega

private lemma Rpoly_palindromic {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ x, bruhat x y → ∀ d, d ≤ invLen y - invLen x →
        Rpoly n x y (invLen y - invLen x - d) =
          (-1 : ℤ) ^ (invLen y - invLen x) * Rpoly n x y d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm x hxy d hd
    by_cases hy1 : y = 1
    · subst hy1
      have hx1 : x = 1 := (bruhat_le_one_iff x).mp hxy
      subst hx1
      have hd0 : d = 0 := by omega
      subst hd0; simp [Rpoly_one]
    · obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc_y
      have hlen_le := bruhat_len_le hxy
      rw [Rpoly_rec x y k hk hdesc_y (invLen y - invLen x - d), Rpoly_rec x y k hk hdesc_y d]
      unfold L_op
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · simp only [if_pos hdesc_x]
        have hlen_xs : invLen (x * s) + 1 = invLen x := invLen_mul_adjSwap_lt x k hk hdesc_x
        have hxs_ys : bruhat (x * s) (y * s) := (bruhat_lifting_lt x y k hk hdesc_y hdesc_x).mp hxy
        have hdiff : invLen y - invLen x = invLen (y * s) - invLen (x * s) := by omega
        rw [hdiff]
        exact ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys d (by omega)
      · simp only [if_neg hdesc_x]
        have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hlen_xs : invLen (x * s) = invLen x + 1 := invLen_mul_adjSwap_gt x k hk hasc_x
        have hx_ys : bruhat x (y * s) := (bruhat_lifting_gt x y k hk hdesc_y hasc_x).mp hxy
        have hlen_x_ys : invLen x ≤ invLen (y * s) := bruhat_len_le hx_ys
        set D := invLen y - invLen x
        have hD_eq : invLen y - invLen x = D := rfl
        have hD_pos : 1 ≤ D := by omega
        have hpow_m1 : (-1 : ℤ) ^ D = - (-1 : ℤ) ^ (D - 1) := by
          conv_lhs => rw [show D = (D - 1) + 1 by omega]
          rw [pow_succ, mul_neg_one]
        -- Term 1: mulQ (Rpoly n (x*s) (y*s)) (D - d) = (-1)^D * mulQ (Rpoly n (x*s) (y*s)) d
        have hT1 : mulQ (Rpoly n (x * s) (y * s)) (D - d) =
            (-1 : ℤ) ^ D * mulQ (Rpoly n (x * s) (y * s)) d := by
          by_cases hxs_ys : bruhat (x * s) (y * s)
          · have hlen_xs_ys : invLen (x * s) ≤ invLen (y * s) := bruhat_len_le hxs_ys
            unfold mulQ
            by_cases hd0 : d = 0
            · subst hd0
              simp only [Nat.sub_zero, if_neg (by omega : D ≠ 0), ↓reduceIte, mul_zero]
              exact Rpoly_deg (invLen (y * s)) (y * s) rfl (x * s) hxs_ys (D - 1) (by omega)
            · by_cases hdD : d = D
              · subst hdD
                simp only [Nat.sub_self, ↓reduceIte, if_neg hd0]
                have := Rpoly_deg (invLen (y * s)) (y * s) rfl (x * s) hxs_ys (D - 1) (by omega)
                rw [this, mul_zero]
              · simp only [if_neg (by omega : D - d ≠ 0), if_neg hd0]
                have hidx : D - d - 1 = invLen (y * s) - invLen (x * s) - (d - 1) := by omega
                have hpow2 : (-1 : ℤ) ^ D = (-1 : ℤ) ^ (invLen (y * s) - invLen (x * s)) := by
                  rw [show D = (invLen (y * s) - invLen (x * s)) + 2 by omega, pow_add]
                  have : (-1 : ℤ) ^ 2 = 1 := by rfl
                  rw [this, mul_one]
                rw [hidx, hpow2]
                exact ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys (d - 1) (by omega)
          · unfold mulQ
            have hz := fun k' => Rpoly_zero_of_not_bruhat (invLen (y * s)) (y * s) rfl (x * s) hxs_ys k'
            split_ifs <;> simp [hz]
        -- Term 2: mulQ (Rpoly n x (y*s)) (D - d) - Rpoly n x (y*s) (D - d) =
        --         (-1)^D * (mulQ (Rpoly n x (y*s)) d - Rpoly n x (y*s) d)
        have hT2a : mulQ (Rpoly n x (y * s)) (D - d) =
            - ((-1 : ℤ) ^ D * Rpoly n x (y * s) d) := by
          unfold mulQ
          by_cases hdD : d = D
          · subst hdD
            simp only [Nat.sub_self, ↓reduceIte]
            rw [Rpoly_deg (invLen (y * s)) (y * s) rfl x hx_ys D (by omega), mul_zero, neg_zero]
          · simp only [if_neg (by omega : D - d ≠ 0)]
            have hidx : D - d - 1 = invLen (y * s) - invLen x - d := by omega
            have hD1 : D - 1 = invLen (y * s) - invLen x := by omega
            rw [hidx, ih (invLen (y * s)) (by omega) (y * s) rfl x hx_ys d (by omega),
              ← hD1, hpow_m1, neg_mul, neg_neg]
        have hT2b : Rpoly n x (y * s) (D - d) =
            - ((-1 : ℤ) ^ D * mulQ (Rpoly n x (y * s)) d) := by
          unfold mulQ
          by_cases hd0 : d = 0
          · subst hd0
            simp only [Nat.sub_zero, ↓reduceIte, mul_zero, neg_zero]
            exact Rpoly_deg (invLen (y * s)) (y * s) rfl x hx_ys D (by omega)
          · simp only [if_neg hd0]
            have hidx : D - d = invLen (y * s) - invLen x - (d - 1) := by omega
            have hD1 : D - 1 = invLen (y * s) - invLen x := by omega
            rw [hidx, ih (invLen (y * s)) (by omega) (y * s) rfl x hx_ys (d - 1) (by omega),
              ← hD1, hpow_m1, neg_mul, neg_neg]
        dsimp only [s] at hT1 hT2a hT2b
        rw [hT1, hT2a, hT2b, mul_sub, mul_add]; omega

-- Pairing sum over S_n by {z, z * s} with z(k) < z(k+1)
private lemma sum_perm_pairs {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (F : Equiv.Perm (Fin n) → ℤ) :
    (∑ z : Equiv.Perm (Fin n), F z) =
      ∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) => z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
        (F z + F (z * adjSwap k hk)) := by
  set s := adjSwap k hk
  set A := Finset.univ.filter (fun z : Equiv.Perm (Fin n) => z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩)
  set B := Finset.univ.filter (fun z : Equiv.Perm (Fin n) => z ⟨k + 1, hk⟩ < z ⟨k, by omega⟩)
  have hunion : (Finset.univ : Finset (Equiv.Perm (Fin n))) = A ∪ B := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, A, B, true_iff]
    have hne : z ⟨k, by omega⟩ ≠ z ⟨k + 1, hk⟩ := fun h => by
      have := congrArg Fin.val (z.injective h); dsimp at this; omega
    exact lt_or_gt_of_ne hne
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at h1 h2
    exact lt_asymm h1 h2
  rw [hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun z _ => z * s) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hz ⊢
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
    exact hz
  · intro z₁ _ z₂ _ h
    have := congrArg (· * s) h; simpa [s, mul_adjSwap_mul_adjSwap] using this
  · intro z hz
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z * s, ?_, mul_adjSwap_mul_adjSwap z k hk⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
    exact hz
  · intro z _; rw [mul_adjSwap_mul_adjSwap]

-- R-inversion over all z ∈ S_n (then restricted to [x, y])
private lemma Rpoly_inversion_univ {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ x d, (∑ z : Equiv.Perm (Fin n),
        (-1 : ℤ) ^ (invLen z) * polyMul (Rpoly n x z) (Rpoly n z y) d) =
          if x = y ∧ d = 0 then (-1 : ℤ) ^ (invLen x) else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm x d
    by_cases hy1 : y = 1
    · subst hy1
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · rw [show Rpoly n 1 1 = (fun k => if k = 0 then 1 else 0) from funext (Rpoly_diag _ 1 rfl)]
        rw [polyMul_one_right, Rpoly_one, invLen_one]
        by_cases h : x = 1 ∧ d = 0
        · rcases h with ⟨rfl, rfl⟩; simp [invLen_one]
        · simp only [if_neg h, mul_zero]
      · intro z _ hne
        have hnot : ¬ bruhat z 1 := fun h => hne ((bruhat_le_one_iff z).mp h)
        have hz : Rpoly n z 1 = fun _ => 0 := funext (Rpoly_zero_of_not_bruhat _ 1 rfl z hnot)
        rw [hz, polyMul_zero_right, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc_y
      rw [sum_perm_pairs k hk]
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · -- Case x*s < x: M(x, y) - (-1) * M(xs, ys) = (q - 1) * M(x, ys)?
        -- Watch sign: we use (-1)^(len z), so M'(x,y) + M'(xs,ys) = ... wait:
        -- In our formula with (-1)^(len z - len x), M(x,y) = (-1)^(len x) * M'(x,y),
        -- so M'(x,y) + M'(xs,ys) = (q - 1) * M'(x, ys)? Let's compute directly on each pair (z, zs)!
        have hpair : ∀ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
            z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
            ((-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z y) d +
             (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n x (z * s)) (Rpoly n (z * s) y) d) =
            - ((-1 : ℤ) ^ invLen z * polyMul (Rpoly n (x * s) z) (Rpoly n z (y * s)) d +
               (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n (x * s) (z * s)) (Rpoly n (z * s) (y * s)) d) +
            (mulQ (fun d' => (-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z (y * s)) d' +
                             (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n x (z * s)) (Rpoly n (z * s) (y * s)) d') d -
             ((-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z (y * s)) d +
              (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n x (z * s)) (Rpoly n (z * s) (y * s)) d)) := by
          intro z hz
          have hasc_z : z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩ := (Finset.mem_filter.mp hz).2
          have hdesc_zs : (z * s) ⟨k + 1, hk⟩ < (z * s) ⟨k, by omega⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
            exact hasc_z
          have hlen_zs : invLen (z * s) = invLen z + 1 := invLen_mul_adjSwap_gt z k hk hasc_z
          have hsgn : (-1 : ℤ) ^ invLen (z * s) = - (-1 : ℤ) ^ invLen z := by
            rw [hlen_zs, pow_succ]; omega
          have hR_zy : Rpoly n z y = fun d' =>
              mulQ (Rpoly n (z * s) (y * s)) d' + mulQ (Rpoly n z (y * s)) d' - Rpoly n z (y * s) d' := by
            funext d'; rw [Rpoly_rec z y k hk hdesc_y d']; unfold L_op; simp [not_lt_of_gt hasc_z, s]
          have hR_zsy : Rpoly n (z * s) y = Rpoly n z (y * s) := by
            funext d'; rw [Rpoly_rec (z * s) y k hk hdesc_y d']; unfold L_op
            rw [if_pos hdesc_zs]; simp only [s, mul_adjSwap_mul_adjSwap]
          have hR_xzs : Rpoly n x (z * s) = Rpoly n (x * s) z := by
            funext d'; rw [Rpoly_rec x (z * s) k hk hdesc_zs d']; unfold L_op
            rw [if_pos hdesc_x]; simp only [s, mul_adjSwap_mul_adjSwap]
          have hasc_xs : (x * s) ⟨k, by omega⟩ < (x * s) ⟨k + 1, hk⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
            exact hdesc_x
          have hR_xszs : Rpoly n (x * s) (z * s) = fun d' =>
              mulQ (Rpoly n x z) d' + mulQ (Rpoly n (x * s) z) d' - Rpoly n (x * s) z d' := by
            funext d'; rw [Rpoly_rec (x * s) (z * s) k hk hdesc_zs d']; unfold L_op
            rw [if_neg (not_lt_of_gt hasc_xs)]; simp only [s, mul_adjSwap_mul_adjSwap]
          have hmulQ_lin : ∀ (a : ℤ) (f₁ f₂ : ℕ → ℤ),
              mulQ (fun d' => a * f₁ d' + (-a) * f₂ d') d = a * mulQ f₁ d - a * mulQ f₂ d := by
            intro a f₁ f₂; unfold mulQ; cases d <;> simp; omega
          rw [hR_zy, hR_zsy, hR_xzs, hR_xszs, hsgn]
          rw [polyMul_sub_right, polyMul_add_right, polyMul_mulQ_right, polyMul_mulQ_right]
          rw [polyMul_sub_left, polyMul_add_left, polyMul_mulQ_left, polyMul_mulQ_left]
          rw [hmulQ_lin ((-1 : ℤ) ^ invLen z)
            (polyMul (Rpoly n x z) (Rpoly n z (y * s)))
            (polyMul (Rpoly n (x * s) z) (Rpoly n (z * s) (y * s)))]
          simp only [mul_sub, mul_add, neg_mul]
          omega
        rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_sub_distrib]
        have hsum1 : (∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
            z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
            ((-1 : ℤ) ^ invLen z * polyMul (Rpoly n (x * s) z) (Rpoly n z (y * s)) d +
             (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n (x * s) (z * s)) (Rpoly n (z * s) (y * s)) d)) =
            if x * s = y * s ∧ d = 0 then (-1 : ℤ) ^ invLen (x * s) else 0 := by
          rw [← sum_perm_pairs k hk]
          exact ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) d
        have hsum2 : ∀ d', (∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
            z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
            ((-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z (y * s)) d' +
             (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n x (z * s)) (Rpoly n (z * s) (y * s)) d')) = 0 := by
          intro d'
          rw [← sum_perm_pairs k hk, ih (invLen (y * s)) (by omega) (y * s) rfl x d']
          have hne : x ≠ y * s := by
            intro h
            have : (y * s) ⟨k + 1, hk⟩ < (y * s) ⟨k, by omega⟩ := h ▸ hdesc_x
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1] at this
            exact lt_asymm hdesc_y this
          simp [hne]
        have hsum2_mulQ : (∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
            z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
            mulQ (fun d' => (-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z (y * s)) d' +
              (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n x (z * s)) (Rpoly n (z * s) (y * s)) d') d) = 0 := by
          unfold mulQ
          cases d with
          | zero => simp
          | succ d => exact hsum2 d
        rw [hsum1, hsum2_mulQ, hsum2 d, sub_zero, add_zero]
        have heq_iff : (x * s = y * s) ↔ (x = y) := by
          constructor
          · intro h; have := congrArg (· * s) h; simpa [s, mul_adjSwap_mul_adjSwap] using this
          · intro h; rw [h]
        have hlen_xs : invLen (x * s) + 1 = invLen x := invLen_mul_adjSwap_lt x k hk hdesc_x
        have hsgn_x : - (-1 : ℤ) ^ invLen (x * s) = (-1 : ℤ) ^ invLen x := by
          rw [← hlen_xs, pow_succ]; omega
        by_cases h : x = y ∧ d = 0
        · rw [if_pos ⟨heq_iff.mpr h.1, h.2⟩, if_pos h, hsgn_x]
        · have h' : ¬ (x * s = y * s ∧ d = 0) := fun ⟨h1, h2⟩ => h ⟨heq_iff.mp h1, h2⟩
          rw [if_neg h', if_neg h, neg_zero]
      · -- Case x*s > x: M'(x, y) = - q * M'(xs, ys) = 0!
        have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hne_xy : x ≠ y := fun h => lt_asymm hasc_x (h ▸ hdesc_y)
        simp only [hne_xy, false_and, ↓reduceIte]
        have hpair : ∀ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
            z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
            ((-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z y) d +
             (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n x (z * s)) (Rpoly n (z * s) y) d) =
            - mulQ (fun d' => (-1 : ℤ) ^ invLen z * polyMul (Rpoly n (x * s) z) (Rpoly n z (y * s)) d' +
              (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n (x * s) (z * s)) (Rpoly n (z * s) (y * s)) d') d := by
          intro z hz
          have hasc_z : z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩ := (Finset.mem_filter.mp hz).2
          have hdesc_zs : (z * s) ⟨k + 1, hk⟩ < (z * s) ⟨k, by omega⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
            exact hasc_z
          have hlen_zs : invLen (z * s) = invLen z + 1 := invLen_mul_adjSwap_gt z k hk hasc_z
          have hsgn : (-1 : ℤ) ^ invLen (z * s) = - (-1 : ℤ) ^ invLen z := by
            rw [hlen_zs, pow_succ]; omega
          have hR_zy : Rpoly n z y = fun d' =>
              mulQ (Rpoly n (z * s) (y * s)) d' + mulQ (Rpoly n z (y * s)) d' - Rpoly n z (y * s) d' := by
            funext d'; rw [Rpoly_rec z y k hk hdesc_y d']; unfold L_op; simp [not_lt_of_gt hasc_z, s]
          have hR_zsy : Rpoly n (z * s) y = Rpoly n z (y * s) := by
            funext d'; rw [Rpoly_rec (z * s) y k hk hdesc_y d']; unfold L_op
            rw [if_pos hdesc_zs]; simp only [s, mul_adjSwap_mul_adjSwap]
          have hR_xzs : Rpoly n x (z * s) = fun d' =>
              mulQ (Rpoly n (x * s) z) d' + mulQ (Rpoly n x z) d' - Rpoly n x z d' := by
            funext d'; rw [Rpoly_rec x (z * s) k hk hdesc_zs d']; unfold L_op
            simp [not_lt_of_gt hasc_x, s, mul_adjSwap_mul_adjSwap]
          have hdesc_xs : (x * s) ⟨k + 1, hk⟩ < (x * s) ⟨k, by omega⟩ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
            exact hasc_x
          have hR_xszs : Rpoly n (x * s) (z * s) = Rpoly n x z := by
            funext d'; rw [Rpoly_rec (x * s) (z * s) k hk hdesc_zs d']; unfold L_op
            rw [if_pos hdesc_xs]; simp only [s, mul_adjSwap_mul_adjSwap]
          have hmulQ_lin : ∀ (a : ℤ) (f₁ f₂ : ℕ → ℤ),
              mulQ (fun d' => a * f₁ d' + (-a) * f₂ d') d = a * mulQ f₁ d - a * mulQ f₂ d := by
            intro a f₁ f₂; unfold mulQ; cases d <;> simp; omega
          rw [hR_zy, hR_zsy, hR_xzs, hR_xszs, hsgn]
          rw [polyMul_sub_right, polyMul_add_right, polyMul_mulQ_right, polyMul_mulQ_right]
          rw [polyMul_sub_left, polyMul_add_left, polyMul_mulQ_left, polyMul_mulQ_left]
          rw [hmulQ_lin ((-1 : ℤ) ^ invLen z)
            (polyMul (Rpoly n (x * s) z) (Rpoly n z (y * s)))
            (polyMul (Rpoly n x z) (Rpoly n (z * s) (y * s)))]
          simp only [mul_sub, mul_add, neg_mul]
          omega
        rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib]
        have hzero : (∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
            z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
            mulQ (fun d' => (-1 : ℤ) ^ invLen z * polyMul (Rpoly n (x * s) z) (Rpoly n z (y * s)) d' +
              (-1 : ℤ) ^ invLen (z * s) * polyMul (Rpoly n (x * s) (z * s)) (Rpoly n (z * s) (y * s)) d') d) = 0 := by
          unfold mulQ
          cases d with
          | zero => simp
          | succ d =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [← sum_perm_pairs k hk, ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) d]
            have hne : x * s ≠ y * s := fun h => hne_xy (by
              have := congrArg (· * s) h; simpa [s, mul_adjSwap_mul_adjSwap] using this)
            simp [hne]
        rw [hzero, neg_zero]

private lemma Rpoly_inversion {n : ℕ} (x y : Equiv.Perm (Fin n)) (_hxy : bruhat x y) (d : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
      (-1 : ℤ) ^ (invLen z - invLen x) * polyMul (Rpoly n x z) (Rpoly n z y) d) =
        if x = y ∧ d = 0 then 1 else 0 := by
  have h1 := Rpoly_inversion_univ (invLen y) y rfl x d
  have hsub : (∑ z : Equiv.Perm (Fin n),
      (-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z y) d) =
      ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
        (-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z y) d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : bruhat x z ∧ bruhat z y
    · simp [hz]
    · simp only [if_neg hz]
      rcases not_and_or.mp hz with h1' | h2'
      · rw [show Rpoly n x z = fun _ => 0 from funext (Rpoly_zero_of_not_bruhat _ z rfl x h1'),
          polyMul_zero_left, mul_zero]
      · rw [show Rpoly n z y = fun _ => 0 from funext (Rpoly_zero_of_not_bruhat _ y rfl z h2'),
          polyMul_zero_right, mul_zero]
  rw [hsub] at h1
  have hmul : (-1 : ℤ) ^ invLen x *
      (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
        (-1 : ℤ) ^ invLen z * polyMul (Rpoly n x z) (Rpoly n z y) d) =
      ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
        (-1 : ℤ) ^ (invLen z - invLen x) * polyMul (Rpoly n x z) (Rpoly n z y) d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hxz : bruhat x z := (Finset.mem_filter.mp hz).2.1
    have hle : invLen x ≤ invLen z := bruhat_len_le hxz
    rw [← mul_assoc, neg_one_pow_sub_eq hle, mul_comm ((-1 : ℤ) ^ invLen z) ((-1 : ℤ) ^ invLen x)]
  rw [← hmul, h1]
  by_cases h : x = y ∧ d = 0
  · simp [h, neg_one_pow_sq]
  · simp [h]

private lemma Rpoly_sum_all {n : ℕ} :
    ∀ m : ℕ, ∀ x : Equiv.Perm (Fin n), invLen (w0Perm n) - invLen x = m →
      ∀ d, (∑ z : Equiv.Perm (Fin n), Rpoly n x z d) =
        if d = invLen (w0Perm n) - invLen x then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm d
    by_cases hxw0 : x = w0Perm n
    · subst hxw0
      rw [Finset.sum_eq_single (w0Perm n)]
      · rw [Rpoly_diag _ (w0Perm n) rfl d, Nat.sub_self]
      · intro z _ hne
        have hnot : ¬ bruhat (w0Perm n) z := fun h => by
          have h1 := bruhat_len_lt (invLen z) (w0Perm n) z rfl h hne.symm
          have h2 := bruhat_len_le (bruhat_le_w0 z)
          omega
        exact Rpoly_zero_of_not_bruhat _ z rfl (w0Perm n) hnot d
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Since x ≠ w0, there exists an ascent k with x k < x (k+1)
      have hasc_ex : ∃ k : ℕ, ∃ hk : k + 1 < n, x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ := by
        have hne1 : w0Perm n * x ≠ 1 := fun h => hxw0 (by
          have : w0Perm n * (w0Perm n * x) = w0Perm n * 1 := congrArg (w0Perm n * ·) h
          have hw0sq : w0Perm n * w0Perm n = 1 := Equiv.ext (fun i => Fin.ext (by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
              w0Perm, Equiv.coe_fn_mk]; omega))
          rw [← mul_assoc, hw0sq, one_mul, mul_one] at this; exact this)
        obtain ⟨k, hk, hdesc⟩ := exists_right_descent (w0Perm n * x) hne1
        refine ⟨k, hk, ?_⟩
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, w0Perm, Equiv.coe_fn_mk, Fin.lt_def] at hdesc
        change (x ⟨k, by omega⟩).val < (x ⟨k + 1, hk⟩).val
        have h1 := (x ⟨k, by omega⟩).isLt
        have h2 := (x ⟨k + 1, hk⟩).isLt
        omega
      obtain ⟨k, hk, hasc_x⟩ := hasc_ex
      set s := adjSwap k hk
      have hlen_xs : invLen (x * s) = invLen x + 1 := invLen_mul_adjSwap_gt x k hk hasc_x
      have hlen_le_w0 : invLen (x * s) ≤ invLen (w0Perm n) := bruhat_len_le (bruhat_le_w0 (x * s))
      rw [sum_perm_pairs k hk]
      have hpair : ∀ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin n) =>
          z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩),
          Rpoly n x z d + Rpoly n x (z * s) d =
            mulQ (fun d' => Rpoly n (x * s) z d' + Rpoly n (x * s) (z * s) d') d := by
        intro z hz
        have hasc_z : z ⟨k, by omega⟩ < z ⟨k + 1, hk⟩ := (Finset.mem_filter.mp hz).2
        have hdesc_zs : (z * s) ⟨k + 1, hk⟩ < (z * s) ⟨k, by omega⟩ := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
          exact hasc_z
        have hdesc_xs : (x * s) ⟨k + 1, hk⟩ < (x * s) ⟨k, by omega⟩ := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, s, adjSwap_apply_k, adjSwap_apply_k1]
          exact hasc_x
        have h1 : Rpoly n x (z * s) d =
            mulQ (Rpoly n (x * s) z) d + mulQ (Rpoly n x z) d - Rpoly n x z d := by
          rw [Rpoly_rec x (z * s) k hk hdesc_zs d]; unfold L_op
          simp [not_lt_of_gt hasc_x, s, mul_adjSwap_mul_adjSwap]
        have h2 : ∀ d', Rpoly n (x * s) (z * s) d' = Rpoly n x z d' := by
          intro d'
          rw [Rpoly_rec (x * s) (z * s) k hk hdesc_zs d']; unfold L_op
          rw [if_pos hdesc_xs]; simp only [s, mul_adjSwap_mul_adjSwap]
        rw [h1]
        unfold mulQ
        cases d with
        | zero => simp
        | succ d =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [h2 d]; omega
      rw [Finset.sum_congr rfl hpair]
      unfold mulQ
      cases d with
      | zero =>
        simp only [↓reduceIte, Finset.sum_const_zero]
        have hne0 : (0 : ℕ) ≠ invLen (w0Perm n) - invLen x := by omega
        simp [hne0]
      | succ d =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← sum_perm_pairs k hk (fun z => Rpoly n (x * s) z d)]
        rw [ih (invLen (w0Perm n) - invLen (x * s)) (by omega) (x * s) rfl d]
        have hiff : (d = invLen (w0Perm n) - invLen (x * s)) ↔
            (d + 1 = invLen (w0Perm n) - invLen x) := by omega
        by_cases h : d = invLen (w0Perm n) - invLen (x * s)
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]

/-! ### Section 5: Constructive Kazhdan-Lusztig P-polynomials on S_n and P_{x, w_0} = 1 -/

private def PpolyAux {n : ℕ} : ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ → ℤ
  | 0, x, y, d => if x = y ∧ d = 0 then 1 else 0
  | m + 1, x, y, d =>
    if x = y then (if d = 0 then 1 else 0)
    else if bruhat x y then
      if 2 * d < invLen y - invLen x then
        - ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
            polyMul (Rpoly n x z) (PpolyAux m z y) d
      else 0
    else 0

private def Ppoly (n : ℕ) (x y : Equiv.Perm (Fin n)) (d : ℕ) : ℤ :=
  PpolyAux (invLen y - invLen x) x y d

private lemma PpolyAux_eq {n : ℕ} :
    ∀ m₁ m₂ : ℕ, ∀ x y : Equiv.Perm (Fin n),
      invLen y - invLen x ≤ m₁ → invLen y - invLen x ≤ m₂ →
        ∀ d, PpolyAux m₁ x y d = PpolyAux m₂ x y d := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ x y h1 _ d
    cases m₂ with
    | zero => rfl
    | succ m₂ =>
      simp only [PpolyAux]
      by_cases heq : x = y
      · simp [heq]
      · simp only [if_neg heq]
        by_cases hxy : bruhat x y
        · exfalso; have := bruhat_len_lt (invLen y) x y rfl hxy heq; omega
        · simp [hxy, heq]
  | succ m₁ ih =>
    intro m₂ x y h1 h2 d
    cases m₂ with
    | zero =>
      simp only [PpolyAux]
      by_cases heq : x = y
      · simp [heq]
      · simp only [if_neg heq]
        by_cases hxy : bruhat x y
        · exfalso; have := bruhat_len_lt (invLen y) x y rfl hxy heq; omega
        · simp [hxy, heq]
    | succ m₂ =>
      simp only [PpolyAux]
      by_cases heq : x = y
      · simp [heq]
      · simp only [if_neg heq]
        by_cases hxy : bruhat x y
        · simp only [if_pos hxy]
          by_cases hd : 2 * d < invLen y - invLen x
          · simp only [if_pos hd]
            congr 1
            refine Finset.sum_congr rfl (fun z hz => ?_)
            have ⟨hxz, hzy, hzx⟩ := (Finset.mem_filter.mp hz).2
            have hlt1 := bruhat_len_lt (invLen z) x z rfl hxz hzx.symm
            have hle2 := bruhat_len_le hzy
            have hfun : PpolyAux m₁ z y = PpolyAux m₂ z y :=
              funext (fun d' => ih m₂ z y (by omega) (by omega) d')
            rw [hfun]
          · simp [hd]
        · simp only [if_neg hxy]

private lemma Ppoly_diag {n : ℕ} (x : Equiv.Perm (Fin n)) (d : ℕ) :
    Ppoly n x x d = if d = 0 then 1 else 0 := by
  unfold Ppoly; simp [PpolyAux]

private lemma Ppoly_zero {n : ℕ} (x y : Equiv.Perm (Fin n)) (hnot : ¬ bruhat x y) (d : ℕ) :
    Ppoly n x y d = 0 := by
  unfold Ppoly
  have hne : x ≠ y := fun h => hnot (h ▸ bruhat_refl x)
  cases h : invLen y - invLen x with
  | zero => simp [PpolyAux, hne]
  | succ m => simp [PpolyAux, hne, hnot]

private lemma Ppoly_deg {n : ℕ} (x y : Equiv.Perm (Fin n)) (hxy : bruhat x y) (hne : x ≠ y)
    (d : ℕ) (hd : invLen y - invLen x ≤ 2 * d) :
    Ppoly n x y d = 0 := by
  unfold Ppoly
  have hlt := bruhat_len_lt (invLen y) x y rfl hxy hne
  cases h : invLen y - invLen x with
  | zero => omega
  | succ m =>
    have hnot : ¬ (2 * d < invLen y - invLen x) := by omega
    simp [PpolyAux, hne, hnot]

private lemma Ppoly_deg_all {n : ℕ} (x y : Equiv.Perm (Fin n)) (hxy : bruhat x y)
    (d : ℕ) (hd : invLen y - invLen x < d) :
    Ppoly n x y d = 0 := by
  by_cases heq : x = y
  · subst heq; rw [Ppoly_diag]; simp [show d ≠ 0 by omega]
  · exact Ppoly_deg x y hxy heq d (by omega)

private lemma Ppoly_def_lt {n : ℕ} (x y : Equiv.Perm (Fin n)) (hxy : bruhat x y) (hne : x ≠ y)
    (d : ℕ) (hd : 2 * d < invLen y - invLen x) :
    Ppoly n x y d =
      - ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
          polyMul (Rpoly n x z) (Ppoly n z y) d := by
  unfold Ppoly
  have hlt := bruhat_len_lt (invLen y) x y rfl hxy hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : invLen y - invLen x ≠ 0)
  rw [hm]
  have hd' : 2 * d < invLen y - invLen x := hd
  simp only [PpolyAux, if_neg hne, if_pos hxy, if_pos hd']
  congr 1
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have ⟨hxz, hzy, hzx⟩ := (Finset.mem_filter.mp hz).2
  have hlt1 := bruhat_len_lt (invLen z) x z rfl hxz hzx.symm
  have hle2 := bruhat_len_le hzy
  have hfun : PpolyAux m z y = (fun d' => PpolyAux (invLen y - invLen z) z y d') :=
    funext (fun d' => PpolyAux_eq m (invLen y - invLen z) z y (by omega) le_rfl d')
  rw [hfun]

private lemma Ppoly_kl {n : ℕ} :
    ∀ m : ℕ, ∀ x y : Equiv.Perm (Fin n), invLen y - invLen x = m → bruhat x y →
      ∀ k, k ≤ m →
        Ppoly n x y (m - k) =
          ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
            polyMul (Rpoly n x z) (Ppoly n z y) k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y hm hxy k hk
    by_cases heq : x = y
    · subst heq
      have hm0 : m = 0 := by omega
      subst hm0
      have hk0 : k = 0 := by omega
      subst hk0
      have hsing : Finset.univ.filter (fun z : Equiv.Perm (Fin n) => bruhat x z ∧ bruhat z x) = {x} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨h1, h2⟩
          by_contra hne
          have := bruhat_len_lt _ x z rfl h1 (Ne.symm hne)
          have := bruhat_len_lt _ z x rfl h2 hne
          omega
        · intro h; rw [h]; exact ⟨bruhat_refl x, bruhat_refl x⟩
      rw [hsing, Finset.sum_singleton]
      rw [show Rpoly n x x = (fun j => if j = 0 then 1 else 0) from funext (Rpoly_diag _ x rfl)]
      rw [polyMul_one_left]
    · -- x < y: let S(k) = ∑_{x < z ≤ y} (R_{x,z} * P_{z,y})(k). Prove S is anti-palindromic!
      set S : ℕ → ℤ := fun d =>
        ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
          polyMul (Rpoly n x z) (Ppoly n z y) d
      have hS_antipal : ∀ d, d ≤ m → S (m - d) = - S d := by
        intro d hd
        -- Compute S(m - d) using polyMul_rev, Rpoly_palindromic, IH on (z, y), and Rpoly_inversion
        have hstep1 : S (m - d) =
            ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
              (-1 : ℤ) ^ (invLen z - invLen x) *
                polyMul (Rpoly n x z)
                  (fun j => ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                    polyMul (Rpoly n z u) (Ppoly n u y) j) d := by
          refine Finset.sum_congr rfl (fun z hz => ?_)
          have ⟨hxz, hzy, hzx⟩ := (Finset.mem_filter.mp hz).2
          have hlt1 := bruhat_len_lt _ x z rfl hxz hzx.symm
          have hle2 := bruhat_len_le hzy
          have hsum_d : (invLen z - invLen x) + (invLen y - invLen z) = m := by omega
          have hrev := polyMul_rev (Rpoly n x z) (Ppoly n z y)
            (df := invLen z - invLen x) (dg := invLen y - invLen z)
            (Rpoly_deg _ z rfl x hxz) (Ppoly_deg_all z y hzy) (d := d) (by omega)
          rw [hsum_d] at hrev
          rw [← hrev]
          unfold polyMul
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h1 : i ≤ invLen z - invLen x
          · by_cases h2 : d - i ≤ invLen y - invLen z
            · simp only [if_pos h1, if_pos h2]
              rw [Rpoly_palindromic _ z rfl x hxz i h1, ← mul_assoc]
              congr 1
              exact ih (invLen y - invLen z) (by omega) z y rfl hzy (d - i) h2
            · simp only [if_pos h1, if_neg h2, mul_zero]
              -- Show RHS inner sum is 0 when d - i > invLen y - invLen z
              have hzero : (∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                  polyMul (Rpoly n z u) (Ppoly n u y) (d - i)) = 0 := by
                refine Finset.sum_eq_zero (fun u hu => ?_)
                have ⟨hzu, huy⟩ := (Finset.mem_filter.mp hu).2
                have hle3 := bruhat_len_le hzu
                have hle4 := bruhat_len_le huy
                unfold polyMul
                refine Finset.sum_eq_zero (fun j hj => ?_)
                have hj' : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                by_cases hj1 : invLen u - invLen z < j
                · rw [Rpoly_deg _ u rfl z hzu j hj1, zero_mul]
                · rw [Ppoly_deg_all u y huy (d - i - j) (by omega), mul_zero]
              unfold polyMul at hzero; rw [hzero, mul_zero, mul_zero]
          · simp only [if_neg h1, zero_mul]
            rw [Rpoly_deg _ z rfl x hxz i (by omega), zero_mul, mul_zero]
        -- Distribute polyMul over sum u, use polyMul_assoc, swap sums z and u, apply Rpoly_inversion
        have hstep2 : S (m - d) =
            ∑ u ∈ Finset.univ.filter (fun u => bruhat x u ∧ bruhat u y ∧ u ≠ x),
              polyMul (fun j => ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x),
                (-1 : ℤ) ^ (invLen z - invLen x) * polyMul (Rpoly n x z) (Rpoly n z u) j)
                (Ppoly n u y) d := by
          rw [hstep1]
          have hdist : ∀ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
              (-1 : ℤ) ^ (invLen z - invLen x) *
                polyMul (Rpoly n x z)
                  (fun j => ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                    polyMul (Rpoly n z u) (Ppoly n u y) j) d =
              ∑ u ∈ Finset.univ.filter (fun u => bruhat x u ∧ bruhat u y ∧ u ≠ x),
                if bruhat z u then
                  (-1 : ℤ) ^ (invLen z - invLen x) *
                    polyMul (polyMul (Rpoly n x z) (Rpoly n z u)) (Ppoly n u y) d
                else 0 := by
            intro z hz
            have ⟨hxz, _, hzx⟩ := (Finset.mem_filter.mp hz).2
            have hlin : polyMul (Rpoly n x z)
                (fun j => ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                  polyMul (Rpoly n z u) (Ppoly n u y) j) d =
                ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                  polyMul (Rpoly n x z) (polyMul (Rpoly n z u) (Ppoly n u y)) d := by
              unfold polyMul
              calc (∑ i ∈ Finset.range (d + 1), Rpoly n x z i *
                      ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                        ∑ j ∈ Finset.range (d - i + 1), Rpoly n z u j * Ppoly n u y (d - i - j))
                  = ∑ i ∈ Finset.range (d + 1),
                      ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                        Rpoly n x z i * ∑ j ∈ Finset.range (d - i + 1), Rpoly n z u j * Ppoly n u y (d - i - j) :=
                    Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
                _ = ∑ u ∈ Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y),
                      ∑ i ∈ Finset.range (d + 1),
                        Rpoly n x z i * ∑ j ∈ Finset.range (d - i + 1), Rpoly n z u j * Ppoly n u y (d - i - j) :=
                    sum_comm_int _ _ _
            rw [hlin, Finset.mul_sum]
            rw [← Finset.sum_filter]
            have hfilt : (Finset.univ.filter (fun u => bruhat x u ∧ bruhat u y ∧ u ≠ x)).filter (fun u => bruhat z u) =
                Finset.univ.filter (fun u => bruhat z u ∧ bruhat u y) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro ⟨⟨_, huy, _⟩, hzu⟩; exact ⟨hzu, huy⟩
              · intro ⟨hzu, huy⟩
                refine ⟨⟨bruhat_trans hxz hzu, huy, ?_⟩, hzu⟩
                intro hux; rw [hux] at hzu
                have := bruhat_len_lt _ x z rfl hxz hzx.symm
                have := bruhat_len_le hzu; omega
            rw [hfilt]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [polyMul_assoc]
          rw [Finset.sum_congr rfl hdist, sum_comm_int]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          have ⟨hxu, _, hux⟩ := (Finset.mem_filter.mp hu).2
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x)).filter (fun z => bruhat z u) =
              Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨⟨hxz, _, hzx⟩, hzu⟩; exact ⟨hxz, hzu, hzx⟩
            · intro ⟨hxz, hzu, hzx⟩; exact ⟨⟨hxz, bruhat_trans hzu (Finset.mem_filter.mp hu).2.2.1, hzx⟩, hzu⟩
          rw [hfilt]
          unfold polyMul
          calc (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x),
                  (-1 : ℤ) ^ (invLen z - invLen x) *
                    ∑ i ∈ Finset.range (d + 1),
                      (∑ j ∈ Finset.range (i + 1), Rpoly n x z j * Rpoly n z u (i - j)) * Ppoly n u y (d - i))
              = ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x),
                  ∑ i ∈ Finset.range (d + 1),
                    ((-1 : ℤ) ^ (invLen z - invLen x) *
                      (∑ j ∈ Finset.range (i + 1), Rpoly n x z j * Rpoly n z u (i - j))) * Ppoly n u y (d - i) := by
                refine Finset.sum_congr rfl (fun z _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
            _ = ∑ i ∈ Finset.range (d + 1),
                  ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x),
                    ((-1 : ℤ) ^ (invLen z - invLen x) *
                      (∑ j ∈ Finset.range (i + 1), Rpoly n x z j * Rpoly n z u (i - j))) * Ppoly n u y (d - i) :=
                sum_comm_int _ _ _
            _ = _ := Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
        rw [hstep2]
        -- For each u with x < u ≤ y, the inner sum over z ∈ (x, u] equals - R_{x,u} by Rpoly_inversion!
        have hinner : ∀ u ∈ Finset.univ.filter (fun u => bruhat x u ∧ bruhat u y ∧ u ≠ x),
            (fun j => ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x),
              (-1 : ℤ) ^ (invLen z - invLen x) * polyMul (Rpoly n x z) (Rpoly n z u) j) =
            fun j => - Rpoly n x u j := by
          intro u hu
          have ⟨hxu, _, hux⟩ := (Finset.mem_filter.mp hu).2
          funext j
          have hinv := Rpoly_inversion x u hxu j
          rw [if_neg (fun h => hux h.1.symm)] at hinv
          have hmem : x ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, bruhat_refl x, hxu⟩
          rw [← Finset.add_sum_erase _ _ hmem] at hinv
          have hRxx : (-1 : ℤ) ^ (invLen x - invLen x) * polyMul (Rpoly n x x) (Rpoly n x u) j =
              Rpoly n x u j := by
            rw [Nat.sub_self, pow_zero, one_mul,
              show Rpoly n x x = (fun k' => if k' = 0 then 1 else 0) from funext (Rpoly_diag _ x rfl),
              polyMul_one_left]
          rw [hRxx] at hinv
          have herase : (Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u)).erase x =
              Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x) := by
            ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [herase] at hinv
          omega
        have hstep3 : (∑ u ∈ Finset.univ.filter (fun u => bruhat x u ∧ bruhat u y ∧ u ≠ x),
            polyMul (fun j => ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z u ∧ z ≠ x),
              (-1 : ℤ) ^ (invLen z - invLen x) * polyMul (Rpoly n x z) (Rpoly n z u) j)
              (Ppoly n u y) d) = - S d := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [hinner u hu]
          unfold polyMul
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun i _ => neg_mul _ _)
        exact hstep3
      -- Now split off z = x from the RHS sum
      have hmem : x ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, bruhat_refl x, hxy⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hRxx : polyMul (Rpoly n x x) (Ppoly n x y) k = Ppoly n x y k := by
        rw [show Rpoly n x x = (fun j => if j = 0 then 1 else 0) from funext (Rpoly_diag _ x rfl),
          polyMul_one_left]
      have herase : (Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y)).erase x =
          Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x) := by
        ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hRxx, herase]
      change Ppoly n x y (m - k) = Ppoly n x y k + S k
      by_cases hlt : 2 * k < m
      · rw [Ppoly_deg x y hxy heq (m - k) (by omega), Ppoly_def_lt x y hxy heq k (by omega)]
        change (0 : ℤ) = - S k + S k; omega
      · by_cases heq2 : 2 * k = m
        · rw [Ppoly_deg x y hxy heq (m - k) (by omega), Ppoly_deg x y hxy heq k (by omega)]
          have hS0 := hS_antipal k hk
          rw [show m - k = k by omega] at hS0
          omega
        · have hgt : m < 2 * k := by omega
          rw [Ppoly_deg x y hxy heq k (by omega), Ppoly_def_lt x y hxy heq (m - k) (by omega)]
          have hS := hS_antipal k hk
          change - S (m - k) = 0 + S k
          omega

private lemma Ppoly_w0 {n : ℕ} (x : Equiv.Perm (Fin n)) (k : ℕ) :
    Ppoly n x (w0Perm n) k = if k = 0 then 1 else 0 := by
  have hmain : ∀ m : ℕ, ∀ u : Equiv.Perm (Fin n), invLen (w0Perm n) - invLen u = m →
      ∀ d, Ppoly n u (w0Perm n) d = if d = 0 then 1 else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u hm d
      by_cases hu : u = w0Perm n
      · subst hu; exact Ppoly_diag (w0Perm n) d
      · by_cases hd : m ≤ 2 * d
        · rw [Ppoly_deg u (w0Perm n) (bruhat_le_w0 u) hu d (by omega)]
          have hlt := bruhat_len_lt _ u (w0Perm n) rfl (bruhat_le_w0 u) hu
          simp [show d ≠ 0 by omega]
        · rw [Ppoly_def_lt u (w0Perm n) (bruhat_le_w0 u) hu d (by omega)]
          have hsum : (∑ z ∈ Finset.univ.filter (fun z => bruhat u z ∧ bruhat z (w0Perm n) ∧ z ≠ u),
              polyMul (Rpoly n u z) (Ppoly n z (w0Perm n)) d) =
              ∑ z ∈ Finset.univ.filter (fun z => bruhat u z ∧ bruhat z (w0Perm n) ∧ z ≠ u),
                Rpoly n u z d := by
            refine Finset.sum_congr rfl (fun z hz => ?_)
            have ⟨huz, _, hzu⟩ := (Finset.mem_filter.mp hz).2
            have hlt1 := bruhat_len_lt _ u z rfl huz hzu.symm
            have hle2 := bruhat_len_le (bruhat_le_w0 z)
            have hPz : Ppoly n z (w0Perm n) = fun j => if j = 0 then 1 else 0 :=
              funext (ih (invLen (w0Perm n) - invLen z) (by omega) z rfl)
            rw [hPz, polyMul_one_right]
          rw [hsum]
          have hall := Rpoly_sum_all m u hm d
          have hmem : u ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) := Finset.mem_univ u
          rw [← Finset.add_sum_erase _ _ hmem] at hall
          have hrest : (∑ z ∈ Finset.univ.erase u, Rpoly n u z d) =
              ∑ z ∈ Finset.univ.filter (fun z => bruhat u z ∧ bruhat z (w0Perm n) ∧ z ≠ u),
                Rpoly n u z d := by
            rw [Finset.sum_filter]
            rw [← Finset.sum_erase_add _ _ hmem]
            have hu0 : (if bruhat u u ∧ bruhat u (w0Perm n) ∧ u ≠ u then Rpoly n u u d else 0) = 0 := by
              simp
            rw [hu0, add_zero]
            refine Finset.sum_congr rfl (fun z hz => ?_)
            have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
            by_cases huz : bruhat u z
            · simp [huz, bruhat_le_w0 z, hzu]
            · simp [huz, Rpoly_zero_of_not_bruhat _ z rfl u huz d]
          rw [hrest, Rpoly_diag _ u rfl d] at hall
          have hlt := bruhat_len_lt _ u (w0Perm n) rfl (bruhat_le_w0 u) hu
          have hne_m : d ≠ invLen (w0Perm n) - invLen u := by omega
          simp only [if_neg hne_m] at hall
          by_cases hd0 : d = 0 <;> simp [hd0] at hall ⊢ <;> omega
  exact hmain (invLen (w0Perm n) - invLen x) x rfl k

/-! ### Section 6: Exact sign-trichotomy witnesses in S_4 and S_5 -/

private lemma Rpoly_zero_at_0 {n : ℕ} :
    ∀ m : ℕ, ∀ y : Equiv.Perm (Fin n), invLen y = m →
      ∀ x, bruhat x y → Rpoly n x y 0 = (-1 : ℤ) ^ (invLen y - invLen x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm x hxy
    by_cases hy1 : y = 1
    · subst hy1
      have hx1 : x = 1 := (bruhat_le_one_iff x).mp hxy
      subst hx1; simp [Rpoly_one]
    · obtain ⟨k, hk, hdesc_y⟩ := exists_right_descent y hy1
      set s := adjSwap k hk
      have hlen_ys : invLen (y * s) + 1 = m := by
        rw [← hm]; exact invLen_mul_adjSwap_lt y k hk hdesc_y
      have hlen_le := bruhat_len_le hxy
      rw [Rpoly_rec x y k hk hdesc_y 0]
      unfold L_op
      by_cases hdesc_x : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
      · simp only [if_pos hdesc_x]
        have hlen_xs : invLen (x * s) + 1 = invLen x := invLen_mul_adjSwap_lt x k hk hdesc_x
        have hxs_ys : bruhat (x * s) (y * s) := (bruhat_lifting_lt x y k hk hdesc_y hdesc_x).mp hxy
        rw [ih (invLen (y * s)) (by omega) (y * s) rfl (x * s) hxs_ys,
          show invLen (y * s) - invLen (x * s) = invLen y - invLen x by omega]
      · simp only [if_neg hdesc_x, mulQ, ↓reduceIte, add_zero, zero_sub]
        have hasc_x : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (not_lt.mp hdesc_x) (fun h => by
            have := congrArg Fin.val (x.injective h); dsimp at this; omega)
        have hx_ys : bruhat x (y * s) := (bruhat_lifting_gt x y k hk hdesc_y hasc_x).mp hxy
        have hlen_x_ys : invLen x ≤ invLen (y * s) := bruhat_len_le hx_ys
        rw [ih (invLen (y * s)) (by omega) (y * s) rfl x hx_ys]
        rw [show invLen y - invLen x = (invLen (y * s) - invLen x) + 1 by omega, pow_succ]
        omega

private lemma Ppoly_at_0 {n : ℕ} :
    ∀ m : ℕ, ∀ x y : Equiv.Perm (Fin n), invLen y - invLen x = m → bruhat x y →
      Ppoly n x y 0 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y hm hxy
    by_cases heq : x = y
    · subst heq; rw [Ppoly_diag]; rfl
    · have hlt := bruhat_len_lt _ x y rfl hxy heq
      rw [Ppoly_def_lt x y hxy heq 0 (by omega)]
      have hsum : (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
          polyMul (Rpoly n x z) (Ppoly n z y) 0) =
          ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x),
            (-1 : ℤ) ^ (invLen z - invLen x) := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        have ⟨hxz, hzy, hzx⟩ := (Finset.mem_filter.mp hz).2
        have hlt1 := bruhat_len_lt _ x z rfl hxz hzx.symm
        have hle2 := bruhat_len_le hzy
        unfold polyMul
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
        rw [Rpoly_zero_at_0 _ z rfl x hxz, ih (invLen y - invLen z) (by omega) z y rfl hzy, mul_one]
      rw [hsum]
      -- Use Rpoly_inversion at d = 0: ∑_{x ≤ z ≤ y} (-1)^(len z - len x) * R(x,z,0) * R(z,y,0) = 0
      have hinv := Rpoly_inversion x y hxy 0
      rw [if_neg (fun h => heq h.1)] at hinv
      have hinv2 : (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
          (-1 : ℤ) ^ (invLen z - invLen x) * polyMul (Rpoly n x z) (Rpoly n z y) 0) =
          (-1 : ℤ) ^ (invLen y - invLen x) *
            ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
              (-1 : ℤ) ^ (invLen z - invLen x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z hz => ?_)
        have ⟨hxz, hzy⟩ := (Finset.mem_filter.mp hz).2
        have hle1 := bruhat_len_le hxz
        have hle2 := bruhat_len_le hzy
        unfold polyMul
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
        rw [Rpoly_zero_at_0 _ z rfl x hxz, Rpoly_zero_at_0 _ y rfl z hzy]
        rw [← mul_assoc, neg_one_pow_sq, one_mul]
        rw [show invLen y - invLen z = (invLen y - invLen x) - (invLen z - invLen x) by omega]
        exact neg_one_pow_sub_eq (by omega)
      rw [hinv2] at hinv
      have htot0 : (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
          (-1 : ℤ) ^ (invLen z - invLen x)) = 0 := by
        have := congrArg ((-1 : ℤ) ^ (invLen y - invLen x) * ·) hinv
        rw [← mul_assoc, neg_one_pow_sq, one_mul, mul_zero] at this
        exact this
      have hmem : x ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, bruhat_refl x, hxy⟩
      rw [← Finset.add_sum_erase _ _ hmem] at htot0
      have herase : (Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y)).erase x =
          Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y ∧ z ≠ x) := by
        ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [herase, Nat.sub_self, pow_zero] at htot0
      omega

private lemma Ppoly_len_le_two {n : ℕ} (x y : Equiv.Perm (Fin n)) (hxy : bruhat x y)
    (hlen : invLen y - invLen x ≤ 2) (k : ℕ) :
    Ppoly n x y k = if k = 0 then 1 else 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Ppoly_at_0 _ x y rfl hxy]
  · simp only [if_neg hk0]
    by_cases heq : x = y
    · subst heq; rw [Ppoly_diag]; simp [hk0]
    · exact Ppoly_deg x y hxy heq k (by omega)

-- Helper: build explicit permutations of Fin 4 and Fin 5 cleanly
private def mkPerm4 (a b c d : Fin 4) (f : Fin 4 → Fin 4)
    (h1 : ∀ i : Fin 4, f (if i = 0 then a else if i = 1 then b else if i = 2 then c else d) = i)
    (h2 : ∀ i : Fin 4, (if f i = 0 then a else if f i = 1 then b else if f i = 2 then c else d) = i) :
    Equiv.Perm (Fin 4) where
  toFun i := if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  invFun := f
  left_inv := h1
  right_inv := h2

private lemma witness_S4 :
    ∃ x y : Equiv.Perm (Fin 4), bruhat x y ∧
      (∑ k ∈ Finset.range (invLen y - invLen x + 1), Ppoly 4 x y k) = 2 ∧
      (∑ k ∈ Finset.range (invLen y - invLen x + 1), Ppoly 4 x y k * (-1 : ℤ) ^ k) = 0 := by
  -- x = s_1 = (0, 2, 1, 3), y = s_1 * s_0 * s_2 * s_1 = (2, 3, 0, 1)
  let s0 : Equiv.Perm (Fin 4) := adjSwap 0 (by decide)
  let s1 : Equiv.Perm (Fin 4) := adjSwap 1 (by decide)
  let s2 : Equiv.Perm (Fin 4) := adjSwap 2 (by decide)
  let x : Equiv.Perm (Fin 4) := s1
  let y : Equiv.Perm (Fin 4) := s1 * s0 * s2 * s1
  have hxy : bruhat x y := by decide
  have hlen_x : invLen x = 1 := by decide
  have hlen_y : invLen y = 4 := by decide
  have hdiff : invLen y - invLen x = 3 := by omega
  -- Compute Ppoly 4 x y at k = 0, 1, 2, 3
  have hP0 : Ppoly 4 x y 0 = 1 := Ppoly_at_0 _ x y rfl hxy
  have hP2 : Ppoly 4 x y 2 = 0 := Ppoly_deg x y hxy (by decide) 2 (by omega)
  have hP3 : Ppoly 4 x y 3 = 0 := Ppoly_deg x y hxy (by decide) 3 (by omega)
  have hP1 : Ppoly 4 x y 1 = 1 := by
    rw [Ppoly_def_lt x y hxy (by decide) 1 (by omega)]
    -- Every z in (x, y] has invLen y - invLen z ≤ 2, so Ppoly 4 z y = 1!
    have hsimp : (∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhat x z ∧ bruhat z y ∧ z ≠ x),
        polyMul (Rpoly 4 x z) (Ppoly 4 z y) 1) =
        ∑ z ∈ Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhat x z ∧ bruhat z y ∧ z ≠ x),
          Rpoly 4 x z 1 := by
      refine Finset.sum_congr rfl (fun z hz => ?_)
      have ⟨hxz, hzy, hzx⟩ := (Finset.mem_filter.mp hz).2
      have hlt1 := bruhat_len_lt _ x z rfl hxz hzx.symm
      have hPz : Ppoly 4 z y = fun j => if j = 0 then 1 else 0 :=
        funext (Ppoly_len_le_two z y hzy (by omega))
      rw [hPz, polyMul_one_right]
    rw [hsimp]
    -- Enumerate the 9 elements of (x, y] in S_4
    let z1 : Equiv.Perm (Fin 4) := s1 * s0
    let z2 : Equiv.Perm (Fin 4) := s1 * s2
    let z3 : Equiv.Perm (Fin 4) := s0 * s1
    let z4 : Equiv.Perm (Fin 4) := s2 * s1
    let z5 : Equiv.Perm (Fin 4) := s1 * s0 * s2
    let z6 : Equiv.Perm (Fin 4) := s0 * s2 * s1
    let z7 : Equiv.Perm (Fin 4) := s1 * s0 * s1
    let z8 : Equiv.Perm (Fin 4) := s1 * s2 * s1
    have hfilt : Finset.univ.filter (fun z : Equiv.Perm (Fin 4) => bruhat x z ∧ bruhat z y ∧ z ≠ x) =
        {z1, z2, z3, z4, z5, z6, z7, z8, y} := by decide
    rw [hfilt]
    have hval : (∑ z ∈ ({z1, z2, z3, z4, z5, z6, z7, z8, y} : Finset (Equiv.Perm (Fin 4))),
        Rpoly 4 x z 1) = -1 := by decide
    rw [hval]; rfl
  refine ⟨x, y, hxy, ?_, ?_⟩
  · rw [hdiff]
    simp [Finset.sum_range_succ, hP0, hP1, hP2, hP3]
  · rw [hdiff]
    simp [Finset.sum_range_succ, hP0, hP1, hP2, hP3]

private lemma witness_S5 :
    ∃ x y : Equiv.Perm (Fin 5), bruhat x y ∧
      (∑ k ∈ Finset.range (invLen y - invLen x + 1), Ppoly 5 x y k) = 3 ∧
      (∑ k ∈ Finset.range (invLen y - invLen x + 1), Ppoly 5 x y k * (-1 : ℤ) ^ k) = -1 := by
  let s0 : Equiv.Perm (Fin 5) := adjSwap 0 (by decide)
  let s1 : Equiv.Perm (Fin 5) := adjSwap 1 (by decide)
  let s2 : Equiv.Perm (Fin 5) := adjSwap 2 (by decide)
  let s3 : Equiv.Perm (Fin 5) := adjSwap 3 (by decide)
  let x : Equiv.Perm (Fin 5) := s1 * s2
  let y : Equiv.Perm (Fin 5) := s1 * s0 * s2 * s1 * s3 * s2
  have hxy : bruhat x y := by decide
  have hlen_x : invLen x = 2 := by decide
  have hlen_y : invLen y = 6 := by decide
  have hdiff : invLen y - invLen x = 4 := by omega
  have hP0 : Ppoly 5 x y 0 = 1 := Ppoly_at_0 _ x y rfl hxy
  have hP2 : Ppoly 5 x y 2 = 0 := Ppoly_deg x y hxy (by decide) 2 (by omega)
  have hP3 : Ppoly 5 x y 3 = 0 := Ppoly_deg x y hxy (by decide) 3 (by omega)
  have hP4 : Ppoly 5 x y 4 = 0 := Ppoly_deg x y hxy (by decide) 4 (by omega)
  let a1 : Equiv.Perm (Fin 5) := s1 * s2 * s3
  let a2 : Equiv.Perm (Fin 5) := s1 * s3 * s2
  let a3 : Equiv.Perm (Fin 5) := s1 * s2 * s1
  let a4 : Equiv.Perm (Fin 5) := s0 * s1 * s2
  let a5 : Equiv.Perm (Fin 5) := s1 * s0 * s2
  let b1 : Equiv.Perm (Fin 5) := s1 * s2 * s3 * s2
  let b2 : Equiv.Perm (Fin 5) := s1 * s2 * s1 * s3
  let b3 : Equiv.Perm (Fin 5) := s2 * s1 * s3 * s2
  let b4 : Equiv.Perm (Fin 5) := s0 * s1 * s3 * s2
  let b5 : Equiv.Perm (Fin 5) := s0 * s1 * s2 * s1
  let b6 : Equiv.Perm (Fin 5) := s1 * s0 * s2 * s3
  let b7 : Equiv.Perm (Fin 5) := s1 * s0 * s3 * s2
  let b8 : Equiv.Perm (Fin 5) := s0 * s1 * s0 * s2
  let b9 : Equiv.Perm (Fin 5) := s1 * s0 * s2 * s1
  let c1 : Equiv.Perm (Fin 5) := s1 * s2 * s1 * s3 * s2
  let c2 : Equiv.Perm (Fin 5) := s0 * s2 * s1 * s3 * s2
  let c3 : Equiv.Perm (Fin 5) := s1 * s0 * s2 * s3 * s2
  let c4 : Equiv.Perm (Fin 5) := s0 * s1 * s0 * s3 * s2
  let c5 : Equiv.Perm (Fin 5) := s1 * s0 * s2 * s1 * s3
  let c6 : Equiv.Perm (Fin 5) := s0 * s1 * s0 * s2 * s1
  let S21 : Finset (Equiv.Perm (Fin 5)) :=
    {a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6, y}
  have hfilt : Finset.univ.filter (fun z : Equiv.Perm (Fin 5) => bruhat x z ∧ bruhat z y ∧ z ≠ x) = S21 := by
    decide
  have hP_len3 : ∀ a ∈ ({a1, a2, a3, a4, a5} : Finset (Equiv.Perm (Fin 5))),
      Ppoly 5 a y 1 = - ∑ z ∈ S21.filter (fun z => bruhat a z ∧ z ≠ a), Rpoly 5 a z 1 := by
    intro a ha
    have ha_props : bruhat a y ∧ a ≠ y ∧ invLen a = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Ppoly_def_lt a y ha_props.1 ha_props.2.1 1 (by omega)]
    have hsub : Finset.univ.filter (fun z : Equiv.Perm (Fin 5) => bruhat a z ∧ bruhat z y ∧ z ≠ a) =
        S21.filter (fun z => bruhat a z ∧ z ≠ a) := by
      rw [← hfilt]
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxa : bruhat x a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
      constructor
      · intro ⟨haz, hzy, hza⟩
        refine ⟨⟨bruhat_trans hxa haz, hzy, ?_⟩, haz, hza⟩
        intro hzx; subst hzx
        have := bruhat_len_le haz; omega
      · intro ⟨⟨_, hzy, _⟩, haz, hza⟩; exact ⟨haz, hzy, hza⟩
    rw [hsub]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have ⟨hS, haz, hza⟩ := Finset.mem_filter.mp hz
    have hzy : bruhat z y := by
      rw [← hfilt] at hS; exact (Finset.mem_filter.mp hS).2.2.1
    have hlt := bruhat_len_lt _ a z rfl haz hza.symm
    have hPz : Ppoly 5 z y = fun j => if j = 0 then 1 else 0 :=
      funext (Ppoly_len_le_two z y hzy (by omega))
    rw [hPz, polyMul_one_right]
  have hPa1 : Ppoly 5 a1 y 1 = 0 := by rw [hP_len3 a1 (by simp)]; decide
  have hPa2 : Ppoly 5 a2 y 1 = 1 := by rw [hP_len3 a2 (by simp)]; decide
  have hPa3 : Ppoly 5 a3 y 1 = 1 := by rw [hP_len3 a3 (by simp)]; decide
  have hPa4 : Ppoly 5 a4 y 1 = 0 := by rw [hP_len3 a4 (by simp)]; decide
  have hPa5 : Ppoly 5 a5 y 1 = 1 := by rw [hP_len3 a5 (by simp)]; decide
  have hP1 : Ppoly 5 x y 1 = 2 := by
    rw [Ppoly_def_lt x y hxy (by decide) 1 (by omega), hfilt]
    have hterm : ∀ z ∈ S21,
        polyMul (Rpoly 5 x z) (Ppoly 5 z y) 1 =
          Rpoly 5 x z 0 * (if z = a2 ∨ z = a3 ∨ z = a5 then 1 else 0) + Rpoly 5 x z 1 := by
      intro z hz
      have hzy : bruhat z y := by
        rw [← hfilt] at hz; exact (Finset.mem_filter.mp hz).2.2.1
      have hPz0 : Ppoly 5 z y 0 = 1 := Ppoly_at_0 _ z y rfl hzy
      unfold polyMul
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, hPz0, mul_one]
      have hPz1 : Ppoly 5 z y 1 = if z = a2 ∨ z = a3 ∨ z = a5 then 1 else 0 := by
        simp only [S21, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPa1]; decide
        · rw [hPa2]; decide
        · rw [hPa3]; decide
        · rw [hPa4]; decide
        · rw [hPa5]; decide
        all_goals
          (rw [Ppoly_len_le_two _ y hzy (by decide) 1]; decide)
      rw [hPz1]
    rw [Finset.sum_congr rfl hterm]
    have hval : (∑ z ∈ S21,
        (Rpoly 5 x z 0 * (if z = a2 ∨ z = a3 ∨ z = a5 then 1 else 0) + Rpoly 5 x z 1)) = -2 := by
      decide
    rw [hval]; rfl
  refine ⟨x, y, hxy, ?_, ?_⟩
  · rw [hdiff]
    simp [Finset.sum_range_succ, hP0, hP1, hP2, hP3, hP4]
  · rw [hdiff]
    simp [Finset.sum_range_succ, hP0, hP1, hP2, hP3, hP4]

/-! ### Final assembly of `OMA.solution` -/

private theorem part2 (n : ℕ) :
    let len : Equiv.Perm (Fin n) → ℕ := fun w =>
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card
    let bruhat' : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop := fun x y =>
      ∀ i j : Fin n,
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).card ≤
        (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ y a)).card
    ∃ (R P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ → ℤ),
      (∀ x k, R x x k = if k = 0 then 1 else 0) ∧
      (∀ x y, ¬ bruhat' x y → ∀ k, R x y k = 0) ∧
      (∀ x y, bruhat' x y → ∀ k, len y - len x < k → R x y k = 0) ∧
      (∀ (x y : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n),
        let s : Equiv.Perm (Fin n) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
        y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩ →
        ∀ d : ℕ,
          R x y d =
            if x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ then
              R (x * s) (y * s) d
            else
              (if d = 0 then 0 else R (x * s) (y * s) (d - 1)) +
              (if d = 0 then 0 else R x (y * s) (d - 1)) - R x (y * s) d) ∧
      (∀ x y, bruhat' x y →
        (∑ k ∈ Finset.range (len y - len x + 1), R x y k) = if x = y then 1 else 0) ∧
      (∀ x y, bruhat' x y → ∀ k, k ≤ len y - len x →
        R x y (len y - len x - k) = (-1 : ℤ) ^ (len y - len x) * R x y k) ∧
      (∀ x y, bruhat' x y → ∀ d, d ≤ len y - len x →
        (∑ z ∈ Finset.univ.filter (fun z => bruhat' x z ∧ bruhat' z y),
          (-1 : ℤ) ^ (len z - len x) * ∑ i ∈ Finset.range (d + 1), R x z i * R z y (d - i)) =
          if x = y ∧ d = 0 then 1 else 0) ∧
      (∀ x k, P x x k = if k = 0 then 1 else 0) ∧
      (∀ x y, ¬ bruhat' x y → ∀ k, P x y k = 0) ∧
      (∀ x y, bruhat' x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P x y k = 0) ∧
      (∀ x y, bruhat' x y → ∀ k, k ≤ len y - len x →
        P x y (len y - len x - k) =
          ∑ z ∈ Finset.univ.filter (fun z => bruhat' x z ∧ bruhat' z y),
            ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) ∧
      (∀ x : Equiv.Perm (Fin n),
        let w0 : Equiv.Perm (Fin n) :=
          { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
            invFun := fun i => ⟨n - 1 - i.val, by omega⟩
            left_inv := fun i => Fin.ext (by dsimp only; omega)
            right_inv := fun i => Fin.ext (by dsimp only; omega) }
        bruhat' x w0 ∧
        (∀ k, P x w0 k = if k = 0 then 1 else 0) ∧
        (∑ k ∈ Finset.range (len w0 - len x + 1), P x w0 k) = 1 ∧
        (∑ k ∈ Finset.range (len w0 - len x + 1), P x w0 k * (-1 : ℤ) ^ k) = 1) ∧
      (n = 4 → ∃ x y : Equiv.Perm (Fin n), bruhat' x y ∧
        (∑ k ∈ Finset.range (len y - len x + 1), P x y k) = 2 ∧
        (∑ k ∈ Finset.range (len y - len x + 1), P x y k * (-1 : ℤ) ^ k) = 0) ∧
      (n = 5 → ∃ x y : Equiv.Perm (Fin n), bruhat' x y ∧
        (∑ k ∈ Finset.range (len y - len x + 1), P x y k) = 3 ∧
        (∑ k ∈ Finset.range (len y - len x + 1), P x y k * (-1 : ℤ) ^ k) = -1) := by
  refine ⟨Rpoly n, Ppoly n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x k => Rpoly_diag _ x rfl k
  · exact fun x y hxy k => Rpoly_zero_of_not_bruhat _ y rfl x hxy k
  · exact fun x y hxy k hk => Rpoly_deg _ y rfl x hxy k hk
  · intro x y k hk s hdesc d
    exact Rpoly_rec x y k hk hdesc d
  · exact fun x y hxy => Rpoly_eval_one _ y rfl x hxy
  · exact fun x y hxy k hk => Rpoly_palindromic _ y rfl x hxy k hk
  · exact fun x y hxy d _ => Rpoly_inversion x y hxy d
  · exact Ppoly_diag
  · exact Ppoly_zero
  · exact Ppoly_deg
  · exact fun x y hxy k hk => Ppoly_kl _ x y rfl hxy k hk
  · intro x
    change bruhat x (w0Perm n) ∧
      (∀ k, Ppoly n x (w0Perm n) k = if k = 0 then 1 else 0) ∧
      (∑ k ∈ Finset.range (invLen (w0Perm n) - invLen x + 1), Ppoly n x (w0Perm n) k) = 1 ∧
      (∑ k ∈ Finset.range (invLen (w0Perm n) - invLen x + 1), Ppoly n x (w0Perm n) k * (-1 : ℤ) ^ k) = 1
    refine ⟨bruhat_le_w0 x, Ppoly_w0 x, ?_, ?_⟩
    · rw [Finset.sum_eq_single 0]
      · simp [Ppoly_w0]
      · intro k _ hk; simp [Ppoly_w0, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    · rw [Finset.sum_eq_single 0]
      · simp [Ppoly_w0]
      · intro k _ hk; simp [Ppoly_w0, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  · intro hn; subst hn; exact witness_S4
  · intro hn; subst hn; exact witness_S5

end OMA.P_mo_433731

theorem OMA.solution : type_of% @OMA.S_mo_433731.main :=
  ⟨OMA.P_mo_433731.part1, OMA.P_mo_433731.part2⟩
