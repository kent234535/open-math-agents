import OMAStatements.S_mo_319442

namespace OMA.S_mo_319442

/-! ### Part 1: `sumFin` Algebra & General Cartan-Matrix Theory of $\rho'$ -/

private theorem sumFin_congr {r : Nat} {f g : Fin r → Int} (h : ∀ i : Fin r, f i = g i) :
    sumFin r f = sumFin r g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_add {r : Nat} (f g : Fin r → Int) :
    sumFin r (fun i => f i + g i) = sumFin r f + sumFin r g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_sub {r : Nat} (f g : Fin r → Int) :
    sumFin r (fun i => f i - g i) = sumFin r f - sumFin r g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_const_one (r : Nat) : sumFin r (fun _ => (1 : Int)) = (r : Int) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_nonneg {r : Nat} (f : Fin r → Int) (h : ∀ i : Fin r, 0 ≤ f i) :
    0 ≤ sumFin r f := by
  induction r with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

private theorem sumFin_zero {r : Nat} : sumFin r (fun _ => (0 : Int)) = 0 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih, Int.add_zero]

private theorem sumFin_ite_eq {r : Nat} (i : Fin r) (c : Int) :
    sumFin r (fun j => if j = i then c else 0) = c := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumFin]
    by_cases hk : i.val = k
    · have hi : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i := Fin.ext hk.symm
      rw [if_pos hi]
      have hz : sumFin k (fun j : Fin k =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero
        · intro j
          have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ i := by
            intro heq
            have hv : j.val = i.val := congrArg Fin.val heq
            omega
          rw [if_neg hne]
      rw [hz, Int.zero_add]
    · have hlt : i.val < k := by omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := by
        intro heq
        have hv : k = i.val := congrArg Fin.val heq
        omega
      rw [if_neg hne, Int.add_zero]
      have hcongr : sumFin k (fun j : Fin k =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i then c else 0) =
        sumFin k (fun j : Fin k => if j = ⟨i.val, hlt⟩ then c else 0) := by
        apply sumFin_congr
        intro j
        by_cases hj : j = ⟨i.val, hlt⟩
        · have hj' : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i := by
            have hv : j.val = i.val := congrArg Fin.val hj
            exact Fin.ext hv
          rw [if_pos hj, if_pos hj']
        · have hj' : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ i := by
            intro heq; apply hj; have hv : j.val = i.val := congrArg Fin.val heq; exact Fin.ext hv
          rw [if_neg hj, if_neg hj']
      rw [hcongr]
      exact ih ⟨i.val, hlt⟩

private theorem corootPair_sub {r : Nat} (C : CartanDatum r) (u v : RootVec r) (i : Fin r) :
    corootPair C (rootSub u v) i = corootPair C u i - corootPair C v i := by
  simp only [corootPair, rootSub]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro j
  exact Int.sub_mul (u j) (v j) (C.A j i)

private theorem corootPair_sumSimple {r : Nat} (C : CartanDatum r) (i : Fin r) :
    corootPair C (sumSimpleRoots r) i = 2 - dynkinValency C i := by
  simp only [corootPair, sumSimpleRoots, dynkinValency]
  have h1 : sumFin r (fun j => 1 * C.A j i) =
      sumFin r (fun j => (if j = i then C.A i i else 0) - (if j = i then 0 else -C.A j i)) := by
    apply sumFin_congr
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h1, sumFin_sub, sumFin_ite_eq, C.diag_two]

private theorem part1_general (r : Nat) (C : CartanDatum r) (twoRho : RootVec r)
    (hRho : ∀ i : Fin r, corootPair C twoRho i = 2) :
    let twoRho' := twoRhoPrimeOf twoRho
    (∀ i : Fin r, corootPair C twoRho' i = dynkinValency C i) ∧
    IsDominant C twoRho' ∧
    rootHeight twoRho' = rootHeight twoRho - (r : Int) ∧
    (∀ i : Fin r, simpleRefl C i twoRho = rootSub twoRho (rootScale 2 (simpleRoot i))) ∧
    (∀ i : Fin r, simpleRefl C i twoRho' = rootSub twoRho' (rootScale (dynkinValency C i) (simpleRoot i))) ∧
    (IsHalfIntegral C twoRho' ↔ ∀ i : Fin r, dynkinValency C i % 2 = 0) := by
  dsimp only
  have hpair : ∀ i : Fin r, corootPair C (twoRhoPrimeOf twoRho) i = dynkinValency C i := by
    intro i
    simp only [twoRhoPrimeOf]
    rw [corootPair_sub, hRho i, corootPair_sumSimple]
    omega
  refine ⟨hpair, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hpair i]
    apply sumFin_nonneg
    intro j
    by_cases hj : j = i
    · rw [if_pos hj]; exact Int.le_refl 0
    · rw [if_neg hj]
      have hle := C.off_nonpos j i hj
      omega
  · change sumFin r (fun j => twoRho j - 1) = sumFin r twoRho - (r : Int)
    rw [sumFin_sub, sumFin_const_one]
  · intro i
    simp only [simpleRefl, hRho i]
  · intro i
    simp only [simpleRefl, hpair i]
  · constructor
    · intro h i
      rw [← hpair i]
      exact h i
    · intro h i
      rw [hpair i]
      exact h i

/-! ### Part 2: Complete Infinite Family Type $A_n$ ($n \ge 1$) -/

private def cartanA (n : Nat) : CartanDatum n where
  A := cartanAMat n
  diag_two i := by simp [cartanAMat]
  off_nonpos i j hij := by
    have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    simp only [cartanAMat, if_neg hne]
    split <;> omega
  sym_zero i j h := by
    simp only [cartanAMat] at h ⊢
    by_cases h1 : i.val = j.val
    · rw [if_pos h1] at h; omega
    · have h1' : j.val ≠ i.val := fun e => h1 e.symm
      rw [if_neg h1] at h
      rw [if_neg h1']
      by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · rw [if_pos h2] at h; omega
      · have h2' : ¬(j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
          intro hc; apply h2; cases hc with | inl a => exact Or.inr a | inr b => exact Or.inl b
        rw [if_neg h2']

private theorem sumFin_interval_aux (m a b : Nat) :
    sumFin m (fun k : Fin m => if a ≤ k.val ∧ k.val ≤ b then (1 : Int) else 0) =
      if a < m ∧ a ≤ b then
        if b < m then ((b - a + 1 : Nat) : Int) else ((m - a : Nat) : Int)
      else 0 := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    by_cases h1 : a ≤ k ∧ k ≤ b
    · rw [if_pos h1]
      by_cases h2 : a < k ∧ a ≤ b
      · rw [if_pos h2]
        have hb : ¬(b < k) := by omega
        rw [if_neg hb]
        have h3 : a < k + 1 ∧ a ≤ b := by omega
        rw [if_pos h3]
        by_cases h4 : b < k + 1
        · rw [if_pos h4]; omega
        · rw [if_neg h4]; omega
      · rw [if_neg h2]
        have ha : a = k := by omega
        have h3 : a < k + 1 ∧ a ≤ b := by omega
        rw [if_pos h3]
        by_cases h4 : b < k + 1
        · rw [if_pos h4]; omega
        · rw [if_neg h4]; omega
    · rw [if_neg h1]
      by_cases h2 : a < k ∧ a ≤ b
      · rw [if_pos h2]
        have hb : b < k := by omega
        rw [if_pos hb]
        have h3 : a < k + 1 ∧ a ≤ b := by omega
        have h4 : b < k + 1 := by omega
        rw [if_pos h3, if_pos h4]; omega
      · rw [if_neg h2]
        have h3 : ¬(a < k + 1 ∧ a ≤ b) := by omega
        rw [if_neg h3]; omega

private theorem rootHeight_intervalRoot (n a b : Nat) (hab : a ≤ b) (hb : b < n) :
    rootHeight (intervalRoot n a b) = ((b - a + 1 : Nat) : Int) := by
  change sumFin n (fun k : Fin n => if a ≤ k.val ∧ k.val ≤ b then (1 : Int) else 0) = _
  rw [sumFin_interval_aux n a b]
  have h1 : a < n ∧ a ≤ b := by omega
  rw [if_pos h1, if_pos hb]

private theorem posRootsAFrom_length (n a m : Nat) :
    (posRootsAFrom n a m).length = if a < m then m - a else 0 := by
  induction m with
  | zero => simp [posRootsAFrom]
  | succ k ih =>
    simp only [posRootsAFrom]
    by_cases ha : a ≤ k
    · rw [if_pos ha, List.length_cons, ih]
      by_cases hlt : a < k
      · rw [if_pos hlt, if_pos (by omega : a < k + 1)]; omega
      · rw [if_neg hlt, if_pos (by omega : a < k + 1)]; omega
    · rw [if_neg ha, ih, if_neg (by omega : ¬(a < k)), if_neg (by omega : ¬(a < k + 1))]

private theorem posRootsAAux_length (n k : Nat) (hk : k ≤ n) :
    2 * (posRootsAAux n k).length = k * (2 * n - k + 1) := by
  induction k with
  | zero => simp [posRootsAAux]
  | succ j ih =>
    simp only [posRootsAAux, List.length_append, posRootsAFrom_length]
    rw [if_pos (by omega : j < n)]
    have ih' := ih (by omega)
    have hmul : 2 * (n - j + (posRootsAAux n j).length) =
        2 * (n - j) + 2 * (posRootsAAux n j).length := Nat.mul_add 2 _ _
    rw [hmul, ih']
    have h1 : j * (2 * n - j + 1) + 2 * (n - j) = (j + 1) * (2 * n - (j + 1) + 1) := by
      have hsub1 : 2 * n - j + 1 = (2 * n - (j + 1) + 1) + 1 := by omega
      have hstep : (j + 1) * (2 * n - (j + 1) + 1) =
          j * (2 * n - (j + 1) + 1) + (2 * n - (j + 1) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsub1, Nat.mul_add, Nat.mul_one, hstep]
      omega
    omega

private theorem nonSimpleRootsAFrom_length (n a m : Nat) (hm : m ≤ n) :
    ((posRootsAFrom n a m).filter (fun v => decide (2 ≤ rootHeight v))).length =
      if a + 1 < m then m - a - 1 else 0 := by
  induction m with
  | zero => simp [posRootsAFrom]
  | succ k ih =>
    simp only [posRootsAFrom]
    by_cases ha : a ≤ k
    · rw [if_pos ha, List.filter_cons]
      have hht := rootHeight_intervalRoot n a k ha (by omega)
      by_cases hlt : a < k
      · have hd : decide (2 ≤ rootHeight (intervalRoot n a k)) = true := by
          rw [hht]; exact decide_eq_true (by omega)
        simp only [hd, ite_true, List.length_cons]
        rw [ih (by omega)]
        by_cases h1 : a + 1 < k
        · rw [if_pos h1, if_pos (by omega : a + 1 < k + 1)]; omega
        · rw [if_neg h1, if_pos (by omega : a + 1 < k + 1)]; omega
      · have hd : decide (2 ≤ rootHeight (intervalRoot n a k)) = false := by
          rw [hht]; exact decide_eq_false (by omega)
        simp only [hd, Bool.false_eq_true, ite_false]
        rw [ih (by omega), if_neg (by omega : ¬(a + 1 < k)), if_neg (by omega : ¬(a + 1 < k + 1))]
    · rw [if_neg ha, ih (by omega), if_neg (by omega : ¬(a + 1 < k)),
          if_neg (by omega : ¬(a + 1 < k + 1))]

private theorem nonSimpleRootsAAux_length (n k : Nat) (hk : k ≤ n) :
    2 * ((posRootsAAux n k).filter (fun v => decide (2 ≤ rootHeight v))).length =
      k * (2 * n - k - 1) := by
  induction k with
  | zero => simp [posRootsAAux]
  | succ j ih =>
    simp only [posRootsAAux, List.filter_append, List.length_append,
               nonSimpleRootsAFrom_length n j n (Nat.le_refl n)]
    have ih' := ih (by omega)
    have hmul : 2 * ((if j + 1 < n then n - j - 1 else 0) +
        ((posRootsAAux n j).filter (fun v => decide (2 ≤ rootHeight v))).length) =
      2 * (if j + 1 < n then n - j - 1 else 0) +
      2 * ((posRootsAAux n j).filter (fun v => decide (2 ≤ rootHeight v))).length := Nat.mul_add 2 _ _
    rw [hmul, ih']
    by_cases hlt : j + 1 < n
    · rw [if_pos hlt]
      have hsub1 : 2 * n - j - 1 = (2 * n - (j + 1) - 1) + 1 := by omega
      rw [hsub1, Nat.mul_add, Nat.mul_one]
      have hstep : (j + 1) * (2 * n - (j + 1) - 1) =
          j * (2 * n - (j + 1) - 1) + (2 * n - (j + 1) - 1) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [if_neg hlt]
      have hjn : j + 1 = n := by omega
      have h2 : 2 * n - (j + 1) - 1 = n - 1 := by omega
      have h3 : 2 * n - j - 1 = n := by omega
      rw [h2, h3]
      have h4 : (j + 1) * (n - 1) = j * (n - 1) + (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
      have h5 : j * n = j * (n - 1) + j := by
        conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega

private theorem sumRoots_append {r : Nat} (l₁ l₂ : List (RootVec r)) (k : Fin r) :
    sumRoots (l₁ ++ l₂) k = sumRoots l₁ k + sumRoots l₂ k := by
  induction l₁ with
  | nil => simp [sumRoots, rootZero]
  | cons v vs ih =>
    simp only [List.cons_append, sumRoots, rootAdd, ih]
    omega

private theorem sumRoots_posRootsAFrom (n a m : Nat) (k : Fin n) :
    sumRoots (posRootsAFrom n a m) k =
      if a ≤ k.val ∧ k.val < m then ((m - k.val : Nat) : Int) else 0 := by
  induction m with
  | zero => simp [posRootsAFrom, sumRoots, rootZero]
  | succ j ih =>
    simp only [posRootsAFrom]
    by_cases ha : a ≤ j
    · rw [if_pos ha]
      simp only [sumRoots, rootAdd, ih, intervalRoot]
      by_cases h1 : a ≤ k.val ∧ k.val < j
      · rw [if_pos h1, if_pos (by omega : a ≤ k.val ∧ k.val ≤ j),
            if_pos (by omega : a ≤ k.val ∧ k.val < j + 1)]
        omega
      · rw [if_neg h1]
        by_cases h2 : a ≤ k.val ∧ k.val ≤ j
        · rw [if_pos h2, if_pos (by omega : a ≤ k.val ∧ k.val < j + 1)]
          omega
        · rw [if_neg h2, if_neg (by omega : ¬(a ≤ k.val ∧ k.val < j + 1))]
          omega
    · rw [if_neg ha, ih, if_neg (by omega : ¬(a ≤ k.val ∧ k.val < j)),
          if_neg (by omega : ¬(a ≤ k.val ∧ k.val < j + 1))]

private theorem sumRoots_posRootsAAux (n j : Nat) (hj : j ≤ n) (k : Fin n) :
    sumRoots (posRootsAAux n j) k =
      ((min j (k.val + 1) : Nat) : Int) * ((n - k.val : Nat) : Int) := by
  induction j with
  | zero => simp [posRootsAAux, sumRoots, rootZero]
  | succ m ih =>
    simp only [posRootsAAux]
    rw [sumRoots_append, sumRoots_posRootsAFrom, ih (by omega)]
    by_cases hmk : m ≤ k.val
    · rw [if_pos ⟨hmk, k.isLt⟩]
      have hmin1 : min m (k.val + 1) = m := by omega
      have hmin2 : min (m + 1) (k.val + 1) = m + 1 := by omega
      rw [hmin1, hmin2]
      have hcast : ((m + 1 : Nat) : Int) = ((m : Nat) : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      omega
    · rw [if_neg (by omega : ¬(m ≤ k.val ∧ k.val < n))]
      have hmin1 : min m (k.val + 1) = k.val + 1 := by omega
      have hmin2 : min (m + 1) (k.val + 1) = k.val + 1 := by omega
      rw [hmin1, hmin2, Int.zero_add]

private theorem sumRoots_posRootsA (n : Nat) (k : Fin n) :
    sumRoots (posRootsA n) k = ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int) := by
  simp only [posRootsA]
  rw [sumRoots_posRootsAAux n n (Nat.le_refl n) k]
  have hmin : min n (k.val + 1) = k.val + 1 := by omega
  rw [hmin]

private theorem sumRoots_nonSimpleRootsAFrom (n a m : Nat) (hm : m ≤ n) (k : Fin n) :
    sumRoots ((posRootsAFrom n a m).filter (fun v => decide (2 ≤ rootHeight v))) k =
      sumRoots (posRootsAFrom n a m) k - (if a < m ∧ k.val = a then 1 else 0) := by
  induction m with
  | zero => simp [posRootsAFrom, sumRoots, rootZero]
  | succ j ih =>
    simp only [posRootsAFrom]
    by_cases ha : a ≤ j
    · rw [if_pos ha, List.filter_cons]
      have hht := rootHeight_intervalRoot n a j ha (by omega)
      by_cases hlt : a < j
      · have hd : decide (2 ≤ rootHeight (intervalRoot n a j)) = true := by
          rw [hht]; exact decide_eq_true (by omega)
        simp only [hd, ite_true, sumRoots, rootAdd]
        rw [ih (by omega)]
        by_cases hka : k.val = a
        · rw [if_pos ⟨hlt, hka⟩, if_pos ⟨by omega, hka⟩]; omega
        · rw [if_neg (by omega : ¬(a < j ∧ k.val = a)),
              if_neg (by omega : ¬(a < j + 1 ∧ k.val = a))]
          omega
      · have hd : decide (2 ≤ rootHeight (intervalRoot n a j)) = false := by
          rw [hht]; exact decide_eq_false (by omega)
        simp only [hd, Bool.false_eq_true, ite_false, sumRoots, rootAdd]
        rw [ih (by omega)]
        have haj : a = j := by omega
        rw [if_neg (by omega : ¬(a < j ∧ k.val = a))]
        simp only [intervalRoot]
        by_cases hka : k.val = a
        · rw [if_pos (by omega : a ≤ k.val ∧ k.val ≤ j),
              if_pos ⟨by omega, hka⟩]
          omega
        · rw [if_neg (by omega : ¬(a ≤ k.val ∧ k.val ≤ j)),
              if_neg (by omega : ¬(a < j + 1 ∧ k.val = a))]
          omega
    · rw [if_neg ha, ih (by omega),
          if_neg (by omega : ¬(a < j ∧ k.val = a)),
          if_neg (by omega : ¬(a < j + 1 ∧ k.val = a))]

private theorem sumRoots_nonSimpleRootsAAux (n j : Nat) (hj : j ≤ n) (k : Fin n) :
    sumRoots ((posRootsAAux n j).filter (fun v => decide (2 ≤ rootHeight v))) k =
      sumRoots (posRootsAAux n j) k - (if k.val < j then 1 else 0) := by
  induction j with
  | zero => simp [posRootsAAux, sumRoots, rootZero]
  | succ m ih =>
    simp only [posRootsAAux, List.filter_append]
    rw [sumRoots_append, sumRoots_append,
        sumRoots_nonSimpleRootsAFrom n m n (Nat.le_refl n) k, ih (by omega)]
    by_cases hkm : k.val < m
    · rw [if_pos hkm, if_pos (by omega : k.val < m + 1),
          if_neg (by omega : ¬(m < n ∧ k.val = m))]
      omega
    · rw [if_neg hkm]
      by_cases hkeq : k.val = m
      · rw [if_pos ⟨by omega, hkeq⟩, if_pos (by omega : k.val < m + 1)]
        omega
      · rw [if_neg (by omega : ¬(m < n ∧ k.val = m)),
            if_neg (by omega : ¬(k.val < m + 1))]
        omega

private theorem sumRoots_nonSimpleRootsA (n : Nat) (k : Fin n) :
    sumRoots (nonSimpleRootsA n) k = sumRoots (posRootsA n) k - 1 := by
  simp only [nonSimpleRootsA, posRootsA]
  rw [sumRoots_nonSimpleRootsAAux n n (Nat.le_refl n) k, if_pos k.isLt]

private theorem sumFin_ite_val_eq {r : Nat} (t : Nat) (c : Int) :
    sumFin r (fun j : Fin r => if j.val = t then c else 0) = if t < r then c else 0 := by
  by_cases ht : t < r
  · rw [if_pos ht]
    have hcongr : sumFin r (fun j : Fin r => if j.val = t then c else 0) =
        sumFin r (fun j : Fin r => if j = ⟨t, ht⟩ then c else 0) := by
      apply sumFin_congr
      intro j
      by_cases hj : j.val = t
      · rw [if_pos hj, if_pos (Fin.ext hj)]
      · rw [if_neg hj, if_neg (fun heq => hj (congrArg Fin.val heq))]
    rw [hcongr]
    exact sumFin_ite_eq ⟨t, ht⟩ c
  · rw [if_neg ht]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero
    · intro j
      have hne : j.val ≠ t := by omega
      rw [if_neg hne]

private theorem corootPair_cartanA_twoRho (n : Nat) (i : Fin n) :
    corootPair (cartanA n) (sumRoots (posRootsA n)) i = 2 := by
  simp only [corootPair, cartanA]
  let f : Nat → Int := fun j => ((j + 1 : Nat) : Int) * ((n - j : Nat) : Int)
  have hsplit : sumFin n (fun j : Fin n => sumRoots (posRootsA n) j * cartanAMat n j i) =
      sumFin n (fun j : Fin n =>
        (if j.val = i.val then 2 * f i.val else 0) +
        ((if j.val + 1 = i.val then -f j.val else 0) +
         (if i.val + 1 = j.val then -f j.val else 0))) := by
    apply sumFin_congr
    intro j
    rw [sumRoots_posRootsA n j]
    simp only [cartanAMat, f]
    by_cases h1 : j.val = i.val
    · rw [if_pos h1, if_pos h1, if_neg (by omega : ¬(j.val + 1 = i.val)),
          if_neg (by omega : ¬(i.val + 1 = j.val))]
      rw [h1]; omega
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.val + 1 = i.val
      · rw [if_pos (Or.inl h2), if_pos h2, if_neg (by omega : ¬(i.val + 1 = j.val))]
        omega
      · by_cases h3 : i.val + 1 = j.val
        · rw [if_pos (Or.inr h3), if_neg h2, if_pos h3]
          omega
        · rw [if_neg (by intro hc; cases hc with | inl a => exact h2 a | inr b => exact h3 b),
              if_neg h2, if_neg h3]
          omega
  rw [hsplit, sumFin_add, sumFin_add, sumFin_ite_val_eq i.val (2 * f i.val), if_pos i.isLt]
  have hprev : sumFin n (fun j : Fin n => if j.val + 1 = i.val then -f j.val else 0) =
      if 0 < i.val then -f (i.val - 1) else 0 := by
    by_cases hi0 : 0 < i.val
    · rw [if_pos hi0]
      have hcongr : sumFin n (fun j : Fin n => if j.val + 1 = i.val then -f j.val else 0) =
          sumFin n (fun j : Fin n => if j.val = i.val - 1 then -f (i.val - 1) else 0) := by
        apply sumFin_congr
        intro j
        by_cases hj : j.val = i.val - 1
        · rw [if_pos hj, if_pos (by omega : j.val + 1 = i.val), hj]
        · rw [if_neg hj, if_neg (by omega : ¬(j.val + 1 = i.val))]
      rw [hcongr, sumFin_ite_val_eq, if_pos (by omega : i.val - 1 < n)]
    · rw [if_neg hi0]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero
      · intro j; rw [if_neg (by omega : ¬(j.val + 1 = i.val))]
  have hnext : sumFin n (fun j : Fin n => if i.val + 1 = j.val then -f j.val else 0) =
      if i.val + 1 < n then -f (i.val + 1) else 0 := by
    have hcongr : sumFin n (fun j : Fin n => if i.val + 1 = j.val then -f j.val else 0) =
        sumFin n (fun j : Fin n => if j.val = i.val + 1 then -f (i.val + 1) else 0) := by
      apply sumFin_congr
      intro j
      by_cases hj : j.val = i.val + 1
      · rw [if_pos hj, if_pos hj.symm, hj]
      · rw [if_neg hj, if_neg (fun e => hj e.symm)]
    rw [hcongr, sumFin_ite_val_eq]
  rw [hprev, hnext]
  have hfv : ∀ x : Nat, x ≤ n →
      f x = ((x : Int) + 1) * ((n : Int) - (x : Int)) := by
    intro x hx; simp only [f]
    have h1 : ((x + 1 : Nat) : Int) = (x : Int) + 1 := by omega
    have h2 : ((n - x : Nat) : Int) = (n : Int) - (x : Int) := by omega
    rw [h1, h2]
  have hfi := hfv i.val (by omega)
  by_cases hi0 : 0 < i.val <;> by_cases hin : i.val + 1 < n
  · rw [if_pos hi0, if_pos hin]
    have hfp := hfv (i.val - 1) (by omega)
    have hfn := hfv (i.val + 1) (by omega)
    have h1 : ((i.val - 1 : Nat) : Int) = (i.val : Int) - 1 := by omega
    have h2 : ((i.val + 1 : Nat) : Int) = (i.val : Int) + 1 := by omega
    rw [hfi, hfp, hfn, h1, h2]
    have hmul : ∀ a b : Int, 2 * ((a + 1) * (b - a)) + (-(a * (b - (a - 1))) + -((a + 2) * (b - (a + 1)))) = 2 := by
      intro a b
      have e1 : (a + 1) * (b - a) = a * b - a * a + b - a := by
        rw [Int.add_mul, Int.one_mul, Int.mul_sub]; omega
      have e2 : a * (b - (a - 1)) = a * b - a * a + a := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
      have e3 : (a + 2) * (b - (a + 1)) = a * b - a * a - a + 2 * b - 2 * a - 2 := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_sub, Int.mul_add, Int.mul_one]
        omega
      rw [e1, e2, e3]; omega
    have hspec := hmul (i.val : Int) (n : Int)
    have hsub1 : (i.val : Int) - 1 + 1 = (i.val : Int) := by omega
    have hadd1 : (i.val : Int) + 1 + 1 = (i.val : Int) + 2 := by omega
    rw [hsub1, hadd1]
    exact hspec
  · rw [if_pos hi0, if_neg hin]
    have hfp := hfv (i.val - 1) (by omega)
    have heq : (i.val : Int) = (n : Int) - 1 := by omega
    have h1 : ((i.val - 1 : Nat) : Int) = (n : Int) - 2 := by omega
    rw [hfi, hfp, heq, h1]
    have e1 : ((n : Int) - 1 + 1) * ((n : Int) - ((n : Int) - 1)) = (n : Int) := by
      have : (n : Int) - ((n : Int) - 1) = 1 := by omega
      rw [this, Int.mul_one]; omega
    have e2 : ((n : Int) - 2 + 1) * ((n : Int) - ((n : Int) - 2)) = 2 * (n : Int) - 2 := by
      have : (n : Int) - ((n : Int) - 2) = 2 := by omega
      rw [this, Int.add_mul, Int.sub_mul]; omega
    rw [e1, e2]; omega
  · rw [if_neg hi0, if_pos hin]
    have hfn := hfv (i.val + 1) (by omega)
    have hi_eq : i.val = 0 := by omega
    rw [hfi, hfn, hi_eq]
    have e1 : ((0 : Nat) : Int) = 0 := rfl
    have e2 : ((0 + 1 : Nat) : Int) = 1 := rfl
    rw [e1, e2]
    have e3 : (0 + 1) * ((n : Int) - 0) = (n : Int) := by rw [Int.sub_zero, Int.zero_add, Int.one_mul]
    have e4 : (1 + 1) * ((n : Int) - 1) = 2 * (n : Int) - 2 := by rw [Int.mul_sub]; omega
    rw [e3, e4]; omega
  · rw [if_neg hi0, if_neg hin]
    have hi_eq : i.val = 0 := by omega
    have hn_eq : n = 1 := by omega
    rw [hfi, hi_eq, hn_eq]; decide

private theorem dynkinValency_cartanA (n : Nat) (i : Fin n) :
    dynkinValency (cartanA n) i =
      if n = 1 then 0
      else if i.val = 0 ∨ i.val + 1 = n then 1
      else 2 := by
  simp only [dynkinValency, cartanA]
  have hsplit : sumFin n (fun j : Fin n => if j = i then 0 else -cartanAMat n j i) =
      sumFin n (fun j : Fin n =>
        (if j.val + 1 = i.val then (1 : Int) else 0) +
        (if i.val + 1 = j.val then (1 : Int) else 0)) := by
    apply sumFin_congr
    intro j
    by_cases h1 : j = i
    · subst h1
      simp only [ite_true]
      rw [if_neg (by omega : ¬(j.val + 1 = j.val))]
      rfl
    · have h1v : j.val ≠ i.val := fun e => h1 (Fin.ext e)
      rw [if_neg h1]
      simp only [cartanAMat, if_neg h1v]
      by_cases h2 : j.val + 1 = i.val
      · rw [if_pos (Or.inl h2), if_pos h2, if_neg (by omega : ¬(i.val + 1 = j.val))]; rfl
      · by_cases h3 : i.val + 1 = j.val
        · rw [if_pos (Or.inr h3), if_neg h2, if_pos h3]; rfl
        · rw [if_neg (by intro hc; cases hc with | inl a => exact h2 a | inr b => exact h3 b),
              if_neg h2, if_neg h3]; rfl
  rw [hsplit, sumFin_add]
  have hprev : sumFin n (fun j : Fin n => if j.val + 1 = i.val then (1 : Int) else 0) =
      if 0 < i.val then 1 else 0 := by
    by_cases hi0 : 0 < i.val
    · rw [if_pos hi0]
      have hcongr : sumFin n (fun j : Fin n => if j.val + 1 = i.val then (1 : Int) else 0) =
          sumFin n (fun j : Fin n => if j.val = i.val - 1 then (1 : Int) else 0) := by
        apply sumFin_congr
        intro j
        by_cases hj : j.val = i.val - 1
        · rw [if_pos hj, if_pos (by omega : j.val + 1 = i.val)]
        · rw [if_neg hj, if_neg (by omega : ¬(j.val + 1 = i.val))]
      rw [hcongr, sumFin_ite_val_eq, if_pos (by omega : i.val - 1 < n)]
    · rw [if_neg hi0]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero
      · intro j; rw [if_neg (by omega : ¬(j.val + 1 = i.val))]
  have hnext : sumFin n (fun j : Fin n => if i.val + 1 = j.val then (1 : Int) else 0) =
      if i.val + 1 < n then 1 else 0 := by
    have hcongr : sumFin n (fun j : Fin n => if i.val + 1 = j.val then (1 : Int) else 0) =
        sumFin n (fun j : Fin n => if j.val = i.val + 1 then (1 : Int) else 0) := by
      apply sumFin_congr
      intro j
      by_cases hj : j.val = i.val + 1
      · rw [if_pos hj, if_pos hj.symm]
      · rw [if_neg hj, if_neg (fun e => hj e.symm)]
    rw [hcongr, sumFin_ite_val_eq]
  rw [hprev, hnext]
  have hi := i.isLt
  by_cases hn1 : n = 1
  · rw [if_pos hn1]; omega
  · rw [if_neg hn1]
    by_cases hend : i.val = 0 ∨ i.val + 1 = n
    · rw [if_pos hend]
      cases hend with
      | inl h0 => rw [if_neg (by omega : ¬(0 < i.val)), if_pos (by omega : i.val + 1 < n)]; rfl
      | inr hl => rw [if_pos (by omega : 0 < i.val), if_neg (by omega : ¬(i.val + 1 < n))]; rfl
    · rw [if_neg hend, if_pos (by omega : 0 < i.val), if_pos (by omega : i.val + 1 < n)]; rfl

private theorem six_sumFin_typeA (n m : Nat) (hm : m ≤ n) :
    6 * sumFin m (fun k : Fin m => ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int)) =
      (m : Int) * ((m : Int) + 1) * (3 * (n : Int) - 2 * (m : Int) + 2) := by
  induction m with
  | zero => simp [sumFin]
  | succ j ih =>
    simp only [sumFin]
    rw [Int.mul_add, ih (by omega)]
    have hj : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    have hsub : ((n - j : Nat) : Int) = (n : Int) - (j : Int) := by omega
    rw [hj, hsub]
    generalize (j : Int) = a
    generalize (n : Int) = b
    have e1 : a * (a + 1) * (3 * b - 2 * a + 2) + 6 * ((a + 1) * (b - a)) =
        (a + 1) * (a * (3 * b - 2 * a + 2) + 6 * (b - a)) := by
      rw [Int.mul_comm a (a + 1), Int.mul_assoc (a + 1) a, Int.mul_comm 6 ((a + 1) * (b - a)),
          Int.mul_assoc (a + 1) (b - a) 6, Int.mul_comm (b - a) 6, ← Int.mul_add]
    have e2 : (a + 1) * (a + 1 + 1) * (3 * b - 2 * (a + 1) + 2) =
        (a + 1) * ((a + 2) * (3 * b - 2 * a)) := by
      have : 3 * b - 2 * (a + 1) + 2 = 3 * b - 2 * a := by omega
      have h2 : a + 1 + 1 = a + 2 := by omega
      rw [this, h2, Int.mul_assoc]
    rw [e1, e2]
    congr 1
    have l1 : a * (3 * b - 2 * a + 2) = 3 * (a * b) - 2 * (a * a) + 2 * a := by
      rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm a 3, Int.mul_comm a 2, Int.mul_assoc, Int.mul_assoc]
    have l2 : (a + 2) * (3 * b - 2 * a) = 3 * (a * b) - 2 * (a * a) + 6 * b - 4 * a := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm a 3, Int.mul_comm a 2, Int.mul_assoc, Int.mul_assoc]
      omega
    rw [l1, l2]; omega

private theorem part2_typeA (n : Nat) (hn : 1 ≤ n) :
    ∃ CA : CartanDatum n,
      CA.A = cartanAMat n ∧
      2 * (posRootsA n).length = n * (n + 1) ∧
      2 * (nonSimpleRootsA n).length = n * (n - 1) ∧
      (∀ k : Fin n, sumRoots (posRootsA n) k = ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int)) ∧
      (∀ k : Fin n, sumRoots (nonSimpleRootsA n) k = ((k.val + 1 : Nat) : Int) * ((n - k.val : Nat) : Int) - 1) ∧
      sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) ∧
      (∀ i : Fin n, corootPair CA (sumRoots (posRootsA n)) i = 2) ∧
      (∀ i : Fin n,
        corootPair CA (sumRoots (nonSimpleRootsA n)) i =
          if n = 1 then 0
          else if i.val = 0 ∨ i.val + 1 = n then 1
          else 2) ∧
      (n = 1 → IsHalfIntegral CA (sumRoots (nonSimpleRootsA n))) ∧
      (2 ≤ n → ¬ IsHalfIntegral CA (sumRoots (nonSimpleRootsA n))) ∧
      6 * rootHeight (sumRoots (posRootsA n)) = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) ∧
      6 * rootHeight (sumRoots (nonSimpleRootsA n)) = (n : Int) * ((n : Int) - 1) * ((n : Int) + 4) := by
  refine ⟨cartanA n, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := posRootsAAux_length n n (Nat.le_refl n)
    have hsub : 2 * n - n + 1 = n + 1 := by omega
    rw [hsub] at h; exact h
  · have h := nonSimpleRootsAAux_length n n (Nat.le_refl n)
    have hsub : 2 * n - n - 1 = n - 1 := by omega
    rw [hsub] at h; exact h
  · exact sumRoots_posRootsA n
  · intro k; rw [sumRoots_nonSimpleRootsA, sumRoots_posRootsA]
  · funext k; exact sumRoots_nonSimpleRootsA n k
  · exact corootPair_cartanA_twoRho n
  · intro i
    have htrp : sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) := by
      funext k; exact sumRoots_nonSimpleRootsA n k
    rw [htrp, (part1_general n (cartanA n) (sumRoots (posRootsA n)) (corootPair_cartanA_twoRho n)).1 i]
    exact dynkinValency_cartanA n i
  · intro hn1 i
    have htrp : sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) := by
      funext k; exact sumRoots_nonSimpleRootsA n k
    rw [htrp, (part1_general n (cartanA n) (sumRoots (posRootsA n)) (corootPair_cartanA_twoRho n)).1 i,
        dynkinValency_cartanA n i, if_pos hn1]
    rfl
  · intro hn2 hint
    have h0 := hint ⟨0, by omega⟩
    have htrp : sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) := by
      funext k; exact sumRoots_nonSimpleRootsA n k
    rw [htrp, (part1_general n (cartanA n) (sumRoots (posRootsA n)) (corootPair_cartanA_twoRho n)).1 ⟨0, by omega⟩,
        dynkinValency_cartanA n ⟨0, by omega⟩, if_neg (by omega : n ≠ 1),
        if_pos (Or.inl rfl)] at h0
    omega
  · simp only [rootHeight]
    rw [sumFin_congr (fun k => sumRoots_posRootsA n k), six_sumFin_typeA n n (Nat.le_refl n)]
    have h : 3 * (n : Int) - 2 * (n : Int) + 2 = (n : Int) + 2 := by omega
    rw [h]
  · have htrp : sumRoots (nonSimpleRootsA n) = twoRhoPrimeOf (sumRoots (posRootsA n)) := by
      funext k; exact sumRoots_nonSimpleRootsA n k
    rw [htrp, (part1_general n (cartanA n) (sumRoots (posRootsA n)) (corootPair_cartanA_twoRho n)).2.2.1]
    have hht : 6 * rootHeight (sumRoots (posRootsA n)) = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) := by
      simp only [rootHeight]
      rw [sumFin_congr (fun k => sumRoots_posRootsA n k), six_sumFin_typeA n n (Nat.le_refl n)]
      have h : 3 * (n : Int) - 2 * (n : Int) + 2 = (n : Int) + 2 := by omega
      rw [h]
    rw [Int.mul_sub, hht]
    generalize (n : Int) = x
    have e1 : x * (x + 1) * (x + 2) - 6 * x = x * ((x + 1) * (x + 2) - 6) := by
      rw [Int.mul_assoc, Int.mul_comm 6 x, ← Int.mul_sub]
    have e2 : x * (x - 1) * (x + 4) = x * ((x - 1) * (x + 4)) := Int.mul_assoc x (x - 1) (x + 4)
    rw [e1, e2]
    congr 1
    have l1 : (x + 1) * (x + 2) = x * x + 3 * x + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]; omega
    have l2 : (x - 1) * (x + 4) = x * x + 3 * x - 4 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul]; omega
    rw [l1, l2]; omega

/-! ### Part 3: Concrete Non-Simply-Laced ($B_2$) and Branched ($D_4$) Witnesses -/

private def cartanB2 : CartanDatum 2 where
  A := cartanB2Mat
  diag_two := by
    intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  off_nonpos := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => simp only [cartanB2Mat]; decide
    | 1, 0 => simp only [cartanB2Mat]; decide
    | 1, 1 => exact absurd rfl hij
  sym_zero := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    match i, j with
    | 0, 0 => simp only [cartanB2Mat] at h; exact absurd h (by decide)
    | 0, 1 => simp only [cartanB2Mat] at h; exact absurd h (by decide)
    | 1, 0 => simp only [cartanB2Mat] at h; exact absurd h (by decide)
    | 1, 1 => simp only [cartanB2Mat] at h; exact absurd h (by decide)

private theorem part3_B2 :
    ∃ CB : CartanDatum 2,
      CB.A = cartanB2Mat ∧
      (∀ i : Fin 2, corootPair CB (sumRoots posRootsB2) i = 2) ∧
      sumRoots nonSimpleRootsB2 = twoRhoPrimeOf (sumRoots posRootsB2) ∧
      corootPair CB (sumRoots nonSimpleRootsB2) ⟨0, by decide⟩ = 1 ∧
      corootPair CB (sumRoots nonSimpleRootsB2) ⟨1, by decide⟩ = 2 ∧
      ¬ IsHalfIntegral CB (sumRoots nonSimpleRootsB2) := by
  refine ⟨cartanB2, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · funext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · rfl
  · rfl
  · intro h
    have h0 := h ⟨0, by decide⟩
    have hv : corootPair cartanB2 (sumRoots nonSimpleRootsB2) ⟨0, by decide⟩ = 1 := rfl
    rw [hv] at h0
    exact absurd h0 (by decide)

private def cartanD4 : CartanDatum 4 where
  A := cartanD4Mat
  diag_two := by
    intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  off_nonpos := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => simp [cartanD4Mat]
    | 0, 2 => simp [cartanD4Mat]
    | 0, 3 => simp [cartanD4Mat]
    | 1, 0 => simp [cartanD4Mat]
    | 1, 2 => simp [cartanD4Mat]
    | 1, 3 => simp [cartanD4Mat]
    | 2, 0 => simp [cartanD4Mat]
    | 2, 1 => simp [cartanD4Mat]
    | 2, 3 => simp [cartanD4Mat]
    | 3, 0 => simp [cartanD4Mat]
    | 3, 1 => simp [cartanD4Mat]
    | 3, 2 => simp [cartanD4Mat]
  sym_zero := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    match i, j with
    | 0, 0 => simp [cartanD4Mat] at h
    | 1, 1 => simp [cartanD4Mat] at h
    | 2, 2 => simp [cartanD4Mat] at h
    | 3, 3 => simp [cartanD4Mat] at h
    | 0, 1 => simp [cartanD4Mat] at h
    | 1, 0 => simp [cartanD4Mat] at h
    | 1, 2 => simp [cartanD4Mat] at h
    | 2, 1 => simp [cartanD4Mat] at h
    | 1, 3 => simp [cartanD4Mat] at h
    | 3, 1 => simp [cartanD4Mat] at h
    | 0, 2 => rfl
    | 2, 0 => rfl
    | 0, 3 => rfl
    | 3, 0 => rfl
    | 2, 3 => rfl
    | 3, 2 => rfl

private theorem part3_D4 :
    ∃ CD : CartanDatum 4,
      CD.A = cartanD4Mat ∧
      (∀ i : Fin 4, corootPair CD (sumRoots posRootsD4) i = 2) ∧
      sumRoots nonSimpleRootsD4 = twoRhoPrimeOf (sumRoots posRootsD4) ∧
      corootPair CD (sumRoots nonSimpleRootsD4) ⟨0, by decide⟩ = 1 ∧
      corootPair CD (sumRoots nonSimpleRootsD4) ⟨1, by decide⟩ = 3 ∧
      corootPair CD (sumRoots nonSimpleRootsD4) ⟨2, by decide⟩ = 1 ∧
      corootPair CD (sumRoots nonSimpleRootsD4) ⟨3, by decide⟩ = 1 ∧
      ¬ IsHalfIntegral CD (sumRoots nonSimpleRootsD4) := by
  refine ⟨cartanD4, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  · funext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro h
    have h1 := h ⟨1, by decide⟩
    have hv : corootPair cartanD4 (sumRoots nonSimpleRootsD4) ⟨1, by decide⟩ = 3 := rfl
    rw [hv] at h1
    exact absurd h1 (by decide)

end OMA.S_mo_319442

theorem OMA.solution : type_of% @OMA.S_mo_319442.main :=
  ⟨OMA.S_mo_319442.part1_general,
   OMA.S_mo_319442.part2_typeA,
   OMA.S_mo_319442.part3_B2,
   OMA.S_mo_319442.part3_D4⟩
