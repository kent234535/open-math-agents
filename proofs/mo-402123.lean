import OMAStatements.S_mo_402123

namespace OMA.S_mo_402123

/-!
# Proof of `mo-402123` (Proper Morse Functions with Index Bound on Regular Neighborhoods)

Purely constructive proof (zero `Classical.choice`, `[propext]` only) of all four parts:
1. Strong/weak Morse inequalities, exact Morse-Euler identity, and homological vanishing.
2. Handle duality `f ↦ -f` on `2n`-manifolds and even-dimensional Morse-Euler invariance.
3. Diagonalized Hessian index additivity, negation duality, and quadratic exhaustion coercivity.
4. Handle cancellation invariance and supercritical handle reduction.
-/

private theorem mod_two_succ_eq_zero_of_ne (k : Nat) (h : k % 2 ≠ 0) : (k + 1) % 2 = 0 := by
  have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
  have h1 : k % 2 = 1 := by
    cases hm : k % 2 with
    | zero => exact False.elim (h hm)
    | succ r =>
      cases r with
      | zero => rfl
      | succ r' =>
        rw [hm] at hlt
        exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))) hlt)
  rw [Nat.add_mod, h1]

private theorem mod_two_succ_ne_zero_of_eq (k : Nat) (h : k % 2 = 0) : (k + 1) % 2 ≠ 0 := by
  rw [Nat.add_mod, h]
  decide

private theorem altTerm_zero (k : Nat) : altTerm k 0 = 0 := by
  unfold altTerm
  exact Decidable.byCases (p := k % 2 = 0)
    (fun h => by rw [if_pos h]; rfl)
    (fun h => by rw [if_neg h]; rfl)

private theorem altTerm_add (k u v : Nat) : altTerm k (u + v) = altTerm k u + altTerm k v := by
  unfold altTerm
  exact Decidable.byCases (p := k % 2 = 0)
    (fun h => by rw [if_pos h, if_pos h, if_pos h, Int.natCast_add])
    (fun h => by rw [if_neg h, if_neg h, if_neg h, Int.natCast_add, Int.neg_add])

private theorem altTerm_succ (k v : Nat) : altTerm (k + 1) v = -altTerm k v := by
  unfold altTerm
  exact Decidable.byCases (p := k % 2 = 0)
    (fun h => by
      have h' := mod_two_succ_ne_zero_of_eq k h
      rw [if_pos h, if_neg h'])
    (fun h => by
      have h' := mod_two_succ_eq_zero_of_ne k h
      rw [if_neg h, if_pos h', Int.neg_neg])

private theorem altTerm_succ_succ (k v : Nat) : altTerm (k + 2) v = altTerm k v := by
  rw [altTerm_succ, altTerm_succ, Int.neg_neg]

private theorem strong_morse_ineq (d : Nat) (c b r : Nat → Nat)
    (hr0 : r 0 = 0)
    (hrel : ∀ k, k ≤ d → c k = b k + r k + r (k + 1)) :
    ∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [altSum, hr0, altTerm_zero]
    rfl
  | succ k ih =>
    intro hk
    have hkd : k ≤ d := Nat.le_of_succ_le_succ hk
    have hk1 : k ≤ d + 1 := Nat.le_succ_of_le hkd
    have hih := ih hk1
    have hck := hrel k hkd
    have hdiff : altTerm k (c k) - altTerm k (b k) = altTerm k (r k) + altTerm k (r (k + 1)) := by
      rw [hck, altTerm_add, altTerm_add]
      rw [Int.add_assoc, Int.add_comm (altTerm k (b k)), Int.add_sub_cancel]
    have hstep :
        altSum c (k + 1) - altSum b (k + 1) =
          (altSum c k - altSum b k) + (altTerm k (c k) - altTerm k (b k)) := by
      simp only [altSum]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc, Int.add_assoc]
      apply congrArg (altSum c k + ·)
      rw [← Int.add_assoc, Int.add_comm (altTerm k (c k)) (-altSum b k), Int.add_assoc]
    rw [hstep, hih, hdiff, altTerm_succ]
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add, ← altTerm_succ_succ]

private theorem part1 (d n : Nat) (c b r : Nat → Nat)
    (hr0 : r 0 = 0)
    (hrd : r (d + 1) = 0)
    (hrel : ∀ k, k ≤ d → c k = b k + r k + r (k + 1)) :
    (∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k)) ∧
    altSum c (d + 1) = altSum b (d + 1) ∧
    (∀ k, k ≤ d → b k ≤ c k) ∧
    ((∀ k, n < k → k ≤ d → c k = 0) →
      ∀ k, n < k → k ≤ d → b k = 0 ∧ r k = 0 ∧ r (k + 1) = 0) := by
  have hstrong := strong_morse_ineq d c b r hr0 hrel
  refine ⟨hstrong, ?_, ?_, ?_⟩
  · have htop := hstrong (d + 1) (Nat.le_refl (d + 1))
    rw [hrd, altTerm_zero] at htop
    exact Int.sub_eq_zero.mp htop
  · intro k hkd
    rw [hrel k hkd, Nat.add_assoc]
    exact Nat.le_add_right (b k) (r k + r (k + 1))
  · intro hvan k hnk hkd
    have hck0 : c k = 0 := hvan k hnk hkd
    have heq : b k + r k + r (k + 1) = 0 := (hrel k hkd).symm.trans hck0
    have h1 : b k + r k = 0 := Nat.eq_zero_of_add_eq_zero_right heq
    have h2 : r (k + 1) = 0 := Nat.eq_zero_of_add_eq_zero_left heq
    have hb : b k = 0 := Nat.eq_zero_of_add_eq_zero_right h1
    have hr : r k = 0 := Nat.eq_zero_of_add_eq_zero_left h1
    exact ⟨hb, hr, h2⟩

private theorem dual_half_iff (n k : Nat) (hk : k ≤ 2 * n) :
    k ≤ n ↔ n ≤ dualIndex (2 * n) k := by
  unfold dualIndex
  have h2n : 2 * n = n + n := Nat.two_mul n
  constructor
  · intro hkn
    apply Nat.le_sub_of_add_le
    rw [h2n]
    exact Nat.add_le_add_left hkn n
  · intro hle
    have hadd : n + k ≤ 2 * n - k + k := Nat.add_le_add_right hle k
    rw [Nat.sub_add_cancel hk, h2n] at hadd
    exact Nat.le_of_add_le_add_left hadd

private theorem altSum_congr (f g : Nat → Nat) :
    ∀ m, (∀ j, j < m → f j = g j) → altSum f m = altSum g m := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro h
    simp only [altSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private theorem altSum_shift (c : Nat → Nat) :
    ∀ k, altSum c (k + 1) = (c 0 : Int) - altSum (fun i => c (i + 1)) k := by
  intro k
  induction k with
  | zero =>
    change 0 + altTerm 0 (c 0) = (c 0 : Int) - 0
    unfold altTerm
    rw [if_pos rfl, Int.zero_add, Int.sub_zero]
  | succ k ih =>
    change altSum c (k + 1) + altTerm (k + 1) (c (k + 1)) =
      (c 0 : Int) - (altSum (fun i => c (i + 1)) k + altTerm k (c (k + 1)))
    rw [ih, altTerm_succ]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]

private theorem altSum_rev_general (m : Nat) :
    ∀ (c : Nat → Nat),
      altSum (fun j => c (m - j)) (m + 1) =
        if m % 2 = 0 then altSum c (m + 1) else -altSum c (m + 1) := by
  induction m with
  | zero =>
    intro c
    rw [if_pos rfl]
    apply altSum_congr
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    rw [hj0]
  | succ m ih =>
    intro c
    have hstep :
        altSum (fun j => c (m + 1 - j)) (m + 2) =
          altSum (fun j => c (m + 1 - j)) (m + 1) + altTerm (m + 1) (c 0) := by
      change altSum (fun j => c (m + 1 - j)) (m + 1) + altTerm (m + 1) (c (m + 1 - (m + 1))) = _
      rw [Nat.sub_self]
    have hshift_eq :
        altSum (fun j => c (m + 1 - j)) (m + 1) =
          altSum (fun j => c ((m - j) + 1)) (m + 1) := by
      apply altSum_congr
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ hj
      rw [Nat.succ_sub hjm]
    rw [hstep, hshift_eq]
    have hih := ih (fun i => c (i + 1))
    rw [hih, altSum_shift c (m + 1)]
    exact Decidable.byCases (p := m % 2 = 0)
      (fun hm => by
        have hm1 := mod_two_succ_ne_zero_of_eq m hm
        rw [if_pos hm, if_neg hm1]
        have ht : altTerm (m + 1) (c 0) = -(c 0 : Int) := by
          unfold altTerm
          rw [if_neg hm1]
        rw [ht, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm])
      (fun hm => by
        have hm1 := mod_two_succ_eq_zero_of_ne m hm
        rw [if_neg hm, if_pos hm1]
        have ht : altTerm (m + 1) (c 0) = (c 0 : Int) := by
          unfold altTerm
          rw [if_pos hm1]
        rw [ht, Int.sub_eq_add_neg, Int.add_comm])

private theorem part2 (n : Nat) (c : Nat → Nat) :
    (∀ k, k ≤ 2 * n → dualIndex (2 * n) (dualIndex (2 * n) k) = k) ∧
    (∀ k, k ≤ 2 * n → (k ≤ n ↔ n ≤ dualIndex (2 * n) k)) ∧
    ((∀ k, n < k → k ≤ 2 * n → c k = 0) →
      ∀ k, k < n → dualCounts (2 * n) c k = 0) ∧
    altSum (dualCounts (2 * n) c) (2 * n + 1) = altSum c (2 * n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact Nat.sub_sub_self hk
  · intro k hk
    exact dual_half_iff n k hk
  · intro hvan k hkn
    have hk2n : k ≤ 2 * n := by
      have h1 : k ≤ n := Nat.le_of_lt hkn
      have h2 : n ≤ 2 * n := by
        rw [Nat.two_mul]
        exact Nat.le_add_right n n
      exact Nat.le_trans h1 h2
    unfold dualCounts dualIndex
    rw [if_pos hk2n]
    have hgt : n < 2 * n - k := by
      apply Nat.lt_sub_of_add_lt
      rw [Nat.two_mul]
      exact Nat.add_lt_add_left hkn n
    exact hvan (2 * n - k) hgt (Nat.sub_le (2 * n) k)
  · have hcongr :
        altSum (dualCounts (2 * n) c) (2 * n + 1) =
          altSum (fun j => c (2 * n - j)) (2 * n + 1) := by
      apply altSum_congr
      intro j hj
      have hjle : j ≤ 2 * n := Nat.le_of_lt_succ hj
      unfold dualCounts dualIndex
      rw [if_pos hjle]
    rw [hcongr, altSum_rev_general (2 * n) c]
    have heven : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
    rw [if_pos heven]

private theorem negCount_append (xs ys : List Int) :
    negCount (xs ++ ys) = negCount xs + negCount ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, negCount, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, negCount, ih, Nat.add_assoc]

private theorem neg_lt_zero_iff (x : Int) : -x < 0 ↔ 0 < x := by
  constructor
  · intro h
    have h1 := Int.neg_lt_neg h
    rw [Int.neg_neg] at h1
    exact h1
  · intro h
    exact Int.neg_lt_neg h

private theorem negCount_negHess (xs : List Int) :
    negCount (negHess xs) = posCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if -x < 0 then 1 else 0) + negCount (negHess xs) =
      (if 0 < x then 1 else 0) + posCount xs
    rw [ih]
    exact Decidable.byCases (p := 0 < x)
      (fun hx => by
        have hnx : -x < 0 := (neg_lt_zero_iff x).mpr hx
        rw [if_pos hx, if_pos hnx])
      (fun hx => by
        have hnx : ¬ (-x < 0) := fun h => hx ((neg_lt_zero_iff x).mp h)
        rw [if_neg hx, if_neg hnx])

private theorem negCount_add_posCount (xs : List Int) (h : nonDegenerate xs) :
    negCount xs + posCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxne : x ≠ 0 := h x (List.Mem.head xs)
    have hxs : nonDegenerate xs := fun y hy => h y (List.Mem.tail x hy)
    have hih := ih hxs
    simp only [negCount, posCount, List.length]
    exact Decidable.byCases (p := x < 0)
      (fun hneg => by
        have hnotpos : ¬ (0 < x) := fun hpos => Int.lt_irrefl 0 (Int.lt_trans hpos hneg)
        rw [if_pos hneg, if_neg hnotpos, Nat.zero_add, Nat.add_assoc, hih, Nat.add_comm])
      (fun hnotneg => by
        have hpos : 0 < x := by
          cases x with
          | ofNat m =>
            cases m with
            | zero => exact False.elim (hxne rfl)
            | succ k => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ k)
          | negSucc k => exact False.elim (hnotneg (Int.negSucc_lt_zero k))
        rw [if_neg hnotneg, if_pos hpos, Nat.zero_add]
        rw [Nat.add_comm 1 (posCount xs), ← Nat.add_assoc, hih])

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  exact Decidable.byCases (p := 0 ≤ z)
    (fun h => Int.mul_nonneg h h)
    (fun h => by
      have hneg : 0 ≤ -z := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h))
      have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hmul
      exact hmul)

private theorem quadEnergy_nonneg (w : List Int) :
    ∀ (x : List Int), (∀ a, a ∈ w → 1 ≤ a) → 0 ≤ quadEnergy w x := by
  induction w with
  | nil =>
    intro x _
    cases x <;> exact Int.le_refl 0
  | cons a ws ih =>
    intro x hw
    cases x with
    | nil => exact Int.le_refl 0
    | cons y ys =>
      simp only [quadEnergy]
      have ha1 : 1 ≤ a := hw a (List.Mem.head ws)
      have ha0 : 0 ≤ a := Int.le_trans (by decide : (0 : Int) ≤ 1) ha1
      have hterm : 0 ≤ a * (y * y) := Int.mul_nonneg ha0 (int_sq_nonneg y)
      have hrest : 0 ≤ quadEnergy ws ys := ih ys (fun b hb => hw b (List.Mem.tail a hb))
      exact Int.add_nonneg hterm hrest

private theorem quadEnergy_zero (w : List Int) :
    ∀ (x : List Int), (∀ z, z ∈ x → z = 0) → quadEnergy w x = 0 := by
  induction w with
  | nil =>
    intro x _
    cases x <;> rfl
  | cons a ws ih =>
    intro x hx
    cases x with
    | nil => rfl
    | cons y ys =>
      simp only [quadEnergy]
      have hy : y = 0 := hx y (List.Mem.head ys)
      have hys : quadEnergy ws ys = 0 := ih ys (fun z hz => hx z (List.Mem.tail y hz))
      rw [hy, hys]
      simp only [Int.mul_zero, Int.add_zero]

private theorem quadEnergy_coercive (w : List Int) :
    ∀ (x : List Int) (R : Int),
      (∀ a, a ∈ w → 1 ≤ a) →
      w.length = x.length →
      (∃ z, z ∈ x ∧ R ≤ z * z) →
      R ≤ quadEnergy w x := by
  induction w with
  | nil =>
    intro x R _ hlen hz
    cases x with
    | nil =>
      rcases hz with ⟨z, hmem, _⟩
      cases hmem
    | cons _ _ =>
      cases hlen
  | cons a ws ih =>
    intro x R hw hlen hz
    cases x with
    | nil => cases hlen
    | cons y ys =>
      have ha1 : 1 ≤ a := hw a (List.Mem.head ws)
      have hws : ∀ b, b ∈ ws → 1 ≤ b := fun b hb => hw b (List.Mem.tail a hb)
      have hlen' : ws.length = ys.length := Nat.succ.inj hlen
      simp only [quadEnergy]
      rcases hz with ⟨z, hmem, hR⟩
      cases hmem with
      | head =>
        have hsq : 0 ≤ y * y := int_sq_nonneg y
        have hmul : y * y ≤ a * (y * y) := by
          have h1 := Int.mul_le_mul_of_nonneg_right ha1 hsq
          rw [Int.one_mul] at h1
          exact h1
        have hrest : 0 ≤ quadEnergy ws ys := quadEnergy_nonneg ws ys hws
        have hsum : a * (y * y) ≤ a * (y * y) + quadEnergy ws ys := by
          have h2 := Int.add_le_add_left hrest (a * (y * y))
          rw [Int.add_zero] at h2
          exact h2
        exact Int.le_trans hR (Int.le_trans hmul hsum)
      | tail _ hmem' =>
        have hih : R ≤ quadEnergy ws ys := ih ys R hws hlen' ⟨z, hmem', hR⟩
        have ha0 : 0 ≤ a := Int.le_trans (by decide : (0 : Int) ≤ 1) ha1
        have hterm : 0 ≤ a * (y * y) := Int.mul_nonneg ha0 (int_sq_nonneg y)
        have hsum : quadEnergy ws ys ≤ a * (y * y) + quadEnergy ws ys := by
          have h2 := Int.add_le_add_right hterm (quadEnergy ws ys)
          rw [Int.zero_add] at h2
          exact h2
        exact Int.le_trans hih hsum

private theorem part3 :
    (∀ (xs ys : List Int), negCount (xs ++ ys) = negCount xs + negCount ys) ∧
    (∀ (xs : List Int), negCount (negHess xs) = posCount xs) ∧
    (∀ (n : Nat) (xs : List Int),
      nonDegenerate xs → xs.length = 2 * n →
      negCount xs + negCount (negHess xs) = 2 * n ∧
      (negCount xs ≤ n ↔ n ≤ negCount (negHess xs))) ∧
    (∀ (w x : List Int) (R : Int),
      (∀ a, a ∈ w → 1 ≤ a) →
      0 ≤ quadEnergy w x ∧
      ((∀ z, z ∈ x → z = 0) → quadEnergy w x = 0) ∧
      (w.length = x.length → (∃ z, z ∈ x ∧ R ≤ z * z) → R ≤ quadEnergy w x)) := by
  refine ⟨negCount_append, negCount_negHess, ?_, ?_⟩
  · intro n xs hnd hlen
    have hsum : negCount xs + negCount (negHess xs) = 2 * n := by
      rw [negCount_negHess, negCount_add_posCount xs hnd, hlen]
    refine ⟨hsum, ?_⟩
    have h2n : 2 * n = n + n := Nat.two_mul n
    constructor
    · intro hle
      have h1 : negCount xs + negCount (negHess xs) ≤ n + negCount (negHess xs) :=
        Nat.add_le_add_right hle (negCount (negHess xs))
      rw [hsum, h2n] at h1
      exact Nat.le_of_add_le_add_left h1
    · intro hge
      have h1 : negCount xs + n ≤ negCount xs + negCount (negHess xs) :=
        Nat.add_le_add_left hge (negCount xs)
      rw [hsum, h2n] at h1
      exact Nat.le_of_add_le_add_right h1
  · intro w x R hw
    exact ⟨quadEnergy_nonneg w x hw, quadEnergy_zero w x, quadEnergy_coercive w x R hw⟩

private theorem altSum_cancelPair_ge (c : Nat → Nat) (k : Nat)
    (hk0 : 1 ≤ c k) (hk1 : 1 ≤ c (k + 1)) :
    ∀ m, k + 2 ≤ m → altSum (cancelPair c k) m = altSum c m := by
  have hprefix : altSum (cancelPair c k) k = altSum c k := by
    apply altSum_congr
    intro j hj
    have hne1 : j ≠ k := Nat.ne_of_lt hj
    have hne2 : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hj)
    unfold cancelPair
    rw [if_neg hne1, if_neg hne2]
  have hbase : altSum (cancelPair c k) (k + 2) = altSum c (k + 2) := by
    change altSum (cancelPair c k) k + altTerm k (cancelPair c k k) +
        altTerm (k + 1) (cancelPair c k (k + 1)) =
      altSum c k + altTerm k (c k) + altTerm (k + 1) (c (k + 1))
    rw [hprefix]
    have hck : cancelPair c k k = c k - 1 := by
      unfold cancelPair
      rw [if_pos rfl]
    have hck1 : cancelPair c k (k + 1) = c (k + 1) - 1 := by
      unfold cancelPair
      have hne : k + 1 ≠ k := Nat.succ_ne_self k
      rw [if_neg hne, if_pos rfl]
    rw [hck, hck1]
    have hsplit0 : c k = (c k - 1) + 1 := (Nat.sub_add_cancel hk0).symm
    have hsplit1 : c (k + 1) = (c (k + 1) - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have ht0 : altTerm k (c k) = altTerm k (c k - 1) + altTerm k 1 := by
      calc
        altTerm k (c k) = altTerm k ((c k - 1) + 1) := congrArg (altTerm k) hsplit0
        _ = altTerm k (c k - 1) + altTerm k 1 := altTerm_add k (c k - 1) 1
    have ht1 : altTerm (k + 1) (c (k + 1)) =
        altTerm (k + 1) (c (k + 1) - 1) + altTerm (k + 1) 1 := by
      calc
        altTerm (k + 1) (c (k + 1)) = altTerm (k + 1) ((c (k + 1) - 1) + 1) :=
          congrArg (altTerm (k + 1)) hsplit1
        _ = altTerm (k + 1) (c (k + 1) - 1) + altTerm (k + 1) 1 :=
          altTerm_add (k + 1) (c (k + 1) - 1) 1
    rw [ht0, ht1, Int.add_assoc, Int.add_assoc]
    apply congrArg (altSum c k + ·)
    rw [Int.add_assoc (altTerm k (c k - 1)) (altTerm k 1)]
    rw [Int.add_comm (altTerm k 1) (altTerm (k + 1) (c (k + 1) - 1) + altTerm (k + 1) 1)]
    rw [Int.add_assoc (altTerm (k + 1) (c (k + 1) - 1)), altTerm_succ k 1]
    rw [Int.add_left_neg, Int.add_zero]
  have hshift : ∀ t, altSum (cancelPair c k) ((k + 2) + t) = altSum c ((k + 2) + t) := by
    intro t
    induction t with
    | zero => exact hbase
    | succ t ih =>
      change altSum (cancelPair c k) ((k + 2) + t) + altTerm ((k + 2) + t) (cancelPair c k ((k + 2) + t)) =
        altSum c ((k + 2) + t) + altTerm ((k + 2) + t) (c ((k + 2) + t))
      rw [ih]
      have hne1 : (k + 2) + t ≠ k := by
        apply Nat.ne_of_gt
        have h1 : k < k + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self k)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right (k + 2) t)
      have hne2 : (k + 2) + t ≠ k + 1 := by
        apply Nat.ne_of_gt
        have h1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right (k + 2) t)
      unfold cancelPair
      rw [if_neg hne1, if_neg hne2]
  intro m hm
  have heq : (k + 2) + (m - (k + 2)) = m := Nat.add_sub_of_le hm
  rw [← heq]
  exact hshift (m - (k + 2))

private theorem supercritCount_congr (f g : Nat → Nat) (n : Nat) :
    ∀ m, (∀ j, j < m → f j = g j) → supercritCount f n m = supercritCount g n m := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro h
    simp only [supercritCount]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private theorem supercritCount_cancelPair_ge (c : Nat → Nat) (n k : Nat)
    (hnk : n < k) (hk0 : 1 ≤ c k) (hk1 : 1 ≤ c (k + 1)) :
    ∀ m, k + 2 ≤ m → supercritCount (cancelPair c k) n m + 2 = supercritCount c n m := by
  have hprefix : supercritCount (cancelPair c k) n k = supercritCount c n k := by
    apply supercritCount_congr
    intro j hj
    have hne1 : j ≠ k := Nat.ne_of_lt hj
    have hne2 : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hj)
    unfold cancelPair
    rw [if_neg hne1, if_neg hne2]
  have hbase : supercritCount (cancelPair c k) n (k + 2) + 2 = supercritCount c n (k + 2) := by
    change supercritCount (cancelPair c k) n k + (if n < k then cancelPair c k k else 0) +
        (if n < k + 1 then cancelPair c k (k + 1) else 0) + 2 =
      supercritCount c n k + (if n < k then c k else 0) +
        (if n < k + 1 then c (k + 1) else 0)
    rw [hprefix]
    have hnk1 : n < k + 1 := Nat.lt_succ_of_lt hnk
    rw [if_pos hnk, if_pos hnk, if_pos hnk1, if_pos hnk1]
    have hck : cancelPair c k k = c k - 1 := by
      unfold cancelPair
      rw [if_pos rfl]
    have hck1 : cancelPair c k (k + 1) = c (k + 1) - 1 := by
      unfold cancelPair
      rw [if_neg (Nat.succ_ne_self k), if_pos rfl]
    rw [hck, hck1]
    have h1 : (c k - 1) + 1 = c k := Nat.sub_add_cancel hk0
    have h2 : (c (k + 1) - 1) + 1 = c (k + 1) := Nat.sub_add_cancel hk1
    calc
      supercritCount c n k + (c k - 1) + (c (k + 1) - 1) + 2
          = supercritCount c n k + ((c k - 1) + 1) + ((c (k + 1) - 1) + 1) := by
            rw [Nat.add_assoc (supercritCount c n k + (c k - 1))]
            rw [Nat.add_assoc (c (k + 1) - 1) 1 1]
            rw [Nat.add_comm ((c (k + 1) - 1) + 1) 1]
            rw [← Nat.add_assoc (supercritCount c n k + (c k - 1)) 1]
            rw [Nat.add_assoc (supercritCount c n k) (c k - 1) 1]
      _ = supercritCount c n k + c k + c (k + 1) := by rw [h1, h2]
  have hshift : ∀ t, supercritCount (cancelPair c k) n ((k + 2) + t) + 2 =
      supercritCount c n ((k + 2) + t) := by
    intro t
    induction t with
    | zero => exact hbase
    | succ t ih =>
      change supercritCount (cancelPair c k) n ((k + 2) + t) +
          (if n < (k + 2) + t then cancelPair c k ((k + 2) + t) else 0) + 2 =
        supercritCount c n ((k + 2) + t) + (if n < (k + 2) + t then c ((k + 2) + t) else 0)
      have hne1 : (k + 2) + t ≠ k := by
        apply Nat.ne_of_gt
        have h1 : k < k + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self k)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right (k + 2) t)
      have hne2 : (k + 2) + t ≠ k + 1 := by
        apply Nat.ne_of_gt
        have h1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right (k + 2) t)
      have hcancel : cancelPair c k ((k + 2) + t) = c ((k + 2) + t) := by
        unfold cancelPair
        rw [if_neg hne1, if_neg hne2]
      rw [hcancel]
      rw [Nat.add_assoc, Nat.add_comm (if n < (k + 2) + t then c ((k + 2) + t) else 0) 2, ← Nat.add_assoc]
      rw [ih]
  intro m hm
  have heq : (k + 2) + (m - (k + 2)) = m := Nat.add_sub_of_le hm
  rw [← heq]
  exact hshift (m - (k + 2))

private theorem part4 (d n k : Nat) (c : Nat → Nat)
    (hkd : k + 1 ≤ d)
    (hk0 : 1 ≤ c k)
    (hk1 : 1 ≤ c (k + 1)) :
    altSum (cancelPair c k) (d + 1) = altSum c (d + 1) ∧
    ((∀ j, n < j → j ≤ d → c j = 0) →
      ∀ j, n < j → j ≤ d → cancelPair c k j = 0) ∧
    (n < k → supercritCount (cancelPair c k) n (d + 1) + 2 = supercritCount c n (d + 1)) := by
  have hkd2 : k + 2 ≤ d + 1 := Nat.succ_le_succ hkd
  refine ⟨altSum_cancelPair_ge c k hk0 hk1 (d + 1) hkd2, ?_, ?_⟩
  · intro hvan j hnj hjd
    have hcj : c j = 0 := hvan j hnj hjd
    unfold cancelPair
    exact Decidable.byCases (p := j = k)
      (fun h => by rw [if_pos h, hcj])
      (fun h => by
        rw [if_neg h]
        exact Decidable.byCases (p := j = k + 1)
          (fun h' => by rw [if_pos h', hcj])
          (fun h' => by rw [if_neg h', hcj]))
  · intro hnk
    exact supercritCount_cancelPair_ge c n k hnk hk0 hk1 (d + 1) hkd2

end OMA.S_mo_402123

theorem OMA.solution : type_of% @OMA.S_mo_402123.main :=
  ⟨OMA.S_mo_402123.part1, OMA.S_mo_402123.part2, OMA.S_mo_402123.part3, OMA.S_mo_402123.part4⟩
