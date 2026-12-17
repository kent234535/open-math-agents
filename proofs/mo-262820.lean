import OMAStatements.S_mo_262820

open OMA.S_mo_262820

-- ============================================================================
-- Section 1: Abelian Group, Alternating Sign, and Finite Sum Infrastructure
-- ============================================================================

private theorem ab_add_zero {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (x : M) : add x z = x := by
  rw [hM.2.1, hM.2.2.1]

private theorem ab_add_neg {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (x : M) : add x (neg x) = z := by
  rw [hM.2.1, hM.2.2.2]

private theorem ab_add_left_cancel {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) {a b c : M} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← hM.1, ← hM.1, hM.2.2.2, hM.2.2.1, hM.2.2.1] at h1
  exact h1

private theorem ab_neg_zero {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) : neg z = z := by
  apply ab_add_left_cancel hM (a := z)
  rw [ab_add_neg hM, hM.2.2.1]

private theorem ab_neg_neg {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (x : M) : neg (neg x) = x := by
  apply ab_add_left_cancel hM (a := neg x)
  rw [ab_add_neg hM, hM.2.2.2]

private theorem ab_neg_add {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (x y : M) : neg (add x y) = add (neg x) (neg y) := by
  apply ab_add_left_cancel hM (a := add x y)
  rw [ab_add_neg hM, hM.1, ← hM.1 y (neg x) (neg y), hM.2.1 y (neg x),
      hM.1 (neg x) y (neg y), ab_add_neg hM, ab_add_zero hM, ab_add_neg hM]

private theorem ab_add4 {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (a b c d : M) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [hM.1, ← hM.1 b c d, hM.2.1 b c, hM.1 c b d, ← hM.1]

private theorem altSign_zero_val {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (k : Nat) : altSign neg k z = z := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk]; rfl
  · rw [hk]; exact ab_neg_zero hM

private theorem altSign_add_dist {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (k : Nat) (x y : M) :
    altSign neg k (add x y) = add (altSign neg k x) (altSign neg k y) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk]; rfl
  · rw [hk]; exact ab_neg_add hM x y

private theorem altSign_succ {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (k : Nat) (x : M) :
    altSign neg (k + 1) x = neg (altSign neg k x) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have h1 : (k + 1) % 2 = 1 := by omega
    rw [hk, h1]; rfl
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [hk, h1]; exact (ab_neg_neg hM x).symm

private theorem altSign_add_succ {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (k : Nat) (x : M) :
    add (altSign neg k x) (altSign neg (k + 1) x) = z := by
  rw [altSign_succ hM, ab_add_neg hM]

private theorem altSign_compose {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (a b : Nat) (x : M) :
    altSign neg a (altSign neg b x) = altSign neg (a + b) x := by
  induction a with
  | zero =>
    simp only [altSign, Nat.zero_mod, beq_self_eq_true, ite_true, Nat.zero_add]
  | succ a ih =>
    rw [altSign_succ hM, ih, Nat.succ_add, altSign_succ hM]

private theorem pair_zeroL {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zM : M} {addM : M → M → M} {negM : M → M} {addB : B → B → B} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) (b : B) : pair zA b = zM := by
  apply ab_add_left_cancel hM (a := pair zA b)
  rw [← hP.1, hA.2.2.1, ab_add_zero hM]

private theorem pair_zeroR {A B M : Type} {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {addA : A → A → A} {pair : A → B → M}
    (hB : IsAbGroup B zB addB negB) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) (a : A) : pair a zB = zM := by
  apply ab_add_left_cancel hM (a := pair a zB)
  rw [← hP.2, hB.2.2.1, ab_add_zero hM]

private theorem pair_negL {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zM : M} {addM : M → M → M} {negM : M → M} {addB : B → B → B} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) (a : A) (b : B) :
    pair (negA a) b = negM (pair a b) := by
  apply ab_add_left_cancel hM (a := pair a b)
  rw [← hP.1, ab_add_neg hA, pair_zeroL hA hM hP, ab_add_neg hM]

private theorem pair_negR {A B M : Type} {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {addA : A → A → A} {pair : A → B → M}
    (hB : IsAbGroup B zB addB negB) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) (a : A) (b : B) :
    pair a (negB b) = negM (pair a b) := by
  apply ab_add_left_cancel hM (a := pair a b)
  rw [← hP.2, ab_add_neg hB, pair_zeroR hB hM hP, ab_add_neg hM]

private theorem pair_altSignL {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zM : M} {addM : M → M → M} {negM : M → M} {addB : B → B → B} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) (k : Nat) (a : A) (b : B) :
    pair (altSign negA k a) b = altSign negM k (pair a b) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk]; rfl
  · rw [hk]; exact pair_negL hA hM hP a b

private theorem pair_altSignR {A B M : Type} {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {addA : A → A → A} {pair : A → B → M}
    (hB : IsAbGroup B zB addB negB) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) (k : Nat) (a : A) (b : B) :
    pair a (altSign negB k b) = altSign negM k (pair a b) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk]; rfl
  · rw [hk]; exact pair_negR hB hM hP a b

private theorem finSum_congr {M : Type} {z : M} {add : M → M → M} :
    ∀ {m : Nat} {f g : Fin m → M}, (∀ i, f i = g i) → finSum z add f = finSum z add g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩,
        finSum_congr (fun k => h ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)]

private theorem finSum_zero {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) :
    ∀ {m : Nat}, finSum z add (fun _ : Fin m => z) = z
  | 0 => rfl
  | _ + 1 => by simp only [finSum, finSum_zero hM, hM.2.2.1]

private theorem finSum_add {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) :
    ∀ {m : Nat} (f g : Fin m → M),
      finSum z add (fun i => add (f i) (g i)) = add (finSum z add f) (finSum z add g)
  | 0, _, _ => (hM.2.2.1 z).symm
  | _ + 1, f, g => by
    simp only [finSum, finSum_add hM]
    exact ab_add4 hM _ _ _ _

private theorem finSum_altSign {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) (k : Nat) :
    ∀ {m : Nat} (f : Fin m → M),
      altSign neg k (finSum z add f) = finSum z add (fun i => altSign neg k (f i))
  | 0, _ => altSign_zero_val hM k
  | _ + 1, f => by
    simp only [finSum, altSign_add_dist hM, finSum_altSign hM k]

private theorem finSum_pairL {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zM : M} {addM : M → M → M} {negM : M → M} {addB : B → B → B} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) :
    ∀ {m : Nat} (f : Fin m → A) (b : B),
      pair (finSum zA addA f) b = finSum zM addM (fun i => pair (f i) b)
  | 0, _, b => pair_zeroL hA hM hP b
  | _ + 1, f, b => by
    simp only [finSum, hP.1, finSum_pairL hA hM hP]

private theorem finSum_pairR {A B M : Type} {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {addA : A → A → A} {pair : A → B → M}
    (hB : IsAbGroup B zB addB negB) (hM : IsAbGroup M zM addM negM)
    (hP : IsBilinearPairing addA addB addM pair) :
    ∀ {m : Nat} (a : A) (g : Fin m → B),
      pair a (finSum zB addB g) = finSum zM addM (fun i => pair a (g i))
  | 0, a, _ => pair_zeroR hB hM hP a
  | _ + 1, a, g => by
    simp only [finSum, hP.2, finSum_pairR hB hM hP]

private theorem finSum_succ_last {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) :
    ∀ {m : Nat} (f : Fin (m + 1) → M),
      finSum z add f = add (finSum z add (fun i : Fin m => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩))
                           (f ⟨m, Nat.lt_succ_self m⟩)
  | 0, f => by simp only [finSum, ab_add_zero hM, hM.2.2.1]
  | k + 1, f => by
    rw [finSum, finSum_succ_last hM (fun i : Fin (k + 1) => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩), ← hM.1]
    rfl

private theorem finSum_cast {M : Type} {z : M} {add : M → M → M}
    {m n : Nat} (h : m = n) (f : Fin m → M) :
    finSum z add f = finSum z add (fun i : Fin n => f ⟨i.1, Nat.lt_of_lt_of_eq i.2 h.symm⟩) := by
  subst h; rfl

private theorem finSum_split {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) :
    ∀ (a b : Nat) (f : Fin (a + b) → M),
      finSum z add f =
        add (finSum z add (fun i : Fin a => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩))
            (finSum z add (fun j : Fin b => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩))
  | 0, b, f => by
    rw [finSum, hM.2.2.1, finSum_cast (Nat.zero_add b) f]
    exact finSum_congr (fun j => congrArg f (Fin.ext (Nat.zero_add j.1).symm))
  | a + 1, b, f => by
    have hEq : a + 1 + b = (a + b) + 1 := Nat.add_right_comm a 1 b
    rw [finSum_cast hEq f, finSum, finSum,
        finSum_split hM a b (fun k => f ⟨k.1 + 1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ k.2) hEq.symm⟩),
        ← hM.1]
    congr 1
    exact finSum_congr (fun j => congrArg f (Fin.ext (Nat.succ_add a j.1).symm))

private theorem finSum_double_cancel {M : Type} {z : M} {add : M → M → M} {neg : M → M}
    (hM : IsAbGroup M z add neg) :
    ∀ {m : Nat} (F : Fin (m + 1) → Fin m → M),
      (∀ (i : Fin m) (j : Fin (m + 1)) (hij : i.1 < j.1),
        add (F j i) (F ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
                       ⟨j.1 - 1, by have := j.2; omega⟩) = z) →
      finSum z add (fun j => finSum z add (fun i => F j i)) = z
  | 0, _, _ => by simp only [finSum, hM.2.2.1]
  | k + 1, F, hCancel => by
    change add (finSum z add (fun i : Fin (k + 1) => F ⟨0, Nat.zero_lt_succ (k + 1)⟩ i))
               (finSum z add (fun j : Fin (k + 1) =>
                 add (F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨0, Nat.zero_lt_succ k⟩)
                     (finSum z add (fun i : Fin k => F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))) = z
    rw [finSum_add hM (fun j : Fin (k + 1) => F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨0, Nat.zero_lt_succ k⟩)
                      (fun j : Fin (k + 1) => finSum z add (fun i : Fin k => F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))]
    have hPair : add (finSum z add (fun i : Fin (k + 1) => F ⟨0, Nat.zero_lt_succ (k + 1)⟩ i))
                     (finSum z add (fun j : Fin (k + 1) => F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨0, Nat.zero_lt_succ k⟩)) = z := by
      rw [← finSum_add hM]
      exact (finSum_congr (fun j : Fin (k + 1) =>
        (hM.2.1 _ _).trans (hCancel ⟨0, Nat.zero_lt_succ k⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.zero_lt_succ j.1)))).trans (finSum_zero hM)
    rw [← hM.1, hPair, hM.2.2.1]
    exact finSum_double_cancel hM
      (fun j i => F ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      (fun i j hij => by
        have h := hCancel ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hij)
        have hj1 : j.1 + 1 - 1 = (j.1 - 1) + 1 := by omega
        simpa only [hj1] using h)

-- ============================================================================
-- Section 2: Simplicial Identities, δ² = 0, and Inflation Functoriality
-- ============================================================================

private theorem barFace_simplicial {G : Type} {eG : G} {mulG : G → G → G} {invG : G → G}
    (hG : IsGroup G eG mulG invG) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
    (g : Fin (n + 2) → G) :
    barFace mulG n i (barFace mulG (n + 1) j g) =
    barFace mulG n ⟨j.1 - 1, by omega⟩ (barFace mulG (n + 1) ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self _)⟩ g) := by
  funext k
  simp only [barFace]
  rcases Decidable.em (i.1 = 0) with hi0 | hi0
  · have hj0 : ¬ (j.1 = 0) := by omega
    simp only [hi0, ite_true, hj0, ite_false]
    rcases Decidable.em (j.1 - 1 = 0) with hj1 | hj1
    · rw [if_pos hj1, if_neg (by omega : ¬ (k.1 + 1 + 1 < j.1)),
          if_neg (by omega : ¬ (k.1 + 1 + 1 = j.1))]
    · rw [if_neg hj1]
      rcases Decidable.em (k.1 + 1 < j.1 - 1) with hklt | hklt
      · rw [if_pos hklt, if_pos (by omega : k.1 + 1 + 1 < j.1)]
      · rw [if_neg hklt]
        rcases Decidable.em (k.1 + 1 = j.1 - 1) with hkeq | hkeq
        · rw [if_pos hkeq, if_neg (by omega : ¬ (k.1 + 1 + 1 < j.1)),
              if_pos (by omega : k.1 + 1 + 1 = j.1)]
        · rw [if_neg hkeq, if_neg (by omega : ¬ (k.1 + 1 + 1 < j.1)),
              if_neg (by omega : ¬ (k.1 + 1 + 1 = j.1))]
  · have hj0 : ¬ (j.1 = 0) := by omega
    have hj1 : ¬ (j.1 - 1 = 0) := by omega
    rw [if_neg hi0, if_neg hj1]
    rcases Decidable.em (k.1 + 1 < i.1) with hki | hki
    · rw [if_pos hki, if_neg hj0, if_pos (by omega : k.1 + 1 < j.1),
          if_pos (by omega : k.1 + 1 < j.1 - 1), if_neg hi0, if_pos hki]
    · rw [if_neg hki]
      rcases Decidable.em (k.1 + 1 = i.1) with hkieq | hkieq
      · rw [if_pos hkieq, if_neg hj0, if_neg hj0, if_pos (by omega : k.1 + 1 < j.1)]
        rcases Decidable.em (j.1 = i.1 + 1) with hji | hji
        · rw [if_neg (by omega : ¬ (k.1 + 1 + 1 < j.1)),
              if_pos (by omega : k.1 + 1 + 1 = j.1),
              if_neg (by omega : ¬ (k.1 + 1 < j.1 - 1)),
              if_pos (by omega : k.1 + 1 = j.1 - 1),
              if_neg hi0, if_neg hi0, if_neg hki, if_pos hkieq,
              if_neg (by omega : ¬ (k.1 + 1 + 1 < i.1)),
              if_neg (by omega : ¬ (k.1 + 1 + 1 = i.1))]
          exact (hG.1 _ _ _).symm
        · rw [if_pos (by omega : k.1 + 1 + 1 < j.1),
              if_pos (by omega : k.1 + 1 < j.1 - 1),
              if_neg hi0, if_neg hki, if_pos hkieq]
      · rw [if_neg hkieq, if_neg hj0]
        rcases Decidable.em (k.1 + 1 < j.1 - 1) with hkj1 | hkj1
        · rw [if_pos hkj1, if_pos (by omega : k.1 + 1 + 1 < j.1),
              if_neg hi0, if_neg hki, if_neg hkieq]
        · rw [if_neg hkj1]
          rcases Decidable.em (k.1 + 1 = j.1 - 1) with hkjeq | hkjeq
          · rw [if_pos hkjeq, if_neg (by omega : ¬ (k.1 + 1 + 1 < j.1)),
                if_pos (by omega : k.1 + 1 + 1 = j.1),
                if_neg hi0, if_neg hi0, if_neg hki, if_neg hkieq,
                if_neg (by omega : ¬ (k.1 + 1 + 1 < i.1)),
                if_neg (by omega : ¬ (k.1 + 1 + 1 = i.1))]
          · rw [if_neg hkjeq, if_neg (by omega : ¬ (k.1 + 1 + 1 < j.1)),
                if_neg (by omega : ¬ (k.1 + 1 + 1 = j.1)),
                if_neg hi0,
                if_neg (by omega : ¬ (k.1 + 1 + 1 < i.1)),
                if_neg (by omega : ¬ (k.1 + 1 + 1 = i.1))]

private theorem coboundary_sq_zero {G : Type} {eG : G} {mulG : G → G → G} {invG : G → G}
    {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    (hG : IsGroup G eG mulG invG) (hM : IsAbGroup M zM addM negM)
    (n : Nat) (f : Cochain G M n) (g : Fin (n + 2) → G) :
    coboundary mulG zM addM negM (n + 1) (coboundary mulG zM addM negM n f) g = zM := by
  simp only [coboundary]
  rw [finSum_congr (fun j : Fin (n + 3) => finSum_altSign hM j.1 _)]
  exact finSum_double_cancel hM
    (fun (j : Fin (n + 3)) (i : Fin (n + 2)) =>
      altSign negM j.1 (altSign negM i.1 (f (barFace mulG n i (barFace mulG (n + 1) j g)))))
    (fun i j hij => by
      rw [altSign_compose hM, altSign_compose hM, barFace_simplicial hG n i j hij g]
      have hidx : j.1 + i.1 = (i.1 + (j.1 - 1)) + 1 := by omega
      rw [hidx, hM.2.1]
      exact altSign_add_succ hM (i.1 + (j.1 - 1)) _)

private theorem barFace_infMap {G Q : Type} {mulG : G → G → G} {mulQ : Q → Q → Q} {R : G → Q}
    (hR : IsGroupHom mulG mulQ R) (n : Nat) (i : Fin (n + 2)) (g : Fin (n + 1) → G) :
    barFace mulQ n i (fun k => R (g k)) = fun k => R (barFace mulG n i g k) := by
  funext k
  simp only [barFace]
  rcases Decidable.em (i.1 = 0) with hi0 | hi0
  · simp only [hi0, ite_true]
  · simp only [hi0, ite_false]
    rcases Decidable.em (k.1 + 1 < i.1) with hlt | hlt
    · simp only [hlt, ite_true]
    · simp only [hlt, ite_false]
      rcases Decidable.em (k.1 + 1 = i.1) with heq | heq
      · rw [if_pos heq, if_pos heq]; exact (hR _ _).symm
      · simp only [heq, ite_false]

private theorem coboundary_infMap {G Q : Type} {mulG : G → G → G} {mulQ : Q → Q → Q} {R : G → Q}
    {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    (hR : IsGroupHom mulG mulQ R) (n : Nat) (α : Cochain Q M n) (g : Fin (n + 1) → G) :
    coboundary mulG zM addM negM n (infMap R n α) g =
    infMap R (n + 1) (coboundary mulQ zM addM negM n α) g := by
  simp only [coboundary, infMap]
  exact finSum_congr (fun i => by rw [barFace_infMap hR n i g])

private theorem infMap_cocycle {G Q : Type} {mulG : G → G → G} {mulQ : Q → Q → Q} {R : G → Q}
    {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    (hR : IsGroupHom mulG mulQ R) (n : Nat) (α : Cochain Q M n)
    (hα : IsCocycle mulQ zM addM negM n α) :
    IsCocycle mulG zM addM negM n (infMap R n α) := fun g => by
  rw [coboundary_infMap hR n α g]
  exact hα (fun i => R (g i))

private theorem infMap_coboundary {G Q : Type} {mulG : G → G → G} {mulQ : Q → Q → Q} {R : G → Q}
    {M : Type} {zM : M} {addM : M → M → M} {negM : M → M}
    (hR : IsGroupHom mulG mulQ R) :
    ∀ (n : Nat) (α : Cochain Q M n),
      IsCoboundary mulQ zM addM negM n α → IsCoboundary mulG zM addM negM n (infMap R n α)
  | 0, _, hα => fun g => hα (fun i => R (g i))
  | k + 1, _, ⟨c, hc⟩ => ⟨infMap R k c, fun g => by
      rw [coboundary_infMap hR k c g]
      exact hc (fun i => R (g i))⟩

-- ============================================================================
-- Section 3: Cup Product Leibniz Rule and Dimension Lifting (D → D + 1)
-- ============================================================================

private theorem takeTuple_barFace_le {G : Type} (mulG : G → G → G) (p q : Nat)
    (i : Fin (p + 1)) (g : Fin (p + q + 1) → G) :
    takeTuple p q (barFace mulG (p + q) ⟨i.1, by omega⟩ g) =
    barFace mulG p ⟨i.1, by omega⟩
      (takeTuple (p + 1) q (fun k => g ⟨k.1, Nat.lt_of_lt_of_eq k.2 (Nat.add_right_comm p 1 q)⟩)) := by
  funext k
  simp only [takeTuple, barFace]

private theorem dropTuple_barFace_le {G : Type} (mulG : G → G → G) (p q : Nat)
    (i : Fin (p + 1)) (g : Fin (p + q + 1) → G) :
    dropTuple p q (barFace mulG (p + q) ⟨i.1, by omega⟩ g) =
    dropTuple (p + 1) q (fun k => g ⟨k.1, Nat.lt_of_lt_of_eq k.2 (Nat.add_right_comm p 1 q)⟩) := by
  funext k
  simp only [dropTuple, barFace]
  rcases Decidable.em (i.1 = 0) with hi0 | hi0
  · rw [if_pos hi0]; exact congrArg g (Fin.ext (Nat.add_right_comm p k.1 1))
  · rw [if_neg hi0, if_neg (by omega : ¬ (p + k.1 + 1 < i.1)),
        if_neg (by omega : ¬ (p + k.1 + 1 = i.1))]
    exact congrArg g (Fin.ext (Nat.add_right_comm p k.1 1))

private theorem takeTuple_barFace_gt {G : Type} (mulG : G → G → G) (p q : Nat)
    (j : Fin (q + 1)) (g : Fin (p + q + 1) → G) :
    takeTuple p q (barFace mulG (p + q) ⟨p + 1 + j.1, by omega⟩ g) =
    takeTuple p (q + 1) g := by
  funext k
  simp only [takeTuple, barFace]
  have h0 : ¬ (p + 1 + j.1 = 0) := by omega
  have hlt : k.1 + 1 < p + 1 + j.1 := by omega
  simp only [h0, hlt, ite_false, ite_true]

private theorem dropTuple_barFace_gt {G : Type} (mulG : G → G → G) (p q : Nat)
    (j : Fin (q + 1)) (g : Fin (p + q + 1) → G) :
    dropTuple p q (barFace mulG (p + q) ⟨p + 1 + j.1, by omega⟩ g) =
    barFace mulG q ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (dropTuple p (q + 1) g) := by
  funext k
  simp only [dropTuple, barFace]
  have h0 : ¬ (p + 1 + j.1 = 0) := by omega
  have h0' : ¬ (j.1 + 1 = 0) := by omega
  simp only [h0, h0', ite_false]
  rcases Decidable.em (k.1 + 1 < j.1 + 1) with hlt | hlt
  · rw [if_pos hlt, if_pos (by omega : p + k.1 + 1 < p + 1 + j.1)]
  · rw [if_neg hlt]
    rcases Decidable.em (k.1 + 1 = j.1 + 1) with heq | heq
    · rw [if_pos heq, if_neg (by omega : ¬ (p + k.1 + 1 < p + 1 + j.1)),
          if_pos (by omega : p + k.1 + 1 = p + 1 + j.1)]
      exact congrArg (mulG _) (congrArg g (Fin.ext (Nat.add_assoc p k.1 1)))
    · rw [if_neg heq, if_neg (by omega : ¬ (p + k.1 + 1 < p + 1 + j.1)),
          if_neg (by omega : ¬ (p + k.1 + 1 = p + 1 + j.1))]
      exact congrArg g (Fin.ext (Nat.add_assoc p k.1 1))

private theorem boundary_take_eq {G : Type} (mulG : G → G → G) (p q : Nat)
    (g : Fin (p + q + 1) → G) :
    barFace mulG p ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
      (takeTuple (p + 1) q (fun k => g ⟨k.1, Nat.lt_of_lt_of_eq k.2 (Nat.add_right_comm p 1 q)⟩)) =
    takeTuple p (q + 1) g := by
  funext k
  simp only [barFace, takeTuple]
  have h0 : ¬ (p + 1 = 0) := by omega
  have hlt : k.1 + 1 < p + 1 := Nat.succ_lt_succ k.2
  simp only [h0, hlt, ite_false, ite_true]

private theorem boundary_drop_eq {G : Type} (mulG : G → G → G) (p q : Nat)
    (g : Fin (p + q + 1) → G) :
    dropTuple (p + 1) q (fun k => g ⟨k.1, Nat.lt_of_lt_of_eq k.2 (Nat.add_right_comm p 1 q)⟩) =
    barFace mulG q ⟨0, Nat.zero_lt_succ (q + 1)⟩ (dropTuple p (q + 1) g) := by
  funext k
  simp only [dropTuple, barFace, ite_true]
  exact congrArg g (Fin.ext (by dsimp only; omega))

private theorem cupProd_coboundary {G : Type} {mulG : G → G → G}
    {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    (hM : IsAbGroup M zM addM negM) (hP : IsBilinearPairing addA addB addM pair)
    (p q : Nat) (α : Cochain G A p) (β : Cochain G B q) (g : Fin (p + q + 1) → G) :
    coboundary mulG zM addM negM (p + q) (cupProd pair p q α β) g =
      addM (cupProd pair (p + 1) q (coboundary mulG zA addA negA p α) β
              (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩))
           (altSign negM p (cupProd pair p (q + 1) α (coboundary mulG zB addB negB q β) g)) := by
  have hDim : p + q + 2 = (p + 1) + (q + 1) := by omega
  let F : Fin (p + q + 2) → M :=
    fun i => altSign negM i.1 (pair (α (takeTuple p q (barFace mulG (p + q) i g)))
                                    (β (dropTuple p q (barFace mulG (p + q) i g))))
  let F' : Fin ((p + 1) + (q + 1)) → M := fun i => F ⟨i.1, Nat.lt_of_lt_of_eq i.2 hDim.symm⟩
  have hLHS : coboundary mulG zM addM negM (p + q) (cupProd pair p q α β) g =
      addM (finSum zM addM (fun i : Fin (p + 1) => F' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩))
           (finSum zM addM (fun j : Fin (q + 1) => F' ⟨p + 1 + j.1, Nat.add_lt_add_left j.2 _⟩)) := by
    change finSum zM addM F = _
    have hEqF : finSum zM addM F = finSum zM addM F' := finSum_cast hDim F
    rw [hEqF, finSum_split hM (p + 1) (q + 1) F']
  let S1 := finSum zM addM (fun i : Fin (p + 1) => F' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
  let S2 := finSum zM addM (fun j : Fin (q + 1) => F' ⟨p + 1 + j.1, Nat.add_lt_add_left j.2 _⟩)
  let B0 := pair (α (takeTuple p (q + 1) g))
                 (β (barFace mulG q ⟨0, Nat.zero_lt_succ (q + 1)⟩ (dropTuple p (q + 1) g)))
  have hTerm1 : cupProd pair (p + 1) q (coboundary mulG zA addA negA p α) β
      (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩) =
      addM S1 (altSign negM (p + 1) B0) := by
    simp only [cupProd, coboundary]
    rw [finSum_pairL hA hM hP, finSum_succ_last hM]
    congr 1
    · exact finSum_congr (fun i : Fin (p + 1) => by
        rw [pair_altSignL hA hM hP]
        simp only [F', F, takeTuple_barFace_le mulG p q i g, dropTuple_barFace_le mulG p q i g])
    · rw [pair_altSignL hA hM hP, boundary_take_eq mulG p q g, boundary_drop_eq mulG p q g]
  have hTerm2 : altSign negM p (cupProd pair p (q + 1) α (coboundary mulG zB addB negB q β) g) =
      addM (altSign negM p B0) S2 := by
    simp only [cupProd, coboundary]
    rw [finSum_pairR hB hM hP, finSum_altSign hM p, finSum]
    exact congrArg (addM (altSign negM p B0)) (finSum_congr (fun j : Fin (q + 1) => by
      rw [pair_altSignR hB hM hP, altSign_compose hM]
      simp only [F', F, takeTuple_barFace_gt mulG p q j g, dropTuple_barFace_gt mulG p q j g]
      have hidx : p + (j.1 + 1) = p + 1 + j.1 := by omega
      rw [hidx]))
  rw [hLHS, hTerm1, hTerm2]
  rw [hM.1 S1 (altSign negM (p + 1) B0), ← hM.1 (altSign negM (p + 1) B0) (altSign negM p B0) S2,
      hM.2.1 (altSign negM (p + 1) B0) (altSign negM p B0), altSign_add_succ hM p B0, hM.2.2.1]

private theorem infMap_cupProd {G Q A B M : Type} (R : G → Q) (pair : A → B → M)
    (p q : Nat) (α : Cochain Q A p) (β : Cochain Q B q) (g : Fin (p + q) → G) :
    infMap R (p + q) (cupProd pair p q α β) g =
    cupProd pair p q (infMap R p α) (infMap R q β) g := rfl

private theorem cupProd_cocycle {G : Type} {mulG : G → G → G}
    {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    (hM : IsAbGroup M zM addM negM) (hP : IsBilinearPairing addA addB addM pair)
    (p q : Nat) (α : Cochain G A p) (β : Cochain G B q)
    (hα : IsCocycle mulG zA addA negA p α) (hβ : IsCocycle mulG zB addB negB q β) :
    IsCocycle mulG zM addM negM (p + q) (cupProd pair p q α β) := fun g => by
  rw [cupProd_coboundary hA hB hM hP p q α β g]
  simp only [cupProd]
  rw [hα, hβ, pair_zeroL hA hM hP, pair_zeroR hB hM hP, altSign_zero_val hM, hM.2.2.1]

private theorem cupProd_coboundary_left {G : Type} {mulG : G → G → G}
    {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    (hM : IsAbGroup M zM addM negM) (hP : IsBilinearPairing addA addB addM pair)
    (D : Nat) (α : Cochain G A (D + 1)) (β : Cochain G B 1)
    (hα : IsCoboundary mulG zA addA negA (D + 1) α) (hβ : IsCocycle mulG zB addB negB 1 β) :
    IsCoboundary mulG zM addM negM (D + 1 + 1) (cupProd pair (D + 1) 1 α β) := by
  rcases hα with ⟨c, hc⟩
  refine ⟨cupProd pair D 1 c β, fun g => ?_⟩
  rw [cupProd_coboundary hA hB hM hP D 1 c β g]
  have h2 : cupProd pair D 2 c (coboundary mulG zB addB negB 1 β) g = zM := by
    simp only [cupProd]; rw [hβ, pair_zeroR hB hM hP]
  rw [h2, altSign_zero_val hM, ab_add_zero hM]
  simp only [cupProd, hc]

private theorem cupProd_coboundary_right {G : Type} {mulG : G → G → G}
    {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {pair : A → B → M}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    (hM : IsAbGroup M zM addM negM) (hP : IsBilinearPairing addA addB addM pair)
    (p q : Nat) (α : Cochain G A p) (β : Cochain G B (q + 1))
    (hα : IsCocycle mulG zA addA negA p α) (hβ : IsCoboundary mulG zB addB negB (q + 1) β) :
    IsCoboundary mulG zM addM negM (p + q + 1) (cupProd pair p (q + 1) α β) := by
  rcases hβ with ⟨c, hc⟩
  refine ⟨fun t => altSign negM p (cupProd pair p q α c t), fun g => ?_⟩
  have hCobAlt : coboundary mulG zM addM negM (p + q) (fun t => altSign negM p (cupProd pair p q α c t)) g =
      altSign negM p (coboundary mulG zM addM negM (p + q) (cupProd pair p q α c) g) := by
    simp only [coboundary]
    rw [finSum_altSign hM p]
    exact finSum_congr (fun i => by
      rw [altSign_compose hM, altSign_compose hM, Nat.add_comm i.1 p])
  rw [hCobAlt, cupProd_coboundary hA hB hM hP p q α c g]
  have h1 : cupProd pair (p + 1) q (coboundary mulG zA addA negA p α) c
      (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩) = zM := by
    simp only [cupProd]; rw [hα, pair_zeroL hA hM hP]
  rw [h1, hM.2.2.1, altSign_compose hM]
  have hEven : (p + p) % 2 = 0 := by omega
  simp only [altSign, hEven, beq_self_eq_true, ite_true, cupProd, hc]

private theorem part2_same_Q_lift {G Q : Type} {mulG : G → G → G} {mulQ : Q → Q → Q} {R : G → Q}
    {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {pair : A → B → M}
    (hR : IsGroupHom mulG mulQ R)
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    (hM : IsAbGroup M zM addM negM) (hP : IsBilinearPairing addA addB addM pair)
    (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q B 1)
    (hα : IsCocycle mulQ zA addA negA (D + 1) α)
    (hβ : IsCocycle mulQ zB addB negB 1 β)
    (hTriv : IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α)) :
    IsCocycle mulQ zM addM negM (D + 1 + 1) (cupProd pair (D + 1) 1 α β) ∧
    IsCoboundary mulG zM addM negM (D + 1 + 1) (infMap R (D + 1 + 1) (cupProd pair (D + 1) 1 α β)) := by
  refine ⟨cupProd_cocycle hA hB hM hP (D + 1) 1 α β hα hβ, ?_⟩
  have hInf : infMap R (D + 1 + 1) (cupProd pair (D + 1) 1 α β) =
      cupProd pair (D + 1) 1 (infMap R (D + 1) α) (infMap R 1 β) :=
    funext (infMap_cupProd R pair (D + 1) 1 α β)
  rw [hInf]
  exact cupProd_coboundary_left hA hB hM hP D (infMap R (D + 1) α) (infMap R 1 β)
    hTriv (infMap_cocycle hR 1 β hβ)

private theorem part2_prod_Q_lift {G Q G0 Q0 : Type}
    {mulG : G → G → G} {mulQ : Q → Q → Q} {mulG0 : G0 → G0 → G0} {mulQ0 : Q0 → Q0 → Q0}
    {R : G → Q} {R0 : G0 → Q0}
    {A B M : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    {zM : M} {addM : M → M → M} {negM : M → M} {pair : A → B → M}
    (hR : IsGroupHom mulG mulQ R) (hR0 : IsGroupHom mulG0 mulQ0 R0)
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    (hM : IsAbGroup M zM addM negM) (hP : IsBilinearPairing addA addB addM pair)
    (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q0 B 1)
    (hα : IsCocycle mulQ zA addA negA (D + 1) α)
    (hβ : IsCocycle mulQ0 zB addB negB 1 β)
    (hTriv : IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α)) :
    let α' := cupProd pair (D + 1) 1 (infMap Prod.fst (D + 1) α) (infMap Prod.snd 1 β)
    IsCocycle (prodMul mulQ mulQ0) zM addM negM (D + 1 + 1) α' ∧
    IsCoboundary (prodMul mulG mulG0) zM addM negM (D + 1 + 1)
      (infMap (prodHom R R0) (D + 1 + 1) α') := by
  have hFstQ : IsGroupHom (prodMul mulQ mulQ0) mulQ Prod.fst := fun _ _ => rfl
  have hSndQ : IsGroupHom (prodMul mulQ mulQ0) mulQ0 Prod.snd := fun _ _ => rfl
  have hFstG : IsGroupHom (prodMul mulG mulG0) mulG Prod.fst := fun _ _ => rfl
  have hProdHom : IsGroupHom (prodMul mulG mulG0) (prodMul mulQ mulQ0) (prodHom R R0) :=
    fun x y => Prod.ext (hR x.1 y.1) (hR0 x.2 y.2)
  have hα' : IsCocycle (prodMul mulQ mulQ0) zA addA negA (D + 1) (infMap Prod.fst (D + 1) α) :=
    infMap_cocycle hFstQ (D + 1) α hα
  have hβ' : IsCocycle (prodMul mulQ mulQ0) zB addB negB 1 (infMap Prod.snd 1 β) :=
    infMap_cocycle hSndQ 1 β hβ
  have hTriv' : IsCoboundary (prodMul mulG mulG0) zA addA negA (D + 1)
      (infMap (prodHom R R0) (D + 1) (infMap Prod.fst (D + 1) α)) := by
    have hEq : infMap (prodHom R R0) (D + 1) (infMap Prod.fst (D + 1) α) =
        infMap Prod.fst (D + 1) (infMap R (D + 1) α) := rfl
    rw [hEq]
    exact infMap_coboundary hFstG (D + 1) (infMap R (D + 1) α) hTriv
  exact part2_same_Q_lift hProdHom hA hB hM hP D _ _ hα' hβ' hTriv'

-- ============================================================================
-- Section 4: Central Extensions, LHS d_2-Transgression, & Z/2 → Z/4 → Z/2
-- ============================================================================

private def mkPair {Q : Type} (x y : Q) : Fin 2 → Q :=
  fun i => if i.1 == 0 then x else y

private def mkTriple {Q : Type} (x y w : Q) : Fin 3 → Q :=
  fun i => if i.1 == 0 then x else if i.1 == 1 then y else w

private theorem barFace2_0 {Q : Type} (mulQ : Q → Q → Q) (x y w : Q) :
    barFace mulQ 2 ⟨0, by decide⟩ (mkTriple x y w) = mkPair y w := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl

private theorem barFace2_1 {Q : Type} (mulQ : Q → Q → Q) (x y w : Q) :
    barFace mulQ 2 ⟨1, by decide⟩ (mkTriple x y w) = mkPair (mulQ x y) w := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl

private theorem barFace2_2 {Q : Type} (mulQ : Q → Q → Q) (x y w : Q) :
    barFace mulQ 2 ⟨2, by decide⟩ (mkTriple x y w) = mkPair x (mulQ y w) := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl

private theorem barFace2_3 {Q : Type} (mulQ : Q → Q → Q) (x y w : Q) :
    barFace mulQ 2 ⟨3, by decide⟩ (mkTriple x y w) = mkPair x y := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl

private theorem cocycle2_eq {Q N : Type} {mulQ : Q → Q → Q}
    {zN : N} {addN : N → N → N} {negN : N → N} {e : Cochain Q N 2}
    (hN : IsAbGroup N zN addN negN)
    (he : IsCocycle mulQ zN addN negN 2 e) (x y w : Q) :
    addN (e (mkPair x y)) (e (mkPair (mulQ x y) w)) =
    addN (e (mkPair y w)) (e (mkPair x (mulQ y w))) := by
  have h := he (mkTriple x y w)
  simp only [coboundary, finSum, altSign] at h
  change addN (e (barFace mulQ 2 ⟨0, by decide⟩ (mkTriple x y w)))
              (addN (negN (e (barFace mulQ 2 ⟨1, by decide⟩ (mkTriple x y w))))
                    (addN (e (barFace mulQ 2 ⟨2, by decide⟩ (mkTriple x y w)))
                          (addN (negN (e (barFace mulQ 2 ⟨3, by decide⟩ (mkTriple x y w)))) zN))) = zN at h
  rw [barFace2_0, barFace2_1, barFace2_2, barFace2_3, ab_add_zero hN] at h
  apply ab_add_left_cancel hN (a := negN (addN (e (mkPair x y)) (e (mkPair (mulQ x y) w))))
  rw [hN.2.2.2, ab_neg_add hN]
  have hRearr : addN (addN (negN (e (mkPair x y))) (negN (e (mkPair (mulQ x y) w))))
                     (addN (e (mkPair y w)) (e (mkPair x (mulQ y w)))) =
      addN (e (mkPair y w)) (addN (negN (e (mkPair (mulQ x y) w)))
                                  (addN (e (mkPair x (mulQ y w))) (negN (e (mkPair x y))))) := by
    rw [ab_add4 hN, hN.2.1 (negN (e (mkPair x y))) (e (mkPair y w)), hN.1,
        ← hN.1 (negN (e (mkPair x y))), hN.2.1 (negN (e (mkPair x y))),
        hN.1, hN.2.1 (negN (e (mkPair x y))) (e (mkPair x (mulQ y w))),
        ← hN.1 (negN (e (mkPair (mulQ x y) w)))]
  rw [hRearr]
  exact h.symm

private theorem ext_isGroup {Q N : Type} {eQ : Q} {mulQ : Q → Q → Q} {invQ : Q → Q}
    {zN : N} {addN : N → N → N} {negN : N → N} {e : Cochain Q N 2}
    (hQ : IsGroup Q eQ mulQ invQ) (hN : IsAbGroup N zN addN negN)
    (he : IsNorm2Cocycle eQ mulQ zN addN negN e) :
    IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨n1, q1⟩ ⟨n2, q2⟩ ⟨n3, q3⟩
    refine Prod.ext ?_ (hQ.1 q1 q2 q3)
    simp only [extMul]
    have hc := cocycle2_eq hN he.1 q1 q2 q3
    change addN (addN (addN (addN n1 n2) (e (mkPair q1 q2))) n3) (e (mkPair (mulQ q1 q2) q3)) =
           addN (addN n1 (addN (addN n2 n3) (e (mkPair q2 q3)))) (e (mkPair q1 (mulQ q2 q3)))
    rw [hN.1 (addN (addN n1 n2) (e (mkPair q1 q2))) n3 (e (mkPair (mulQ q1 q2) q3)),
        ab_add4 hN, hc, hN.1 n1 n2 n3,
        ← hN.1 (addN n1 (addN n2 n3)) (e (mkPair q2 q3)) (e (mkPair q1 (mulQ q2 q3))),
        hN.1 n1 (addN n2 n3) (e (mkPair q2 q3))]
  · intro ⟨n, q⟩
    refine Prod.ext ?_ (hQ.2.1 q)
    simp only [extMul, hN.2.2.1, he.2.1 q, ab_add_zero hN]
  · intro ⟨n, q⟩
    refine Prod.ext ?_ (hQ.2.2.1 q)
    simp only [extMul, ab_add_zero hN, he.2.2 q]
  · intro ⟨n, q⟩
    refine Prod.ext ?_ (hQ.2.2.2.1 q)
    simp only [extMul, extInv]
    have hSym : e (mkPair (invQ q) q) = e (mkPair q (invQ q)) := by
      have hc := cocycle2_eq hN he.1 (invQ q) q (invQ q)
      rw [hQ.2.2.2.1 q, hQ.2.2.2.2 q] at hc
      have hL : e (mkPair eQ (invQ q)) = zN := he.2.1 (invQ q)
      have hR : e (mkPair (invQ q) eQ) = zN := he.2.2 (invQ q)
      rw [hL, hR, ab_add_zero hN, ab_add_zero hN] at hc
      exact hc
    change addN (addN (addN (negN n) (negN (e (mkPair q (invQ q))))) n) (e (mkPair (invQ q) q)) = zN
    rw [hSym, hN.1 (negN n), hN.2.1 (negN (e (mkPair q (invQ q)))) n,
        ← hN.1 (negN n) n, hN.2.2.2, hN.2.2.1, hN.2.2.2]
  · intro ⟨n, q⟩
    refine Prod.ext ?_ (hQ.2.2.2.2 q)
    simp only [extMul, extInv]
    change addN (addN n (addN (negN n) (negN (e (mkPair q (invQ q)))))) (e (mkPair q (invQ q))) = zN
    rw [← hN.1 n (negN n), ab_add_neg hN, hN.2.2.1, hN.2.2.2]

private theorem ext_inf_coboundary {Q N : Type} {mulQ : Q → Q → Q}
    {zN : N} {addN : N → N → N} {negN : N → N} {e : Cochain Q N 2}
    (hN : IsAbGroup N zN addN negN) :
    IsCoboundary (extMul mulQ addN e) zN addN negN 2 (infMap Prod.snd 2 e) := by
  refine ⟨fun g => negN (g ⟨0, Nat.zero_lt_succ 0⟩).1, fun g => ?_⟩
  change addN (negN (g ⟨1, by decide⟩).1)
              (addN (negN (negN (addN (addN (g ⟨0, by decide⟩).1 (g ⟨1, by decide⟩).1)
                                      (e (mkPair (g ⟨0, by decide⟩).2 (g ⟨1, by decide⟩).2)))))
                    (addN (negN (g ⟨0, by decide⟩).1) zN)) =
         e (fun i => (g i).2)
  rw [ab_add_zero hN, ab_neg_neg hN,
      hN.2.1 (addN (addN (g ⟨0, by decide⟩).1 (g ⟨1, by decide⟩).1)
                   (e (mkPair (g ⟨0, by decide⟩).2 (g ⟨1, by decide⟩).2)))
             (negN (g ⟨0, by decide⟩).1),
      ← hN.1 (negN (g ⟨1, by decide⟩).1) (negN (g ⟨0, by decide⟩).1),
      ← ab_neg_add hN, hN.2.1 (g ⟨1, by decide⟩).1 (g ⟨0, by decide⟩).1,
      ← hN.1 (negN (addN (g ⟨0, by decide⟩).1 (g ⟨1, by decide⟩).1))
             (addN (g ⟨0, by decide⟩).1 (g ⟨1, by decide⟩).1),
      hN.2.2.2, hN.2.2.1]
  have hPair : mkPair (g ⟨0, by decide⟩).2 (g ⟨1, by decide⟩).2 =
      fun i : Fin 2 => (g i).2 := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  rw [hPair]

private def abHomZero {N M : Type} {zM : M} {addN : N → N → N} {addM : M → M → M} {negM : M → M}
    (hM : IsAbGroup M zM addM negM) : AbHom addN addM :=
  ⟨fun _ => zM, fun _ _ => (hM.2.2.1 zM).symm⟩

private def abHomAdd {N M : Type} {zM : M} {addN : N → N → N} {addM : M → M → M} {negM : M → M}
    (hM : IsAbGroup M zM addM negM) (f g : AbHom addN addM) : AbHom addN addM :=
  ⟨fun x => addM (f.1 x) (g.1 x), fun a b => by dsimp only; rw [f.2, g.2, ab_add4 hM]⟩

private def abHomNeg {N M : Type} {zM : M} {addN : N → N → N} {addM : M → M → M} {negM : M → M}
    (hM : IsAbGroup M zM addM negM) (f : AbHom addN addM) : AbHom addN addM :=
  ⟨fun x => negM (f.1 x), fun a b => by dsimp only; rw [f.2, ab_neg_add hM]⟩

private theorem abHom_isAbGroup {N M : Type} {addN : N → N → N}
    {zM : M} {addM : M → M → M} {negM : M → M}
    (hM : IsAbGroup M zM addM negM) :
    IsAbGroup (AbHom addN addM) (abHomZero hM) (abHomAdd hM) (abHomNeg hM) ∧
    IsBilinearPairing (abHomAdd hM) addN addM (evalPairing (addN := addN) (addM := addM)) :=
  ⟨⟨fun f g h => Subtype.ext (funext fun x => hM.1 (f.1 x) (g.1 x) (h.1 x)),
    fun f g => Subtype.ext (funext fun x => hM.2.1 (f.1 x) (g.1 x)),
    fun f => Subtype.ext (funext fun x => hM.2.2.1 (f.1 x)),
    fun f => Subtype.ext (funext fun x => hM.2.2.2 (f.1 x))⟩,
   ⟨fun _ _ _ => rfl, fun f a b => f.2 a b⟩⟩

private theorem abHom_finSum_eval {N M : Type} {zM : M} {addN : N → N → N} {addM : M → M → M}
    {negM : M → M} (hM : IsAbGroup M zM addM negM) :
    ∀ {m : Nat} (F : Fin m → AbHom addN addM) (n : N),
      (finSum (abHomZero hM) (abHomAdd hM) F).1 n =
      finSum zM addM (fun i => (F i).1 n)
  | 0, _, _ => rfl
  | _ + 1, F, n => by
    simp only [finSum]
    exact congrArg (addM ((F ⟨0, Nat.zero_lt_succ _⟩).1 n))
      (abHom_finSum_eval hM (fun k => F ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) n)

private theorem abHom_altSign_eval {N M : Type} {zM : M} {addN : N → N → N} {addM : M → M → M}
    {negM : M → M} (hM : IsAbGroup M zM addM negM) (k : Nat) (f : AbHom addN addM) (n : N) :
    (altSign (abHomNeg hM) k f).1 n = altSign negM k (f.1 n) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk]; rfl
  · rw [hk]; rfl

private theorem lhs_d2_transgression {Q N M : Type} {mulQ : Q → Q → Q}
    {zN : N} {addN : N → N → N} {negN : N → N}
    {zM : M} {addM : M → M → M} {negM : M → M}
    {e : Cochain Q N 2}
    (hN : IsAbGroup N zN addN negN) (hM : IsAbGroup M zM addM negM)
    (he : IsCocycle mulQ zN addN negN 2 e)
    (k : Nat) (φ : Cochain Q (AbHom addN addM) k)
    (hφ : ∀ g n, coboundary mulQ zM addM negM k (fun t => (φ t).1 n) g = zM) :
    IsCocycle mulQ zM addM negM (k + 2) (lhsD2 e k φ) ∧
    IsCoboundary (extMul mulQ addN e) zM addM negM (k + 2)
      (infMap Prod.snd (k + 2) (lhsD2 e k φ)) := by
  rcases abHom_isAbGroup (addN := addN) hM with ⟨hH, hEv⟩
  have hφCoc : IsCocycle mulQ (abHomZero hM) (abHomAdd hM) (abHomNeg hM) k φ := fun g => by
    apply Subtype.ext
    funext n
    simp only [coboundary]
    rw [abHom_finSum_eval hM]
    rw [finSum_congr (fun i => abHom_altSign_eval hM i.1 (φ (barFace mulQ k i g)) n)]
    exact hφ g n
  refine ⟨cupProd_cocycle hH hN hM hEv k 2 φ e hφCoc he, ?_⟩
  have hR : IsGroupHom (extMul mulQ addN e) mulQ Prod.snd := fun _ _ => rfl
  have hInf : infMap (Prod.snd : N × Q → Q) (k + 2) (lhsD2 e k φ) =
      cupProd (evalPairing (addN := addN) (addM := addM)) k 2
        (infMap (Prod.snd : N × Q → Q) k φ) (infMap (Prod.snd : N × Q → Q) 2 e) := rfl
  rw [hInf]
  exact cupProd_coboundary_right hH hN hM hEv k 1 (infMap Prod.snd k φ) (infMap Prod.snd 2 e)
    (infMap_cocycle hR k φ hφCoc) (ext_inf_coboundary hN)

-- ============================================================================
-- Section 5: Concrete Non-Trivial D = 2 → D + 1 = 3 Realization on Z/2 → Z/4 → Z/2
-- ============================================================================

private theorem z2_isAbGroup : IsAbGroup Bool false z2Add id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a; cases a <;> rfl
  · intro a; cases a <;> rfl

private theorem z2_and_bilinear : IsBilinearPairing z2Add z2Add z2Add (fun a b => a && b) := by
  refine ⟨?_, ?_⟩
  · intro a1 a2 b; cases a1 <;> cases a2 <;> cases b <;> rfl
  · intro a b1 b2; cases a <;> cases b1 <;> cases b2 <;> rfl

private theorem z2Cocycle2_isCocycle : IsCocycle z2Add false z2Add id 2 z2Cocycle2 := by
  intro g
  simp only [coboundary, finSum, altSign, barFace, z2Cocycle2, z2Add, id]
  cases g ⟨0, by decide⟩ <;> cases g ⟨1, by decide⟩ <;> cases g ⟨2, by decide⟩ <;> rfl

private theorem z2Cocycle1_isCocycle : IsCocycle z2Add false z2Add id 1 z2Cocycle1 := by
  intro g
  simp only [coboundary, finSum, altSign, barFace, z2Cocycle1, z2Add, id]
  cases g ⟨0, by decide⟩ <;> cases g ⟨1, by decide⟩ <;> rfl

private theorem z2Cocycle2_not_coboundary :
    ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 := by
  rintro ⟨c, hc⟩
  have h11 := hc (mkPair true true)
  have h00 := hc (mkPair false false)
  have hF0 : barFace z2Add 1 ⟨0, by decide⟩ (mkPair true true) = fun _ => true := by
    funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  have hF1 : barFace z2Add 1 ⟨1, by decide⟩ (mkPair true true) = fun _ => false := by
    funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  have hF2 : barFace z2Add 1 ⟨2, by decide⟩ (mkPair true true) = fun _ => true := by
    funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  have hG0 : barFace z2Add 1 ⟨0, by decide⟩ (mkPair false false) = fun _ => false := by
    funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  have hG1 : barFace z2Add 1 ⟨1, by decide⟩ (mkPair false false) = fun _ => false := by
    funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  have hG2 : barFace z2Add 1 ⟨2, by decide⟩ (mkPair false false) = fun _ => false := by
    funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl
  change z2Add (c (barFace z2Add 1 ⟨0, by decide⟩ (mkPair true true)))
           (z2Add (c (barFace z2Add 1 ⟨1, by decide⟩ (mkPair true true)))
             (z2Add (c (barFace z2Add 1 ⟨2, by decide⟩ (mkPair true true))) false)) = true at h11
  change z2Add (c (barFace z2Add 1 ⟨0, by decide⟩ (mkPair false false)))
           (z2Add (c (barFace z2Add 1 ⟨1, by decide⟩ (mkPair false false)))
             (z2Add (c (barFace z2Add 1 ⟨2, by decide⟩ (mkPair false false))) false)) = false at h00
  rw [hF0, hF1, hF2] at h11
  rw [hG0, hG1, hG2] at h00
  revert h11 h00
  cases c (fun _ => true) <;> cases c (fun _ => false) <;> decide

private theorem z2_alpha3_not_coboundary :
    let α3 := cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1
    ¬ IsCoboundary z2Add false z2Add id 3 α3 := by
  intro α3 ⟨c, hc⟩
  have hEval : ∀ a b d : Bool,
      z2Add (c (mkPair b d)) (z2Add (c (mkPair (z2Add a b) d))
        (z2Add (c (mkPair a (z2Add b d))) (z2Add (c (mkPair a b)) false))) = ((a && b) && d) := by
    intro a b d
    have h := hc (mkTriple a b d)
    change z2Add (c (barFace z2Add 2 ⟨0, by decide⟩ (mkTriple a b d)))
      (z2Add (c (barFace z2Add 2 ⟨1, by decide⟩ (mkTriple a b d)))
        (z2Add (c (barFace z2Add 2 ⟨2, by decide⟩ (mkTriple a b d)))
          (z2Add (c (barFace z2Add 2 ⟨3, by decide⟩ (mkTriple a b d))) false))) = ((a && b) && d) at h
    rw [barFace2_0, barFace2_1, barFace2_2, barFace2_3] at h
    exact h
  have h111 := hEval true true true
  have h001 := hEval false false true
  have h100 := hEval true false false
  simp only [z2Add, Bool.true_xor, Bool.false_xor, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false] at h111 h001 h100
  revert h111 h001 h100
  cases c (mkPair true true) <;> cases c (mkPair false true) <;>
    cases c (mkPair true false) <;> cases c (mkPair false false) <;> decide

private theorem z2_concrete_realization :
    let Gmul := extMul z2Add z2Add z2Cocycle2
    let α3 := cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1
    let α3' := cupProd (fun a b => a && b) 2 1
                 (infMap (Prod.fst : Bool × Bool → Bool) 2 z2Cocycle2)
                 (infMap (Prod.snd : Bool × Bool → Bool) 1 z2Cocycle1)
    IsCocycle z2Add false z2Add id 2 z2Cocycle2 ∧
    ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 ∧
    IsCoboundary Gmul false z2Add id 2 (infMap Prod.snd 2 z2Cocycle2) ∧
    IsCocycle z2Add false z2Add id 3 α3 ∧
    ¬ IsCoboundary z2Add false z2Add id 3 α3 ∧
    IsCoboundary Gmul false z2Add id 3 (infMap Prod.snd 3 α3) ∧
    IsCocycle (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
    ¬ IsCoboundary (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
    IsCoboundary (prodMul Gmul z2Add) false z2Add id 3
      (infMap (prodHom (Prod.snd : Bool × Bool → Bool) id) 3 α3') := by
  have hTriv2 : IsCoboundary (extMul z2Add z2Add z2Cocycle2) false z2Add id 2
      (infMap Prod.snd 2 z2Cocycle2) := ext_inf_coboundary z2_isAbGroup
  have hSame := part2_same_Q_lift (fun _ _ => rfl)
    z2_isAbGroup z2_isAbGroup z2_isAbGroup z2_and_bilinear
    1 z2Cocycle2 z2Cocycle1 z2Cocycle2_isCocycle z2Cocycle1_isCocycle hTriv2
  have hProd := part2_prod_Q_lift (mulG0 := z2Add) (mulQ0 := z2Add)
    (R := (Prod.snd : Bool × Bool → Bool)) (R0 := (id : Bool → Bool))
    (fun _ _ => rfl) (fun _ _ => rfl)
    z2_isAbGroup z2_isAbGroup z2_isAbGroup z2_and_bilinear
    1 z2Cocycle2 z2Cocycle1 z2Cocycle2_isCocycle z2Cocycle1_isCocycle hTriv2
  have hNotCob3' :
      ¬ IsCoboundary (prodMul z2Add z2Add) false z2Add id 3
          (cupProd (fun a b => a && b) 2 1
            (infMap (Prod.fst : Bool × Bool → Bool) 2 z2Cocycle2)
            (infMap (Prod.snd : Bool × Bool → Bool) 1 z2Cocycle1)) := by
    intro hCob
    have hDiag : IsGroupHom z2Add (prodMul z2Add z2Add) (fun b : Bool => (b, b)) := fun _ _ => rfl
    have hPull := infMap_coboundary hDiag 3 _ hCob
    exact z2_alpha3_not_coboundary hPull
  exact ⟨z2Cocycle2_isCocycle, z2Cocycle2_not_coboundary, hTriv2,
         hSame.1, z2_alpha3_not_coboundary, hSame.2,
         hProd.1, hNotCob3', hProd.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_262820.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, z2_concrete_realization⟩
  · intro G eG mulG invG M zM addM negM hG hM n f g
    exact coboundary_sq_zero hG hM n f g
  · intro G Q mulG mulQ R M zM addM negM hR
    exact ⟨fun n α g => coboundary_infMap hR n α g,
           fun n α hα => infMap_cocycle hR n α hα,
           fun n α hα => infMap_coboundary hR n α hα⟩
  · intro G H Q R1 R2 M n α g
    rfl
  · intro G eG mulG invG A B M zA addA negA zB addB negB zM addM negM pair _ hA hB hM hP p q α β g
    exact cupProd_coboundary hA hB hM hP p q α β g
  · intro G Q eG mulG invG eQ mulQ invQ R A B M zA addA negA zB addB negB zM addM negM pair
          _ _ hR hA hB hM hP D α β hα hβ hTriv
    exact part2_same_Q_lift hR hA hB hM hP D α β hα hβ hTriv
  · intro G Q G0 Q0 eG mulG invG eQ mulQ invQ eG0 mulG0 invG0 eQ0 mulQ0 invQ0 R R0
          A B M zA addA negA zB addB negB zM addM negM pair
          _ _ _ _ hR hR0 hA hB hM hP D α β hα hβ hTriv
    exact part2_prod_Q_lift hR hR0 hA hB hM hP D α β hα hβ hTriv
  · intro Q N M eQ mulQ invQ zN addN negN zM addM negM e hQ hN hM he
    exact ⟨ext_isGroup hQ hN he, fun _ _ => rfl, ext_inf_coboundary hN,
           fun k φ hφ => lhs_d2_transgression hN hM he.1 k φ hφ⟩
