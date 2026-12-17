import OMAStatements.S_mo_183113

namespace OMA.P_mo_183113

open OMA.S_mo_183113

private def xCoord {n : Nat} (S : Fin (n - 1) → Bool) : (k : Nat) → k < n → Int
  | 0, _ => 0
  | k + 1, hk =>
    xCoord S k (Nat.lt_of_succ_lt hk) +
      if S ⟨k, by omega⟩ then 0 else 1

private theorem xCoord_mono {n : Nat} (S : Fin (n - 1) → Bool) :
    ∀ {i j : Nat} (hi : i < n) (hj : j < n), i ≤ j → xCoord S i hi ≤ xCoord S j hj := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst h0
    exact Int.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      exact Int.le_refl _
    · have hle : i ≤ j := by omega
      have hstep : xCoord S i hi ≤ xCoord S j (Nat.lt_of_succ_lt hj) :=
        ih (Nat.lt_of_succ_lt hj) hle
      have hadd : (0 : Int) ≤ if S ⟨j, by omega⟩ then 0 else 1 := by
        cases S ⟨j, by omega⟩ <;> decide
      change xCoord S i hi ≤ xCoord S j (Nat.lt_of_succ_lt hj) +
        if S ⟨j, by omega⟩ then 0 else 1
      omega

private theorem stratum_surjective (n : Nat) (S : Fin (n - 1) → Bool) :
    ∃ z : LexConfig n, fnStratum z = S := by
  let z : LexConfig n :=
    { pts := fun i => (xCoord S i.1 i.2, (i.1 : Int))
      strictlyOrdered := fun i j hij => by
        have hle : xCoord S i.1 i.2 ≤ xCoord S j.1 j.2 :=
          xCoord_mono S i.2 j.2 (Nat.le_of_lt hij)
        by_cases heq : xCoord S i.1 i.2 = xCoord S j.1 j.2
        · exact Or.inr ⟨heq, by omega⟩
        · exact Or.inl (by omega) }
  refine ⟨z, ?_⟩
  funext i
  unfold fnStratum
  dsimp only [z, xCoord]
  have h1 : (⟨i.1, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
  by_cases hSi : S i = true
  · simp [h1, hSi]
  · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
    simp [h1, hSf]
    omega

private theorem countPrefix_eq_zero {m : Nat} (S : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      countPrefix S k hk = 0 ↔ ∀ j : Fin m, j.1 < k → S j = false := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro _ j hj
      exact absurd hj (Nat.not_lt_zero _)
    · intro _
      rfl
  | succ k ih =>
    intro hk
    simp only [countPrefix]
    cases hSk : S ⟨k, hk⟩ with
    | true =>
      simp only [ite_true]
      constructor
      · intro h
        omega
      · intro h
        have hf : S ⟨k, hk⟩ = false := h ⟨k, hk⟩ (Nat.lt_succ_self k)
        rw [hSk] at hf
        cases hf
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ih (Nat.le_of_succ_le hk)]
      constructor
      · intro h j hj
        by_cases hjk : j.1 = k
        · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
          rw [hjEq, hSk]
        · exact h j (by omega)
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

private theorem cellDim_eq_zero_iff (n : Nat) (S : Fin (n - 1) → Bool) :
    cellDim S = 0 ↔ S = fun _ => false := by
  unfold cellDim
  rw [countPrefix_eq_zero]
  constructor
  · intro h
    funext j
    exact h j j.2
  · intro h j _
    rw [h]

private theorem countPrefix_eq_one {m : Nat} (S : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      countPrefix S k hk = 1 ↔
        ∃ i : Fin m, i.1 < k ∧ ∀ j : Fin m, j.1 < k → S j = decide (j = i) := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro h
      cases h
    · rintro ⟨i, hi, _⟩
      exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk
    simp only [countPrefix]
    cases hSk : S ⟨k, hk⟩ with
    | true =>
      simp only [ite_true]
      constructor
      · intro h
        have hz : countPrefix S k (Nat.le_of_succ_le hk) = 0 := by omega
        have hall := (countPrefix_eq_zero S k (Nat.le_of_succ_le hk)).mp hz
        refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, ?_⟩
        intro j hj
        by_cases hjk : j.1 = k
        · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hjEq
          simpa using hSk
        · have hne : j ≠ ⟨k, hk⟩ := fun he => hjk (congrArg Fin.val he)
          rw [hall j (by omega)]
          simp [hne]
      · rintro ⟨i, hi, hS⟩
        have hki : S ⟨k, hk⟩ = decide (⟨k, hk⟩ = i) := hS ⟨k, hk⟩ (Nat.lt_succ_self k)
        rw [hSk] at hki
        have hiEq : (⟨k, hk⟩ : Fin m) = i := of_decide_eq_true hki.symm
        subst hiEq
        have hall : ∀ j : Fin m, j.1 < k → S j = false := by
          intro j hj
          have hne : j ≠ ⟨k, hk⟩ := fun he => by
            have hval : j.1 = k := congrArg Fin.val he
            omega
          rw [hS j (Nat.lt_succ_of_lt hj)]
          simp [hne]
        have hz := (countPrefix_eq_zero S k (Nat.le_of_succ_le hk)).mpr hall
        omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ih (Nat.le_of_succ_le hk)]
      constructor
      · rintro ⟨i, hi, hS⟩
        refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
        intro j hj
        by_cases hjk : j.1 = k
        · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hjEq
          have hne : (⟨k, hk⟩ : Fin m) ≠ i := fun he => by
            have hval : k = i.1 := congrArg Fin.val he
            omega
          rw [hSk]
          simp [hne]
        · exact hS j (by omega)
      · rintro ⟨i, hi, hS⟩
        have hne : i.1 ≠ k := by
          intro hEq
          have hiEq : i = ⟨k, hk⟩ := Fin.ext hEq
          subst hiEq
          have hki := hS ⟨k, hk⟩ (Nat.lt_succ_self k)
          rw [hSk] at hki
          simp at hki
        refine ⟨i, by omega, ?_⟩
        intro j hj
        exact hS j (Nat.lt_succ_of_lt hj)

private theorem cellDim_eq_one_iff (n : Nat) (S : Fin (n - 1) → Bool) :
    cellDim S = 1 ↔ ∃ i : Fin (n - 1), S = oneCell n i := by
  unfold cellDim oneCell
  rw [countPrefix_eq_one]
  constructor
  · rintro ⟨i, _, hS⟩
    refine ⟨i, ?_⟩
    funext j
    exact hS j j.2
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, fun _ _ => rfl⟩

private theorem oneCell_inj (n : Nat) (i j : Fin (n - 1)) :
    oneCell n i = oneCell n j → i = j := by
  intro h
  have hi := congrFun h i
  simp [oneCell] at hi
  exact hi

private theorem countPrefix_eq_two {m : Nat} (S : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      countPrefix S k hk = 2 ↔
        ∃ i j : Fin m, i.1 < j.1 ∧ j.1 < k ∧
          ∀ r : Fin m, r.1 < k → S r = decide (r = i ∨ r = j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro h
      cases h
    · rintro ⟨_, j, _, hj, _⟩
      exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk
    simp only [countPrefix]
    cases hSk : S ⟨k, hk⟩ with
    | true =>
      simp only [ite_true]
      constructor
      · intro h
        have hone : countPrefix S k (Nat.le_of_succ_le hk) = 1 := by omega
        rcases (countPrefix_eq_one S k (Nat.le_of_succ_le hk)).mp hone with ⟨i, hi, hS⟩
        refine ⟨i, ⟨k, hk⟩, hi, Nat.lt_succ_self k, ?_⟩
        intro r hr
        by_cases hrk : r.1 = k
        · have hrEq : r = ⟨k, hk⟩ := Fin.ext hrk
          subst hrEq
          rw [hSk]
          simp
        · have hne : r ≠ ⟨k, hk⟩ := fun he => hrk (congrArg Fin.val he)
          rw [hS r (by omega)]
          simp [hne]
      · rintro ⟨i, j, hij, hjk, hS⟩
        have hSkEq := hS ⟨k, hk⟩ (Nat.lt_succ_self k)
        rw [hSk] at hSkEq
        have hdisj : (⟨k, hk⟩ : Fin m) = i ∨ (⟨k, hk⟩ : Fin m) = j :=
          of_decide_eq_true hSkEq.symm
        have hjEq : j = ⟨k, hk⟩ := by
          cases hdisj with
          | inl h =>
            have : k = i.1 := congrArg Fin.val h
            omega
          | inr h =>
            exact h.symm
        subst hjEq
        have hone : countPrefix S k (Nat.le_of_succ_le hk) = 1 := by
          apply (countPrefix_eq_one S k (Nat.le_of_succ_le hk)).mpr
          refine ⟨i, hij, ?_⟩
          intro r hr
          have hne : r ≠ ⟨k, hk⟩ := fun he => by
            have hval : r.1 = k := congrArg Fin.val he
            omega
          rw [hS r (Nat.lt_succ_of_lt hr)]
          simp [hne]
        omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ih (Nat.le_of_succ_le hk)]
      constructor
      · rintro ⟨i, j, hij, hjk, hS⟩
        refine ⟨i, j, hij, Nat.lt_succ_of_lt hjk, ?_⟩
        intro r hr
        by_cases hrk : r.1 = k
        · have hrEq : r = ⟨k, hk⟩ := Fin.ext hrk
          subst hrEq
          have hnei : (⟨k, hk⟩ : Fin m) ≠ i := fun he => by
            have hval : k = i.1 := congrArg Fin.val he
            omega
          have hnej : (⟨k, hk⟩ : Fin m) ≠ j := fun he => by
            have hval : k = j.1 := congrArg Fin.val he
            omega
          rw [hSk]
          simp [hnei, hnej]
        · exact hS r (by omega)
      · rintro ⟨i, j, hij, hjk, hS⟩
        have hjne : j.1 ≠ k := by
          intro hEq
          have hjEq : j = ⟨k, hk⟩ := Fin.ext hEq
          subst hjEq
          have hki := hS ⟨k, hk⟩ (Nat.lt_succ_self k)
          rw [hSk] at hki
          simp at hki
        refine ⟨i, j, hij, by omega, ?_⟩
        intro r hr
        exact hS r (Nat.lt_succ_of_lt hr)

private theorem cellDim_eq_two_iff (n : Nat) (S : Fin (n - 1) → Bool) :
    cellDim S = 2 ↔ ∃ i j : Fin (n - 1), i.1 < j.1 ∧ S = twoCell n i j := by
  unfold cellDim twoCell
  rw [countPrefix_eq_two]
  constructor
  · rintro ⟨i, j, hij, _, hS⟩
    refine ⟨i, j, hij, ?_⟩
    funext r
    exact hS r r.2
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, j.2, fun _ _ => rfl⟩

private theorem twoCell_inj (n : Nat) (i₁ j₁ i₂ j₂ : Fin (n - 1))
    (h1 : i₁.1 < j₁.1) (h2 : i₂.1 < j₂.1)
    (heq : twoCell n i₁ j₁ = twoCell n i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi1 := congrFun heq i₁
  have hi2 := congrFun heq i₂
  have hj1 := congrFun heq j₁
  simp [twoCell] at hi1 hi2 hj1
  have hiEq : i₁ = i₂ := by
    cases hi1 with
    | inl h => exact h
    | inr h =>
      cases hi2 with
      | inl h' => exact h'.symm
      | inr h' =>
        have h1' : i₁.1 = j₂.1 := congrArg Fin.val h
        have h2' : i₂.1 = j₁.1 := congrArg Fin.val h'
        omega
  subst hiEq
  cases hj1 with
  | inl h =>
    have : j₁.1 = i₁.1 := congrArg Fin.val h
    omega
  | inr h =>
    exact ⟨rfl, h⟩

private theorem twoCell_classification (n : Nat) (i j : Fin (n - 1)) (hij : i.1 < j.1) :
    ((j.1 = i.1 + 1 ∧ classifyTwoCell i j = TwoCellType.braid ∧ (boundaryWord i j).length = 6) ∨
     (i.1 + 2 ≤ j.1 ∧ classifyTwoCell i j = TwoCellType.farComm ∧ (boundaryWord i j).length = 4)) ∧
    expSum (boundaryWord i j) = 0 := by
  by_cases h : j.1 = i.1 + 1
  · constructor
    · exact Or.inl ⟨h, by simp [classifyTwoCell, h], by simp [boundaryWord, h]⟩
    · simp [boundaryWord, h, expSum]
  · constructor
    · exact Or.inr ⟨by omega, by simp [classifyTwoCell, h], by simp [boundaryWord, h]⟩
    · simp [boundaryWord, h, expSum]

private theorem twoCell_count_split (n : Nat) (hn : 2 ≤ n) :
    (n - 2) + choose2 (n - 2) = choose2 (n - 1) := by
  unfold choose2
  have h1 : n - 1 = (n - 2) + 1 := by omega
  rw [h1]
  generalize n - 2 = m
  cases m with
  | zero => rfl
  | succ k =>
    have hmul : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) := by
      have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      rw [hsub1, hsub2]
      have hleft : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
      have hcomm : k * (k + 1) = (k + 1) * k := Nat.mul_comm k (k + 1)
      rw [hleft, hcomm]
    rw [hmul, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]

end OMA.P_mo_183113

theorem OMA.solution : type_of% @OMA.S_mo_183113.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_183113.stratum_surjective
  · exact OMA.P_mo_183113.cellDim_eq_zero_iff
  · exact OMA.P_mo_183113.cellDim_eq_one_iff
  · exact OMA.P_mo_183113.oneCell_inj
  · exact OMA.P_mo_183113.cellDim_eq_two_iff
  · exact OMA.P_mo_183113.twoCell_inj
  · exact OMA.P_mo_183113.twoCell_classification
  · exact OMA.P_mo_183113.twoCell_count_split
