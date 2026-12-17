import OMAStatements.S_mo_373884

namespace OMA.P_mo_373884

open OMA.S_mo_373884

private theorem finSumPrefix_congr {c : Nat} (f g : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c),
      (∀ i : Fin c, i.1 < k → f i = g i) →
      finSumPrefix f k hk = finSumPrefix g k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [finSumPrefix]
    rw [finSumPrefix_congr f g k (Nat.le_of_succ_le hk)
          (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem finSumPrefix_le {c : Nat} (f g : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c),
      (∀ i : Fin c, i.1 < k → f i ≤ g i) →
      finSumPrefix f k hk ≤ finSumPrefix g k hk
  | 0, _, _ => Nat.le_refl 0
  | k + 1, hk, h => by
    simp only [finSumPrefix]
    have h1 := finSumPrefix_le f g k (Nat.le_of_succ_le hk)
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
    omega

private theorem exists_le_with_sum {c : Nat} (cap : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c) (N : Nat),
      N ≤ finSumPrefix cap k hk →
      ∃ β : Fin c → Nat,
        (∀ i : Fin c, i.1 < k → β i ≤ cap i) ∧
        finSumPrefix β k hk = N := by
  intro k
  induction k with
  | zero =>
    intro hk N hN
    have h0 : N = 0 := Nat.eq_zero_of_le_zero hN
    subst h0
    exact ⟨fun _ => 0, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | succ k ih =>
    intro hk N hN
    simp only [finSumPrefix] at hN
    let d : Nat := min N (cap ⟨k, hk⟩)
    let N' : Nat := N - d
    have hN' : N' ≤ finSumPrefix cap k (Nat.le_of_succ_le hk) := by
      dsimp only [N', d]
      omega
    rcases ih (Nat.le_of_succ_le hk) N' hN' with ⟨β', hβ'le, hβ'sum⟩
    let β : Fin c → Nat := fun i => if i.1 = k then d else β' i
    refine ⟨β, ?_, ?_⟩
    · intro i hi
      by_cases hik : i.1 = k
      · have hiEq : i = ⟨k, hk⟩ := Fin.ext hik
        subst hiEq
        simp only [β, ↓reduceIte, d]
        omega
      · simp only [β, hik, ↓reduceIte]
        exact hβ'le i (by omega)
    · simp only [finSumPrefix]
      have hpref : finSumPrefix β k (Nat.le_of_succ_le hk) = finSumPrefix β' k (Nat.le_of_succ_le hk) := by
        apply finSumPrefix_congr
        intro i hi
        have hne : i.1 ≠ k := by omega
        simp [β, hne]
      rw [hpref, hβ'sum]
      simp only [β, ↓reduceIte, N', d]
      omega

private theorem inFiltration_iff (c N : Nat) (e : LocalBasis c) :
    inFiltration N e ↔ excessDeg e < N := by
  constructor
  · intro hfilt
    by_cases hlt : excessDeg e < N
    · exact hlt
    · have hle : N ≤ finSumPrefix (fun i => e.exp i - 1) c (Nat.le_refl c) := by
        unfold excessDeg finSum at hlt
        omega
      rcases exists_le_with_sum (fun i => e.exp i - 1) c (Nat.le_refl c) N hle with ⟨β, hβle, hβsum⟩
      have hact_none : monomialAct β e = none := hfilt β hβsum
      have hall : ∀ i : Fin c, β i < e.exp i := by
        intro i
        have h1 := hβle i i.2
        have h2 := e.pos i
        omega
      unfold monomialAct at hact_none
      rw [dif_pos hall] at hact_none
      cases hact_none
  · intro hlt β hβsum
    unfold monomialAct
    by_cases hall : ∀ i : Fin c, β i < e.exp i
    · have hle : finSum β ≤ excessDeg e := by
        unfold finSum excessDeg
        apply finSumPrefix_le
        intro i _
        have hi := hall i
        omega
      omega
    · rw [dif_neg hall]

private theorem ofSym_toSym (c n : Nat) (e : { e : LocalBasis c // excessDeg e = n }) :
    ofSym (toSym e) = e := by
  rcases e with ⟨⟨exp, pos⟩, hdeg⟩
  apply Subtype.ext
  change LocalBasis.mk (fun i => exp i - 1 + 1) _ = LocalBasis.mk exp pos
  have hexp : (fun i => exp i - 1 + 1) = exp := by
    funext i
    have hi := pos i
    omega
  congr

private theorem toSym_ofSym (c n : Nat) (a : SymMonomial c n) :
    toSym (ofSym a) = a := rfl

private theorem finSumPrefix_eq_zero {c : Nat} (f : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c),
      finSumPrefix f k hk = 0 → ∀ i : Fin c, i.1 < k → f i = 0
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, hsum, i, hi => by
    simp only [finSumPrefix] at hsum
    by_cases hik : i.1 = k
    · have hiEq : i = ⟨k, hk⟩ := Fin.ext hik
      subst hiEq
      omega
    · exact finSumPrefix_eq_zero f k (Nat.le_of_succ_le hk) (by omega) i (by omega)

private theorem symZero_unique (c : Nat) (a b : SymMonomial c 0) : a = b := by
  rcases a with ⟨fa, ha⟩
  rcases b with ⟨fb, hb⟩
  have hfa : fa = fun _ => 0 := by
    funext i
    exact finSumPrefix_eq_zero fa c (Nat.le_refl c) ha i i.2
  have hfb : fb = fun _ => 0 := by
    funext i
    exact finSumPrefix_eq_zero fb c (Nat.le_refl c) hb i i.2
  subst hfa
  subst hfb
  rfl

private theorem finSumPrefix_eq_one {c : Nat} (f : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c),
      finSumPrefix f k hk = 1 →
      ∃ i : Fin c, i.1 < k ∧ ∀ j : Fin c, j.1 < k → f j = if j = i then 1 else 0
  | 0, _, hsum => by cases hsum
  | k + 1, hk, hsum => by
    simp only [finSumPrefix] at hsum
    by_cases hfk : f ⟨k, hk⟩ = 0
    · have hprev : finSumPrefix f k (Nat.le_of_succ_le hk) = 1 := by omega
      rcases finSumPrefix_eq_one f k (Nat.le_of_succ_le hk) hprev with ⟨i, hi, hrest⟩
      refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
      intro j hj
      by_cases hjk : j.1 = k
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hjEq
        have hne : (⟨k, hk⟩ : Fin c) ≠ i := fun he => by
          have hval : k = i.1 := congrArg Fin.val he
          omega
        simp [hfk, hne]
      · exact hrest j (by omega)
    · have hfk1 : f ⟨k, hk⟩ = 1 := by omega
      have hprev0 : finSumPrefix f k (Nat.le_of_succ_le hk) = 0 := by omega
      refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, ?_⟩
      intro j hj
      by_cases hjk : j.1 = k
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hjEq
        simp [hfk1]
      · have hne : j ≠ ⟨k, hk⟩ := fun he => hjk (congrArg Fin.val he)
        have h0 := finSumPrefix_eq_zero f k (Nat.le_of_succ_le hk) hprev0 j (by omega)
        simp [h0, hne]

private theorem symOne_exists_gen (c : Nat) (a : SymMonomial c 1) :
    ∃ i : Fin c, a.deg = normalGen i := by
  rcases finSumPrefix_eq_one a.deg c (Nat.le_refl c) a.total with ⟨i, _, hi⟩
  refine ⟨i, ?_⟩
  funext j
  exact hi j j.2

private theorem normalGen_inj (c : Nat) (i j : Fin c) (h : normalGen i = normalGen j) :
    i = j := by
  have hi := congrFun h i
  simp only [normalGen, ↓reduceIte] at hi
  by_cases hij : i = j
  · exact hij
  · simp [hij] at hi

private theorem localBasis_infinite (c : Nat) (hc : 1 ≤ c) :
    ∃ f : Nat → LocalBasis c, ∀ m n : Nat, f m = f n → m = n := by
  let f : Nat → LocalBasis c := fun m =>
    ⟨fun i => if i.1 = 0 then m + 1 else 1, fun i => by
      by_cases h : i.1 = 0 <;> simp [h]⟩
  refine ⟨f, ?_⟩
  intro m n h
  have h0 := congrArg (fun b : LocalBasis c => b.exp ⟨0, hc⟩) h
  simp only [f, ↓reduceIte] at h0
  omega

end OMA.P_mo_373884

theorem OMA.solution : type_of% @OMA.S_mo_373884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_373884.inFiltration_iff
  · exact OMA.P_mo_373884.ofSym_toSym
  · exact OMA.P_mo_373884.toSym_ofSym
  · exact OMA.P_mo_373884.symZero_unique
  · exact OMA.P_mo_373884.symOne_exists_gen
  · exact OMA.P_mo_373884.normalGen_inj
  · exact OMA.P_mo_373884.localBasis_infinite
