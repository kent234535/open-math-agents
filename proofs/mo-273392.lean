import OMAStatements.S_mo_273392

namespace OMA.S_mo_273392

/-! ### Section 1: Elementary CommRing, Koszul Sign, and Boolean-Sum Helpers -/

private theorem r_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (R : CommRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel (R : CommRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_eq_of_add_eq_zero (R : CommRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, R.add_neg]

private theorem r_add_self_eq_self (R : CommRing) {a : R.Carrier}
    (h : a = R.add a a) : a = R.zero := by
  apply r_add_left_cancel R (a := a)
  rw [← h, r_add_zero]

private theorem r_neg_zero (R : CommRing) : R.neg R.zero = R.zero :=
  (r_neg_eq_of_add_eq_zero R (R.zero_add R.zero)).symm

private theorem r_neg_neg (R : CommRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_eq_of_add_eq_zero R (r_neg_add R a)).symm

private theorem r_add_four (R : CommRing) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem r_mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_self_eq_self R
  rw [← R.left_distrib, R.zero_add]

private theorem r_zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (R : CommRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, R.add_neg, r_mul_zero]

private theorem r_neg_mul (R : CommRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem rsign_zero (R : CommRing) (a : R.Carrier) : rsign R 0 a = a := rfl

private theorem rsign_of_zero (R : CommRing) (k : Nat) : rsign R k R.zero = R.zero := by
  unfold rsign
  split
  · rfl
  · exact r_neg_zero R

private theorem rsign_eq_zero (R : CommRing) (k : Nat) {a : R.Carrier}
    (h : rsign R k a = R.zero) : a = R.zero := by
  unfold rsign at h
  split at h
  · exact h
  · have h1 := congrArg R.neg h
    rw [r_neg_neg, r_neg_zero] at h1
    exact h1

private theorem rsign_rsign (R : CommRing) (k : Nat) (a : R.Carrier) :
    rsign R k (rsign R k a) = a := by
  unfold rsign
  split
  · rfl
  · exact r_neg_neg R a

private theorem rsign_mul_one (R : CommRing) (k : Nat) (a : R.Carrier) :
    R.mul (rsign R k R.one) a = rsign R k a := by
  unfold rsign
  split
  · exact R.one_mul a
  · rw [r_neg_mul, R.one_mul]

private theorem sumBool_zero (R : CommRing) : ∀ (n : Nat),
    sumBool R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
    show R.add (sumBool R n (fun _ => R.zero)) (sumBool R n (fun _ => R.zero)) = R.zero
    rw [sumBool_zero R n, R.zero_add]

private theorem sumBool_congr (R : CommRing) : ∀ (n : Nat) (f g : (Fin n → Bool) → R.Carrier),
    (∀ S, f S = g S) → sumBool R n f = sumBool R n g
  | 0, _, _, h => h Fin.elim0
  | n + 1, f, g, h => by
    show R.add (sumBool R n (fun S => f (Fin.cases false S)))
               (sumBool R n (fun S => f (Fin.cases true S))) =
         R.add (sumBool R n (fun S => g (Fin.cases false S)))
               (sumBool R n (fun S => g (Fin.cases true S)))
    rw [sumBool_congr R n _ _ (fun S => h (Fin.cases false S)),
        sumBool_congr R n _ _ (fun S => h (Fin.cases true S))]

private theorem sumBool_add (R : CommRing) : ∀ (n : Nat) (f g : (Fin n → Bool) → R.Carrier),
    sumBool R n (fun S => R.add (f S) (g S)) = R.add (sumBool R n f) (sumBool R n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show R.add (sumBool R n (fun S => R.add (f (Fin.cases false S)) (g (Fin.cases false S))))
               (sumBool R n (fun S => R.add (f (Fin.cases true S)) (g (Fin.cases true S)))) =
         R.add (R.add (sumBool R n (fun S => f (Fin.cases false S)))
                      (sumBool R n (fun S => f (Fin.cases true S))))
               (R.add (sumBool R n (fun S => g (Fin.cases false S)))
                      (sumBool R n (fun S => g (Fin.cases true S))))
    rw [sumBool_add R n, sumBool_add R n, r_add_four]

private theorem fin_cases_eta {n : Nat} (T : Fin (n + 1) → Bool) :
    Fin.cases (T ⟨0, Nat.zero_lt_succ n⟩) (fun i => T i.succ) = T := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem sumBool_single (R : CommRing) : ∀ (n : Nat) (T : Fin n → Bool)
    (f : (Fin n → Bool) → R.Carrier),
    (∀ S, S ≠ T → f S = R.zero) → sumBool R n f = f T
  | 0, T, f, _ => by
    show f Fin.elim0 = f T
    have hT : Fin.elim0 = T := by funext i; exact Fin.elim0 i
    rw [hT]
  | n + 1, T, f, h => by
    show R.add (sumBool R n (fun S => f (Fin.cases false S)))
               (sumBool R n (fun S => f (Fin.cases true S))) = f T
    cases h0 : T ⟨0, Nat.zero_lt_succ n⟩
    · have htrue : sumBool R n (fun S => f (Fin.cases true S)) = R.zero := by
        rw [sumBool_congr R n _ (fun _ => R.zero), sumBool_zero]
        intro S
        apply h
        intro heq
        have hc := congrFun heq ⟨0, Nat.zero_lt_succ n⟩
        change true = T ⟨0, Nat.zero_lt_succ n⟩ at hc
        rw [h0] at hc
        exact Bool.noConfusion hc
      have hfalse : sumBool R n (fun S => f (Fin.cases false S)) =
                    f (Fin.cases false (fun i => T i.succ)) := by
        apply sumBool_single R n (fun i => T i.succ)
        intro S hne
        apply h
        intro heq
        apply hne
        funext j
        have hc := congrFun heq j.succ
        simp only [Fin.cases_succ] at hc
        exact hc
      rw [htrue, hfalse, r_add_zero]
      have heta : Fin.cases false (fun i => T i.succ) = T := by
        rw [← h0]; exact fin_cases_eta T
      rw [heta]
    · have hfalse : sumBool R n (fun S => f (Fin.cases false S)) = R.zero := by
        rw [sumBool_congr R n _ (fun _ => R.zero), sumBool_zero]
        intro S
        apply h
        intro heq
        have hc := congrFun heq ⟨0, Nat.zero_lt_succ n⟩
        change false = T ⟨0, Nat.zero_lt_succ n⟩ at hc
        rw [h0] at hc
        exact Bool.noConfusion hc
      have htrue : sumBool R n (fun S => f (Fin.cases true S)) =
                   f (Fin.cases true (fun i => T i.succ)) := by
        apply sumBool_single R n (fun i => T i.succ)
        intro S hne
        apply h
        intro heq
        apply hne
        funext j
        have hc := congrFun heq j.succ
        simp only [Fin.cases_succ] at hc
        exact hc
      rw [hfalse, htrue, R.zero_add]
      have heta : Fin.cases true (fun i => T i.succ) = T := by
        rw [← h0]; exact fin_cases_eta T
      rw [heta]

/-! ### Section 2: Subset, Cardinality, Bidegree, and Koszul Helpers -/

private theorem subsetCard_eq_zero_iff : ∀ {n : Nat} (S : Fin n → Bool),
    subsetCard S = 0 ↔ ∀ i : Fin n, S i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, S => by
    unfold subsetCard
    rw [Nat.add_eq_zero_iff, subsetCard_eq_zero_iff (fun i => S i.succ)]
    constructor
    · rintro ⟨h0, hs⟩ i
      cases i using Fin.cases with
      | zero =>
        cases hval : S ⟨0, Nat.zero_lt_succ n⟩
        · exact hval
        · rw [hval] at h0; simp at h0
      | succ j => exact hs j
    · intro h
      exact ⟨by rw [h ⟨0, Nat.zero_lt_succ n⟩]; rfl, fun j => h j.succ⟩

private theorem isEmpty_iff {n : Nat} (S : Fin n → Bool) :
    isEmpty S = true ↔ ∀ i : Fin n, S i = false := by
  unfold isEmpty
  rw [decide_eq_true_iff, subsetCard_eq_zero_iff]

private theorem isEmpty_false_iff {n : Nat} (S : Fin n → Bool) :
    isEmpty S = false ↔ subsetCard S ≠ 0 := by
  unfold isEmpty
  rw [decide_eq_false_iff_not]

private theorem isDisjoint_iff : ∀ {n : Nat} (A B : Fin n → Bool),
    isDisjoint A B = true ↔ ∀ i : Fin n, ¬ (A i = true ∧ B i = true)
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, A, B => by
    unfold isDisjoint
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        isDisjoint_iff (fun i => A i.succ) (fun i => B i.succ)]
    constructor
    · rintro ⟨h0, hs⟩ i
      cases i using Fin.cases with
      | zero =>
        rintro ⟨ha, hb⟩
        change A ⟨0, Nat.zero_lt_succ n⟩ = true at ha
        change B ⟨0, Nat.zero_lt_succ n⟩ = true at hb
        rcases h0 with h0 | h0
        · rw [ha] at h0; exact Bool.noConfusion h0
        · rw [hb] at h0; exact Bool.noConfusion h0
      | succ j => exact hs j
    · intro h
      refine ⟨?_, fun j => h j.succ⟩
      cases ha : A ⟨0, Nat.zero_lt_succ n⟩
      · left; rfl
      · cases hb : B ⟨0, Nat.zero_lt_succ n⟩
        · right; rfl
        · exact False.elim (h ⟨0, Nat.zero_lt_succ n⟩ ⟨ha, hb⟩)

private theorem isSub_iff : ∀ {n : Nat} (A S : Fin n → Bool),
    isSub A S = true ↔ ∀ i : Fin n, A i = true → S i = true
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, A, S => by
    unfold isSub
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        isSub_iff (fun i => A i.succ) (fun i => S i.succ)]
    constructor
    · rintro ⟨h0, hs⟩ i ha
      cases i using Fin.cases with
      | zero =>
        change A ⟨0, Nat.zero_lt_succ n⟩ = true at ha
        rcases h0 with h0 | h0
        · rw [ha] at h0; exact Bool.noConfusion h0
        · exact h0
      | succ j => exact hs j ha
    · intro h
      refine ⟨?_, fun j => h j.succ⟩
      cases ha : A ⟨0, Nat.zero_lt_succ n⟩
      · left; rfl
      · right; exact h ⟨0, Nat.zero_lt_succ n⟩ ha

private theorem boolEq_iff {n : Nat} (T S : Fin n → Bool) :
    (isSub T S && isSub S T) = true ↔ T = S := by
  rw [Bool.and_eq_true, isSub_iff, isSub_iff]
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    cases ht : T i <;> cases hs : S i
    · rfl
    · have := h2 i hs; rw [ht] at this; exact Bool.noConfusion this
    · have := h1 i ht; rw [hs] at this; exact Bool.noConfusion this
    · rfl
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => h⟩

private theorem extBasis_self (R : CommRing) {n : Nat} (T : Fin n → Bool) :
    extBasis R T T = R.one := by
  unfold extBasis
  rw [(boolEq_iff T T).mpr rfl, if_pos rfl]

private theorem extBasis_ne (R : CommRing) {n : Nat} {T S : Fin n → Bool} (h : T ≠ S) :
    extBasis R T S = R.zero := by
  unfold extBasis
  have hf : (isSub T S && isSub S T) = false := by
    cases hb : (isSub T S && isSub S T)
    · rfl
    · exact False.elim (h ((boolEq_iff T S).mp hb))
  rw [hf]
  rfl

private theorem subsetCard_singleton : ∀ {n : Nat} (i : Fin n),
    subsetCard (singleton i) = 1
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    cases i using Fin.cases with
    | zero =>
      unfold subsetCard
      have h0 : singleton (0 : Fin (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ = true := by
        unfold singleton; exact decide_eq_true rfl
      have hs : subsetCard (fun j : Fin n => singleton (0 : Fin (n + 1)) j.succ) = 0 := by
        rw [subsetCard_eq_zero_iff]
        intro j
        unfold singleton
        exact decide_eq_false (Fin.succ_ne_zero j)
      rw [h0, hs]; rfl
    | succ k =>
      unfold subsetCard
      have h0 : singleton k.succ ⟨0, Nat.zero_lt_succ n⟩ = false := by
        unfold singleton
        exact decide_eq_false (Ne.symm (Fin.succ_ne_zero k))
      have hs : (fun j : Fin n => singleton k.succ j.succ) = singleton k := by
        funext j
        unfold singleton
        cases hjk : decide (j = k)
        · exact decide_eq_false (fun h => by
            have := Fin.ext (Nat.succ.inj (congrArg Fin.val h))
            rw [decide_eq_true this] at hjk
            exact Bool.noConfusion hjk)
        · exact decide_eq_true (congrArg Fin.succ (of_decide_eq_true hjk))
      rw [h0, hs, subsetCard_singleton k]; rfl

private theorem subsetCard_eq_one_iff : ∀ {n : Nat} (S : Fin n → Bool),
    subsetCard S = 1 ↔ ∃ i : Fin n, S = singleton i
  | 0, S => ⟨fun h => by unfold subsetCard at h; exact Nat.noConfusion h,
             fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, S => by
    constructor
    · intro h
      unfold subsetCard at h
      cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
      · rw [h0] at h
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at h
        rcases (subsetCard_eq_one_iff (fun j => S j.succ)).mp h with ⟨k, hk⟩
        refine ⟨k.succ, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero =>
          change S ⟨0, Nat.zero_lt_succ n⟩ = singleton k.succ ⟨0, Nat.zero_lt_succ n⟩
          rw [h0]; unfold singleton
          exact (decide_eq_false (Ne.symm (Fin.succ_ne_zero k))).symm
        | succ j =>
          have hj := congrFun hk j
          rw [hj]; unfold singleton
          cases hjk : decide (j = k)
          · exact (decide_eq_false (fun he => by
              have := Fin.ext (Nat.succ.inj (congrArg Fin.val he))
              rw [decide_eq_true this] at hjk
              exact Bool.noConfusion hjk)).symm
          · exact (decide_eq_true (congrArg Fin.succ (of_decide_eq_true hjk))).symm
      · rw [h0] at h
        simp only [ite_true] at h
        have hs0 : subsetCard (fun j => S j.succ) = 0 := by omega
        have hall := (subsetCard_eq_zero_iff (fun j => S j.succ)).mp hs0
        refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero =>
          change S ⟨0, Nat.zero_lt_succ n⟩ = singleton ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩
          rw [h0]; unfold singleton; exact (decide_eq_true rfl).symm
        | succ j =>
          rw [hall j]; unfold singleton
          exact (decide_eq_false (Fin.succ_ne_zero j)).symm
    · rintro ⟨i, rfl⟩
      exact subsetCard_singleton i

private theorem subsetCard_union_disjoint : ∀ {n : Nat} (A B : Fin n → Bool),
    isDisjoint A B = true → subsetCard (boolUnion A B) = subsetCard A + subsetCard B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    unfold isDisjoint at h
    rw [Bool.and_eq_true] at h
    have hih := subsetCard_union_disjoint (fun i => A i.succ) (fun i => B i.succ) h.2
    unfold subsetCard boolUnion
    have h0 := h.1
    cases ha : A ⟨0, Nat.zero_lt_succ n⟩ <;> cases hb : B ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_or, Bool.false_eq_true, ite_false, Nat.zero_add]; exact hih
    · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]; unfold boolUnion at hih; rw [hih]; omega
    · simp only [Bool.true_or, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]; unfold boolUnion at hih; rw [hih]; omega
    · rw [ha, hb] at h0; exact Bool.noConfusion h0

private theorem subsetCard_ge_two_split : ∀ {n : Nat} (S : Fin n → Bool),
    subsetCard S ≥ 2 →
    ∃ A B : Fin n → Bool,
      isDisjoint A B = true ∧ isEmpty A = false ∧ isEmpty B = false ∧ boolUnion A B = S
  | 0, S, h => by unfold subsetCard at h; omega
  | n + 1, S, h => by
    unfold subsetCard at h
    cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
    · rw [h0] at h
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at h
      rcases subsetCard_ge_two_split (fun i => S i.succ) h with ⟨A', B', hdisj, hA', hB', hunion⟩
      refine ⟨Fin.cases false A', Fin.cases false B', ?_, ?_, ?_, ?_⟩
      · rw [isDisjoint_iff]
        intro i
        cases i using Fin.cases with
        | zero => rintro ⟨ha, _⟩; exact Bool.noConfusion ha
        | succ j => exact (isDisjoint_iff A' B').mp hdisj j
      · rw [isEmpty_false_iff]; unfold subsetCard
        change (if false = true then 1 else 0) + subsetCard A' ≠ 0
        have := (isEmpty_false_iff A').mp hA'; omega
      · rw [isEmpty_false_iff]; unfold subsetCard
        change (if false = true then 1 else 0) + subsetCard B' ≠ 0
        have := (isEmpty_false_iff B').mp hB'; omega
      · funext i
        cases i using Fin.cases with
        | zero => change (false || false) = S ⟨0, Nat.zero_lt_succ n⟩; rw [h0]; rfl
        | succ j => unfold boolUnion; simp only [Fin.cases_succ]; exact congrFun hunion j
    · rw [h0] at h
      simp only [ite_true] at h
      have hs1 : subsetCard (fun i => S i.succ) ≥ 1 := by omega
      refine ⟨Fin.cases true (fun _ => false), Fin.cases false (fun i => S i.succ), ?_, ?_, ?_, ?_⟩
      · rw [isDisjoint_iff]
        intro i
        cases i using Fin.cases with
        | zero => rintro ⟨_, hb⟩; exact Bool.noConfusion hb
        | succ j => rintro ⟨ha, _⟩; exact Bool.noConfusion ha
      · rw [isEmpty_false_iff]; unfold subsetCard
        change 1 + subsetCard (fun _ : Fin n => false) ≠ 0; omega
      · rw [isEmpty_false_iff]; unfold subsetCard
        change 0 + subsetCard (fun i => S i.succ) ≠ 0; omega
      · funext i
        cases i using Fin.cases with
        | zero => change (true || false) = S ⟨0, Nat.zero_lt_succ n⟩; rw [h0]; rfl
        | succ j => unfold boolUnion; simp only [Fin.cases_succ, Bool.false_or]

private theorem oddCount_empty : ∀ {n : Nat} (bideg : Fin n → Nat × Nat) (A : Fin n → Bool),
    (∀ i, A i = false) → oddCount bideg A = 0
  | 0, _, _, _ => rfl
  | n + 1, bideg, A, h => by
    unfold oddCount
    rw [h ⟨0, Nat.zero_lt_succ n⟩, Bool.false_and]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact oddCount_empty (fun i => bideg i.succ) (fun i => A i.succ) (fun j => h j.succ)

private theorem koszulCount_empty_left : ∀ {n : Nat} (bideg : Fin n → Nat × Nat)
    (A B : Fin n → Bool), (∀ i, A i = false) → koszulCount bideg A B = 0
  | 0, _, _, _, _ => rfl
  | n + 1, bideg, A, B, h => by
    unfold koszulCount
    rw [oddCount_empty (fun i => bideg i.succ) (fun i => A i.succ) (fun j => h j.succ),
        koszulCount_empty_left (fun i => bideg i.succ) (fun i => A i.succ) (fun i => B i.succ)
          (fun j => h j.succ)]
    split <;> rfl

private theorem koszulCount_empty_right : ∀ {n : Nat} (bideg : Fin n → Nat × Nat)
    (A B : Fin n → Bool), (∀ i, B i = false) → koszulCount bideg A B = 0
  | 0, _, _, _, _ => rfl
  | n + 1, bideg, A, B, h => by
    unfold koszulCount
    rw [h ⟨0, Nat.zero_lt_succ n⟩, Bool.false_and]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact koszulCount_empty_right (fun i => bideg i.succ) (fun i => A i.succ) (fun i => B i.succ)
      (fun j => h j.succ)

private theorem biDegP_empty : ∀ {n : Nat} (bideg : Fin n → Nat × Nat) (S : Fin n → Bool),
    (∀ i, S i = false) → biDegP bideg S = 0
  | 0, _, _, _ => rfl
  | n + 1, bideg, S, h => by
    unfold biDegP
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact biDegP_empty (fun i => bideg i.succ) (fun i => S i.succ) (fun j => h j.succ)

private theorem biDegQ_empty : ∀ {n : Nat} (bideg : Fin n → Nat × Nat) (S : Fin n → Bool),
    (∀ i, S i = false) → biDegQ bideg S = 0
  | 0, _, _, _ => rfl
  | n + 1, bideg, S, h => by
    unfold biDegQ
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact biDegQ_empty (fun i => bideg i.succ) (fun i => S i.succ) (fun j => h j.succ)

private theorem biDegP_singleton : ∀ {n : Nat} (bideg : Fin n → Nat × Nat) (i : Fin n),
    biDegP bideg (singleton i) = (bideg i).1
  | 0, _, i => Fin.elim0 i
  | n + 1, bideg, i => by
    cases i using Fin.cases with
    | zero =>
      unfold biDegP
      have h0 : singleton (0 : Fin (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ = true := by
        unfold singleton; exact decide_eq_true rfl
      have hs : biDegP (fun j => bideg j.succ)
                  (fun j : Fin n => singleton (0 : Fin (n + 1)) j.succ) = 0 := by
        apply biDegP_empty
        intro j; unfold singleton; exact decide_eq_false (Fin.succ_ne_zero j)
      rw [h0, hs]; simp
    | succ k =>
      unfold biDegP
      have h0 : singleton k.succ ⟨0, Nat.zero_lt_succ n⟩ = false := by
        unfold singleton; exact decide_eq_false (Ne.symm (Fin.succ_ne_zero k))
      have hs : (fun j : Fin n => singleton k.succ j.succ) = singleton k := by
        funext j; unfold singleton
        cases hjk : decide (j = k)
        · exact decide_eq_false (fun h => by
            have := Fin.ext (Nat.succ.inj (congrArg Fin.val h))
            rw [decide_eq_true this] at hjk; exact Bool.noConfusion hjk)
        · exact decide_eq_true (congrArg Fin.succ (of_decide_eq_true hjk))
      rw [h0, hs, biDegP_singleton (fun j => bideg j.succ) k]
      simp

private theorem biDegQ_singleton : ∀ {n : Nat} (bideg : Fin n → Nat × Nat) (i : Fin n),
    biDegQ bideg (singleton i) = (bideg i).2
  | 0, _, i => Fin.elim0 i
  | n + 1, bideg, i => by
    cases i using Fin.cases with
    | zero =>
      unfold biDegQ
      have h0 : singleton (0 : Fin (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ = true := by
        unfold singleton; exact decide_eq_true rfl
      have hs : biDegQ (fun j => bideg j.succ)
                  (fun j : Fin n => singleton (0 : Fin (n + 1)) j.succ) = 0 := by
        apply biDegQ_empty
        intro j; unfold singleton; exact decide_eq_false (Fin.succ_ne_zero j)
      rw [h0, hs]; simp
    | succ k =>
      unfold biDegQ
      have h0 : singleton k.succ ⟨0, Nat.zero_lt_succ n⟩ = false := by
        unfold singleton; exact decide_eq_false (Ne.symm (Fin.succ_ne_zero k))
      have hs : (fun j : Fin n => singleton k.succ j.succ) = singleton k := by
        funext j; unfold singleton
        cases hjk : decide (j = k)
        · exact decide_eq_false (fun h => by
            have := Fin.ext (Nat.succ.inj (congrArg Fin.val h))
            rw [decide_eq_true this] at hjk; exact Bool.noConfusion hjk)
        · exact decide_eq_true (congrArg Fin.succ (of_decide_eq_true hjk))
      rw [h0, hs, biDegQ_singleton (fun j => bideg j.succ) k]
      simp

/-! ### Section 3: Part 1 — Primitive Characterization -/

private theorem part1_primitives (R : CommRing) (n : Nat)
    (bideg : Fin n → Nat × Nat) (u : ExtAlg R n) :
    IsPrimitive bideg u ↔ (∀ S : Fin n → Bool, subsetCard S ≠ 1 → u S = R.zero) := by
  constructor
  · intro hprim S hcard
    cases hc : subsetCard S with
    | zero =>
      have hall := (subsetCard_eq_zero_iff S).mp hc
      have h0 := hprim S S
      unfold extComul extInl extInr at h0
      have hdisj : isDisjoint S S = true :=
        (isDisjoint_iff S S).mpr (fun i ⟨ha, _⟩ => by rw [hall i] at ha; exact Bool.noConfusion ha)
      have hemp : isEmpty S = true := (isEmpty_iff S).mpr hall
      have hkz : koszulCount bideg S S = 0 := koszulCount_empty_left bideg S S hall
      have hunion : boolUnion S S = S := by funext i; unfold boolUnion; rw [hall i]; rfl
      rw [hdisj, hemp, hkz, hunion, if_pos rfl, if_pos rfl, rsign_zero] at h0
      exact r_add_self_eq_self R h0
    | succ m =>
      cases m with
      | zero => exact False.elim (hcard hc)
      | succ k =>
        have hge2 : subsetCard S ≥ 2 := by omega
        rcases subsetCard_ge_two_split S hge2 with ⟨A, B, hdisj, hA, hB, hunion⟩
        have h0 := hprim A B
        unfold extComul extInl extInr at h0
        rw [hdisj, hA, hB, hunion, if_pos rfl] at h0
        simp only [Bool.false_eq_true, ite_false, R.zero_add] at h0
        exact rsign_eq_zero R (koszulCount bideg A B) h0
  · intro hsupp A B
    unfold extComul extInl extInr
    cases hA : isEmpty A
    · cases hB : isEmpty B
      · simp only [Bool.false_eq_true, ite_false, R.zero_add]
        cases hdisj : isDisjoint A B
        · rfl
        · rw [if_pos rfl]
          have hcardA : subsetCard A ≠ 0 := (isEmpty_false_iff A).mp hA
          have hcardB : subsetCard B ≠ 0 := (isEmpty_false_iff B).mp hB
          have hcardU : subsetCard (boolUnion A B) ≠ 1 := by
            rw [subsetCard_union_disjoint A B hdisj]; omega
          rw [hsupp (boolUnion A B) hcardU, rsign_of_zero]
      · have hallB := (isEmpty_iff B).mp hB
        have hdisj : isDisjoint A B = true :=
          (isDisjoint_iff A B).mpr (fun i ⟨_, hb⟩ => by rw [hallB i] at hb; exact Bool.noConfusion hb)
        have hkz : koszulCount bideg A B = 0 := koszulCount_empty_right bideg A B hallB
        have hunion : boolUnion A B = A := by funext i; unfold boolUnion; rw [hallB i, Bool.or_false]
        rw [hdisj, hkz, hunion, if_pos rfl, if_pos rfl, rsign_zero]
        simp only [Bool.false_eq_true, ite_false, r_add_zero]
    · have hallA := (isEmpty_iff A).mp hA
      have hdisj : isDisjoint A B = true :=
        (isDisjoint_iff A B).mpr (fun i ⟨ha, _⟩ => by rw [hallA i] at ha; exact Bool.noConfusion ha)
      have hkz : koszulCount bideg A B = 0 := koszulCount_empty_left bideg A B hallA
      have hunion : boolUnion A B = B := by funext i; unfold boolUnion; rw [hallA i, Bool.false_or]
      cases hB : isEmpty B
      · rw [hdisj, hkz, hunion, if_pos rfl, if_pos rfl, rsign_zero]
        simp only [Bool.false_eq_true, ite_false, R.zero_add]
      · have hallB := (isEmpty_iff B).mp hB
        have hcardB : subsetCard B ≠ 1 := by
          rw [(subsetCard_eq_zero_iff B).mpr hallB]; omega
        have hcardA : subsetCard A ≠ 1 := by
          rw [(subsetCard_eq_zero_iff A).mpr hallA]; omega
        rw [hdisj, hkz, hunion, if_pos rfl, if_pos rfl, if_pos rfl, rsign_zero,
            hsupp B hcardB, hsupp A hcardA, R.zero_add]

/-! ### Section 4: Linear Decomposition & Part 2 — Coderivations Preserve Primitives -/

private theorem lin_decomp (R : CommRing) : ∀ (n : Nat) (f : ExtAlg R n → R.Carrier),
    (∀ u v, f (extAdd u v) = R.add (f u) (f v)) →
    (∀ c u, f (extScale c u) = R.mul c (f u)) →
    ∀ u : ExtAlg R n, f u = sumBool R n (fun S => R.mul (u S) (f (extBasis R S)))
  | 0, f, _, hscale, u => by
    have hu : u = extScale (u Fin.elim0) (extBasis R Fin.elim0) := by
      funext S
      have hS : S = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [hS]; unfold extScale; rw [extBasis_self, r_mul_one]
    show f u = R.mul (u Fin.elim0) (f (extBasis R Fin.elim0))
    rw [← hscale (u Fin.elim0) (extBasis R Fin.elim0), ← hu]
  | n + 1, f, hadd, hscale, u => by
    let embF : ExtAlg R n → ExtAlg R (n + 1) :=
      fun v S => if S ⟨0, Nat.zero_lt_succ n⟩ then R.zero else v (fun i => S i.succ)
    let embT : ExtAlg R n → ExtAlg R (n + 1) :=
      fun v S => if S ⟨0, Nat.zero_lt_succ n⟩ then v (fun i => S i.succ) else R.zero
    have hu : u = extAdd (embF (fun S => u (Fin.cases false S)))
                         (embT (fun S => u (Fin.cases true S))) := by
      funext S
      unfold extAdd
      dsimp only [embF, embT]
      cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
      · simp only [Bool.false_eq_true, ite_false, r_add_zero]
        have heta : Fin.cases false (fun i => S i.succ) = S := by rw [← h0]; exact fin_cases_eta S
        rw [heta]
      · simp only [ite_true, R.zero_add]
        have heta : Fin.cases true (fun i => S i.succ) = S := by rw [← h0]; exact fin_cases_eta S
        rw [heta]
    have hf0_add : ∀ v w, f (embF (extAdd v w)) = R.add (f (embF v)) (f (embF w)) := by
      intro v w
      have h1 : embF (extAdd v w) = extAdd (embF v) (embF w) := by
        funext S; unfold extAdd; dsimp only [embF]
        cases S ⟨0, Nat.zero_lt_succ n⟩
        · rfl
        · simp only [ite_true, R.zero_add]
      rw [h1, hadd]
    have hf0_scale : ∀ c v, f (embF (extScale c v)) = R.mul c (f (embF v)) := by
      intro c v
      have h1 : embF (extScale c v) = extScale c (embF v) := by
        funext S; unfold extScale; dsimp only [embF]
        cases S ⟨0, Nat.zero_lt_succ n⟩
        · rfl
        · simp only [ite_true, r_mul_zero]
      rw [h1, hscale]
    have hf1_add : ∀ v w, f (embT (extAdd v w)) = R.add (f (embT v)) (f (embT w)) := by
      intro v w
      have h1 : embT (extAdd v w) = extAdd (embT v) (embT w) := by
        funext S; unfold extAdd; dsimp only [embT]
        cases S ⟨0, Nat.zero_lt_succ n⟩
        · simp only [Bool.false_eq_true, ite_false, R.zero_add]
        · rfl
      rw [h1, hadd]
    have hf1_scale : ∀ c v, f (embT (extScale c v)) = R.mul c (f (embT v)) := by
      intro c v
      have h1 : embT (extScale c v) = extScale c (embT v) := by
        funext S; unfold extScale; dsimp only [embT]
        cases S ⟨0, Nat.zero_lt_succ n⟩
        · simp only [Bool.false_eq_true, ite_false, r_mul_zero]
        · rfl
      rw [h1, hscale]
    have hembF_basis : ∀ T : Fin n → Bool, embF (extBasis R T) = extBasis R (Fin.cases false T) := by
      intro T; funext S; dsimp only [embF]; unfold extBasis
      cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
      · have heq : (isSub (Fin.cases false T) S && isSub S (Fin.cases false T)) =
                   (isSub T (fun i => S i.succ) && isSub (fun i => S i.succ) T) := by
          show (((!false || S ⟨0, Nat.zero_lt_succ n⟩) && isSub T (fun i => S i.succ)) &&
                ((!S ⟨0, Nat.zero_lt_succ n⟩ || false) && isSub (fun i => S i.succ) T)) = _
          rw [h0]; rfl
        rw [heq]; rfl
      · have hf : (isSub (Fin.cases false T) S && isSub S (Fin.cases false T)) = false := by
          show (((!false || S ⟨0, Nat.zero_lt_succ n⟩) && isSub T (fun i => S i.succ)) &&
                ((!S ⟨0, Nat.zero_lt_succ n⟩ || false) && isSub (fun i => S i.succ) T)) = false
          rw [h0]; simp
        rw [hf]; rfl
    have hembT_basis : ∀ T : Fin n → Bool, embT (extBasis R T) = extBasis R (Fin.cases true T) := by
      intro T; funext S; dsimp only [embT]; unfold extBasis
      cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
      · have hf : (isSub (Fin.cases true T) S && isSub S (Fin.cases true T)) = false := by
          show (((!true || S ⟨0, Nat.zero_lt_succ n⟩) && isSub T (fun i => S i.succ)) &&
                ((!S ⟨0, Nat.zero_lt_succ n⟩ || true) && isSub (fun i => S i.succ) T)) = false
          rw [h0]; simp
        rw [hf]; rfl
      · have heq : (isSub (Fin.cases true T) S && isSub S (Fin.cases true T)) =
                   (isSub T (fun i => S i.succ) && isSub (fun i => S i.succ) T) := by
          show (((!true || S ⟨0, Nat.zero_lt_succ n⟩) && isSub T (fun i => S i.succ)) &&
                ((!S ⟨0, Nat.zero_lt_succ n⟩ || true) && isSub (fun i => S i.succ) T)) = _
          rw [h0]; rfl
        rw [heq]; rfl
    have hf_split : f u = R.add (f (embF (fun S => u (Fin.cases false S))))
                                (f (embT (fun S => u (Fin.cases true S)))) := by
      rw [← hadd, ← hu]
    have hIH0 := lin_decomp R n (fun v => f (embF v)) hf0_add hf0_scale (fun S => u (Fin.cases false S))
    have hIH1 := lin_decomp R n (fun v => f (embT v)) hf1_add hf1_scale (fun S => u (Fin.cases true S))
    rw [hf_split, hIH0, hIH1]
    show R.add (sumBool R n (fun S => R.mul (u (Fin.cases false S)) (f (embF (extBasis R S)))))
               (sumBool R n (fun S => R.mul (u (Fin.cases true S)) (f (embT (extBasis R S))))) =
         R.add (sumBool R n (fun S => R.mul (u (Fin.cases false S)) (f (extBasis R (Fin.cases false S)))))
               (sumBool R n (fun S => R.mul (u (Fin.cases true S)) (f (extBasis R (Fin.cases true S)))))
    exact congrArg₂ R.add
      (sumBool_congr R n _ _ (fun S => by rw [hembF_basis S]))
      (sumBool_congr R n _ _ (fun S => by rw [hembT_basis S]))

private theorem hopfDiff_zero {R : CommRing} {n : Nat} {bideg : Fin n → Nat × Nat} {r : Nat}
    (d : HopfDiff R bideg r) (S : Fin n → Bool) :
    d.toFun (fun _ => R.zero) S = R.zero := by
  have hz : (fun _ : Fin n → Bool => R.zero) = extScale R.zero (extOne R n) := by
    funext T; unfold extScale; exact (r_zero_mul R _).symm
  rw [hz, d.map_scale, r_zero_mul]

private theorem part2_preserve_primitives (R : CommRing) (n : Nat)
    (bideg : Fin n → Nat × Nat) (r : Nat) (d : HopfDiff R bideg r)
    (u : ExtAlg R n) (hprim : IsPrimitive bideg u) :
    IsPrimitive bideg (d.toFun u) := by
  intro A B
  rw [d.coderiv u A B]
  have hL : tensorMapLeft d.toFun (extComul bideg u) A B = extInl (d.toFun u) A B := by
    unfold tensorMapLeft
    rw [sumBool_congr R n _ _ (fun S => by rw [hprim S B, R.left_distrib]), sumBool_add]
    have hL1 : sumBool R n (fun S => R.mul (d.toFun (extBasis R S) A) (extInl u S B)) =
               extInl (d.toFun u) A B := by
      unfold extInl
      cases hB : isEmpty B
      · simp only [Bool.false_eq_true, ite_false, r_mul_zero, sumBool_zero]
      · simp only [ite_true]
        rw [sumBool_congr R n _ _ (fun S => R.mul_comm (d.toFun (extBasis R S) A) (u S))]
        exact (lin_decomp R n (fun v => d.toFun v A)
          (fun v w => d.map_add v w A) (fun c v => d.map_scale c v A) u).symm
    have hL2 : sumBool R n (fun S => R.mul (d.toFun (extBasis R S) A) (extInr u S B)) = R.zero := by
      rw [sumBool_congr R n _ (fun _ => R.zero), sumBool_zero]
      intro S
      unfold extInr
      cases hS : isEmpty S
      · simp only [Bool.false_eq_true, ite_false, r_mul_zero]
      · have hS0 : S = (fun _ => false) := funext ((isEmpty_iff S).mp hS)
        rw [hS0]
        change R.mul (d.toFun (extOne R n) A) _ = R.zero
        rw [d.map_one, r_zero_mul]
    rw [hL1, hL2, r_add_zero]
  have hR : tensorMapRight bideg d.toFun (extComul bideg u) A B = extInr (d.toFun u) A B := by
    unfold tensorMapRight
    have hslice : extComul bideg u A = extAdd (extInl u A) (extInr u A) := by
      funext C; exact hprim A C
    rw [hslice, d.map_add (extInl u A) (extInr u A) B]
    have hR1 : d.toFun (extInl u A) B = R.zero := by
      have hsc : extInl u A = extScale (u A) (extOne R n) := by
        funext C; unfold extInl extScale extOne extBasis
        cases hC : isEmpty C
        · have hf : (isSub (fun _ => false) C && isSub C (fun _ => false)) = false := by
            cases hb : (isSub (fun _ => false) C && isSub C (fun _ => false))
            · rfl
            · have heq := (boolEq_iff (fun _ => false) C).mp hb
              rw [← heq] at hC
              have := (isEmpty_iff (fun _ : Fin n => false)).mpr (fun _ => rfl)
              rw [this] at hC; exact Bool.noConfusion hC
          rw [hf]; simp only [Bool.false_eq_true, ite_false, r_mul_zero]
        · have hC0 : C = (fun _ => false) := funext ((isEmpty_iff C).mp hC)
          rw [hC0, (boolEq_iff _ _).mpr rfl]; simp only [ite_true, r_mul_one]
      rw [hsc, d.map_scale, d.map_one, r_mul_zero]
    rw [hR1, R.zero_add]
    unfold extInr
    cases hA : isEmpty A
    · change rsign R (totDeg bideg A) (d.toFun (fun _ => R.zero) B) = R.zero
      rw [hopfDiff_zero d B, rsign_of_zero]
    · have htot : totDeg bideg A = 0 := by
        unfold totDeg
        rw [biDegP_empty bideg A ((isEmpty_iff A).mp hA),
            biDegQ_empty bideg A ((isEmpty_iff A).mp hA)]
      change rsign R (totDeg bideg A) (d.toFun u B) = d.toFun u B
      rw [htot, rsign_zero]
  rw [hL, hR]

/-! ### Section 5: Part 3 — Serre Spectral Sequence Collapse & Hopf Basis Survival -/

private theorem exists_true_of_card_pos : ∀ {n : Nat} (S : Fin n → Bool),
    subsetCard S ≠ 0 → ∃ i : Fin n, S i = true
  | 0, S, h => by unfold subsetCard at h; exact False.elim (h rfl)
  | n + 1, S, h => by
    unfold subsetCard at h
    cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
    · rw [h0] at h
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at h
      rcases exists_true_of_card_pos (fun j => S j.succ) h with ⟨k, hk⟩
      exact ⟨k.succ, hk⟩
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩

private theorem subsetCard_diff_singleton : ∀ {n : Nat} (S : Fin n → Bool) (i : Fin n),
    S i = true → subsetCard (boolDiff S (singleton i)) + 1 = subsetCard S
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, S, i, hi => by
    cases i using Fin.cases with
    | zero =>
      unfold subsetCard boolDiff
      have h0 : singleton (0 : Fin (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ = true := by
        unfold singleton; exact decide_eq_true rfl
      have hi' : S ⟨0, Nat.zero_lt_succ n⟩ = true := hi
      have htail : (fun j : Fin n => S j.succ && !(singleton (0 : Fin (n + 1)) j.succ)) =
                   (fun j : Fin n => S j.succ) := by
        funext j
        have hf : singleton (0 : Fin (n + 1)) j.succ = false := by
          unfold singleton; exact decide_eq_false (Fin.succ_ne_zero j)
        rw [hf]; simp
      rw [h0, hi', htail]; simp [Nat.add_comm]
    | succ k =>
      unfold subsetCard boolDiff
      have h0 : singleton k.succ ⟨0, Nat.zero_lt_succ n⟩ = false := by
        unfold singleton; exact decide_eq_false (Ne.symm (Fin.succ_ne_zero k))
      have htail : (fun j : Fin n => S j.succ && !(singleton k.succ j.succ)) =
                   boolDiff (fun j => S j.succ) (singleton k) := by
        funext j; unfold boolDiff singleton
        cases hjk : decide (j = k)
        · have hf : decide (j.succ = k.succ) = false := decide_eq_false (fun h => by
            have := Fin.ext (Nat.succ.inj (congrArg Fin.val h))
            rw [decide_eq_true this] at hjk; exact Bool.noConfusion hjk)
          rw [hf]
        · have ht : decide (j.succ = k.succ) = true := decide_eq_true (congrArg Fin.succ (of_decide_eq_true hjk))
          rw [ht]
      rw [h0, htail]
      have hih := subsetCard_diff_singleton (fun j => S j.succ) k hi
      simp only [Bool.not_false, Bool.and_true]
      omega

private theorem extMul_gen_basis {R : CommRing} {n : Nat} (bideg : Fin n → Nat × Nat)
    (S : Fin n → Bool) (i : Fin n) (hi : S i = true) :
    extMul bideg (extGen R i) (extBasis R (boolDiff S (singleton i))) =
    extScale (rsign R (koszulCount bideg (singleton i) (boolDiff S (singleton i))) R.one)
             (extBasis R S) := by
  funext T
  unfold extMul extGen extScale
  rw [sumBool_single R n (singleton i) _ (fun A hne => by
        cases hsub : isSub A T
        · rfl
        · rw [if_pos rfl, extBasis_ne R hne.symm, r_zero_mul, rsign_of_zero])]
  rw [extBasis_self, R.one_mul]
  cases hsub : isSub (singleton i) T
  · have hne : S ≠ T := by
      intro heq; subst heq
      have h1 : isSub (singleton i) S = true := (isSub_iff _ _).mpr (fun j hj => by
        unfold singleton at hj
        rw [of_decide_eq_true hj]; exact hi)
      rw [h1] at hsub; exact Bool.noConfusion hsub
    rw [extBasis_ne R hne, r_mul_zero]; rfl
  · rw [if_pos rfl]
    have hTi : T i = true := (isSub_iff _ _).mp hsub i (by unfold singleton; exact decide_eq_true rfl)
    have hiff : boolDiff S (singleton i) = boolDiff T (singleton i) ↔ S = T := by
      constructor
      · intro hdiff
        funext j
        cases hji : decide (j = i)
        · have hj := congrFun hdiff j
          unfold boolDiff singleton at hj
          rw [hji] at hj; simp at hj; exact hj
        · rw [of_decide_eq_true hji, hi, hTi]
      · rintro rfl; rfl
    cases heq : (isSub S T && isSub T S)
    · have hne : S ≠ T := fun h => by rw [(boolEq_iff S T).mpr h] at heq; exact Bool.noConfusion heq
      have hne' : boolDiff S (singleton i) ≠ boolDiff T (singleton i) := fun h => hne (hiff.mp h)
      rw [extBasis_ne R hne', extBasis_ne R hne, rsign_of_zero, r_mul_zero]
    · have hST : S = T := (boolEq_iff S T).mp heq
      subst hST
      rw [extBasis_self, extBasis_self, r_mul_one]

private theorem part3_collapse (R : CommRing) (n : Nat) (bideg : Fin n → Nat × Nat)
    (hodd : ∀ i : Fin n,
      ((bideg i).1 = 0 ∧ (bideg i).2 % 2 = 1) ∨
      ((bideg i).2 = 0 ∧ (bideg i).1 % 2 = 1))
    (r : Nat) (hr : r ≥ 2) (d : HopfDiff R bideg r) :
    (∀ (i : Fin n) (S : Fin n → Bool), d.toFun (extGen R i) S = R.zero) ∧
    (∀ (u : ExtAlg R n) (S : Fin n → Bool), d.toFun u S = R.zero) ∧
    (R.one ≠ R.zero → ∀ (i : Fin n) (u : ExtAlg R n),
      ¬ (∀ S : Fin n → Bool, d.toFun u S = extGen R i S)) := by
  have hgen : ∀ (i : Fin n) (T : Fin n → Bool), d.toFun (extGen R i) T = R.zero := by
    intro i T
    apply Classical.byContradiction
    intro hne
    have hprim_gen : IsPrimitive bideg (extGen R i) := by
      rw [part1_primitives]
      intro S hcard
      apply extBasis_ne R
      intro heq
      rw [← heq, subsetCard_singleton] at hcard
      exact hcard rfl
    have hprim_d : IsPrimitive bideg (d.toFun (extGen R i)) :=
      part2_preserve_primitives R n bideg r d (extGen R i) hprim_gen
    have hcardT : subsetCard T = 1 := by
      apply Classical.byContradiction
      intro hc
      exact hne ((part1_primitives R n bideg (d.toFun (extGen R i))).mp hprim_d T hc)
    rcases (subsetCard_eq_one_iff T).mp hcardT with ⟨k, rfl⟩
    rcases d.bideg_shift (singleton i) (singleton k) hne with ⟨hP, hQ⟩
    rw [biDegP_singleton, biDegP_singleton] at hP
    rw [biDegQ_singleton, biDegQ_singleton] at hQ
    rcases hodd i with ⟨hi1, hi2⟩ | ⟨hi2, _⟩
    · rcases hodd k with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩ <;> omega
    · omega
  have hbasis : ∀ (m : Nat) (S : Fin n → Bool), subsetCard S = m →
      ∀ T : Fin n → Bool, d.toFun (extBasis R S) T = R.zero := by
    intro m
    induction m with
    | zero =>
      intro S hcard T
      have hS : S = (fun _ => false) := funext ((subsetCard_eq_zero_iff S).mp hcard)
      rw [hS]
      exact d.map_one T
    | succ k ih =>
      intro S hcard T
      have hpos : subsetCard S ≠ 0 := by omega
      rcases exists_true_of_card_pos S hpos with ⟨i, hi⟩
      let S' := boolDiff S (singleton i)
      have hcard' : subsetCard S' = k := by
        dsimp only [S']; have := subsetCard_diff_singleton S i hi; omega
      let c := rsign R (koszulCount bideg (singleton i) S') R.one
      have hmul : extMul bideg (extGen R i) (extBasis R S') = extScale c (extBasis R S) :=
        extMul_gen_basis bideg S i hi
      have hinv : extBasis R S = extScale c (extMul bideg (extGen R i) (extBasis R S')) := by
        funext U
        rw [hmul]
        unfold extScale
        dsimp only [c]
        rw [rsign_mul_one, rsign_mul_one, rsign_rsign]
      rw [hinv, d.map_scale, d.leibniz]
      have hterm1 : extMul bideg (d.toFun (extGen R i)) (extBasis R S') T = R.zero := by
        unfold extMul
        rw [sumBool_congr R n _ (fun _ => R.zero), sumBool_zero]
        intro A
        split
        · rw [hgen i A, r_zero_mul, rsign_of_zero]
        · rfl
      have hterm2 : extMul bideg (extParity bideg (extGen R i)) (d.toFun (extBasis R S')) T = R.zero := by
        unfold extMul
        rw [sumBool_congr R n _ (fun _ => R.zero), sumBool_zero]
        intro A
        split
        · rw [ih S' hcard' (boolDiff T A), r_mul_zero, rsign_of_zero]
        · rfl
      rw [hterm1, hterm2, R.zero_add, r_mul_zero]
  have hall : ∀ (u : ExtAlg R n) (T : Fin n → Bool), d.toFun u T = R.zero := by
    intro u T
    rw [lin_decomp R n (fun v => d.toFun v T)
      (fun v w => d.map_add v w T) (fun c v => d.map_scale c v T) u]
    rw [sumBool_congr R n _ (fun _ => R.zero), sumBool_zero]
    intro S
    rw [hbasis (subsetCard S) S rfl T, r_mul_zero]
  refine ⟨hgen, hall, ?_⟩
  intro hone i u heq
  have h1 := heq (singleton i)
  rw [hall u (singleton i)] at h1
  unfold extGen at h1
  rw [extBasis_self] at h1
  exact hone h1.symm

/-! ### Section 6: Part 4 — Necessity of Odd-Degree Primitives (Explicit Counterexample over F_2) -/

private def F2 : CommRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

private def ceBideg : Fin 2 → Nat × Nat :=
  fun i => if i.val = 0 then (0, 1) else (2, 0)

private def ceS0 : Fin 2 → Bool := fun _ => false
private def ceSa : Fin 2 → Bool := singleton ⟨0, by decide⟩
private def ceSb : Fin 2 → Bool := singleton ⟨1, by decide⟩
private def ceSab : Fin 2 → Bool := fun _ => true

private theorem fin2_bool_cases (S : Fin 2 → Bool) :
    S = ceS0 ∨ S = ceSa ∨ S = ceSb ∨ S = ceSab := by
  cases h0 : S ⟨0, by decide⟩ <;> cases h1 : S ⟨1, by decide⟩
  · left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · right; right; left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · right; left; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
  · right; right; right; funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1

private def ceFun (u : ExtAlg F2 2) : ExtAlg F2 2 :=
  fun S => if isSub ceSb S && isSub S ceSb then u ceSa else false

private def ceEval (c0 ca cb cab : Bool) : ExtAlg F2 2 :=
  fun S => if S ⟨0, by decide⟩ then (if S ⟨1, by decide⟩ then cab else ca)
           else (if S ⟨1, by decide⟩ then cb else c0)

private theorem ce_eq_eval (u : ExtAlg F2 2) :
    u = ceEval (u ceS0) (u ceSa) (u ceSb) (u ceSab) := by
  funext S
  rcases fin2_bool_cases S with rfl | rfl | rfl | rfl <;> rfl

private theorem ce_leibniz_eval (c0 ca cb cab d0 da db dab : Bool) (S : Fin 2 → Bool) :
    ceFun (extMul ceBideg (ceEval c0 ca cb cab) (ceEval d0 da db dab)) S =
    F2.add (extMul ceBideg (ceFun (ceEval c0 ca cb cab)) (ceEval d0 da db dab) S)
           (extMul ceBideg (extParity ceBideg (ceEval c0 ca cb cab)) (ceFun (ceEval d0 da db dab)) S) := by
  rcases fin2_bool_cases S with rfl | rfl | rfl | rfl <;>
  · cases c0 <;> cases ca <;> cases cb <;> cases cab <;>
    cases d0 <;> cases da <;> cases db <;> cases dab <;> rfl

private theorem ce_coderiv_eval (c0 ca cb cab : Bool) (A B : Fin 2 → Bool) :
    extComul ceBideg (ceFun (ceEval c0 ca cb cab)) A B =
    F2.add (tensorMapLeft ceFun (extComul ceBideg (ceEval c0 ca cb cab)) A B)
           (tensorMapRight ceBideg ceFun (extComul ceBideg (ceEval c0 ca cb cab)) A B) := by
  rcases fin2_bool_cases A with rfl | rfl | rfl | rfl <;>
  rcases fin2_bool_cases B with rfl | rfl | rfl | rfl <;>
  · cases c0 <;> cases ca <;> cases cb <;> cases cab <;> rfl

private def ceDiff : HopfDiff F2 ceBideg 2 where
  toFun := ceFun
  map_add := by
    intro u v S; unfold ceFun extAdd; cases (isSub ceSb S && isSub S ceSb) <;> rfl
  map_scale := by
    intro c u S; unfold ceFun extScale; cases (isSub ceSb S && isSub S ceSb)
    · exact (Bool.and_false c).symm
    · rfl
  map_one := by
    intro S; unfold ceFun; cases (isSub ceSb S && isSub S ceSb) <;> rfl
  bideg_shift := by
    intro S T hne
    rcases fin2_bool_cases S with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases T with rfl | rfl | rfl | rfl
    all_goals first | (exact ⟨rfl, rfl⟩) | (exact False.elim (hne rfl))
  leibniz := by
    intro u v S
    have hu := ce_eq_eval u
    have hv := ce_eq_eval v
    rw [hu, hv]
    exact ce_leibniz_eval _ _ _ _ _ _ _ _ S
  coderiv := by
    intro u A B
    have hu := ce_eq_eval u
    rw [hu]
    exact ce_coderiv_eval _ _ _ _ A B

private theorem part4_counterexample :
    ∃ (R : CommRing) (bideg : Fin 2 → Nat × Nat) (d : HopfDiff R bideg 2),
      R.one ≠ R.zero ∧
      bideg ⟨0, by decide⟩ = (0, 1) ∧
      bideg ⟨1, by decide⟩ = (2, 0) ∧
      (∀ u S, d.toFun (d.toFun u) S = R.zero) ∧
      (∀ S, d.toFun (extGen R ⟨0, by decide⟩) S = extGen R ⟨1, by decide⟩ S) ∧
      ¬ (∀ S, d.toFun (extGen R ⟨0, by decide⟩) S = R.zero) := by
  refine ⟨F2, ceBideg, ceDiff, Bool.noConfusion, rfl, rfl, ?_, ?_, ?_⟩
  · intro u S; change (if isSub ceSb S && isSub S ceSb then ceFun u ceSa else false) = false
    cases (isSub ceSb S && isSub S ceSb) <;> rfl
  · intro S; rcases fin2_bool_cases S with rfl | rfl | rfl | rfl <;> rfl
  · intro h; have h1 := h ceSb; exact Bool.noConfusion h1

end OMA.S_mo_273392

theorem OMA.solution : type_of% @OMA.S_mo_273392.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_273392.part1_primitives
  · exact OMA.S_mo_273392.part2_preserve_primitives
  · exact OMA.S_mo_273392.part3_collapse
  · exact OMA.S_mo_273392.part4_counterexample
