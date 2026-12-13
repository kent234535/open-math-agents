import OMAStatements.S_mo_138346

namespace OMA.P_mo_138346

open OMA.S_mo_138346

-- ============================================================================
-- Section 1: Constructive Rat and Fin helpers
-- ============================================================================

private theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  cases hn

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  cases hn

private theorem rat_one_ne_two : (1 : Rat) ≠ (2 : Rat) := by
  intro h
  have hn := congrArg Rat.num h
  cases hn

private theorem rat_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun x => a⁻¹ * x) h
    rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul,
      Rat.mul_zero] at h1
    exact h1

private theorem rat_add_neg_eq_zero {a b : Rat} : a + -b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a + -b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
    exact h1
  · intro h
    rw [h, Rat.add_neg_cancel]

private theorem rat_sub_ne_zero {a b : Rat} : a + -b ≠ 0 ↔ a ≠ b :=
  not_congr rat_add_neg_eq_zero

private theorem rat_mul_ne_zero {a b : Rat} : a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun ha => h (by rw [ha, Rat.zero_mul]), fun hb => h (by rw [hb, Rat.mul_zero])⟩
  · intro ⟨ha, hb⟩ h
    rcases rat_mul_eq_zero h with rfl | rfl
    · exact ha rfl
    · exact hb rfl

private def finCons {α : Type} {n : Nat} (x : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem sumExp_finCons {n : Nat} (k : Nat) (d : Fin n → Nat) :
    sumExp (finCons k d) = k + sumExp d := rfl

-- ============================================================================
-- Section 2: Finite sum helper and listGetP
-- ============================================================================

private def sumRange (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumRange f k + f k

private theorem sumRange_zero_all {f : Nat → Rat} {m : Nat}
    (hf : ∀ i, i < m → f i = 0) : sumRange f m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k), Rat.add_zero]

private theorem sumRange_congr {f g : Nat → Rat} {m : Nat}
    (h : ∀ i, i < m → f i = g i) : sumRange f m = sumRange g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumRange_add (f g : Nat → Rat) (m : Nat) :
    sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => simp only [sumRange, Rat.add_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc (sumRange g k) (f k),
      Rat.add_comm (sumRange g k) (f k), Rat.add_assoc (f k), ← Rat.add_assoc]

private theorem sumRange_succ_shift (f : Nat → Rat) (m : Nat) :
    sumRange f (m + 1) = f 0 + sumRange (fun i => f (i + 1)) m := by
  induction m with
  | zero =>
    simp only [sumRange, Rat.zero_add, Rat.add_zero]
  | succ k ih =>
    change sumRange f (k + 1) + f (k + 1) = f 0 + (sumRange (fun i => f (i + 1)) k + f (k + 1))
    rw [ih, Rat.add_assoc]

private theorem sumRange_single {f : Nat → Rat} {m j : Nat} (hj : j < m)
    (hf : ∀ i, i < m → i ≠ j → f i = 0) : sumRange f m = f j := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    simp only [sumRange]
    by_cases hjk : j = k
    · subst hjk
      rw [sumRange_zero_all (fun i hi => hf i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
        Rat.zero_add]
    · have hj' : j < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk
      rw [ih hj' (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne),
        hf k (Nat.lt_succ_self k) (Ne.symm hjk), Rat.add_zero]

private def listGetP {n : Nat} (ps : List (MPoly n)) (k : Nat) : MPoly n :=
  match ps[k]? with
  | none => zeroP n
  | some p => p

private theorem listGetP_nil {n : Nat} (k : Nat) : listGetP (n := n) [] k = zeroP n := rfl

private theorem listGetP_cons_zero {n : Nat} (p : MPoly n) (ps : List (MPoly n)) :
    listGetP (p :: ps) 0 = p := rfl

private theorem listGetP_cons_succ {n : Nat} (p : MPoly n) (ps : List (MPoly n)) (k : Nat) :
    listGetP (p :: ps) (k + 1) = listGetP ps k := rfl

private theorem listGetP_ge {n : Nat} {ps : List (MPoly n)} {k : Nat} (hk : ps.length ≤ k) :
    listGetP ps k = zeroP n := by
  unfold listGetP
  rw [List.getElem?_eq_none hk]

private theorem listGetP_take {n : Nat} (ps : List (MPoly n)) (m k : Nat) :
    listGetP (ps.take m) k = if k < m then listGetP ps k else zeroP n := by
  induction ps generalizing m k with
  | nil =>
    simp only [List.take_nil, listGetP_nil, ite_self]
  | cons p ps ih =>
    cases m with
    | zero =>
      simp only [List.take_zero, listGetP_nil, Nat.not_lt_zero, ↓reduceIte]
    | succ m' =>
      cases k with
      | zero =>
        simp only [List.take_succ_cons, listGetP_cons_zero, Nat.zero_lt_succ, ↓reduceIte]
      | succ k' =>
        simp only [List.take_succ_cons, listGetP_cons_succ, Nat.succ_lt_succ_iff]
        exact ih m' k'

private theorem coeff_zeroP : (n : Nat) → (d : Fin n → Nat) → coeff (zeroP n) d = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem coeff_succ {n : Nat} (ps : MPoly (n + 1)) (d : Fin (n + 1) → Nat) :
    coeff ps d = coeff (listGetP ps (d 0)) (fun i => d i.succ) := by
  simp only [coeff, listGetP]
  cases ps[d 0]? with
  | none => exact (coeff_zeroP n (fun i => d i.succ)).symm
  | some p => rfl

private theorem coeff_succ_finCons {n : Nat} (ps : MPoly (n + 1)) (k : Nat) (d' : Fin n → Nat) :
    coeff ps (finCons k d') = coeff (listGetP ps k) d' := by
  rw [coeff_succ]
  rfl

-- ============================================================================
-- Section 3: coeff homomorphisms, polyEq, and HasTotalDeg
-- ============================================================================

private theorem coeff_addList_aux {n : Nat}
    (ih : ∀ (p q : MPoly n) (d : Fin n → Nat), coeff (addP p q) d = coeff p d + coeff q d)
    (ps qs : List (MPoly n)) (k : Nat) (d : Fin n → Nat) :
    coeff (listGetP (addList addP ps qs) k) d =
      coeff (listGetP ps k) d + coeff (listGetP qs k) d := by
  induction ps generalizing qs k with
  | nil =>
    simp only [addList, listGetP_nil, coeff_zeroP, Rat.zero_add]
  | cons p ps ihp =>
    cases qs with
    | nil =>
      simp only [addList, listGetP_nil, coeff_zeroP, Rat.add_zero]
    | cons q qs =>
      cases k with
      | zero =>
        simp only [addList, listGetP_cons_zero]
        exact ih p q d
      | succ k' =>
        simp only [addList, listGetP_cons_succ]
        exact ihp qs k'

private theorem coeff_addP : {n : Nat} → (p q : MPoly n) → (d : Fin n → Nat) →
    coeff (addP p q) d = coeff p d + coeff q d
  | 0, _, _, _ => rfl
  | _ + 1, ps, qs, d => by
    rw [coeff_succ, coeff_succ, coeff_succ]
    exact coeff_addList_aux coeff_addP ps qs (d 0) (fun i => d i.succ)

private theorem coeff_map_aux {n : Nat} (f : MPoly n → MPoly n) (g : Rat → Rat)
    (h0 : g 0 = 0) (hf : ∀ p d, coeff (f p) d = g (coeff p d))
    (ps : List (MPoly n)) (k : Nat) (d : Fin n → Nat) :
    coeff (listGetP (ps.map f) k) d = g (coeff (listGetP ps k) d) := by
  induction ps generalizing k with
  | nil =>
    simp only [List.map_nil, listGetP_nil, coeff_zeroP, h0]
  | cons p ps ih =>
    cases k with
    | zero =>
      simp only [List.map_cons, listGetP_cons_zero]
      exact hf p d
    | succ k' =>
      simp only [List.map_cons, listGetP_cons_succ]
      exact ih k'

private theorem coeff_negP : {n : Nat} → (p : MPoly n) → (d : Fin n → Nat) →
    coeff (negP p) d = -(coeff p d)
  | 0, _, _ => rfl
  | _ + 1, ps, d => by
    rw [coeff_succ, coeff_succ]
    exact coeff_map_aux negP (fun x => -x) Rat.neg_zero coeff_negP ps (d 0) (fun i => d i.succ)

private theorem coeff_subP {n : Nat} (p q : MPoly n) (d : Fin n → Nat) :
    coeff (subP p q) d = coeff p d + -(coeff q d) := by
  unfold subP
  rw [coeff_addP, coeff_negP]

private theorem coeff_constP : (n : Nat) → (r : Rat) → (d : Fin n → Nat) →
    coeff (constP n r) d = if sumExp d = 0 then r else 0
  | 0, _, _ => rfl
  | n + 1, r, d => by
    rw [coeff_succ]
    change coeff (listGetP [constP n r] (d 0)) (fun i => d i.succ) =
      if d 0 + sumExp (fun i => d i.succ) = 0 then r else 0
    cases h0 : d 0 with
    | zero =>
      simp only [listGetP_cons_zero, Nat.zero_add]
      exact coeff_constP n r (fun i => d i.succ)
    | succ k =>
      simp only [listGetP_cons_succ, listGetP_nil, coeff_zeroP, Nat.succ_add,
        Nat.succ_ne_zero, ↓reduceIte]

private theorem coeff_oneP : (n : Nat) → (d : Fin n → Nat) →
    coeff (oneP n) d = if sumExp d = 0 then 1 else 0
  | 0, _ => rfl
  | n + 1, d => by
    rw [coeff_succ]
    change coeff (listGetP [oneP n] (d 0)) (fun i => d i.succ) =
      if d 0 + sumExp (fun i => d i.succ) = 0 then 1 else 0
    cases h0 : d 0 with
    | zero =>
      simp only [listGetP_cons_zero, Nat.zero_add]
      exact coeff_oneP n (fun i => d i.succ)
    | succ k =>
      simp only [listGetP_cons_succ, listGetP_nil, coeff_zeroP, Nat.succ_add,
        Nat.succ_ne_zero, ↓reduceIte]

private theorem coeff_mulP_zero_left : {n : Nat} → (q : MPoly n) → (d : Fin n → Nat) →
    coeff (mulP (zeroP n) q) d = 0
  | 0, _, _ => Rat.zero_mul _
  | _ + 1, _, _ => rfl

private theorem coeff_mulList_nil_right {n : Nat} (ps : List (MPoly n)) (k : Nat)
    (d' : Fin n → Nat) :
    coeff (listGetP (mulList (zeroP n) addP mulP ps []) k) d' = 0 := by
  induction ps generalizing k with
  | nil => simp only [mulList, listGetP_nil, coeff_zeroP]
  | cons p ps ih =>
    simp only [mulList, List.map_nil, addList]
    cases k with
    | zero => simp only [listGetP_cons_zero, coeff_zeroP]
    | succ k' =>
      simp only [listGetP_cons_succ]
      exact ih k'

private theorem coeff_mulP_zero_right : {n : Nat} → (p : MPoly n) → (d : Fin n → Nat) →
    coeff (mulP p (zeroP n)) d = 0
  | 0, _, _ => Rat.mul_zero _
  | n + 1, ps, d => by
    rw [coeff_succ]
    exact coeff_mulList_nil_right ps (d 0) (fun i => d i.succ)

private theorem coeff_mulP_succ {n : Nat} (ps qs : MPoly (n + 1)) (k : Nat) (d' : Fin n → Nat) :
    coeff (listGetP (mulP ps qs) k) d' =
      sumRange (fun i => coeff (mulP (listGetP ps i) (listGetP qs (k - i))) d') (k + 1) := by
  change coeff (listGetP (mulList (zeroP n) addP mulP ps qs) k) d' = _
  induction ps generalizing k with
  | nil =>
    simp only [mulList, listGetP_nil, coeff_zeroP]
    symm
    exact sumRange_zero_all (fun i _ => coeff_mulP_zero_left _ _)
  | cons p ps ih =>
    simp only [mulList]
    rw [coeff_addList_aux coeff_addP]
    rw [sumRange_succ_shift]
    cases k with
    | zero =>
      simp only [listGetP_cons_zero, coeff_zeroP, Rat.add_zero, Nat.sub_zero, sumRange]
      cases qs with
      | nil => simp only [List.map_nil, listGetP_nil, coeff_zeroP, coeff_mulP_zero_right]
      | cons q qs => rfl
    | succ k' =>
      simp only [listGetP_cons_succ, listGetP_cons_zero, Nat.sub_zero]
      have hmap : coeff (listGetP (qs.map (mulP p)) (k' + 1)) d' =
          coeff (mulP p (listGetP qs (k' + 1))) d' := by
        cases hq : qs[k' + 1]? with
        | none =>
          have hlen : qs.length ≤ k' + 1 := List.getElem?_eq_none_iff.mp hq
          have hlen' : (qs.map (mulP p)).length ≤ k' + 1 := by simp only [List.length_map]; exact hlen
          rw [listGetP_ge hlen', listGetP_ge hlen, coeff_zeroP, coeff_mulP_zero_right]
        | some q =>
          unfold listGetP
          rw [List.getElem?_map, hq]
          rfl
      rw [hmap, ih k']
      congr 1
      apply sumRange_congr
      intro i _
      simp only [Nat.succ_sub_succ_eq_sub]

private theorem polyEq_refl {n : Nat} (p : MPoly n) : polyEq p p := fun _ => rfl

private theorem polyEq_symm {n : Nat} {p q : MPoly n} (h : polyEq p q) : polyEq q p :=
  fun d => (h d).symm

private theorem polyEq_mulP_congr : {n : Nat} → {p1 p2 q1 q2 : MPoly n} →
    polyEq p1 p2 → polyEq q1 q2 → polyEq (mulP p1 q1) (mulP p2 q2)
  | 0, _, _, _, _, hp, hq, d => by
    have h1 := hp d
    have h2 := hq d
    exact congrArg₂ (· * ·) h1 h2
  | n + 1, p1, p2, q1, q2, hp, hq, d => by
    rw [coeff_succ, coeff_succ, coeff_mulP_succ, coeff_mulP_succ]
    apply sumRange_congr
    intro i _
    have hpi : polyEq (listGetP p1 i) (listGetP p2 i) := fun e => by
      have := hp (finCons i e)
      simpa only [coeff_succ_finCons] using this
    have hqi : polyEq (listGetP q1 (d 0 - i)) (listGetP q2 (d 0 - i)) := fun e => by
      have := hq (finCons (d 0 - i) e)
      simpa only [coeff_succ_finCons] using this
    exact polyEq_mulP_congr hpi hqi (fun j => d j.succ)

private theorem polyEq_mulP_one_left : {n : Nat} → (p : MPoly n) → polyEq (mulP (oneP n) p) p
  | 0, p, _ => Rat.one_mul p
  | n + 1, ps, d => by
    rw [coeff_succ, coeff_succ, coeff_mulP_succ]
    have h0 : (0 : Nat) < d 0 + 1 := Nat.zero_lt_succ (d 0)
    rw [sumRange_single h0]
    · simp only [oneP, listGetP_cons_zero, Nat.sub_zero]
      exact polyEq_mulP_one_left (listGetP ps (d 0)) (fun i => d i.succ)
    · intro i _ hne
      cases i with
      | zero => exact absurd rfl hne
      | succ i' =>
        simp only [oneP, listGetP_cons_succ, listGetP_nil]
        exact coeff_mulP_zero_left _ _

private theorem polyEq_mulP_one_right : {n : Nat} → (p : MPoly n) → polyEq (mulP p (oneP n)) p
  | 0, p, _ => Rat.mul_one p
  | n + 1, ps, d => by
    rw [coeff_succ, coeff_succ, coeff_mulP_succ]
    have hk : d 0 < d 0 + 1 := Nat.lt_succ_self (d 0)
    rw [sumRange_single hk]
    · simp only [Nat.sub_self, oneP, listGetP_cons_zero]
      exact polyEq_mulP_one_right (listGetP ps (d 0)) (fun i => d i.succ)
    · intro i hi hne
      have hpos : 0 < d 0 - i := by omega
      cases hsub : d 0 - i with
      | zero => omega
      | succ m =>
        simp only [oneP, listGetP_cons_succ, listGetP_nil]
        exact coeff_mulP_zero_right _ _

private theorem polyEq_mulP_add_left : {n : Nat} → (p q r : MPoly n) →
    polyEq (mulP (addP p q) r) (addP (mulP p r) (mulP q r))
  | 0, a, b, c, _ => Rat.add_mul a b c
  | n + 1, ps, qs, rs, d => by
    rw [coeff_addP, coeff_succ, coeff_succ, coeff_succ,
      coeff_mulP_succ, coeff_mulP_succ, coeff_mulP_succ, ← sumRange_add]
    apply sumRange_congr
    intro i _
    have hadd : polyEq (listGetP (addP ps qs) i) (addP (listGetP ps i) (listGetP qs i)) := by
      intro e
      have h1 := coeff_addP ps qs (finCons i e)
      rw [coeff_succ_finCons, coeff_succ_finCons, coeff_succ_finCons] at h1
      rw [coeff_addP]
      exact h1
    rw [polyEq_mulP_congr hadd (polyEq_refl _) (fun j => d j.succ)]
    rw [polyEq_mulP_add_left (listGetP ps i) (listGetP qs i) (listGetP rs (d 0 - i))
      (fun j => d j.succ)]
    exact coeff_addP _ _ _

private theorem hasTotalDeg_zeroP {n : Nat} (D : Nat) : HasTotalDeg D (zeroP n) :=
  fun d _ => coeff_zeroP n d

private theorem hasTotalDeg_constP {n : Nat} (r : Rat) : HasTotalDeg 0 (constP n r) := by
  intro d hd
  rw [coeff_constP]
  have hne : sumExp d ≠ 0 := Nat.ne_of_gt hd
  simp only [hne, ↓reduceIte]

private theorem hasTotalDeg_oneP {n : Nat} : HasTotalDeg 0 (oneP n) := by
  intro d hd
  rw [coeff_oneP]
  have hne : sumExp d ≠ 0 := Nat.ne_of_gt hd
  simp only [hne, ↓reduceIte]

private theorem hasTotalDeg_varP : {n : Nat} → (i : Fin n) → HasTotalDeg 1 (varP i)
  | n + 1, ⟨0, _⟩, d, hd => by
    rw [coeff_succ]
    change coeff (listGetP [zeroP n, oneP n] (d 0)) (fun j => d j.succ) = 0
    cases h0 : d 0 with
    | zero =>
      simp only [listGetP_cons_zero, coeff_zeroP]
    | succ k =>
      cases k with
      | zero =>
        simp only [listGetP_cons_succ, listGetP_cons_zero]
        have hpos : 0 < sumExp (fun j => d j.succ) := by
          have : 1 < d 0 + sumExp (fun j => d j.succ) := hd
          omega
        exact hasTotalDeg_oneP (fun j => d j.succ) hpos
      | succ k' =>
        simp only [listGetP_cons_succ, listGetP_nil, coeff_zeroP]
  | n + 1, ⟨k + 1, hk⟩, d, hd => by
    rw [coeff_succ]
    change coeff (listGetP [varP (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩] (d 0))
      (fun j => d j.succ) = 0
    cases h0 : d 0 with
    | zero =>
      simp only [listGetP_cons_zero]
      have hgt : 1 < sumExp (fun j => d j.succ) := by
        have : 1 < d 0 + sumExp (fun j => d j.succ) := hd
        omega
      exact hasTotalDeg_varP ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => d j.succ) hgt
    | succ m =>
      simp only [listGetP_cons_succ, listGetP_nil, coeff_zeroP]

private theorem hasTotalDeg_addP {n : Nat} {D : Nat} {p q : MPoly n}
    (hp : HasTotalDeg D p) (hq : HasTotalDeg D q) : HasTotalDeg D (addP p q) := by
  intro d hd
  rw [coeff_addP, hp d hd, hq d hd, Rat.add_zero]

private theorem hasTotalDeg_negP {n : Nat} {D : Nat} {p : MPoly n}
    (hp : HasTotalDeg D p) : HasTotalDeg D (negP p) := by
  intro d hd
  rw [coeff_negP, hp d hd, Rat.neg_zero]

private theorem hasTotalDeg_subP {n : Nat} {D : Nat} {p q : MPoly n}
    (hp : HasTotalDeg D p) (hq : HasTotalDeg D q) : HasTotalDeg D (subP p q) :=
  hasTotalDeg_addP hp (hasTotalDeg_negP hq)

private theorem hasTotalDeg_mulP : {n : Nat} → {D1 D2 : Nat} → {p q : MPoly n} →
    HasTotalDeg D1 p → HasTotalDeg D2 q → HasTotalDeg (D1 + D2) (mulP p q)
  | 0, _, _, _, _, _, _, d, hd => by
    exfalso
    exact Nat.not_lt_zero _ hd
  | n + 1, D1, D2, ps, qs, hp, hq, d, hd => by
    rw [coeff_succ, coeff_mulP_succ]
    apply sumRange_zero_all
    intro i hi
    have hi_le : i ≤ d 0 := Nat.le_of_lt_succ hi
    by_cases h1 : D1 < i
    · have hzero : polyEq (listGetP ps i) (zeroP n) := fun e => by
        rw [coeff_zeroP, ← coeff_succ_finCons]
        exact hp (finCons i e) (by rw [sumExp_finCons]; omega)
      rw [polyEq_mulP_congr hzero (polyEq_refl _) (fun j => d j.succ)]
      exact coeff_mulP_zero_left _ _
    · by_cases h2 : D2 < d 0 - i
      · have hzero : polyEq (listGetP qs (d 0 - i)) (zeroP n) := fun e => by
          rw [coeff_zeroP, ← coeff_succ_finCons]
          exact hq (finCons (d 0 - i) e) (by rw [sumExp_finCons]; omega)
        rw [polyEq_mulP_congr (polyEq_refl _) hzero (fun j => d j.succ)]
        exact coeff_mulP_zero_right _ _
      · have hpi : HasTotalDeg (D1 - i) (listGetP ps i) := fun e he => by
          rw [← coeff_succ_finCons]
          exact hp (finCons i e) (by rw [sumExp_finCons]; omega)
        have hqi : HasTotalDeg (D2 - (d 0 - i)) (listGetP qs (d 0 - i)) := fun e he => by
          rw [← coeff_succ_finCons]
          exact hq (finCons (d 0 - i) e) (by rw [sumExp_finCons]; omega)
        have hsum : (D1 - i) + (D2 - (d 0 - i)) < sumExp (fun j => d j.succ) := by
          have : D1 + D2 < d 0 + sumExp (fun j => d j.succ) := hd
          omega
        exact hasTotalDeg_mulP hpi hqi (fun j => d j.succ) hsum

-- ============================================================================
-- Section 4: Evaluation homomorphisms
-- ============================================================================

private theorem eval_zeroP : (n : Nat) → (a : Fin n → Rat) → eval (zeroP n) a = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem eval_oneP : (n : Nat) → (a : Fin n → Rat) → eval (oneP n) a = 1
  | 0, _ => rfl
  | n + 1, a => by
    simp only [oneP, eval, evalList, eval_oneP n, Rat.mul_zero, Rat.add_zero]

private theorem eval_constP : (n : Nat) → (r : Rat) → (a : Fin n → Rat) →
    eval (constP n r) a = r
  | 0, _, _ => rfl
  | n + 1, r, a => by
    simp only [constP, eval, evalList, eval_constP n, Rat.mul_zero, Rat.add_zero]

private theorem eval_varP : {n : Nat} → (i : Fin n) → (a : Fin n → Rat) → eval (varP i) a = a i
  | n + 1, ⟨0, _⟩, a => by
    simp only [varP, eval, evalList, eval_zeroP, eval_oneP, Rat.mul_zero, Rat.add_zero,
      Rat.mul_one, Rat.zero_add]
    rfl
  | n + 1, ⟨k + 1, hk⟩, a => by
    simp only [varP, eval, evalList, Rat.mul_zero, Rat.add_zero]
    exact eval_varP ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => a j.succ)

private theorem evalList_addList {n : Nat}
    (ih : ∀ (p q : MPoly n) (a' : Fin n → Rat), eval (addP p q) a' = eval p a' + eval q a')
    (ps qs : List (MPoly n)) (x0 : Rat) (a' : Fin n → Rat) :
    evalList eval (addList addP ps qs) x0 a' =
      evalList eval ps x0 a' + evalList eval qs x0 a' := by
  induction ps generalizing qs with
  | nil => simp only [addList, evalList, Rat.zero_add]
  | cons p ps ihp =>
    cases qs with
    | nil => simp only [addList, evalList, Rat.add_zero]
    | cons q qs =>
      simp only [addList, evalList]
      rw [ih, ihp, Rat.mul_add]
      rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc (eval q a'),
        Rat.add_comm (eval q a') (x0 * evalList eval ps x0 a'), Rat.add_assoc, ← Rat.add_assoc]

private theorem eval_addP : {n : Nat} → (p q : MPoly n) → (a : Fin n → Rat) →
    eval (addP p q) a = eval p a + eval q a
  | 0, _, _, _ => rfl
  | _ + 1, ps, qs, a => evalList_addList eval_addP ps qs (a 0) (fun i => a i.succ)

private theorem evalList_neg {n : Nat}
    (ih : ∀ (p : MPoly n) (a' : Fin n → Rat), eval (negP p) a' = -(eval p a'))
    (ps : List (MPoly n)) (x0 : Rat) (a' : Fin n → Rat) :
    evalList eval (ps.map negP) x0 a' = -(evalList eval ps x0 a') := by
  induction ps with
  | nil => simp only [List.map_nil, evalList, Rat.neg_zero]
  | cons p ps ihp =>
    simp only [List.map_cons, evalList]
    rw [ih, ihp, Rat.mul_neg, Rat.neg_add]

private theorem eval_negP : {n : Nat} → (p : MPoly n) → (a : Fin n → Rat) →
    eval (negP p) a = -(eval p a)
  | 0, _, _ => rfl
  | _ + 1, ps, a => evalList_neg eval_negP ps (a 0) (fun i => a i.succ)

private theorem eval_subP {n : Nat} (p q : MPoly n) (a : Fin n → Rat) :
    eval (subP p q) a = eval p a + -(eval q a) := by
  unfold subP
  rw [eval_addP, eval_negP]

private theorem evalList_map_mul {n : Nat}
    (ih : ∀ (p q : MPoly n) (a' : Fin n → Rat), eval (mulP p q) a' = eval p a' * eval q a')
    (p : MPoly n) (qs : List (MPoly n)) (x0 : Rat) (a' : Fin n → Rat) :
    evalList eval (qs.map (mulP p)) x0 a' = eval p a' * evalList eval qs x0 a' := by
  induction qs with
  | nil => simp only [List.map_nil, evalList, Rat.mul_zero]
  | cons q qs ihq =>
    simp only [List.map_cons, evalList]
    rw [ih, ihq, Rat.mul_add]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm x0 (eval p a'), Rat.mul_assoc]

private theorem evalList_mulList {n : Nat}
    (ih : ∀ (p q : MPoly n) (a' : Fin n → Rat), eval (mulP p q) a' = eval p a' * eval q a')
    (ps qs : List (MPoly n)) (x0 : Rat) (a' : Fin n → Rat) :
    evalList eval (mulList (zeroP n) addP mulP ps qs) x0 a' =
      evalList eval ps x0 a' * evalList eval qs x0 a' := by
  induction ps with
  | nil => simp only [mulList, evalList, Rat.zero_mul]
  | cons p ps ihp =>
    simp only [mulList]
    rw [evalList_addList eval_addP, evalList_map_mul ih]
    simp only [evalList, eval_zeroP, Rat.zero_add]
    rw [ihp, Rat.add_mul, Rat.mul_assoc]

private theorem eval_mulP : {n : Nat} → (p q : MPoly n) → (a : Fin n → Rat) →
    eval (mulP p q) a = eval p a * eval q a
  | 0, _, _, _ => rfl
  | _ + 1, ps, qs, a => evalList_mulList eval_mulP ps qs (a 0) (fun i => a i.succ)

private theorem evalList_polyEq_zero {n : Nat}
    (ih : ∀ (p q : MPoly n) (a' : Fin n → Rat), polyEq p q → eval p a' = eval q a')
    (ps : List (MPoly n)) (x0 : Rat) (a' : Fin n → Rat)
    (h : ∀ k, polyEq (listGetP ps k) (zeroP n)) :
    evalList eval ps x0 a' = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ihp =>
    simp only [evalList]
    have hp : eval p a' = 0 := by
      rw [ih p (zeroP n) a' (h 0), eval_zeroP]
    have hps : evalList eval ps x0 a' = 0 := ihp (fun k => h (k + 1))
    rw [hp, hps, Rat.mul_zero, Rat.add_zero]

private theorem evalList_polyEq {n : Nat}
    (ih : ∀ (p q : MPoly n) (a' : Fin n → Rat), polyEq p q → eval p a' = eval q a')
    (ps qs : List (MPoly n)) (x0 : Rat) (a' : Fin n → Rat)
    (h : ∀ k, polyEq (listGetP ps k) (listGetP qs k)) :
    evalList eval ps x0 a' = evalList eval qs x0 a' := by
  induction ps generalizing qs with
  | nil =>
    symm
    exact evalList_polyEq_zero ih qs x0 a' (fun k => polyEq_symm (h k))
  | cons p ps ihp =>
    cases qs with
    | nil =>
      exact evalList_polyEq_zero ih (p :: ps) x0 a' h
    | cons q qs =>
      simp only [evalList]
      rw [ih p q a' (h 0), ihp qs (fun k => h (k + 1))]

private theorem polyEq_eval : {n : Nat} → {p q : MPoly n} → (a : Fin n → Rat) →
    polyEq p q → eval p a = eval q a
  | 0, _, _, _, h => h Fin.elim0
  | n + 1, ps, qs, a, h => by
    apply evalList_polyEq (fun p q a' hpq => polyEq_eval a' hpq)
    intro k e
    have := h (finCons k e)
    simpa only [coeff_succ_finCons] using this

private theorem eval_vanishingPoly {n : Nat} (i : Fin n) (S : List Rat) (a : Fin n → Rat)
    (ha : a i ∈ S) : eval (vanishingPoly i S) a = 0 := by
  induction S with
  | nil => cases ha
  | cons s ss ih =>
    simp only [vanishingPoly, eval_mulP, eval_subP, eval_varP, eval_constP]
    rcases List.mem_cons.mp ha with rfl | hss
    · rw [Rat.add_neg_cancel, Rat.zero_mul]
    · rw [ih hss, Rat.mul_zero]

private theorem eval_idealSum {n : Nat} (S : Fin n → List Rat) (h : Fin n → MPoly n)
    (k : Nat) (hk : k ≤ n) (a : Fin n → Rat) (ha : ∀ i, a i ∈ S i) :
    eval (idealSum S h k hk) a = 0 := by
  induction k with
  | zero => exact eval_zeroP n a
  | succ m ih =>
    simp only [idealSum, eval_addP, eval_mulP]
    rw [ih (Nat.le_of_succ_le hk), eval_vanishingPoly ⟨m, hk⟩ (S ⟨m, hk⟩) a (ha ⟨m, hk⟩),
      Rat.mul_zero, Rat.add_zero]

-- ============================================================================
-- Section 5: Univariate evaluation, Ruffini division, and root-vanishing
-- ============================================================================

private def evalUni : List Rat → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * evalUni cs x

private theorem eval_eq_evalUni {n : Nat} (ps : MPoly (n + 1)) (x0 : Rat) (a' : Fin n → Rat) :
    eval ps (finCons x0 a') = evalUni (ps.map (fun p => eval p a')) x0 := by
  change evalList eval ps x0 a' = evalUni (ps.map (fun p => eval p a')) x0
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalList, List.map_cons, evalUni]
    rw [ih]

private def ruffiniDiv : List Rat → Rat → Rat × List Rat
  | [], _ => (0, [])
  | [c], _ => (c, [])
  | c :: d :: cs, s =>
    let res := ruffiniDiv (d :: cs) s
    (c + s * res.1, res.1 :: res.2)

private theorem ruffiniDiv_spec (p : List Rat) (s x : Rat) :
    evalUni p x = (ruffiniDiv p s).1 + (x + -s) * evalUni (ruffiniDiv p s).2 x := by
  induction p with
  | nil =>
    simp only [ruffiniDiv, evalUni, Rat.mul_zero, Rat.add_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [ruffiniDiv, evalUni, Rat.mul_zero, Rat.add_zero]
    | cons d ds =>
      change c + x * evalUni (d :: ds) x =
        (c + s * (ruffiniDiv (d :: ds) s).1) +
          (x + -s) * ((ruffiniDiv (d :: ds) s).1 + x * evalUni (ruffiniDiv (d :: ds) s).2 x)
      rw [ih]
      set r := (ruffiniDiv (d :: ds) s).1
      set q := evalUni (ruffiniDiv (d :: ds) s).2 x
      have h1 : x * (r + (x + -s) * q) = s * r + (x + -s) * (r + x * q) := by
        rw [Rat.mul_add, Rat.mul_add (x + -s), Rat.add_mul x (-s) r, Rat.neg_mul,
          ← Rat.add_assoc (s * r), Rat.add_comm (s * r) (x * r + -(s * r)),
          Rat.add_assoc (x * r), Rat.neg_add_cancel, Rat.add_zero]
        congr 1
        rw [← Rat.mul_assoc, Rat.mul_comm x (x + -s), Rat.mul_assoc]
      rw [h1, Rat.add_assoc]

private theorem ruffiniDiv_length (p : List Rat) (s : Rat) (hp : p ≠ []) :
    (ruffiniDiv p s).2.length + 1 = p.length := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      have hsub := ih (List.cons_ne_nil d ds)
      simp only [ruffiniDiv, List.length_cons] at hsub ⊢
      omega

private theorem ruffiniDiv_all_zero (p : List Rat) (s : Rat)
    (hrem : (ruffiniDiv p s).1 = 0) (hq : ∀ y ∈ (ruffiniDiv p s).2, y = 0) :
    ∀ c ∈ p, c = 0 := by
  induction p with
  | nil => intro _ hc; cases hc
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hnil
      · exact hrem
      · cases hnil
    | cons d ds =>
      simp only [ruffiniDiv] at hrem hq
      have hr0 : (ruffiniDiv (d :: ds) s).1 = 0 := hq _ (List.mem_cons_self ..)
      have hq' : ∀ y ∈ (ruffiniDiv (d :: ds) s).2, y = 0 :=
        fun y hy => hq y (List.mem_cons_of_mem _ hy)
      have hc0 : c = 0 := by
        rw [hr0, Rat.mul_zero, Rat.add_zero] at hrem
        exact hrem
      have hds := ih hr0 hq'
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hc0
      · exact hds y hmem

private theorem uni_root_vanishing (S : List Rat) (hnd : S.Nodup) (p : List Rat)
    (hlen : p.length ≤ S.length) (hvan : ∀ x ∈ S, evalUni p x = 0) :
    ∀ c ∈ p, c = 0 := by
  induction S generalizing p with
  | nil =>
    cases p with
    | nil => intro _ hc; cases hc
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons s ss ih =>
    cases p with
    | nil => intro _ hc; cases hc
    | cons c cs =>
      have ⟨hs_notin, hss_nd⟩ := List.nodup_cons.mp hnd
      have hrem : (ruffiniDiv (c :: cs) s).1 = 0 := by
        have h0 := hvan s (List.mem_cons_self ..)
        rw [ruffiniDiv_spec (c :: cs) s s, Rat.add_neg_cancel, Rat.zero_mul, Rat.add_zero] at h0
        exact h0
      have hqlen : (ruffiniDiv (c :: cs) s).2.length ≤ ss.length := by
        have hl := ruffiniDiv_length (c :: cs) s (List.cons_ne_nil c cs)
        simp only [List.length_cons] at hlen hl
        omega
      have hqvan : ∀ x ∈ ss, evalUni (ruffiniDiv (c :: cs) s).2 x = 0 := by
        intro x hx
        have hxs : x ≠ s := fun heq => hs_notin (heq ▸ hx)
        have hx0 := hvan x (List.mem_cons_of_mem s hx)
        rw [ruffiniDiv_spec (c :: cs) s x, hrem, Rat.zero_add] at hx0
        rcases rat_mul_eq_zero hx0 with hsub | hq0
        · exact absurd (rat_add_neg_eq_zero.mp hsub) hxs
        · exact hq0
      exact ruffiniDiv_all_zero (c :: cs) s hrem (ih hss_nd _ hqlen hqvan)

private theorem uni_exists_nonzero (S : List Rat) (hnd : S.Nodup) (p : List Rat)
    (hlen : p.length ≤ S.length) (hnz : ∃ c ∈ p, c ≠ 0) :
    ∃ x ∈ S, evalUni p x ≠ 0 := by
  have hdec : ∀ L : List Rat, (∃ x ∈ L, evalUni p x ≠ 0) ∨ (∀ x ∈ L, evalUni p x = 0) := by
    intro L
    induction L with
    | nil => right; intro _ hx; cases hx
    | cons s ss ih =>
      by_cases hs : evalUni p s = 0
      · rcases ih with ⟨x, hx, hne⟩ | hall
        · exact Or.inl ⟨x, List.mem_cons_of_mem s hx, hne⟩
        · right
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hs
          · exact hall y hmem
      · exact Or.inl ⟨s, List.mem_cons_self .., hs⟩
  rcases hdec S with hex | hall
  · exact hex
  · exfalso
    rcases hnz with ⟨c, hc, hne⟩
    exact hne (uni_root_vanishing S hnd p hlen hall c hc)

-- ============================================================================
-- Section 6: Multivariate division by vanishingPoly 0 L
-- ============================================================================

private def shiftX0 {n : Nat} : Nat → MPoly n → MPoly (n + 1)
  | 0, p => [p]
  | k + 1, p => zeroP n :: shiftX0 k p

private theorem listGetP_shiftX0 {n : Nat} (k : Nat) (p : MPoly n) (j : Nat) :
    listGetP (shiftX0 k p) j = if j = k then p else zeroP n := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' => rfl
  | succ k' ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [shiftX0, listGetP_cons_succ, Nat.succ_inj]
      exact ih j'

private theorem coeff_mulP_shiftX0 {n : Nat} (k : Nat) (p : MPoly n)
    (g : MPoly (n + 1)) (j : Nat) (d' : Fin n → Nat) :
    coeff (listGetP (mulP (shiftX0 k p) g) j) d' =
      if k ≤ j then coeff (mulP p (listGetP g (j - k))) d' else 0 := by
  rw [coeff_mulP_succ]
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte]
    have hlt : k < j + 1 := Nat.lt_succ_of_le hkj
    rw [sumRange_single hlt]
    · rw [listGetP_shiftX0, if_pos rfl]
    · intro i _ hne
      rw [listGetP_shiftX0, if_neg hne]
      exact coeff_mulP_zero_left _ _
  · simp only [hkj, ↓reduceIte]
    apply sumRange_zero_all
    intro i hi
    have hne : i ≠ k := by omega
    rw [listGetP_shiftX0, if_neg hne]
    exact coeff_mulP_zero_left _ _

private theorem vanishingPoly_zero_props {n : Nat} (L : List Rat) :
    (∀ k, HasTotalDeg 0 (listGetP (vanishingPoly (n := n + 1) 0 L) k)) ∧
    polyEq (listGetP (vanishingPoly (n := n + 1) 0 L) L.length) (oneP n) ∧
    (∀ k, L.length < k → polyEq (listGetP (vanishingPoly (n := n + 1) 0 L) k) (zeroP n)) := by
  induction L with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero => exact hasTotalDeg_oneP
      | succ _ => exact hasTotalDeg_zeroP 0
    · exact polyEq_refl (oneP n)
    · intro k hk
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero 0)
      | succ _ => exact polyEq_refl (zeroP n)
  | cons s ss ih =>
    rcases ih with ⟨ih_deg, ih_lead, ih_gt⟩
    set g := vanishingPoly (n := n + 1) 0 ss
    set lin := subP (varP (n := n + 1) 0) (constP (n + 1) s)
    have hlin0 : listGetP lin 0 = addP (zeroP n) (negP (constP n s)) := rfl
    have hlin1 : listGetP lin 1 = oneP n := rfl
    have hlin_ge2 : ∀ i, 2 ≤ i → listGetP lin i = zeroP n := by
      intro i hi
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ _ => rfl
    have hstep : ∀ k d',
        coeff (listGetP (mulP lin g) k) d' =
          coeff (mulP (listGetP lin 0) (listGetP g k)) d' +
            (if 0 < k then coeff (listGetP g (k - 1)) d' else 0) := by
      intro k d'
      rw [coeff_mulP_succ]
      cases k with
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceIte, Rat.add_zero, sumRange, Rat.zero_add, Nat.sub_zero]
      | succ k' =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.succ_sub_one]
        rw [sumRange_succ_shift, Nat.sub_zero]
        congr 1
        rw [sumRange_succ_shift]
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hlin1]
        rw [polyEq_mulP_one_left (listGetP g k') d']
        have hrest : sumRange (fun i =>
            coeff (mulP (listGetP lin (i + 1 + 1)) (listGetP g (k' - (i + 1)))) d') k' = 0 := by
          apply sumRange_zero_all
          intro i _
          rw [hlin_ge2 (i + 2) (by omega)]
          exact coeff_mulP_zero_left _ _
        rw [hrest, Rat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro k d' hd'
      change coeff (listGetP (mulP lin g) k) d' = 0
      rw [hstep]
      have h0deg : HasTotalDeg 0 (listGetP lin 0) := by
        rw [hlin0]
        exact hasTotalDeg_addP (hasTotalDeg_zeroP 0) (hasTotalDeg_negP (hasTotalDeg_constP s))
      have hterm1 : coeff (mulP (listGetP lin 0) (listGetP g k)) d' = 0 :=
        hasTotalDeg_mulP h0deg (ih_deg k) d' hd'
      rw [hterm1, Rat.zero_add]
      split
      · exact ih_deg (k - 1) d' hd'
      · rfl
    · intro d'
      change coeff (listGetP (mulP lin g) (ss.length + 1)) d' = coeff (oneP n) d'
      rw [hstep]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.succ_sub_one]
      have hg_gt : polyEq (listGetP g (ss.length + 1)) (zeroP n) :=
        ih_gt (ss.length + 1) (Nat.lt_succ_self ss.length)
      rw [polyEq_mulP_congr (polyEq_refl _) hg_gt d', coeff_mulP_zero_right, Rat.zero_add,
        ih_lead d']
    · intro k hk d'
      change coeff (listGetP (mulP lin g) k) d' = coeff (zeroP n) d'
      rw [hstep, coeff_zeroP]
      have hk1 : ss.length < k := by simp only [List.length_cons] at hk; omega
      have hk2 : 0 < k := by omega
      have hk3 : ss.length < k - 1 := by simp only [List.length_cons] at hk; omega
      simp only [hk2, ↓reduceIte]
      rw [polyEq_mulP_congr (polyEq_refl _) (ih_gt k hk1) d', coeff_mulP_zero_right,
        ih_gt (k - 1) hk3 d', coeff_zeroP, Rat.add_zero]

private theorem divMod_vanishingPoly_aux {n : Nat} (L : List Rat) :
    ∀ (k : Nat) (f : MPoly (n + 1)), f.length ≤ L.length + k →
    ∃ q r : MPoly (n + 1),
      polyEq f (addP (mulP q (vanishingPoly 0 L)) r) ∧
      r.length ≤ L.length ∧
      (∀ D, HasTotalDeg D f →
        HasTotalDeg D r ∧
        ∀ d : Fin (n + 1) → Nat, sumExp d = D → d 0 < L.length → coeff r d = coeff f d) := by
  intro k
  have ⟨hg_deg, hg_lead, hg_gt⟩ := vanishingPoly_zero_props (n := n) L
  set g := vanishingPoly (n := n + 1) 0 L
  induction k with
  | zero =>
    intro f hlen
    refine ⟨zeroP (n + 1), f, ?_, by omega, fun D hD => ⟨hD, fun _ _ _ => rfl⟩⟩
    intro d
    rw [coeff_addP, coeff_mulP_zero_left, Rat.zero_add]
  | succ k ih =>
    intro f hlen
    by_cases hle : f.length ≤ L.length + k
    · exact ih f hle
    · set p := listGetP f (L.length + k)
      set q1 := shiftX0 k p
      set f1 : MPoly (n + 1) := (subP f (mulP q1 g)).take (L.length + k)
      have hf1_len : f1.length ≤ L.length + k := List.length_take_le (L.length + k) _
      have hf1_eq : polyEq f1 (subP f (mulP q1 g)) := by
        intro d
        rw [coeff_succ, listGetP_take]
        by_cases hlt : d 0 < L.length + k
        · simp only [hlt, ↓reduceIte, ← coeff_succ]
        · simp only [hlt, ↓reduceIte, coeff_zeroP]
          symm
          rw [coeff_subP, coeff_succ, coeff_succ, coeff_mulP_shiftX0]
          have hk_le : k ≤ d 0 := by omega
          simp only [hk_le, ↓reduceIte]
          by_cases heq : d 0 = L.length + k
          · rw [heq, Nat.add_sub_cancel, polyEq_mulP_congr (polyEq_refl _) hg_lead,
              polyEq_mulP_one_right, Rat.add_neg_cancel]
          · have hgt_f : f.length ≤ d 0 := by omega
            have hgt_g : L.length < d 0 - k := by omega
            rw [listGetP_ge hgt_f, coeff_zeroP,
              polyEq_mulP_congr (polyEq_refl _) (hg_gt (d 0 - k) hgt_g),
              coeff_mulP_zero_right, Rat.neg_zero, Rat.add_zero]
      rcases ih f1 hf1_len with ⟨q2, r, hr_eq, hr_len, hr_deg⟩
      refine ⟨addP q1 q2, r, ?_, hr_len, ?_⟩
      · intro d
        rw [coeff_addP, polyEq_mulP_add_left q1 q2 g d, coeff_addP, Rat.add_assoc]
        have h1 := hr_eq d
        rw [coeff_addP] at h1
        rw [← h1, hf1_eq d, coeff_subP, Rat.add_comm (coeff f d), ← Rat.add_assoc,
          Rat.add_neg_cancel, Rat.zero_add]
      · intro D hD
        have hq1g_zero : ∀ d : Fin (n + 1) → Nat, D ≤ sumExp d → d 0 < L.length + k →
            coeff (mulP q1 g) d = 0 := by
          intro d hsum hd0
          rw [coeff_succ, coeff_mulP_shiftX0]
          split
          · have hp_deg : ∀ e : Fin n → Nat, D < (L.length + k) + sumExp e → coeff p e = 0 := by
              intro e he
              rw [← coeff_succ_finCons]
              exact hD (finCons (L.length + k) e) (by rw [sumExp_finCons]; exact he)
            by_cases hDle : L.length + k ≤ D
            · have hp_zero : HasTotalDeg (D - (L.length + k)) p := fun e he =>
                hp_deg e (by omega)
              have hlt_e : (D - (L.length + k)) + 0 < sumExp (fun i => d i.succ) := by
                have : D ≤ d 0 + sumExp (fun i => d i.succ) := hsum
                omega
              exact hasTotalDeg_mulP hp_zero (hg_deg (d 0 - k)) (fun i => d i.succ) hlt_e
            · have hp_all0 : polyEq p (zeroP n) := fun e => by
                rw [coeff_zeroP]
                exact hp_deg e (by omega)
              rw [polyEq_mulP_congr hp_all0 (polyEq_refl _) (fun i => d i.succ)]
              exact coeff_mulP_zero_left _ _
          · rfl
        have hf1_deg : HasTotalDeg D f1 := by
          intro d hd
          by_cases hd0 : d 0 < L.length + k
          · rw [hf1_eq d, coeff_subP, hD d hd, hq1g_zero d (Nat.le_of_lt hd) hd0,
              Rat.neg_zero, Rat.add_zero]
          · rw [coeff_succ, listGetP_ge (by omega), coeff_zeroP]
        rcases hr_deg D hf1_deg with ⟨hrD, hr_coeff⟩
        refine ⟨hrD, fun d hsum hd0 => ?_⟩
        rw [hr_coeff d hsum hd0, hf1_eq d, coeff_subP,
          hq1g_zero d (Nat.le_of_eq hsum.symm) (by omega), Rat.neg_zero, Rat.add_zero]

private theorem divMod_vanishingPoly {n : Nat} (L : List Rat) (f : MPoly (n + 1)) :
    ∃ q r : MPoly (n + 1),
      polyEq f (addP (mulP q (vanishingPoly 0 L)) r) ∧
      r.length ≤ L.length ∧
      (∀ D, HasTotalDeg D f →
        HasTotalDeg D r ∧
        ∀ d : Fin (n + 1) → Nat, sumExp d = D → d 0 < L.length → coeff r d = coeff f d) :=
  divMod_vanishingPoly_aux L f.length f (Nat.le_add_left f.length L.length)

-- ============================================================================
-- Section 7: Alon's Combinatorial Nullstellensatz (Theorems 1.1 and 1.2)
-- ============================================================================

private theorem list_exists_extract {α β : Type} {P : α → β → Prop} :
    (xs : List α) → (∀ x ∈ xs, ∃ y : β, P x y) →
    ∃ (ys : List β) (hlen : ys.length = xs.length),
      ∀ (k : Nat) (hk : k < xs.length), P xs[k] (ys[k]'(hlen.symm ▸ hk))
  | [], _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | x :: xs, hall => by
    rcases hall x (List.mem_cons_self ..) with ⟨y, hy⟩
    rcases list_exists_extract xs (fun z hz => hall z (List.mem_cons_of_mem x hz)) with
      ⟨ys, hlen, hP⟩
    refine ⟨y :: ys, by simp only [List.length_cons, hlen], fun k hk => ?_⟩
    cases k with
    | zero => exact hy
    | succ k' => exact hP k' (Nat.lt_of_succ_lt_succ hk)

private theorem polyEq_mulP_singleton_right {n : Nat} (ps : MPoly (n + 1)) (g : MPoly n)
    (k : Nat) : polyEq (listGetP (mulP ps [g]) k) (mulP (listGetP ps k) g) := by
  intro d'
  rw [coeff_mulP_succ]
  have hk : k < k + 1 := Nat.lt_succ_self k
  rw [sumRange_single hk]
  · simp only [Nat.sub_self, listGetP_cons_zero]
  · intro i hi hne
    have hpos : 0 < k - i := by omega
    cases hsub : k - i with
    | zero => omega
    | succ m =>
      simp only [listGetP_cons_succ, listGetP_nil]
      exact coeff_mulP_zero_right _ _

private theorem polyEq_vanishingPoly_succ {n : Nat} (j : Fin n) (L : List Rat) :
    polyEq (vanishingPoly (n := n + 1) j.succ L) [vanishingPoly j L] := by
  induction L with
  | nil => exact polyEq_refl _
  | cons s ss ih =>
    intro d
    change coeff (mulP (subP [varP j] [constP n s]) (vanishingPoly j.succ ss)) d =
      coeff [mulP (subP (varP j) (constP n s)) (vanishingPoly j ss)] d
    rw [polyEq_mulP_congr (polyEq_refl _) ih d]
    rw [coeff_succ, coeff_succ, polyEq_mulP_singleton_right _ _ (d 0) (fun i => d i.succ)]
    cases h0 : d 0 with
    | zero => rfl
    | succ k =>
      have hsub0 : listGetP (subP (n := n + 1) [varP j] [constP n s]) (k + 1) = zeroP n := by
        simp only [subP, addP, negP, addList, List.map, listGetP_cons_succ, listGetP_nil]
      rw [hsub0, coeff_mulP_zero_left]
      simp only [listGetP_cons_succ, listGetP_nil, coeff_zeroP]

private theorem idealSum_lift_step {n : Nat} (S : Fin (n + 1) → List Rat)
    (q : MPoly (n + 1)) (hs : List (Fin n → MPoly n)) :
    ∀ (m : Nat) (hm : m ≤ n) (k : Nat),
      polyEq (listGetP (idealSum S (finCons q (fun j => hs.map (fun h => h j)))
        (m + 1) (Nat.succ_le_succ hm)) k)
        (addP (listGetP (mulP q (vanishingPoly 0 (S 0))) k)
          (idealSum (fun i => S i.succ)
            (fun j => listGetP (hs.map (fun h => h j)) k) m hm)) := by
  intro m
  induction m with
  | zero =>
    intro _ k d'
    change coeff (listGetP (addP (zeroP (n + 1)) (mulP q (vanishingPoly 0 (S 0)))) k) d' =
      coeff (addP (listGetP (mulP q (vanishingPoly 0 (S 0))) k) (zeroP n)) d'
    rw [← coeff_succ_finCons, coeff_addP, coeff_zeroP, Rat.zero_add,
      coeff_addP, coeff_zeroP, Rat.add_zero, coeff_succ_finCons]
  | succ m ih =>
    intro hm k d'
    set j : Fin n := ⟨m, hm⟩
    let H : Fin (n + 1) → MPoly (n + 1) := finCons q (fun j => hs.map (fun h => h j))
    change coeff (listGetP (addP (idealSum S H (m + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hm)))
      (mulP (H j.succ) (vanishingPoly j.succ (S j.succ)))) k) d' = _
    rw [← coeff_succ_finCons, coeff_addP, coeff_succ_finCons, coeff_succ_finCons]
    rw [ih (Nat.le_of_succ_le hm) k d']
    rw [← coeff_succ_finCons,
      polyEq_mulP_congr (polyEq_refl _) (polyEq_vanishingPoly_succ j (S j.succ)) (finCons k d'),
      coeff_succ_finCons, polyEq_mulP_singleton_right _ _ k d']
    simp only [idealSum, coeff_addP]
    rw [Rat.add_assoc]
    rfl

private theorem combin_nullstellensatz_1_1 :
    ∀ (n : Nat) (S : Fin n → List Rat) (f : MPoly n),
      (∀ i, (S i).Nodup) →
      ((∀ a : Fin n → Rat, (∀ i, a i ∈ S i) → eval f a = 0) ↔ InGridIdeal S f)
  | 0, S, f, _ => by
    constructor
    · intro hvan
      have hf0 : f = 0 := hvan Fin.elim0 (fun i => Fin.elim0 i)
      refine ⟨Fin.elim0, fun _ => hf0⟩
    · intro ⟨h, heq⟩ a _
      rw [polyEq_eval a heq]
      exact eval_idealSum S h 0 (Nat.le_refl 0) a (fun i => Fin.elim0 i)
  | n + 1, S, f, hnd => by
    constructor
    · intro hvan
      rcases divMod_vanishingPoly (S 0) f with ⟨q, r, hfr, hrlen, _⟩
      have hrvan : ∀ (a' : Fin n → Rat), (∀ i, a' i ∈ S i.succ) →
          ∀ p ∈ r, eval p a' = 0 := by
        intro a' ha'
        have huni : ∀ x0 ∈ S 0, evalUni (r.map (fun p => eval p a')) x0 = 0 := by
          intro x0 hx0
          rw [← eval_eq_evalUni]
          have ha_all : ∀ i : Fin (n + 1), finCons x0 a' i ∈ S i := fun i => by
            cases i using Fin.cases with
            | zero => exact hx0
            | succ j => exact ha' j
          have hf0 := hvan (finCons x0 a') ha_all
          rw [polyEq_eval (finCons x0 a') hfr, eval_addP, eval_mulP,
            eval_vanishingPoly 0 (S 0) (finCons x0 a') (ha_all 0), Rat.mul_zero,
            Rat.zero_add] at hf0
          exact hf0
        have hall0 := uni_root_vanishing (S 0) (hnd 0) (r.map (fun p => eval p a'))
          (by simp only [List.length_map]; exact hrlen) huni
        intro p hp
        exact hall0 (eval p a') (List.mem_map_of_mem hp)
      have hr_ideal : ∀ p ∈ r, InGridIdeal (fun i => S i.succ) p := by
        intro p hp
        exact (combin_nullstellensatz_1_1 n (fun i => S i.succ) p (fun i => hnd i.succ)).mp
          (fun a' ha' => hrvan a' ha' p hp)
      rcases list_exists_extract r hr_ideal with ⟨hs, hslen, hsP⟩
      refine ⟨finCons q (fun j => hs.map (fun h => h j)), ?_⟩
      intro d
      rw [hfr d, coeff_addP, coeff_succ, coeff_succ, coeff_succ,
        idealSum_lift_step S q hs n (Nat.le_refl n) (d 0) (fun i => d i.succ),
        coeff_addP]
      congr 1
      by_cases hlt : d 0 < r.length
      · have hget_r : listGetP r (d 0) = r[d 0] := by
          unfold listGetP
          rw [List.getElem?_eq_getElem hlt]
        have hget_hs : ∀ j : Fin n,
            listGetP (hs.map (fun h => h j)) (d 0) = (hs[d 0]'(hslen.symm ▸ hlt)) j := by
          intro j
          unfold listGetP
          rw [List.getElem?_map, List.getElem?_eq_getElem (hslen.symm ▸ hlt)]
          rfl
        have hsum_eq :
            idealSum (fun i => S i.succ) (fun j => listGetP (hs.map (fun h => h j)) (d 0)) n
              (Nat.le_refl n) =
            idealSum (fun i => S i.succ) (hs[d 0]'(hslen.symm ▸ hlt)) n (Nat.le_refl n) := by
          congr 1
          funext j
          exact hget_hs j
        rw [hget_r, hsum_eq]
        exact hsP (d 0) hlt (fun i => d i.succ)
      · have hge_r : r.length ≤ d 0 := Nat.le_of_not_lt hlt
        rw [listGetP_ge hge_r, coeff_zeroP]
        symm
        have hzero_sum : ∀ (m : Nat) (hm : m ≤ n),
            polyEq (idealSum (fun i => S i.succ)
              (fun j => listGetP (hs.map (fun h => h j)) (d 0)) m hm) (zeroP n) := by
          intro m
          induction m with
          | zero => intro _; exact polyEq_refl (zeroP n)
          | succ m' ihm =>
            intro hm e
            simp only [idealSum, coeff_addP, coeff_zeroP]
            rw [ihm (Nat.le_of_succ_le hm) e, coeff_zeroP, Rat.zero_add]
            have hge_hs : (hs.map (fun h => h ⟨m', hm⟩)).length ≤ d 0 := by
              simp only [List.length_map, hslen]; exact hge_r
            rw [listGetP_ge hge_hs, coeff_mulP_zero_left]
        rw [hzero_sum n (Nat.le_refl n) (fun i => d i.succ), coeff_zeroP]
    · intro ⟨h, heq⟩ a ha
      rw [polyEq_eval a heq]
      exact eval_idealSum S h (n + 1) (Nat.le_refl (n + 1)) a ha

private theorem combin_nullstellensatz_1_2 :
    ∀ (n : Nat) (S : Fin n → List Rat) (t : Fin n → Nat) (f : MPoly n),
      (∀ i, (S i).Nodup) →
      (∀ i, t i < (S i).length) →
      HasTotalDeg (sumExp t) f →
      coeff f t ≠ 0 →
      ∃ a : Fin n → Rat, (∀ i, a i ∈ S i) ∧ eval f a ≠ 0
  | 0, _, _, f, _, _, _, hne =>
    ⟨Fin.elim0, fun i => Fin.elim0 i, hne⟩
  | n + 1, S, t, f, hnd, ht, hdeg, hne => by
    rcases divMod_vanishingPoly (S 0) f with ⟨q, r, hfr, hrlen, hrdeg⟩
    rcases hrdeg (sumExp t) hdeg with ⟨hrD, hr_coeff⟩
    have hrt : coeff r t ≠ 0 := by
      rw [hr_coeff t rfl (ht 0)]
      exact hne
    set t' : Fin n → Nat := fun i => t i.succ
    set rk : MPoly n := listGetP r (t 0)
    have hrk_ne : coeff rk t' ≠ 0 := by
      rw [coeff_succ] at hrt
      exact hrt
    have hrk_deg : HasTotalDeg (sumExp t') rk := by
      intro d' hd'
      rw [← coeff_succ_finCons]
      exact hrD (finCons (t 0) d') (by rw [sumExp_finCons]; change t 0 + sumExp t' < t 0 + sumExp d'; omega)
    rcases combin_nullstellensatz_1_2 n (fun i => S i.succ) t' rk
        (fun i => hnd i.succ) (fun i => ht i.succ) hrk_deg hrk_ne with ⟨a', ha', heval_rk⟩
    have hlt_r : t 0 < r.length := by
      by_cases h : t 0 < r.length
      · exact h
      · exfalso
        have hge : r.length ≤ t 0 := Nat.le_of_not_lt h
        have hrk0 : rk = zeroP n := listGetP_ge hge
        rw [hrk0, coeff_zeroP] at hrk_ne
        exact hrk_ne rfl
    have hmem_rk : eval rk a' ∈ r.map (fun p => eval p a') := by
      have hrk_eq : rk = r[t 0] := by
        unfold rk listGetP
        rw [List.getElem?_eq_getElem hlt_r]
      rw [hrk_eq]
      exact List.mem_map_of_mem (List.getElem_mem hlt_r)
    rcases uni_exists_nonzero (S 0) (hnd 0) (r.map (fun p => eval p a'))
        (by simp only [List.length_map]; exact hrlen) ⟨eval rk a', hmem_rk, heval_rk⟩ with
      ⟨x0, hx0, huni_ne⟩
    have hx0' : finCons x0 a' 0 ∈ S 0 := hx0
    refine ⟨finCons x0 a', fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact hx0
      | succ j => exact ha' j
    · rw [polyEq_eval (finCons x0 a') hfr, eval_addP, eval_mulP,
        eval_vanishingPoly 0 (S 0) (finCons x0 a') hx0', Rat.mul_zero, Rat.zero_add,
        eval_eq_evalUni]
      exact huni_ne

-- ============================================================================
-- Section 8: Graph polynomial and Alon-Tarsi list-coloring theorem
-- ============================================================================

private theorem eval_graphPolyList_ne_zero {n : Nat} (es : List (Fin n × Fin n))
    (c : Fin n → Rat) :
    eval (graphPolyList es) c ≠ 0 ↔ ∀ e ∈ es, c e.1 ≠ c e.2 := by
  induction es with
  | nil =>
    simp only [graphPolyList, eval_oneP]
    constructor
    · intro _ _ h; cases h
    · intro _; exact rat_one_ne_zero
  | cons e es ih =>
    simp only [graphPolyList, eval_mulP, eval_subP, eval_varP, rat_mul_ne_zero, rat_sub_ne_zero,
      ih]
    constructor
    · intro ⟨h1, h2⟩ e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact h1
      · exact h2 e' hmem
    · intro hall
      exact ⟨hall e (List.mem_cons_self ..), fun e' he' => hall e' (List.mem_cons_of_mem e he')⟩

private theorem hasTotalDeg_graphPolyList {n : Nat} (es : List (Fin n × Fin n)) :
    HasTotalDeg es.length (graphPolyList es) := by
  induction es with
  | nil => exact hasTotalDeg_oneP
  | cons e es ih =>
    simp only [graphPolyList, List.length_cons]
    have h1 : HasTotalDeg 1 (subP (varP e.1) (varP e.2)) :=
      hasTotalDeg_subP (hasTotalDeg_varP e.1) (hasTotalDeg_varP e.2)
    have hmul := hasTotalDeg_mulP h1 ih
    simpa only [Nat.add_comm 1 es.length] using hmul

private theorem graph_poly_characterization (n : Nat) (G : FinGraph n) :
    (∀ c : Fin n → Rat, eval (graphPoly G) c ≠ 0 ↔ IsProperColoring G c) ∧
    (∀ S : List Rat, S.Nodup →
      ((¬∃ c : Fin n → Rat, (∀ i, c i ∈ S) ∧ IsProperColoring G c) ↔
        InGridIdeal (fun _ => S) (graphPoly G))) ∧
    (∀ (L : Fin n → List Rat) (t : Fin n → Nat),
      (∀ i, (L i).Nodup) →
      (∀ i, t i < (L i).length) →
      sumExp t = G.edges.length →
      coeff (graphPoly G) t ≠ 0 →
      ∃ c : Fin n → Rat, (∀ i, c i ∈ L i) ∧ IsProperColoring G c) := by
  have heval : ∀ c : Fin n → Rat, eval (graphPoly G) c ≠ 0 ↔ IsProperColoring G c :=
    fun c => eval_graphPolyList_ne_zero G.edges c
  refine ⟨heval, ?_, ?_⟩
  · intro S hnd
    rw [← combin_nullstellensatz_1_1 n (fun _ => S) (graphPoly G) (fun _ => hnd)]
    constructor
    · intro hno c hc
      by_cases h0 : eval (graphPoly G) c = 0
      · exact h0
      · exfalso
        exact hno ⟨c, hc, (heval c).mp h0⟩
    · intro hvan ⟨c, hc, hprop⟩
      exact ((heval c).mpr hprop) (hvan c hc)
  · intro L t hnd ht hsum hcoeff
    have hdeg : HasTotalDeg (sumExp t) (graphPoly G) := by
      rw [hsum]
      exact hasTotalDeg_graphPolyList G.edges
    rcases combin_nullstellensatz_1_2 n L t (graphPoly G) hnd ht hdeg hcoeff with ⟨c, hc, hne⟩
    exact ⟨c, hc, (heval c).mp hne⟩

-- ============================================================================
-- Section 9: Concrete K₃ witness
-- ============================================================================

private theorem nodup_01 : ([0, 1] : List Rat).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  intro h
  rcases List.mem_cons.mp h with h01 | hnil
  · exact rat_one_ne_zero h01.symm
  · cases hnil

private theorem nodup_012 : ([0, 1, 2] : List Rat).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
  · intro h
    rcases List.mem_cons.mp h with h01 | hrest
    · exact rat_one_ne_zero h01.symm
    · rcases List.mem_cons.mp hrest with h02 | hnil
      · exact rat_two_ne_zero h02.symm
      · cases hnil
  · intro h
    rcases List.mem_cons.mp h with h12 | hnil
    · exact rat_one_ne_two h12
    · cases hnil

private theorem k3_no_2_coloring :
    ¬∃ c : Fin 3 → Rat, (∀ i, c i ∈ ([0, 1] : List Rat)) ∧ IsProperColoring graphK3 c := by
  intro ⟨c, hc, hprop⟩
  have h01 : c 0 ≠ c 1 := hprop (0, 1) (List.mem_cons_self ..)
  have h02 : c 0 ≠ c 2 := hprop (0, 2) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h12 : c 1 ≠ c 2 :=
    hprop (1, 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc0 hc1 hc2
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)

private theorem k3_has_3_coloring :
    ∃ c : Fin 3 → Rat, (∀ i, c i ∈ ([0, 1, 2] : List Rat)) ∧ IsProperColoring graphK3 c := by
  let c : Fin 3 → Rat
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  refine ⟨c, ?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact List.mem_cons_self ..
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro e he
    simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact fun h => rat_one_ne_zero h.symm
    · exact fun h => rat_two_ne_zero h.symm
    · exact rat_one_ne_two

private def tK3 : Fin 3 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private theorem coeff_k3_tK3 : coeff (graphPoly graphK3) tK3 = 1 := by
  simp only [graphPoly, graphK3, graphPolyList, tK3, coeff, varP, subP, addP, negP, mulP,
    zeroP, oneP, addList, mulList, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Fin.succ, Rat.add_zero, Rat.mul_zero, Rat.mul_one, Rat.neg_zero, Rat.mul_neg, Rat.neg_neg]

private theorem k3_witness :
    InGridIdeal (fun _ : Fin 3 => ([0, 1] : List Rat)) (graphPoly graphK3) ∧
    ¬InGridIdeal (fun _ : Fin 3 => ([0, 1, 2] : List Rat)) (graphPoly graphK3) ∧
    ∀ L : Fin 3 → List Rat,
      (∀ i, (L i).Nodup) →
      3 ≤ (L 0).length → 2 ≤ (L 1).length → 1 ≤ (L 2).length →
      ∃ c : Fin 3 → Rat, (∀ i, c i ∈ L i) ∧ IsProperColoring graphK3 c := by
  have ⟨_, h_ideal, h_at⟩ := graph_poly_characterization 3 graphK3
  refine ⟨?_, ?_, ?_⟩
  · exact (h_ideal [0, 1] nodup_01).mp k3_no_2_coloring
  · intro hin
    exact ((h_ideal [0, 1, 2] nodup_012).mpr hin) k3_has_3_coloring
  · intro L hnd hL0 hL1 hL2
    apply h_at L tK3 hnd
    · intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact Nat.lt_of_lt_of_le (by omega : 2 < 3) hL0
      | 1, _ => exact Nat.lt_of_lt_of_le (by omega : 1 < 2) hL1
      | 2, _ => exact Nat.lt_of_lt_of_le (by omega : 0 < 1) hL2
    · rfl
    · rw [coeff_k3_tK3]
      exact rat_one_ne_zero

end OMA.P_mo_138346

theorem OMA.solution : type_of% @OMA.S_mo_138346.main :=
  ⟨OMA.P_mo_138346.combin_nullstellensatz_1_1,
   OMA.P_mo_138346.combin_nullstellensatz_1_2,
   OMA.P_mo_138346.graph_poly_characterization,
   OMA.P_mo_138346.k3_witness⟩
