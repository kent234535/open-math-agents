import OMAStatements.S_mo_446416

open OMA.S_mo_446416

/-! ### Part 1: Basic field, vector space, and list-sum/composition lemmas -/

private theorem field_inv_mul_cancel (K : FieldK) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem vec_add_zero {K : FieldK} (V : KVec K) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem vec_add_right_neg {K : FieldK} (V : KVec K) (x : V.Carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem vec_add_left_cancel {K : FieldK} (V : KVec K) {x y z : V.Carrier}
    (h : V.add x y = V.add x z) : y = z := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem vec_neg_add_cancel_left {K : FieldK} (V : KVec K) (x y : V.Carrier) :
    V.add (V.neg x) (V.add x y) = y := by
  rw [← V.add_assoc, V.add_left_neg, V.zero_add]

private theorem vec_add_neg_cancel_left {K : FieldK} (V : KVec K) (x y : V.Carrier) :
    V.add x (V.add (V.neg x) y) = y := by
  rw [← V.add_assoc, vec_add_right_neg, V.zero_add]

private theorem vec_add_neg_cancel_right {K : FieldK} (V : KVec K) (x y : V.Carrier) :
    V.add (V.add x y) (V.neg y) = x := by
  rw [V.add_assoc, vec_add_right_neg, vec_add_zero]

private theorem vec_neg_unique {K : FieldK} (V : KVec K) {x y : V.Carrier}
    (h : V.add x y = V.zero) : y = V.neg x := by
  apply vec_add_left_cancel V (x := x)
  rw [h, vec_add_right_neg]

private theorem vec_neg_add {K : FieldK} (V : KVec K) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply vec_neg_unique V
  rw [V.add_assoc, ← V.add_assoc y (V.neg x) (V.neg y), V.add_comm y (V.neg x),
      V.add_assoc (V.neg x) y (V.neg y), vec_add_right_neg, vec_add_zero, vec_add_right_neg]

private theorem vec_neg_neg {K : FieldK} (V : KVec K) (x : V.Carrier) :
    V.neg (V.neg x) = x :=
  (vec_neg_unique V (V.add_left_neg x)).symm

private theorem vec_smul_zero {K : FieldK} (V : KVec K) (c : K.Carrier) :
    V.smul c V.zero = V.zero := by
  have h : V.add (V.smul c V.zero) (V.smul c V.zero) = V.add (V.smul c V.zero) V.zero := by
    rw [← V.smul_add, V.zero_add, vec_add_zero]
  exact vec_add_left_cancel V h

private theorem vec_smul_neg {K : FieldK} (V : KVec K) (c : K.Carrier) (x : V.Carrier) :
    V.smul c (V.neg x) = V.neg (V.smul c x) := by
  apply vec_neg_unique V
  rw [← V.smul_add, vec_add_right_neg, vec_smul_zero]

private theorem linEquiv_map_zero {K : FieldK} {V W : KVec K} (e : KLinEquiv V W) :
    e.toFun V.zero = W.zero := by
  have h : W.add (e.toFun V.zero) (e.toFun V.zero) = W.add (e.toFun V.zero) W.zero := by
    rw [← e.map_add, V.zero_add, vec_add_zero]
  exact vec_add_left_cancel W h

private theorem linEquiv_map_neg {K : FieldK} {V W : KVec K} (e : KLinEquiv V W) (x : V.Carrier) :
    e.toFun (V.neg x) = W.neg (e.toFun x) := by
  apply vec_neg_unique W
  rw [← e.map_add, vec_add_right_neg, linEquiv_map_zero]

private theorem linEquiv_inv_smul {K : FieldK} {V W : KVec K} (e : KLinEquiv V W)
    (c : K.Carrier) (y : W.Carrier) :
    e.invFun (W.smul c y) = V.smul c (e.invFun y) :=
  e.symm.map_smul c y

private theorem compList_append {K : FieldK} {V : KVec K}
    (l₁ l₂ : List (KLinEquiv V V)) (x : V.Carrier) :
    (compList (l₁ ++ l₂)).toFun x = (compList l₁).toFun ((compList l₂).toFun x) := by
  induction l₁ with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, compList, KLinEquiv.comp]
    rw [ih]

private theorem compList_map_congr {K : FieldK} {V : KVec K} {α : Type}
    (l : List α) (f g : α → KLinEquiv V V)
    (h : ∀ a ∈ l, ∀ x, (f a).toFun x = (g a).toFun x) (x : V.Carrier) :
    (compList (l.map f)).toFun x = (compList (l.map g)).toFun x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, compList, KLinEquiv.comp]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    exact h a List.mem_cons_self _

private def locSysIso_refl {K : FieldK} {n : Nat} (L : LocSys K n) : LocSysIso L L where
  equiv := KLinEquiv.id L.V
  comm := fun _ _ => rfl

private def locSysIso_symm {K : FieldK} {n : Nat} {L₁ L₂ : LocSys K n}
    (e : LocSysIso L₁ L₂) : LocSysIso L₂ L₁ where
  equiv := e.equiv.symm
  comm := fun k y => by
    have h := e.comm k (e.equiv.invFun y)
    rw [e.equiv.right_inv] at h
    have h' := congrArg e.equiv.invFun h
    rw [e.equiv.left_inv] at h'
    exact h'.symm

private def locSysIso_trans {K : FieldK} {n : Nat} {L₁ L₂ L₃ : LocSys K n}
    (e₁ : LocSysIso L₁ L₂) (e₂ : LocSysIso L₂ L₃) : LocSysIso L₁ L₃ where
  equiv := e₂.equiv.comp e₁.equiv
  comm := fun k x => by
    dsimp only [KLinEquiv.comp]
    rw [e₁.comm, e₂.comm]

private theorem finRange_succ_split (m : Nat) :
    List.finRange (m + 1) =
    (List.finRange m).map (fun r => (⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1))) ++
    [⟨m, Nat.lt_succ_self m⟩] := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
  · intro idx h1 h2
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast]
    by_cases hm : idx < m
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; exact hm),
          List.getElem_map, List.getElem_finRange]
      simp only [Fin.val_cast]
    · have hidx : idx = m := by simp only [List.length_finRange] at h1; omega
      have hlen : ((List.finRange m).map fun r => (⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1))).length = m := by
        simp only [List.length_map, List.length_finRange]
      rw [List.getElem_append_right (by omega)]
      have h0 : idx - ((List.finRange m).map fun r => (⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1))).length = 0 := by
        omega
      simp only [List.getElem_singleton]
      exact hidx

private theorem finRange_split_idx (n i : Nat) (hi : i < n) :
    ∃ (pref suff : List (Fin n)),
      List.finRange n = pref ++ [⟨i, hi⟩] ++ suff ∧
      (∀ k ∈ pref, k.val < i) ∧
      (∀ k ∈ suff, i < k.val) := by
  refine ⟨(List.finRange n).take i, (List.finRange n).drop (i + 1), ?_, ?_, ?_⟩
  · have hlen : (List.finRange n).length = n := List.length_finRange
    have hdrop : (List.finRange n).drop i = ⟨i, hi⟩ :: (List.finRange n).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 1
      apply Fin.ext
      simp only [List.getElem_finRange, Fin.val_cast]
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  · intro k hk
    rcases List.mem_iff_getElem.mp hk with ⟨idx, hidx, rfl⟩
    rw [List.getElem_take, List.getElem_finRange]
    have h1 : idx < min i n := by simpa only [List.length_take, List.length_finRange] using hidx
    simp only [Fin.val_cast]; omega
  · intro k hk
    rcases List.mem_iff_getElem.mp hk with ⟨idx, hidx, rfl⟩
    rw [List.getElem_drop, List.getElem_finRange]
    simp only [Fin.val_cast]; omega

private theorem finRange_split_adj (n i : Nat) (hi : i + 1 < n) :
    ∃ (pref suff : List (Fin n)),
      List.finRange n = pref ++ [⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩] ++ suff ∧
      (∀ k ∈ pref, k.val < i) ∧
      (∀ k ∈ suff, i + 1 < k.val) := by
  refine ⟨(List.finRange n).take i, (List.finRange n).drop (i + 2), ?_, ?_, ?_⟩
  · have hlen : (List.finRange n).length = n := List.length_finRange
    have hdrop1 : (List.finRange n).drop (i + 1) = ⟨i + 1, hi⟩ :: (List.finRange n).drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 1; apply Fin.ext; simp only [List.getElem_finRange, Fin.val_cast]
    have hdrop0 : (List.finRange n).drop i = ⟨i, Nat.lt_of_succ_lt hi⟩ :: (List.finRange n).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 1; apply Fin.ext; simp only [List.getElem_finRange, Fin.val_cast]
    rw [List.append_assoc, List.cons_append, List.singleton_append, ← hdrop1, ← hdrop0,
        List.take_append_drop]
  · intro k hk
    rcases List.mem_iff_getElem.mp hk with ⟨idx, hidx, rfl⟩
    rw [List.getElem_take, List.getElem_finRange]
    have h1 : idx < min i n := by simpa only [List.length_take, List.length_finRange] using hidx
    simp only [Fin.val_cast]; omega
  · intro k hk
    rcases List.mem_iff_getElem.mp hk with ⟨idx, hidx, rfl⟩
    rw [List.getElem_drop, List.getElem_finRange]
    simp only [Fin.val_cast]; omega

/-! ### Part 2: Hurwitz braid group action and pure braid generators -/

private def hurwitzTwistDef {K : FieldK} {n : Nat} (i : Nat) (hi : i + 1 < n)
    (L : LocSys K n) : LocSys K n where
  V := L.V
  mono := hurwitzMono L i hi
  prod_eq_id := fun x => by
    rcases finRange_split_adj n i hi with ⟨pref, suff, hsp, hpref, hsuff⟩
    have hL := L.prod_eq_id x
    rw [hsp] at hL ⊢
    simp only [List.map_append, List.map_cons, List.map_nil] at hL ⊢
    rw [compList_append, compList_append] at hL ⊢
    have hs : (compList (suff.map (hurwitzMono L i hi))).toFun x =
        (compList (suff.map L.mono)).toFun x := by
      apply compList_map_congr
      intro k hk y
      have hgt := hsuff k hk
      dsimp only [hurwitzMono]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hs]
    have hmid : ∀ y,
        (compList [hurwitzMono L i hi ⟨i, Nat.lt_of_succ_lt hi⟩, hurwitzMono L i hi ⟨i + 1, hi⟩]).toFun y =
        (compList [L.mono ⟨i, Nat.lt_of_succ_lt hi⟩, L.mono ⟨i + 1, hi⟩]).toFun y := by
      intro y
      have hne : ¬(i + 1 = i) := by omega
      simp only [compList, KLinEquiv.comp, KLinEquiv.id, hurwitzMono, hne, ↓reduceIte]
      dsimp only [KLinEquiv.comp, KLinEquiv.symm]
      rw [(L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv]
    rw [hmid]
    have hp : ∀ y, (compList (pref.map (hurwitzMono L i hi))).toFun y =
        (compList (pref.map L.mono)).toFun y := by
      intro y
      apply compList_map_congr
      intro k hk z
      have hlt := hpref k hk
      dsimp only [hurwitzMono]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hp]
    exact hL

private def hurwitzTwistInvDef {K : FieldK} {n : Nat} (i : Nat) (hi : i + 1 < n)
    (L : LocSys K n) : LocSys K n where
  V := L.V
  mono := hurwitzMonoInv L i hi
  prod_eq_id := fun x => by
    rcases finRange_split_adj n i hi with ⟨pref, suff, hsp, hpref, hsuff⟩
    have hL := L.prod_eq_id x
    rw [hsp] at hL ⊢
    simp only [List.map_append, List.map_cons, List.map_nil] at hL ⊢
    rw [compList_append, compList_append] at hL ⊢
    have hs : (compList (suff.map (hurwitzMonoInv L i hi))).toFun x =
        (compList (suff.map L.mono)).toFun x := by
      apply compList_map_congr
      intro k hk y
      have hgt := hsuff k hk
      dsimp only [hurwitzMonoInv]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hs]
    have hmid : ∀ y,
        (compList [hurwitzMonoInv L i hi ⟨i, Nat.lt_of_succ_lt hi⟩, hurwitzMonoInv L i hi ⟨i + 1, hi⟩]).toFun y =
        (compList [L.mono ⟨i, Nat.lt_of_succ_lt hi⟩, L.mono ⟨i + 1, hi⟩]).toFun y := by
      intro y
      have hne : ¬(i + 1 = i) := by omega
      simp only [compList, KLinEquiv.comp, KLinEquiv.id, hurwitzMonoInv, hne, ↓reduceIte]
      dsimp only [KLinEquiv.comp, KLinEquiv.symm]
      rw [(L.mono ⟨i + 1, hi⟩).right_inv]
    rw [hmid]
    have hp : ∀ y, (compList (pref.map (hurwitzMonoInv L i hi))).toFun y =
        (compList (pref.map L.mono)).toFun y := by
      intro y
      apply compList_map_congr
      intro k hk z
      have hlt := hpref k hk
      dsimp only [hurwitzMonoInv]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hp]
    exact hL

private theorem pureGen_isPure {n : Nat} (i : Nat) (hi : i + 1 < n) :
    IsPureBraid (pureGen i hi) := by
  intro k
  have hne : ¬(i + 1 = i) := by omega
  by_cases h1 : k.val = i
  · simp only [pureGen, braidPerm, h1, hne, ↓reduceIte]
    exact Fin.ext h1.symm
  · by_cases h2 : k.val = i + 1
    · simp only [pureGen, braidPerm, h2, hne, ↓reduceIte]
      exact Fin.ext h2.symm
    · simp only [pureGen, braidPerm, h1, h2, ↓reduceIte]

private theorem hurwitz_exists_and_inv {K : FieldK} {n : Nat} (i : Nat) (hi : i + 1 < n)
    (L : LocSys K n) :
    ∃ L', IsHurwitzTwist i hi L L' ∧ IsHurwitzTwistInv i hi L' L := by
  refine ⟨hurwitzTwistDef i hi L, ⟨KLinEquiv.id L.V, fun _ _ => rfl⟩,
    ⟨KLinEquiv.id L.V, fun k x => ?_⟩⟩
  have hne : ¬(i + 1 = i) := by omega
  by_cases h1 : k.val = i
  · have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h1
    subst hk
    simp only [KLinEquiv.id, hurwitzMonoInv, hurwitzTwistDef, hurwitzMono, hne, ↓reduceIte]
  · by_cases h2 : k.val = i + 1
    · have hk : k = ⟨i + 1, hi⟩ := Fin.ext h2
      subst hk
      simp only [KLinEquiv.id, hurwitzMonoInv, hurwitzTwistDef, hurwitzMono, hne, ↓reduceIte,
        KLinEquiv.comp, KLinEquiv.symm]
      exact ((L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv _).trans
        (congrArg (L.mono ⟨i + 1, hi⟩).toFun ((L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv x))
    · simp only [KLinEquiv.id, hurwitzMonoInv, hurwitzTwistDef, hurwitzMono, h1, h2, ↓reduceIte]

private theorem hurwitzInv_exists_and_inv {K : FieldK} {n : Nat} (i : Nat) (hi : i + 1 < n)
    (L : LocSys K n) :
    ∃ L', IsHurwitzTwistInv i hi L L' ∧ IsHurwitzTwist i hi L' L := by
  refine ⟨hurwitzTwistInvDef i hi L, ⟨KLinEquiv.id L.V, fun _ _ => rfl⟩,
    ⟨KLinEquiv.id L.V, fun k x => ?_⟩⟩
  have hne : ¬(i + 1 = i) := by omega
  by_cases h1 : k.val = i
  · have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h1
    subst hk
    simp only [KLinEquiv.id, hurwitzMono, hurwitzTwistInvDef, hurwitzMonoInv, hne, ↓reduceIte,
      KLinEquiv.comp, KLinEquiv.symm]
    exact ((L.mono ⟨i + 1, hi⟩).right_inv _).trans
      (congrArg (L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((L.mono ⟨i + 1, hi⟩).right_inv x))
  · by_cases h2 : k.val = i + 1
    · have hk : k = ⟨i + 1, hi⟩ := Fin.ext h2
      subst hk
      simp only [KLinEquiv.id, hurwitzMono, hurwitzTwistInvDef, hurwitzMonoInv, hne, ↓reduceIte]
    · simp only [KLinEquiv.id, hurwitzMono, hurwitzTwistInvDef, hurwitzMonoInv, h1, h2, ↓reduceIte]

private theorem hurwitz_iso_transport {K : FieldK} {n : Nat} {i : Nat} {hi : i + 1 < n}
    {L₁ L₂ L₁' L₂' : LocSys K n}
    (e : LocSysIso L₁ L₂) (h₁ : IsHurwitzTwist i hi L₁ L₁') (h₂ : IsHurwitzTwist i hi L₂ L₂') :
    Nonempty (LocSysIso L₁' L₂') := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  refine ⟨⟨(e₂.comp e.equiv).comp e₁.symm, fun k x => ?_⟩⟩
  have hinv : ∀ (j : Fin n) (y : L₁.V.Carrier),
      e.equiv.toFun ((L₁.mono j).invFun y) = (L₂.mono j).invFun (e.equiv.toFun y) := by
    intro j y
    have h := e.comm j ((L₁.mono j).invFun y)
    rw [(L₁.mono j).right_inv] at h
    have h' := congrArg (L₂.mono j).invFun h
    rw [(L₂.mono j).left_inv] at h'
    exact h'.symm
  have hmon : ∀ (y : L₁.V.Carrier),
      e.equiv.toFun ((hurwitzMono L₁ i hi k).toFun y) =
      (hurwitzMono L₂ i hi k).toFun (e.equiv.toFun y) := by
    intro y
    dsimp only [hurwitzMono]
    by_cases h1 : k.val = i
    · rw [if_pos h1, if_pos h1]
      dsimp only [KLinEquiv.comp, KLinEquiv.symm]
      rw [e.comm, e.comm, hinv]
    · by_cases h2 : k.val = i + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        exact e.comm _ y
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        exact e.comm k y
  dsimp only [KLinEquiv.comp, KLinEquiv.symm]
  have h1' : e₁.invFun ((L₁'.mono k).toFun x) = (hurwitzMono L₁ i hi k).toFun (e₁.invFun x) := by
    have h := he₁ k (e₁.invFun x)
    rw [e₁.right_inv] at h
    have h' := congrArg e₁.invFun h
    rw [e₁.left_inv] at h'
    exact h'.symm
  rw [h1', hmon, he₂]

private theorem hurwitz_far_comm {K : FieldK} {n i j : Nat}
    (hi : i + 1 < n) (hj : j + 1 < n) (hfar : i + 1 < j)
    (L L₁ L₂ L₁₂ L₂₁ : LocSys K n)
    (h1 : IsHurwitzTwist i hi L L₁) (h12 : IsHurwitzTwist j hj L₁ L₁₂)
    (h2 : IsHurwitzTwist j hj L L₂) (h21 : IsHurwitzTwist i hi L₂ L₂₁) :
    Nonempty (LocSysIso L₁₂ L₂₁) := by
  let D₁ := hurwitzTwistDef i hi L
  let D₁₂ := hurwitzTwistDef j hj D₁
  let D₂ := hurwitzTwistDef j hj L
  let D₂₁ := hurwitzTwistDef i hi D₂
  rcases hurwitz_iso_transport (locSysIso_refl L) h1 (⟨KLinEquiv.id L.V, fun _ _ => rfl⟩ : IsHurwitzTwist i hi L D₁) with ⟨e₁⟩
  rcases hurwitz_iso_transport e₁ h12 (⟨KLinEquiv.id D₁.V, fun _ _ => rfl⟩ : IsHurwitzTwist j hj D₁ D₁₂) with ⟨e₁₂⟩
  rcases hurwitz_iso_transport (locSysIso_refl L) h2 (⟨KLinEquiv.id L.V, fun _ _ => rfl⟩ : IsHurwitzTwist j hj L D₂) with ⟨e₂⟩
  rcases hurwitz_iso_transport e₂ h21 (⟨KLinEquiv.id D₂.V, fun _ _ => rfl⟩ : IsHurwitzTwist i hi D₂ D₂₁) with ⟨e₂₁⟩
  have eMid : LocSysIso D₁₂ D₂₁ := by
    refine ⟨KLinEquiv.id L.V, fun k x => ?_⟩
    have hne_ij : ¬(i = j) := by omega
    have hne_ij1 : ¬(i = j + 1) := by omega
    have hne_i1j : ¬(i + 1 = j) := by omega
    have hne_i1j1 : ¬(i + 1 = j + 1) := by omega
    have hne_ji : ¬(j = i) := by omega
    have hne_ji1 : ¬(j = i + 1) := by omega
    have hne_j1i : ¬(j + 1 = i) := by omega
    have hne_j1i1 : ¬(j + 1 = i + 1) := by omega
    have hne_i1i : ¬(i + 1 = i) := by omega
    have hne_j1j : ¬(j + 1 = j) := by omega
    by_cases hki : k.val = i
    · simp only [KLinEquiv.id, D₁₂, D₁, D₂₁, D₂, hurwitzTwistDef, hurwitzMono,
        hki, hne_ij, hne_ij1, hne_i1j, hne_i1j1, ↓reduceIte]
    · by_cases hki1 : k.val = i + 1
      · simp only [KLinEquiv.id, D₁₂, D₁, D₂₁, D₂, hurwitzTwistDef, hurwitzMono,
          hki1, hne_i1i, hne_i1j, hne_i1j1, hne_ij, hne_ij1, ↓reduceIte]
      · by_cases hkj : k.val = j
        · simp only [KLinEquiv.id, D₁₂, D₁, D₂₁, D₂, hurwitzTwistDef, hurwitzMono,
            hkj, hne_ji, hne_ji1, hne_j1i, hne_j1i1, ↓reduceIte]
        · by_cases hkj1 : k.val = j + 1
          · simp only [KLinEquiv.id, D₁₂, D₁, D₂₁, D₂, hurwitzTwistDef, hurwitzMono,
              hkj1, hne_j1j, hne_j1i, hne_j1i1, hne_ji, hne_ji1, ↓reduceIte]
          · simp only [KLinEquiv.id, D₁₂, D₁, D₂₁, D₂, hurwitzTwistDef, hurwitzMono,
              hki, hki1, hkj, hkj1, ↓reduceIte]
  exact ⟨locSysIso_trans (locSysIso_trans e₁₂ eMid) (locSysIso_symm e₂₁)⟩

private theorem hurwitz_braid_rel {K : FieldK} {n i : Nat}
    (hi : i + 1 < n) (hi1 : i + 2 < n)
    (L A₁ A₂ A₃ B₁ B₂ B₃ : LocSys K n)
    (ha1 : IsHurwitzTwist i hi L A₁) (ha2 : IsHurwitzTwist (i + 1) hi1 A₁ A₂)
    (ha3 : IsHurwitzTwist i hi A₂ A₃)
    (hb1 : IsHurwitzTwist (i + 1) hi1 L B₁) (hb2 : IsHurwitzTwist i hi B₁ B₂)
    (hb3 : IsHurwitzTwist (i + 1) hi1 B₂ B₃) :
    Nonempty (LocSysIso A₃ B₃) := by
  let DA₁ := hurwitzTwistDef i hi L
  let DA₂ := hurwitzTwistDef (i + 1) hi1 DA₁
  let DA₃ := hurwitzTwistDef i hi DA₂
  let DB₁ := hurwitzTwistDef (i + 1) hi1 L
  let DB₂ := hurwitzTwistDef i hi DB₁
  let DB₃ := hurwitzTwistDef (i + 1) hi1 DB₂
  rcases hurwitz_iso_transport (locSysIso_refl L) ha1 (⟨KLinEquiv.id L.V, fun _ _ => rfl⟩ : IsHurwitzTwist i hi L DA₁) with ⟨ea1⟩
  rcases hurwitz_iso_transport ea1 ha2 (⟨KLinEquiv.id DA₁.V, fun _ _ => rfl⟩ : IsHurwitzTwist (i + 1) hi1 DA₁ DA₂) with ⟨ea2⟩
  rcases hurwitz_iso_transport ea2 ha3 (⟨KLinEquiv.id DA₂.V, fun _ _ => rfl⟩ : IsHurwitzTwist i hi DA₂ DA₃) with ⟨ea3⟩
  rcases hurwitz_iso_transport (locSysIso_refl L) hb1 (⟨KLinEquiv.id L.V, fun _ _ => rfl⟩ : IsHurwitzTwist (i + 1) hi1 L DB₁) with ⟨eb1⟩
  rcases hurwitz_iso_transport eb1 hb2 (⟨KLinEquiv.id DB₁.V, fun _ _ => rfl⟩ : IsHurwitzTwist i hi DB₁ DB₂) with ⟨eb2⟩
  rcases hurwitz_iso_transport eb2 hb3 (⟨KLinEquiv.id DB₂.V, fun _ _ => rfl⟩ : IsHurwitzTwist (i + 1) hi1 DB₂ DB₃) with ⟨eb3⟩
  have eMid : LocSysIso DA₃ DB₃ := by
    refine ⟨KLinEquiv.id L.V, fun k x => ?_⟩
    have hn01 : ¬(i = i + 1) := by omega
    have hn02 : ¬(i = i + 2) := by omega
    have hn10 : ¬(i + 1 = i) := by omega
    have hn20 : ¬(i + 2 = i) := by omega
    have hn21 : ¬(i + 2 = i + 1) := by omega
    by_cases h0 : k.val = i
    · have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h0
      subst hk
      simp only [KLinEquiv.id, DA₃, DA₂, DA₁, DB₃, DB₂, DB₁, hurwitzTwistDef, hurwitzMono,
        hn01, hn02, hn10, hn20, hn21, ↓reduceIte, KLinEquiv.comp, KLinEquiv.symm]
      rw [(L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv,
          (L.mono ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv]
    · by_cases h1 : k.val = i + 1
      · have hk : k = ⟨i + 1, hi⟩ := Fin.ext h1
        subst hk
        simp only [KLinEquiv.id, DA₃, DA₂, DA₁, DB₃, DB₂, DB₁, hurwitzTwistDef, hurwitzMono,
          hn01, hn02, hn10, hn20, hn21, ↓reduceIte, KLinEquiv.comp, KLinEquiv.symm]
      · by_cases h2 : k.val = i + 2
        · have hk : k = ⟨i + 2, hi1⟩ := Fin.ext h2
          subst hk
          simp only [KLinEquiv.id, DA₃, DA₂, DA₁, DB₃, DB₂, DB₁, hurwitzTwistDef, hurwitzMono,
            hn01, hn02, hn10, hn20, hn21, ↓reduceIte]
        · simp only [KLinEquiv.id, DA₃, DA₂, DA₁, DB₃, DB₂, DB₁, hurwitzTwistDef, hurwitzMono,
            h0, h1, h2, ↓reduceIte]
  exact ⟨locSysIso_trans (locSysIso_trans ea3 eMid) (locSysIso_symm eb3)⟩

/-! ### Part 3: Family 1 — Rank-one local system tensoring -/

private theorem compList_scale {K : FieldK} {V : KVec K} {α : Type}
    (l : List α) (sc : α → K.Carrier) (hsc : ∀ a, sc a ≠ K.zero)
    (A : α → KLinEquiv V V) (x : V.Carrier) :
    (compList (l.map fun a => KLinEquiv.scale (sc a) (hsc a) (A a))).toFun x =
    V.smul (fieldProd K (l.map sc)) ((compList (l.map A)).toFun x) := by
  induction l with
  | nil =>
    simp only [List.map_nil, compList, KLinEquiv.id, fieldProd, V.one_smul]
  | cons a as ih =>
    simp only [List.map_cons, compList, KLinEquiv.comp, fieldProd]
    rw [ih]
    dsimp only [KLinEquiv.scale]
    rw [(A a).map_smul, ← V.mul_smul]

private def tensorRankOneDef {K : FieldK} {n : Nat}
    (L : RankOneLocSys K n) (V : LocSys K n) : LocSys K n where
  V := V.V
  mono := fun k => KLinEquiv.scale (L.sc k) (L.sc_ne_zero k) (V.mono k)
  prod_eq_id := fun x => by
    rw [compList_scale (List.finRange n) L.sc L.sc_ne_zero V.mono x,
        L.prod_eq_one, V.V.one_smul, V.prod_eq_id]

private theorem tensorRankOne_exists {K : FieldK} {n : Nat}
    (L : RankOneLocSys K n) (V : LocSys K n) :
    ∃ W : LocSys K n, IsTensorRankOne L V W :=
  ⟨tensorRankOneDef L V, ⟨KLinEquiv.id V.V, fun _ _ => rfl⟩⟩

private def permSwap {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) : Fin n :=
  if k.val = i then ⟨i + 1, hi⟩
  else if k.val = i + 1 then ⟨i, Nat.lt_of_succ_lt hi⟩
  else k

private theorem permSwap_invol {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) :
    permSwap i hi (permSwap i hi k) = k := by
  have hne : ¬(i + 1 = i) := by omega
  by_cases h1 : k.val = i
  · simp only [permSwap, h1, hne, ↓reduceIte]; exact Fin.ext h1.symm
  · by_cases h2 : k.val = i + 1
    · simp only [permSwap, h2, hne, ↓reduceIte]; exact Fin.ext h2.symm
    · simp only [permSwap, h1, h2, ↓reduceIte]

private def braidPermInv {n : Nat} : BraidWord n → Fin n → Fin n
  | .nil, k => k
  | .pos i hi w, k => braidPermInv w (permSwap i hi k)
  | .neg i hi w, k => braidPermInv w (permSwap i hi k)

private theorem braidPermInv_right_inv {n : Nat} (w : BraidWord n) (k : Fin n) :
    braidPerm w (braidPermInv w k) = k := by
  induction w generalizing k with
  | nil => rfl
  | pos i hi w ih =>
    dsimp only [braidPerm, braidPermInv]
    change permSwap i hi (braidPerm w (braidPermInv w (permSwap i hi k))) = k
    rw [ih, permSwap_invol]
  | neg i hi w ih =>
    dsimp only [braidPerm, braidPermInv]
    change permSwap i hi (braidPerm w (braidPermInv w (permSwap i hi k))) = k
    rw [ih, permSwap_invol]

private theorem braidPermInv_of_pure {n : Nat} {w : BraidWord n} (hp : IsPureBraid w) (k : Fin n) :
    braidPermInv w k = k := by
  have h := braidPermInv_right_inv w k
  rw [hp (braidPermInv w k)] at h
  exact h

private theorem scale_braid_transport {K : FieldK} {n : Nat}
    (sc : Fin n → K.Carrier) (hsc : ∀ k, sc k ≠ K.zero) (w : BraidWord n) :
    ∀ {V Vw Vt Vtw : LocSys K n},
      (∃ e : KLinEquiv V.V Vt.V,
        ∀ (k : Fin n) (x : V.V.Carrier),
          e.toFun (V.V.smul (sc k) ((V.mono k).toFun x)) = (Vt.mono k).toFun (e.toFun x)) →
      BraidActionRel w V Vw →
      BraidActionRel w Vt Vtw →
      ∃ e : KLinEquiv Vw.V Vtw.V,
        ∀ (k : Fin n) (x : Vw.V.Carrier),
          e.toFun (Vw.V.smul (sc (braidPermInv w k)) ((Vw.mono k).toFun x)) =
            (Vtw.mono k).toFun (e.toFun x) := by
  induction w with
  | nil =>
    intro V Vw Vt Vtw ⟨e0, he0⟩ hw htw
    cases hw with | nil eV =>
    cases htw with | nil eT =>
    refine ⟨(eT.equiv.comp e0).comp eV.equiv.symm, fun k x => ?_⟩
    dsimp only [KLinEquiv.comp, KLinEquiv.symm, braidPermInv]
    have h1 : eV.equiv.invFun ((Vw.mono k).toFun x) = (V.mono k).toFun (eV.equiv.invFun x) := by
      have h := eV.comm k (eV.equiv.invFun x)
      rw [eV.equiv.right_inv] at h
      have h' := congrArg eV.equiv.invFun h
      rw [eV.equiv.left_inv] at h'
      exact h'.symm
    rw [linEquiv_inv_smul eV.equiv, h1, he0, eT.comm]
  | pos i hi w ih =>
    intro V Vw Vt Vtw hinit hw htw
    cases hw with | @pos _ _ _ _ M _ hwM htwM =>
    cases htw with | @pos _ _ _ _ Mt _ htwM' htwT =>
    rcases ih hinit hwM htwM' with ⟨eM, heM⟩
    rcases htwM with ⟨e1, he1⟩
    rcases htwT with ⟨e2, he2⟩
    have hinv : ∀ (j : Fin n) (y : M.V.Carrier),
        eM.toFun (M.V.smul (K.inv (sc (braidPermInv w j))) ((M.mono j).invFun y)) =
        (Mt.mono j).invFun (eM.toFun y) := by
      intro j y
      have h4 := congrArg (Mt.mono j).invFun
        (heM j (M.V.smul (K.inv (sc (braidPermInv w j))) ((M.mono j).invFun y)))
      rw [(M.mono j).map_smul, (M.mono j).right_inv, ← M.V.mul_smul,
          K.mul_inv_cancel _ (hsc _), M.V.one_smul, (Mt.mono j).left_inv] at h4
      exact h4.symm
    refine ⟨(e2.comp eM).comp e1.symm, fun k x => ?_⟩
    dsimp only [KLinEquiv.comp, KLinEquiv.symm, braidPermInv]
    have h1' : e1.invFun ((Vw.mono k).toFun x) = (hurwitzMono M i hi k).toFun (e1.invFun x) := by
      have h := he1 k (e1.invFun x)
      rw [e1.right_inv] at h
      have h' := congrArg e1.invFun h
      rw [e1.left_inv] at h'
      exact h'.symm
    rw [linEquiv_inv_smul e1, h1', ← he2]
    apply congrArg e2.toFun
    dsimp only [hurwitzMono, permSwap]
    by_cases h1 : k.val = i
    · rw [if_pos h1, if_pos h1, if_pos h1]
      dsimp only [KLinEquiv.comp, KLinEquiv.symm]
      let y := e1.invFun x
      let ci := sc (braidPermInv w ⟨i, Nat.lt_of_succ_lt hi⟩)
      let ci1 := sc (braidPermInv w ⟨i + 1, hi⟩)
      have hci : ci ≠ K.zero := hsc _
      have hstep1 : (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun (eM.toFun y) =
          eM.toFun (M.V.smul (K.inv ci) ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y)) :=
        (hinv ⟨i, Nat.lt_of_succ_lt hi⟩ y).symm
      have hstep2 : (Mt.mono ⟨i + 1, hi⟩).toFun (eM.toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y)) =
          eM.toFun (M.V.smul ci1 ((M.mono ⟨i + 1, hi⟩).toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y))) :=
        (heM ⟨i + 1, hi⟩ _).symm
      have hstep3 : (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
          (eM.toFun ((M.mono ⟨i + 1, hi⟩).toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y))) =
          eM.toFun (M.V.smul ci ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
            ((M.mono ⟨i + 1, hi⟩).toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y)))) :=
        (heM ⟨i, Nat.lt_of_succ_lt hi⟩ _).symm
      change eM.toFun (M.V.smul ci1 ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
        ((M.mono ⟨i + 1, hi⟩).toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y)))) =
        (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((Mt.mono ⟨i + 1, hi⟩).toFun
          ((Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun (eM.toFun y)))
      have hsc_eq : K.mul (K.mul (K.inv ci) ci1) ci = ci1 := by
        rw [K.mul_assoc, K.mul_comm ci1 ci, ← K.mul_assoc, field_inv_mul_cancel K ci hci, K.one_mul]
      have hrhs :
          (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((Mt.mono ⟨i + 1, hi⟩).toFun
            ((Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun (eM.toFun y))) =
          eM.toFun (M.V.smul ci1 ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
            ((M.mono ⟨i + 1, hi⟩).toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).invFun y)))) := by
        rw [hstep1, eM.map_smul, (Mt.mono ⟨i + 1, hi⟩).map_smul, (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).map_smul,
            hstep2, eM.map_smul, (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).map_smul,
            hstep3, ← eM.map_smul, ← eM.map_smul, ← M.V.mul_smul, ← M.V.mul_smul, hsc_eq]
      exact hrhs.symm
    · by_cases h2 : k.val = i + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        exact heM ⟨i, Nat.lt_of_succ_lt hi⟩ (e1.invFun x)
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        exact heM k (e1.invFun x)
  | neg i hi w ih =>
    intro V Vw Vt Vtw hinit hw htw
    cases hw with | @neg _ _ _ _ M _ hwM htwM =>
    cases htw with | @neg _ _ _ _ Mt _ htwM' htwT =>
    rcases ih hinit hwM htwM' with ⟨eM, heM⟩
    rcases htwM with ⟨e1, he1⟩
    rcases htwT with ⟨e2, he2⟩
    have hinv : ∀ (j : Fin n) (y : M.V.Carrier),
        eM.toFun (M.V.smul (K.inv (sc (braidPermInv w j))) ((M.mono j).invFun y)) =
        (Mt.mono j).invFun (eM.toFun y) := by
      intro j y
      have h4 := congrArg (Mt.mono j).invFun
        (heM j (M.V.smul (K.inv (sc (braidPermInv w j))) ((M.mono j).invFun y)))
      rw [(M.mono j).map_smul, (M.mono j).right_inv, ← M.V.mul_smul,
          K.mul_inv_cancel _ (hsc _), M.V.one_smul, (Mt.mono j).left_inv] at h4
      exact h4.symm
    refine ⟨(e2.comp eM).comp e1.symm, fun k x => ?_⟩
    dsimp only [KLinEquiv.comp, KLinEquiv.symm, braidPermInv]
    have h1' : e1.invFun ((Vw.mono k).toFun x) = (hurwitzMonoInv M i hi k).toFun (e1.invFun x) := by
      have h := he1 k (e1.invFun x)
      rw [e1.right_inv] at h
      have h' := congrArg e1.invFun h
      rw [e1.left_inv] at h'
      exact h'.symm
    rw [linEquiv_inv_smul e1, h1', ← he2]
    apply congrArg e2.toFun
    dsimp only [hurwitzMonoInv, permSwap]
    by_cases h1 : k.val = i
    · rw [if_pos h1, if_pos h1, if_pos h1]
      exact heM ⟨i + 1, hi⟩ (e1.invFun x)
    · by_cases h2 : k.val = i + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        dsimp only [KLinEquiv.comp, KLinEquiv.symm]
        let y := e1.invFun x
        let ci := sc (braidPermInv w ⟨i, Nat.lt_of_succ_lt hi⟩)
        let ci1 := sc (braidPermInv w ⟨i + 1, hi⟩)
        have hci1 : ci1 ≠ K.zero := hsc _
        have hstep1 : (Mt.mono ⟨i + 1, hi⟩).toFun (eM.toFun y) =
            eM.toFun (M.V.smul ci1 ((M.mono ⟨i + 1, hi⟩).toFun y)) :=
          (heM ⟨i + 1, hi⟩ y).symm
        have hstep2 : (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
            (eM.toFun ((M.mono ⟨i + 1, hi⟩).toFun y)) =
            eM.toFun (M.V.smul ci ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
              ((M.mono ⟨i + 1, hi⟩).toFun y))) :=
          (heM ⟨i, Nat.lt_of_succ_lt hi⟩ _).symm
        have hstep3 : (Mt.mono ⟨i + 1, hi⟩).invFun
            (eM.toFun ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((M.mono ⟨i + 1, hi⟩).toFun y))) =
            eM.toFun (M.V.smul (K.inv ci1) ((M.mono ⟨i + 1, hi⟩).invFun
              ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((M.mono ⟨i + 1, hi⟩).toFun y)))) :=
          (hinv ⟨i + 1, hi⟩ _).symm
        change eM.toFun (M.V.smul ci ((M.mono ⟨i + 1, hi⟩).invFun
          ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((M.mono ⟨i + 1, hi⟩).toFun y)))) =
          (Mt.mono ⟨i + 1, hi⟩).invFun ((Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
            ((Mt.mono ⟨i + 1, hi⟩).toFun (eM.toFun y)))
        have hsc_eq : K.mul (K.mul ci1 ci) (K.inv ci1) = ci := by
          rw [K.mul_assoc, K.mul_comm ci (K.inv ci1), ← K.mul_assoc, K.mul_inv_cancel ci1 hci1, K.one_mul]
        have hrhs :
            (Mt.mono ⟨i + 1, hi⟩).invFun ((Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun
              ((Mt.mono ⟨i + 1, hi⟩).toFun (eM.toFun y))) =
            eM.toFun (M.V.smul ci ((M.mono ⟨i + 1, hi⟩).invFun
              ((M.mono ⟨i, Nat.lt_of_succ_lt hi⟩).toFun ((M.mono ⟨i + 1, hi⟩).toFun y)))) := by
          rw [hstep1, eM.map_smul, (Mt.mono ⟨i, Nat.lt_of_succ_lt hi⟩).map_smul,
              linEquiv_inv_smul (Mt.mono ⟨i + 1, hi⟩),
              hstep2, eM.map_smul, linEquiv_inv_smul (Mt.mono ⟨i + 1, hi⟩),
              hstep3, ← eM.map_smul, ← eM.map_smul, ← M.V.mul_smul, ← M.V.mul_smul, hsc_eq]
        exact hrhs.symm
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        exact heM k (e1.invFun x)

private theorem tensorRankOne_pure_comm {K : FieldK} {n : Nat}
    (L : RankOneLocSys K n) (w : BraidWord n) (hp : IsPureBraid w)
    (V Vw Vt Vtw Vwt : LocSys K n)
    (hVw : BraidActionRel w V Vw) (hVwt : IsTensorRankOne L Vw Vwt)
    (hVt : IsTensorRankOne L V Vt) (hVtw : BraidActionRel w Vt Vtw) :
    Nonempty (LocSysIso Vwt Vtw) := by
  rcases hVt with ⟨eVt, heVt⟩
  rcases scale_braid_transport L.sc L.sc_ne_zero w ⟨eVt, heVt⟩ hVw hVtw with ⟨eM, heM⟩
  rcases hVwt with ⟨eVwt, heVwt⟩
  refine ⟨⟨eM.comp eVwt.symm, fun k x => ?_⟩⟩
  dsimp only [KLinEquiv.comp, KLinEquiv.symm]
  have h1 : eVwt.invFun ((Vwt.mono k).toFun x) =
      Vw.V.smul (L.sc k) ((Vw.mono k).toFun (eVwt.invFun x)) := by
    have h := heVwt k (eVwt.invFun x)
    rw [eVwt.right_inv] at h
    have h' := congrArg eVwt.invFun h
    rw [eVwt.left_inv] at h'
    exact h'.symm
  rw [h1]
  have hp' := braidPermInv_of_pure hp k
  have h2 := heM k (eVwt.invFun x)
  rw [hp'] at h2
  exact h2

/-! ### Finite field `𝔽₅` for the explicit non-pure separation witness -/

private def invF5 : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨4, by omega⟩

private def fieldF5 : FieldK where
  Carrier := Fin 5
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(5 - a.val) % 5, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by omega)⟩
  inv := invF5
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

private def vecSelf (K : FieldK) : KVec K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_left_neg := K.add_left_neg
  one_smul := K.one_mul
  mul_smul := K.mul_assoc
  smul_add := K.left_distrib
  add_smul := fun a b x => by rw [K.mul_comm, K.left_distrib, K.mul_comm x a, K.mul_comm x b]

private theorem tensorRankOne_nonpure_sep :
    ∃ (K : FieldK) (L : RankOneLocSys K 3) (V Vt Vtw Vwt : LocSys K 3),
      IsTensorRankOne L V Vt ∧
      IsHurwitzTwist 0 (by omega) Vt Vtw ∧
      (∃ Vw, IsHurwitzTwist 0 (by omega) V Vw ∧ IsTensorRankOne L Vw Vwt) ∧
      ¬ Nonempty (LocSysIso Vwt Vtw) := by
  let sc : Fin 3 → Fin 5 := fun k =>
    if k.val = 0 then ⟨2, by omega⟩
    else if k.val = 1 then ⟨3, by omega⟩
    else ⟨1, by omega⟩
  let L : RankOneLocSys fieldF5 3 :=
    { sc := sc
      sc_ne_zero := fun k => by
        dsimp only [sc, fieldF5]
        revert k; decide
      prod_eq_one := by
        dsimp only [sc, fieldF5, fieldProd, List.finRange]
        decide }
  let V : LocSys fieldF5 3 :=
    { V := vecSelf fieldF5
      mono := fun _ => KLinEquiv.id (vecSelf fieldF5)
      prod_eq_id := fun _ => rfl }
  let Vt := tensorRankOneDef L V
  let Vtw := hurwitzTwistDef 0 (by omega) Vt
  let Vw := hurwitzTwistDef 0 (by omega) V
  let Vwt := tensorRankOneDef L Vw
  refine ⟨fieldF5, L, V, Vt, Vtw, Vwt,
    ⟨KLinEquiv.id _, fun _ _ => rfl⟩,
    ⟨KLinEquiv.id _, fun _ _ => rfl⟩,
    ⟨Vw, ⟨KLinEquiv.id _, fun _ _ => rfl⟩, ⟨KLinEquiv.id _, fun _ _ => rfl⟩⟩, ?_⟩
  rintro ⟨iso⟩
  have hcomm := iso.comm ⟨0, by omega⟩ ⟨1, by omega⟩
  have hlhs : (Vwt.mono ⟨0, by omega⟩).toFun ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
  have hrhs : ∀ y : Fin 5, (Vtw.mono ⟨0, by omega⟩).toFun y = fieldF5.mul ⟨3, by omega⟩ y := by
    intro y
    change fieldF5.mul ⟨2, by omega⟩ (fieldF5.mul ⟨3, by omega⟩ (fieldF5.mul ⟨3, by omega⟩ y)) =
      fieldF5.mul ⟨3, by omega⟩ y
    dsimp only [fieldF5]
    revert y; decide
  rw [hlhs, hrhs (iso.equiv.toFun ⟨1, by omega⟩)] at hcomm
  have hlin : iso.equiv.toFun ⟨2, by omega⟩ = fieldF5.mul ⟨2, by omega⟩ (iso.equiv.toFun ⟨1, by omega⟩) :=
    iso.equiv.map_smul ⟨2, by omega⟩ ⟨1, by omega⟩
  rw [hlin] at hcomm
  have hz : iso.equiv.toFun ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    have hmul : ∀ y : Fin 5, fieldF5.mul ⟨2, by omega⟩ y = fieldF5.mul ⟨3, by omega⟩ y →
        y = ⟨0, by omega⟩ := by
      dsimp only [fieldF5]; decide
    exact hmul (iso.equiv.toFun ⟨1, by omega⟩) hcomm
  have h0 : iso.equiv.toFun ⟨0, by omega⟩ = ⟨0, by omega⟩ := linEquiv_map_zero iso.equiv
  have h10 : (⟨1, by omega⟩ : Fin 5) = ⟨0, by omega⟩ := by
    have h := congrArg iso.equiv.invFun (hz.trans h0.symm)
    exact (iso.equiv.left_inv (⟨1, by omega⟩ : Vwt.V.Carrier)).symm.trans
      (h.trans (iso.equiv.left_inv (⟨0, by omega⟩ : Vwt.V.Carrier)))
  exact absurd h10 (by decide)

/-! ### Part 4: Family 2 — Field automorphism twists `Aut(K)` -/

private def twistLocSys_iso {K : FieldK} {n : Nat} (τ : FieldAut K)
    {L₁ L₂ : LocSys K n} (e : LocSysIso L₁ L₂) :
    LocSysIso (twistLocSys τ L₁) (twistLocSys τ L₂) where
  equiv :=
    { toFun := e.equiv.toFun
      invFun := e.equiv.invFun
      left_inv := e.equiv.left_inv
      right_inv := e.equiv.right_inv
      map_add := e.equiv.map_add
      map_smul := fun c x => e.equiv.map_smul (τ.invFun c) x }
  comm := e.comm

private theorem twistLocSys_hurwitz {K : FieldK} {n : Nat} (τ : FieldAut K)
    {i : Nat} {hi : i + 1 < n} {L L' : LocSys K n}
    (h : IsHurwitzTwist i hi L L') :
    IsHurwitzTwist i hi (twistLocSys τ L) (twistLocSys τ L') := by
  rcases h with ⟨e, he⟩
  refine ⟨{ toFun := e.toFun
            invFun := e.invFun
            left_inv := e.left_inv
            right_inv := e.right_inv
            map_add := e.map_add
            map_smul := fun c x => e.map_smul (τ.invFun c) x }, fun k x => ?_⟩
  have h1 := he k x
  dsimp only [hurwitzMono, twistLocSys] at h1 ⊢
  by_cases hc1 : k.val = i
  · rw [if_pos hc1] at h1 ⊢; exact h1
  · by_cases hc2 : k.val = i + 1
    · rw [if_neg hc1, if_pos hc2] at h1 ⊢; exact h1
    · rw [if_neg hc1, if_neg hc2] at h1 ⊢; exact h1

private theorem twistLocSys_hurwitzInv {K : FieldK} {n : Nat} (τ : FieldAut K)
    {i : Nat} {hi : i + 1 < n} {L L' : LocSys K n}
    (h : IsHurwitzTwistInv i hi L L') :
    IsHurwitzTwistInv i hi (twistLocSys τ L) (twistLocSys τ L') := by
  rcases h with ⟨e, he⟩
  refine ⟨{ toFun := e.toFun
            invFun := e.invFun
            left_inv := e.left_inv
            right_inv := e.right_inv
            map_add := e.map_add
            map_smul := fun c x => e.map_smul (τ.invFun c) x }, fun k x => ?_⟩
  have h1 := he k x
  dsimp only [hurwitzMonoInv, twistLocSys] at h1 ⊢
  by_cases hc1 : k.val = i
  · rw [if_pos hc1] at h1 ⊢; exact h1
  · by_cases hc2 : k.val = i + 1
    · rw [if_neg hc1, if_pos hc2] at h1 ⊢; exact h1
    · rw [if_neg hc1, if_neg hc2] at h1 ⊢; exact h1

private theorem twistLocSys_braid_comm {K : FieldK} {n : Nat} (τ : FieldAut K)
    (w : BraidWord n) :
    ∀ {V Vw : LocSys K n},
      BraidActionRel w V Vw →
      BraidActionRel w (twistLocSys τ V) (twistLocSys τ Vw) := by
  induction w with
  | nil =>
    intro V Vw h
    cases h with | nil e => exact BraidActionRel.nil (twistLocSys_iso τ e)
  | pos i hi w ih =>
    intro V Vw h
    cases h with | pos hw ht => exact BraidActionRel.pos (ih hw) (twistLocSys_hurwitz τ ht)
  | neg i hi w ih =>
    intro V Vw h
    cases h with | neg hw ht => exact BraidActionRel.neg (ih hw) (twistLocSys_hurwitzInv τ ht)

/-! ### Finite quadratic extension `𝔽₂₅ = 𝔽₅[√2]` for the `Aut(K)` non-triviality witness -/

private def addF25 (x y : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (fieldF5.add x.1 y.1, fieldF5.add x.2 y.2)

private def negF25 (x : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (fieldF5.neg x.1, fieldF5.neg x.2)

private def mulF25 (x y : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (fieldF5.add (fieldF5.mul x.1 y.1) (fieldF5.mul ⟨2, by omega⟩ (fieldF5.mul x.2 y.2)),
   fieldF5.add (fieldF5.mul x.1 y.2) (fieldF5.mul x.2 y.1))

private def invF25 (x : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  let norm := fieldF5.add (fieldF5.mul x.1 x.1)
    (fieldF5.neg (fieldF5.mul ⟨2, by omega⟩ (fieldF5.mul x.2 x.2)))
  let ni := fieldF5.inv norm
  (fieldF5.mul x.1 ni, fieldF5.mul (fieldF5.neg x.2) ni)

private def fieldF25 : FieldK where
  Carrier := Fin 5 × Fin 5
  zero := (⟨0, by omega⟩, ⟨0, by omega⟩)
  one := (⟨1, by omega⟩, ⟨0, by omega⟩)
  add := addF25
  neg := negF25
  mul := mulF25
  inv := invF25
  add_assoc := fun a b c => Prod.ext (fieldF5.add_assoc a.1 b.1 c.1) (fieldF5.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (fieldF5.add_comm a.1 b.1) (fieldF5.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (fieldF5.zero_add a.1) (fieldF5.zero_add a.2)
  add_left_neg := fun a => Prod.ext (fieldF5.add_left_neg a.1) (fieldF5.add_left_neg a.2)
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply Prod.ext <;> dsimp only [mulF25, fieldF5] <;> apply Fin.ext
    · have h : (a1.val * b1.val + 2 * (a2.val * b2.val)) * c1.val +
          2 * ((a1.val * b2.val + a2.val * b1.val) * c2.val) =
          a1.val * (b1.val * c1.val + 2 * (b2.val * c2.val)) +
          2 * (a2.val * (b1.val * c2.val + b2.val * c1.val)) := by
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
      have hm := congrArg (· % 5) h
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hm
    · have h : (a1.val * b1.val + 2 * (a2.val * b2.val)) * c2.val +
          (a1.val * b2.val + a2.val * b1.val) * c1.val =
          a1.val * (b1.val * c2.val + b2.val * c1.val) +
          a2.val * (b1.val * c1.val + 2 * (b2.val * c2.val)) := by
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
      have hm := congrArg (· % 5) h
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hm
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    apply Prod.ext
    · dsimp only [mulF25]; rw [fieldF5.mul_comm a1 b1, fieldF5.mul_comm a2 b2]
    · dsimp only [mulF25]; rw [fieldF5.add_comm, fieldF5.mul_comm a1 b2, fieldF5.mul_comm a2 b1]
  one_mul := fun ⟨a1, a2⟩ => by
    apply Prod.ext
    · dsimp only [mulF25, fieldF5]
      revert a1 a2; decide
    · dsimp only [mulF25, fieldF5]
      revert a1 a2; decide
  left_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply Prod.ext <;> dsimp only [mulF25, addF25, fieldF5] <;> apply Fin.ext
    · have h : a1.val * (b1.val + c1.val) + 2 * (a2.val * (b2.val + c2.val)) =
          (a1.val * b1.val + 2 * (a2.val * b2.val)) + (a1.val * c1.val + 2 * (a2.val * c2.val)) := by
        simp only [Nat.mul_add]; ac_rfl
      have hm := congrArg (· % 5) h
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hm
    · have h : a1.val * (b2.val + c2.val) + a2.val * (b1.val + c1.val) =
          (a1.val * b2.val + a2.val * b1.val) + (a1.val * c2.val + a2.val * c1.val) := by
        simp only [Nat.mul_add]; ac_rfl
      have hm := congrArg (· % 5) h
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hm
  zero_ne_one := by decide
  mul_inv_cancel := fun ⟨a, b⟩ => by
    revert a b; decide

private def conjF25 : FieldAut fieldF25 where
  toFun := fun x => (x.1, fieldF5.neg x.2)
  invFun := fun x => (x.1, fieldF5.neg x.2)
  left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp only [fieldF5]; revert b; decide)
  right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp only [fieldF5]; revert b; decide)
  map_zero := by dsimp only [fieldF25]; decide
  map_one := by dsimp only [fieldF25]; decide
  map_add := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    dsimp only [fieldF25, addF25]
    revert a1 a2 b1 b2; decide
  map_mul := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    dsimp only [fieldF25, mulF25]
    revert a1 a2 b1 b2; decide

private theorem twistLocSys_nontrivial :
    ∃ (K : FieldK) (τ : FieldAut K) (V : LocSys K 3),
      ¬ Nonempty (LocSysIso (twistLocSys τ V) V) := by
  let sq2 : Fin 5 × Fin 5 := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let sq2Inv : Fin 5 × Fin 5 := (⟨0, by omega⟩, ⟨3, by omega⟩)
  let sc : Fin 3 → Fin 5 × Fin 5 := fun k =>
    if k.val = 0 then sq2
    else if k.val = 1 then sq2Inv
    else (⟨1, by omega⟩, ⟨0, by omega⟩)
  let L : RankOneLocSys fieldF25 3 :=
    { sc := sc
      sc_ne_zero := fun k => by
        dsimp only [sc, sq2, sq2Inv, fieldF25]
        revert k; decide
      prod_eq_one := by
        dsimp only [sc, sq2, sq2Inv, fieldF25, fieldProd, List.finRange]
        decide }
  let V0 : LocSys fieldF25 3 :=
    { V := vecSelf fieldF25
      mono := fun _ => KLinEquiv.id (vecSelf fieldF25)
      prod_eq_id := fun _ => rfl }
  let V := tensorRankOneDef L V0
  refine ⟨fieldF25, conjF25, V, ?_⟩
  rintro ⟨iso⟩
  have hcomm := iso.comm ⟨0, by omega⟩ fieldF25.one
  have hlhs : ((twistLocSys conjF25 V).mono ⟨0, by omega⟩).toFun fieldF25.one = sq2 := rfl
  have hrhs : (V.mono ⟨0, by omega⟩).toFun (iso.equiv.toFun fieldF25.one) =
      fieldF25.mul sq2 (iso.equiv.toFun fieldF25.one) := rfl
  rw [hlhs, hrhs] at hcomm
  have hsmul : iso.equiv.toFun sq2 =
      fieldF25.mul (conjF25.toFun sq2) (iso.equiv.toFun fieldF25.one) := by
    have h := iso.equiv.map_smul (conjF25.toFun sq2) fieldF25.one
    have harg : (twistLocSys conjF25 V).V.smul (conjF25.toFun sq2) fieldF25.one = sq2 := by
      dsimp only [twistLocSys, twistVec, V, tensorRankOneDef, V0, vecSelf, conjF25, sq2, fieldF25]
      decide
    rw [harg] at h
    exact h
  rw [hsmul] at hcomm
  have hz : iso.equiv.toFun fieldF25.one = fieldF25.zero := by
    change mulF25 (conjF25.toFun sq2) (iso.equiv.toFun fieldF25.one) =
      mulF25 sq2 (iso.equiv.toFun fieldF25.one) at hcomm
    have hm : ∀ y1 y2 : Fin 5,
        mulF25 (conjF25.toFun sq2) (y1, y2) = mulF25 sq2 (y1, y2) →
        (y1, y2) = fieldF25.zero := by
      dsimp only [mulF25, conjF25, sq2, fieldF25]; decide
    rcases hy : iso.equiv.toFun fieldF25.one with ⟨y1, y2⟩
    rw [hy] at hcomm
    exact hm y1 y2 hcomm
  have h0 : iso.equiv.toFun fieldF25.zero = fieldF25.zero := linEquiv_map_zero iso.equiv
  have h10 : (fieldF25.one : (twistLocSys conjF25 V).V.Carrier) = fieldF25.zero := by
    have h := congrArg iso.equiv.invFun (hz.trans h0.symm)
    exact (iso.equiv.left_inv (fieldF25.one : (twistLocSys conjF25 V).V.Carrier)).symm.trans
      (h.trans (iso.equiv.left_inv (fieldF25.zero : (twistLocSys conjF25 V).V.Carrier)))
  exact absurd h10.symm fieldF25.zero_ne_one

/-! ### Part 5: Family 3 — Dettweiler–Reiter convolution `C_λ` and Katz subspaces -/

private theorem vecSum_append {K : FieldK} (V : KVec K) (l₁ l₂ : List V.Carrier) :
    vecSum V (l₁ ++ l₂) = V.add (vecSum V l₁) (vecSum V l₂) := by
  induction l₁ with
  | nil => exact (V.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, vecSum, ih, V.add_assoc]

private theorem vecSum_map_add {K : FieldK} (V : KVec K) {α : Type}
    (l : List α) (f g : α → V.Carrier) :
    vecSum V (l.map fun a => V.add (f a) (g a)) =
    V.add (vecSum V (l.map f)) (vecSum V (l.map g)) := by
  induction l with
  | nil => exact (V.zero_add V.zero).symm
  | cons a as ih =>
    simp only [List.map_cons, vecSum, ih]
    rw [V.add_assoc, ← V.add_assoc (g a), V.add_comm (g a) (vecSum V (as.map f)),
        V.add_assoc (vecSum V (as.map f)), ← V.add_assoc]

private theorem vecSum_map_smul {K : FieldK} (V : KVec K) {α : Type}
    (l : List α) (c : K.Carrier) (f : α → V.Carrier) :
    vecSum V (l.map fun a => V.smul c (f a)) =
    V.smul c (vecSum V (l.map f)) := by
  induction l with
  | nil => exact (vec_smul_zero V c).symm
  | cons a as ih =>
    simp only [List.map_cons, vecSum, ih, V.smul_add]

private theorem vecSum_map_zero {K : FieldK} (V : KVec K) {α : Type}
    (l : List α) (f : α → V.Carrier) (h : ∀ a ∈ l, f a = V.zero) :
    vecSum V (l.map f) = V.zero := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, vecSum]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb)), V.zero_add]

private theorem vecSum_map_congr {K : FieldK} (V : KVec K) {α : Type}
    (l : List α) (f g : α → V.Carrier) (h : ∀ a ∈ l, f a = g a) :
    vecSum V (l.map f) = vecSum V (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, vecSum]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem vecSum_map_linEquiv {K : FieldK} {V W : KVec K} (e : KLinEquiv V W)
    {α : Type} (l : List α) (f : α → V.Carrier) :
    e.toFun (vecSum V (l.map f)) = vecSum W (l.map fun a => e.toFun (f a)) := by
  induction l with
  | nil => exact linEquiv_map_zero e
  | cons a as ih =>
    simp only [List.map_cons, vecSum, e.map_add, ih]

private def convOffDiagSum {K : FieldK} {m : Nat} (lam : K.Carrier)
    (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier) : L.V.Carrier :=
  vecSum L.V ((List.finRange m).map fun r =>
    let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
    let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
    if r.val < k.val then L.V.smul lam diff
    else if r = k then L.V.zero
    else diff)

private theorem convStepFun_at_k {K : FieldK} {m : Nat} (lam : K.Carrier)
    (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier) :
    convStepFun lam L k v k =
    L.V.add (L.V.smul lam ((L.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun (v k)))
      (convOffDiagSum lam L k v) := by
  dsimp only [convStepFun, convOffDiagSum]
  rw [if_pos rfl]
  rcases finRange_split_idx m k.val k.isLt with ⟨pref, suff, hsp, hpref, hsuff⟩
  rw [hsp]
  have hkk : (⟨k.val, k.isLt⟩ : Fin m) = k := Fin.ext rfl
  have hlt : ¬(k.val < k.val) := Nat.lt_irrefl k.val
  simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum,
    hlt, hkk, ↓reduceIte, vec_add_zero, L.V.zero_add]
  have h1 : ∀ a b c : L.V.Carrier, L.V.add (L.V.add a b) c = L.V.add b (L.V.add a c) := fun a b c => by
    rw [L.V.add_comm a b, L.V.add_assoc]
  rw [h1]
  apply congrArg (L.V.add _)
  have hp : vecSum L.V (pref.map fun r =>
      if r.val < k.val then L.V.smul lam (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r)))
      else if r = k then L.V.smul lam ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r))
      else L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r))) =
      vecSum L.V (pref.map fun r =>
      if r.val < k.val then L.V.smul lam (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r)))
      else if r = k then L.V.zero
      else L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r))) := by
    apply vecSum_map_congr; intro r hr; rw [if_pos (hpref r hr), if_pos (hpref r hr)]
  have hs : vecSum L.V (suff.map fun r =>
      if r.val < k.val then L.V.smul lam (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r)))
      else if r = k then L.V.smul lam ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r))
      else L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r))) =
      vecSum L.V (suff.map fun r =>
      if r.val < k.val then L.V.smul lam (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r)))
      else if r = k then L.V.zero
      else L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r))) := by
    apply vecSum_map_congr; intro r hr
    have hgt := hsuff r hr
    have hnl : ¬(r.val < k.val) := by omega
    have hne : r ≠ k := fun h => by have := congrArg Fin.val h; omega
    rw [if_neg hnl, if_neg hne, if_neg hnl, if_neg hne]
  rw [hp, hs]

private theorem convOffDiagSum_eq_of_eq_ne {K : FieldK} {m : Nat} (lam : K.Carrier)
    (L : LocSys K (m + 1)) (k : Fin m) (u v : Fin m → L.V.Carrier)
    (h : ∀ r : Fin m, r ≠ k → u r = v r) :
    convOffDiagSum lam L k u = convOffDiagSum lam L k v := by
  dsimp only [convOffDiagSum]
  apply vecSum_map_congr
  intro r _
  by_cases hrk : r = k
  · subst hrk; rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · rw [h r hrk]

private def convOpEquiv {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L : LocSys K (m + 1)) (k : Fin m) :
    KLinEquiv (vecPow m L.V) (vecPow m L.V) where
  toFun := convStepFun lam L k
  invFun := fun w j =>
    if j = k then
      (L.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).invFun
        (L.V.smul (K.inv lam) (L.V.add (w k) (L.V.neg (convOffDiagSum lam L k w))))
    else w j
  left_inv := fun v => funext fun j => by
    let v' : Fin m → L.V.Carrier := v
    change (if j = k then
        (L.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).invFun
          (L.V.smul (K.inv lam) (L.V.add (convStepFun lam L k v' k) (L.V.neg (convOffDiagSum lam L k (convStepFun lam L k v')))))
      else convStepFun lam L k v' j) = v' j
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      have hoff : convOffDiagSum lam L j (convStepFun lam L j v') = convOffDiagSum lam L j v' := by
        apply convOffDiagSum_eq_of_eq_ne
        intro r hrj
        dsimp only [convStepFun]
        rw [if_neg hrj]
      rw [hoff, convStepFun_at_k, vec_add_neg_cancel_right,
          ← L.V.mul_smul, field_inv_mul_cancel K lam hlam, L.V.one_smul,
          (L.mono ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩).left_inv]
    · rw [if_neg hjk]
      dsimp only [convStepFun]
      rw [if_neg hjk]
  right_inv := fun w => funext fun j => by
    let w' : Fin m → L.V.Carrier := w
    change convStepFun lam L k (fun r =>
      if r = k then
        (L.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).invFun
          (L.V.smul (K.inv lam) (L.V.add (w' k) (L.V.neg (convOffDiagSum lam L k w'))))
      else w' r) j = w' j
    by_cases hjk : j = k
    · subst hjk
      rw [convStepFun_at_k]
      have hoff : convOffDiagSum lam L j (fun r =>
          if r = j then
            (L.mono ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩).invFun
              (L.V.smul (K.inv lam) (L.V.add (w' j) (L.V.neg (convOffDiagSum lam L j w'))))
          else w' r) = convOffDiagSum lam L j w' := by
        apply convOffDiagSum_eq_of_eq_ne
        intro r hrj
        rw [if_neg hrj]
      rw [hoff, if_pos rfl,
          (L.mono ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩).right_inv,
          ← L.V.mul_smul, K.mul_inv_cancel lam hlam, L.V.one_smul,
          L.V.add_assoc, L.V.add_left_neg, vec_add_zero]
    · dsimp only [convStepFun]
      rw [if_neg hjk, if_neg hjk]
  map_add := fun u v => funext fun j => by
    dsimp only [convStepFun, vecPow]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk, if_pos hjk, ← vecSum_map_add]
      apply vecSum_map_congr
      intro r _
      have hdiff : L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (L.V.add (u r) (v r)))
          (L.V.neg (L.V.add (u r) (v r))) =
          L.V.add (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (u r)) (L.V.neg (u r)))
            (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r))) := by
        rw [(L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).map_add, vec_neg_add]
        rw [L.V.add_assoc, ← L.V.add_assoc ((L.mono _).toFun (v r)), L.V.add_comm ((L.mono _).toFun (v r)) (L.V.neg (u r)),
            L.V.add_assoc (L.V.neg (u r)), ← L.V.add_assoc]
      by_cases hlt : r.val < k.val
      · rw [if_pos hlt, if_pos hlt, if_pos hlt, hdiff, L.V.smul_add]
      · by_cases heq : r = k
        · rw [if_neg hlt, if_pos heq, if_neg hlt, if_pos heq, if_neg hlt, if_pos heq,
              (L.mono _).map_add, L.V.smul_add]
        · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq, if_neg hlt, if_neg heq, hdiff]
    · rw [if_neg hjk, if_neg hjk, if_neg hjk]
  map_smul := fun c u => funext fun j => by
    dsimp only [convStepFun, vecPow]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk, ← vecSum_map_smul]
      apply vecSum_map_congr
      intro r _
      have hdiff : L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (L.V.smul c (u r)))
          (L.V.neg (L.V.smul c (u r))) =
          L.V.smul c (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (u r)) (L.V.neg (u r))) := by
        rw [(L.mono _).map_smul, ← vec_smul_neg, L.V.smul_add]
      by_cases hlt : r.val < k.val
      · rw [if_pos hlt, if_pos hlt, hdiff, ← L.V.mul_smul, ← L.V.mul_smul, K.mul_comm]
      · by_cases heq : r = k
        · rw [if_neg hlt, if_pos heq, if_neg hlt, if_pos heq, (L.mono _).map_smul,
              ← L.V.mul_smul, ← L.V.mul_smul, K.mul_comm]
        · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq, hdiff]
    · rw [if_neg hjk, if_neg hjk]

private def convLocSysDef {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L : LocSys K (m + 1)) : LocSys K (m + 1) where
  V := vecPow m L.V
  mono := fun k =>
    if hk : k.val < m then convOpEquiv lam hlam L ⟨k.val, hk⟩
    else (compList ((List.finRange m).map (convOpEquiv lam hlam L))).symm
  prod_eq_id := fun x => by
    rw [finRange_succ_split m, List.map_append, List.map_map, List.map_cons, List.map_nil, compList_append]
    simp only [compList, KLinEquiv.comp, KLinEquiv.id, Nat.lt_irrefl, ↓reduceDIte]
    have hcongr : ∀ y,
        (compList ((List.finRange m).map (fun r =>
          if hk : r.val < m then convOpEquiv lam hlam L ⟨r.val, hk⟩
          else (compList ((List.finRange m).map (convOpEquiv lam hlam L))).symm))).toFun y =
        (compList ((List.finRange m).map (convOpEquiv lam hlam L))).toFun y := by
      intro y
      apply compList_map_congr
      intro r _ z
      simp only [r.isLt, ↓reduceDIte]
    dsimp only [Function.comp_def]
    rw [hcongr]
    exact (compList ((List.finRange m).map (convOpEquiv lam hlam L))).right_inv x

private theorem convSubK_inv {K : FieldK} {m : Nat} (lam : K.Carrier)
    (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier)
    (hv : convSubK L v) : convSubK L (convStepFun lam L k v) := by
  intro r
  by_cases hrk : r = k
  · subst hrk
    rw [convStepFun_at_k]
    have hoff : convOffDiagSum lam L r v = L.V.zero := by
      dsimp only [convOffDiagSum]
      apply vecSum_map_zero
      intro s _
      have hs := hv s
      have hdiff : L.V.add ((L.mono ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m)⟩).toFun (v s))
          (L.V.neg (v s)) = L.V.zero := by
        rw [hs, vec_add_right_neg]
      by_cases hlt : s.val < r.val
      · rw [if_pos hlt, hdiff, vec_smul_zero]
      · by_cases heq : s = r
        · rw [if_neg hlt, if_pos heq]
        · rw [if_neg hlt, if_neg heq, hdiff]
    rw [hoff, vec_add_zero, (L.mono _).map_smul, hv r, hv r]
  · dsimp only [convStepFun]
    rw [if_neg hrk]
    exact hv r

private theorem convSubL_inv {K : FieldK} {m : Nat} (lam : K.Carrier)
    (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier)
    (hv : convSubL lam L v) : convSubL lam L (convStepFun lam L k v) := by
  rw [hv k]
  exact hv

/-! ### Explicit `B_{n-1}`-equivariance isomorphism `Φ_i` for `C_λ` -/

private def phiEquiv {K : FieldK} {m : Nat} (L : LocSys K (m + 1))
    (i : Nat) (hi : i + 1 < m) :
    KLinEquiv (vecPow m L.V) (vecPow m L.V) :=
  let fi : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin m := ⟨i + 1, hi⟩
  let Ai := L.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩
  let Ai1 := L.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩
  { toFun := fun v j =>
      if j.val = i then Ai.toFun (v fi1)
      else if j.val = i + 1 then L.V.add (v fi) (L.V.add (v fi1) (L.V.neg (Ai1.toFun (v fi1))))
      else v j
    invFun := fun w j =>
      if j.val = i then
        L.V.add (w fi1) (L.V.add (Ai1.toFun (Ai.invFun (w fi))) (L.V.neg (Ai.invFun (w fi))))
      else if j.val = i + 1 then Ai.invFun (w fi)
      else w j
    left_inv := fun v => funext fun j => by
      dsimp only
      have hne : ¬(i + 1 = i) := by omega
      by_cases h0 : j.val = i
      · simp only [h0, hne, fi, fi1, ↓reduceIte, Ai.left_inv]
        rw [L.V.add_assoc, L.V.add_assoc, ← L.V.add_assoc (L.V.neg (Ai1.toFun (v ⟨i + 1, hi⟩))),
            L.V.add_left_neg, L.V.zero_add, vec_add_right_neg, vec_add_zero]
        exact congrArg v (Fin.ext h0.symm)
      · by_cases h1 : j.val = i + 1
        · simp only [h1, hne, fi, fi1, ↓reduceIte, Ai.left_inv]
          exact congrArg v (Fin.ext h1.symm : (⟨i + 1, hi⟩ : Fin m) = j)
        · simp only [h0, h1, ↓reduceIte]
    right_inv := fun w => funext fun j => by
      dsimp only
      have hne : ¬(i + 1 = i) := by omega
      by_cases h0 : j.val = i
      · simp only [h0, hne, fi, fi1, ↓reduceIte, Ai.right_inv]
        exact congrArg w (Fin.ext h0.symm)
      · by_cases h1 : j.val = i + 1
        · simp only [h1, hne, fi, fi1, ↓reduceIte]
          rw [L.V.add_assoc, L.V.add_assoc, ← L.V.add_assoc (L.V.neg (Ai.invFun (w ⟨i, Nat.lt_of_succ_lt hi⟩))),
              L.V.add_left_neg, L.V.zero_add, vec_add_right_neg, vec_add_zero]
          exact congrArg w (Fin.ext h1.symm : (⟨i + 1, hi⟩ : Fin m) = j)
        · simp only [h0, h1, ↓reduceIte]
    map_add := fun u v => funext fun j => by
      dsimp only [vecPow]
      by_cases h0 : j.val = i
      · rw [if_pos h0, if_pos h0, if_pos h0, Ai.map_add]
      · by_cases h1 : j.val = i + 1
        · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, if_neg h0, if_pos h1,
              Ai1.map_add, vec_neg_add]
          have hr : ∀ a1 a2 b1 b2 c1 c2 : L.V.Carrier,
              L.V.add (L.V.add a1 a2) (L.V.add (L.V.add b1 b2) (L.V.add c1 c2)) =
              L.V.add (L.V.add a1 (L.V.add b1 c1)) (L.V.add a2 (L.V.add b2 c2)) := by
            intro a1 a2 b1 b2 c1 c2
            have h4 : ∀ p q r s : L.V.Carrier,
                L.V.add (L.V.add p q) (L.V.add r s) = L.V.add (L.V.add p r) (L.V.add q s) := by
              intro p q r s
              rw [L.V.add_assoc p q, ← L.V.add_assoc q r s, L.V.add_comm q r,
                  L.V.add_assoc r q s, ← L.V.add_assoc p r]
            rw [h4 b1 b2 c1 c2, h4 a1 a2 (L.V.add b1 c1) (L.V.add b2 c2)]
          exact hr _ _ _ _ _ _
        · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1, if_neg h0, if_neg h1]
    map_smul := fun c u => funext fun j => by
      dsimp only [vecPow]
      by_cases h0 : j.val = i
      · rw [if_pos h0, if_pos h0, Ai.map_smul]
      · by_cases h1 : j.val = i + 1
        · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, Ai1.map_smul,
              ← vec_smul_neg, L.V.smul_add, L.V.smul_add]
        · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1] }

private theorem phi_pair_diff {K : FieldK} {m : Nat} (L : LocSys K (m + 1))
    (i : Nat) (hi : i + 1 < m) (v : Fin m → L.V.Carrier) :
    let L' := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L
    let w := (phiEquiv L i hi).toFun v
    let fi : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
    let fi1 : Fin m := ⟨i + 1, hi⟩
    let Ai := L.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩
    let Ai1 := L.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩
    let Ai' := L'.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩
    let Ai1' := L'.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩
    L.V.add (L.V.add (Ai'.toFun (w fi)) (L.V.neg (w fi)))
            (L.V.add (Ai1'.toFun (w fi1)) (L.V.neg (w fi1))) =
    L.V.add (L.V.add (Ai.toFun (v fi)) (L.V.neg (v fi)))
            (L.V.add (Ai1.toFun (v fi1)) (L.V.neg (v fi1))) := by
  intro L' w fi fi1 Ai Ai1 Ai' Ai1'
  have hne : ¬(i + 1 = i) := by omega
  have hwi : w fi = Ai.toFun (v fi1) := by
    dsimp only [w, phiEquiv, fi]; rw [if_pos rfl]
  have hwi1 : w fi1 = L.V.add (v fi) (L.V.add (v fi1) (L.V.neg (Ai1.toFun (v fi1)))) := by
    dsimp only [w, phiEquiv, fi1]; rw [if_neg hne, if_pos rfl]
  have hAi' : Ai'.toFun (w fi) = Ai.toFun (Ai1.toFun (v fi1)) := by
    rw [hwi]
    dsimp only [Ai', L', hurwitzTwistDef, hurwitzMono]
    rw [if_pos rfl]
    dsimp only [KLinEquiv.comp, KLinEquiv.symm]
    rw [Ai.left_inv]
  have hAi1' : Ai1'.toFun (w fi1) =
      L.V.add (Ai.toFun (v fi)) (L.V.add (Ai.toFun (v fi1)) (L.V.neg (Ai.toFun (Ai1.toFun (v fi1))))) := by
    rw [hwi1]
    dsimp only [Ai1', L', hurwitzTwistDef, hurwitzMono]
    rw [if_neg hne, if_pos rfl, Ai.map_add, Ai.map_add, linEquiv_map_neg]
  rw [hAi', hAi1', hwi, hwi1, vec_neg_add, vec_neg_add, vec_neg_neg]
  have hc : ∀ p q r s t u : L.V.Carrier,
      L.V.add (L.V.add p (L.V.neg q))
        (L.V.add (L.V.add r (L.V.add q (L.V.neg p))) (L.V.add (L.V.neg s) (L.V.add (L.V.neg t) u))) =
      L.V.add (L.V.add r (L.V.neg s)) (L.V.add u (L.V.neg t)) := by
    intro p q r s t u
    have hc1 : L.V.add (L.V.add p (L.V.neg q)) (L.V.add r (L.V.add q (L.V.neg p))) = r := by
      rw [L.V.add_comm r (L.V.add q (L.V.neg p)), ← L.V.add_assoc,
          L.V.add_assoc p (L.V.neg q), vec_neg_add_cancel_left, vec_add_right_neg, L.V.zero_add]
    rw [← L.V.add_assoc, hc1, ← L.V.add_assoc, L.V.add_comm (L.V.neg t) u]
  exact hc _ _ _ _ _ _

private theorem convStepFun_self {K : FieldK} {m : Nat} (lam : K.Carrier)
    (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier) :
    convStepFun lam L k v k =
      vecSum L.V ((List.finRange m).map fun r =>
        let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
        let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
        if r.val < k.val then L.V.smul lam diff
        else if r = k then L.V.smul lam (Ar.toFun (v r))
        else diff) := by
  dsimp only [convStepFun]; rw [if_pos rfl]

private theorem phi_intertwines_affine {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L : LocSys K (m + 1)) (i : Nat) (hi : i + 1 < m) (k : Fin m) (v : Fin m → L.V.Carrier) :
    let C := convLocSysDef lam hlam L
    let L' := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L
    let C_tw := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) C
    let C' := convLocSysDef lam hlam L'
    (phiEquiv L i hi).toFun ((C_tw.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun v) =
    (C'.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun ((phiEquiv L i hi).toFun v) := by
  intro C L' C_tw C'
  let fi : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin m := ⟨i + 1, hi⟩
  let Ai := L.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩
  let Ai1 := L.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩
  have hne_i1 : ¬(i + 1 = i) := by omega
  have hne_fi : fi1 ≠ fi := fun h => hne_i1 (congrArg Fin.val h)
  have hne_fi' : fi ≠ fi1 := fun h => hne_i1 (congrArg Fin.val h).symm
  have hC'k : (C'.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun ((phiEquiv L i hi).toFun v) =
      convStepFun lam L' k ((phiEquiv L i hi).toFun v) := by
    dsimp only [C', convLocSysDef]
    rw [dif_pos k.isLt]
    rfl
  rw [hC'k]
  by_cases hki : k.val = i
  · have hsubst : ∀ u : Fin m → L.V.Carrier,
        (phiEquiv L i hi).toFun (convStepFun lam L fi (convStepFun lam L fi1 u)) =
        convStepFun lam L' fi ((phiEquiv L i hi).toFun (convStepFun lam L fi u)) := by
      intro u
      funext j
      have hGu_ne : ∀ r : Fin m, r.val ≠ i → convStepFun lam L fi u r = u r := fun r hr => by
        dsimp only [convStepFun]; rw [if_neg (fun h => hr (congrArg Fin.val h))]
      have hGu1_ne : ∀ r : Fin m, r.val ≠ i + 1 → convStepFun lam L fi1 u r = u r := fun r hr => by
        dsimp only [convStepFun]; rw [if_neg (fun h => hr (congrArg Fin.val h))]
      rcases finRange_split_adj m i hi with ⟨pref, suff, hsp, hpref, hsuff⟩
      let S_pref := vecSum L.V (pref.map fun r =>
        L.V.smul lam (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (u r)) (L.V.neg (u r))))
      let S_suff := vecSum L.V (suff.map fun r =>
        L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (u r)) (L.V.neg (u r)))
      have hGiu_i : convStepFun lam L fi u fi =
          L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi)))
            (L.V.add (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))) S_suff)) := by
        dsimp only [convStepFun]
        rw [if_pos rfl, hsp]
        simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
        have hp : vecSum L.V (pref.map fun r =>
            let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (u r)) (L.V.neg (u r))
            if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (u r)) else diff) = S_pref := by
          apply vecSum_map_congr; intro r hr; rw [if_pos (hpref r hr)]
        have hs : vecSum L.V (suff.map fun r =>
            let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (u r)) (L.V.neg (u r))
            if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (u r)) else diff) = S_suff := by
          apply vecSum_map_congr; intro r hr
          have hgt := hsuff r hr
          have h1 : ¬(r.val < i) := by omega
          have h2 : r ≠ fi := fun h => by have := congrArg Fin.val h; dsimp only [fi] at this; omega
          dsimp only [fi]; rw [if_neg h1, if_neg h2]
        have hn1 : ¬(i < i) := Nat.lt_irrefl i
        have hn2 : ¬(i + 1 < i) := by omega
        rw [hp, hs]
        dsimp only [fi, fi1, Ai, Ai1]
        rw [if_neg hn1, if_pos rfl, if_neg hn2, if_neg hne_fi, vec_add_zero, L.V.add_assoc, L.V.add_assoc]
      have hGi1u_i1 : convStepFun lam L fi1 u fi1 =
          L.V.add S_pref (L.V.add (L.V.smul lam (L.V.add (Ai.toFun (u fi)) (L.V.neg (u fi))))
            (L.V.add (L.V.smul lam (Ai1.toFun (u fi1))) S_suff)) := by
        dsimp only [convStepFun]
        rw [if_pos rfl, hsp]
        simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
        have hp : vecSum L.V (pref.map fun r =>
            let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (u r)) (L.V.neg (u r))
            if r.val < fi1.val then L.V.smul lam diff else if r = fi1 then L.V.smul lam (Ar.toFun (u r)) else diff) = S_pref := by
          apply vecSum_map_congr; intro r hr; have hlt := hpref r hr; dsimp only [fi1]; rw [if_pos (by omega)]
        have hs : vecSum L.V (suff.map fun r =>
            let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (u r)) (L.V.neg (u r))
            if r.val < fi1.val then L.V.smul lam diff else if r = fi1 then L.V.smul lam (Ar.toFun (u r)) else diff) = S_suff := by
          apply vecSum_map_congr; intro r hr
          have hgt := hsuff r hr
          have h1 : ¬(r.val < i + 1) := by omega
          have h2 : r ≠ fi1 := fun h => by have := congrArg Fin.val h; dsimp only [fi1] at this; omega
          dsimp only [fi1]; rw [if_neg h1, if_neg h2]
        have hlt1 : i < i + 1 := Nat.lt_succ_self i
        have hn2 : ¬(i + 1 < i + 1) := Nat.lt_irrefl (i + 1)
        rw [hp, hs]
        dsimp only [fi, fi1, Ai, Ai1]
        rw [if_pos hlt1, if_neg hn2, if_pos rfl, vec_add_zero, L.V.add_assoc, L.V.add_assoc]
      by_cases hj0 : j.val = i
      · have hLHS : (phiEquiv L i hi).toFun (convStepFun lam L fi (convStepFun lam L fi1 u)) j =
            Ai.toFun (convStepFun lam L fi1 u fi1) := by
          dsimp only [phiEquiv]; rw [if_pos hj0]
          have hne : convStepFun lam L fi (convStepFun lam L fi1 u) fi1 = convStepFun lam L fi1 u fi1 := by
            dsimp only [convStepFun]; rw [if_neg hne_fi]
          rw [hne]
        rw [hLHS, hGi1u_i1]
        have hjf : j = fi := Fin.ext hj0
        rw [hjf]
        let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun (convStepFun lam L fi u)
        change Ai.toFun _ = convStepFun lam L' fi w' fi
        have hR_unfold : convStepFun lam L' fi w' fi =
            vecSum L.V ((List.finRange m).map fun r =>
              let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
              let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
              if r.val < fi.val then L.V.smul lam diff
              else if r = fi then L.V.smul lam (Ar.toFun (w' r))
              else diff) := convStepFun_self lam L' fi w'
        rw [hR_unfold, hsp]
        simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
        have hpR : vecSum L.V (pref.map fun r =>
            let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
            if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (w' r)) else diff) = S_pref := by
          apply vecSum_map_congr; intro r hr
          have hlt := hpref r hr
          dsimp only [fi, L', hurwitzTwistDef, hurwitzMono, w', phiEquiv]
          rw [if_pos hlt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hGu_ne r (by omega)]
        have hsR : vecSum L.V (suff.map fun r =>
            let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
            if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (w' r)) else diff) = S_suff := by
          apply vecSum_map_congr; intro r hr
          have hgt := hsuff r hr
          have h1 : ¬(r.val < i) := by omega
          have h2 : r ≠ fi := fun h => by have := congrArg Fin.val h; dsimp only [fi] at this; omega
          dsimp only [fi, L', hurwitzTwistDef, hurwitzMono, w', phiEquiv]
          rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hGu_ne r (by omega)]
        have hn1 : ¬(i < i) := Nat.lt_irrefl i
        have hn2 : ¬(i + 1 < i) := by omega
        rw [hpR, hsR]
        change Ai.toFun _ = L.V.add (L.V.add S_pref _) S_suff
        dsimp only [fi]
        rw [if_neg hn1, if_pos rfl, if_neg hn2, if_neg hne_fi, vec_add_zero]
        have hphii : (phiEquiv L i hi).toFun (convStepFun lam L fi u) fi = Ai.toFun (u fi1) := by
          dsimp only [phiEquiv, fi]; rw [if_pos rfl, hGu_ne fi1 hne_i1]
        have hphii1 : (phiEquiv L i hi).toFun (convStepFun lam L fi u) fi1 =
            L.V.add (convStepFun lam L fi u fi) (L.V.add (u fi1) (L.V.neg (Ai1.toFun (u fi1)))) := by
          dsimp only [phiEquiv, fi1]; rw [if_neg hne_i1, if_pos rfl, hGu_ne fi1 hne_i1]
        have hterm_i : (L'.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩).toFun
            ((phiEquiv L i hi).toFun (convStepFun lam L fi u) fi) = Ai.toFun (Ai1.toFun (u fi1)) := by
          rw [hphii]
          dsimp only [L', hurwitzTwistDef, hurwitzMono]
          rw [if_pos rfl]
          dsimp only [KLinEquiv.comp, KLinEquiv.symm]
          rw [Ai.left_inv]
        have hterm_i1_mono : (L'.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩).toFun
            ((phiEquiv L i hi).toFun (convStepFun lam L fi u) fi1) =
            Ai.toFun ((phiEquiv L i hi).toFun (convStepFun lam L fi u) fi1) := by
          dsimp only [L', hurwitzTwistDef, hurwitzMono]
          rw [if_neg hne_i1, if_pos rfl]
        dsimp only [w']; rw [hterm_i, hterm_i1_mono, hphii1, hGiu_i]
        have hcancel : L.V.add (L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi)))
              (L.V.add (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))) S_suff)))
            (L.V.add (u fi1) (L.V.neg (Ai1.toFun (u fi1)))) =
            L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi))) S_suff) := by
          rw [L.V.add_assoc S_pref, L.V.add_assoc (L.V.smul lam (Ai.toFun (u fi))),
              L.V.add_assoc (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))),
              L.V.add_comm S_suff, ← L.V.add_assoc (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))),
              L.V.add_assoc (Ai1.toFun (u fi1)) (L.V.neg (u fi1)),
              vec_neg_add_cancel_left, vec_add_right_neg, L.V.zero_add]
        rw [hcancel]
        rw [Ai.map_add, Ai.map_add, Ai.map_add, Ai.map_add, Ai.map_add,
            Ai.map_smul, Ai.map_smul, Ai.map_smul, Ai.map_add, linEquiv_map_neg,
            L.V.smul_add, vec_smul_neg, vec_neg_add, vec_neg_add]
        have halg : ∀ a b x1 x2 y1 y2 z : L.V.Carrier,
            L.V.add x1 (L.V.add (L.V.add y1 (L.V.neg y2)) (L.V.add z x2)) =
            L.V.add (L.V.add a (L.V.add z (L.V.add (L.V.add x1 (L.V.add y1 x2))
              (L.V.add (L.V.neg a) (L.V.add (L.V.neg y2) (L.V.neg b)))))) b := by
          intro a b x1 x2 y1 y2 z
          have hrb : L.V.add (L.V.add a (L.V.add z (L.V.add (L.V.add x1 (L.V.add y1 x2))
                (L.V.add (L.V.neg a) (L.V.add (L.V.neg y2) (L.V.neg b)))))) b =
              L.V.add z (L.V.add (L.V.add x1 (L.V.add y1 x2)) (L.V.neg y2)) := by
            rw [L.V.add_assoc a, L.V.add_assoc z, L.V.add_assoc (L.V.add x1 (L.V.add y1 x2)),
                L.V.add_assoc (L.V.neg a), L.V.add_assoc (L.V.neg y2),
                L.V.add_left_neg, vec_add_zero]
            rw [L.V.add_comm (L.V.neg a) (L.V.neg y2), ← L.V.add_assoc (L.V.add x1 (L.V.add y1 x2)),
                ← L.V.add_assoc z, L.V.add_comm (L.V.add z _) (L.V.neg a),
                vec_add_neg_cancel_left]
          rw [hrb]
          rw [L.V.add_comm z (L.V.add (L.V.add x1 (L.V.add y1 x2)) (L.V.neg y2)),
              L.V.add_assoc x1 (L.V.add y1 x2), L.V.add_assoc x1 (L.V.add (L.V.add y1 x2) (L.V.neg y2))]
          apply congrArg (L.V.add x1)
          rw [L.V.add_assoc y1 x2 (L.V.neg y2), L.V.add_comm x2 (L.V.neg y2),
              ← L.V.add_assoc y1 (L.V.neg y2) x2, L.V.add_assoc (L.V.add y1 (L.V.neg y2)) x2 z,
              L.V.add_comm x2 z]
        exact halg _ _ _ _ _ _ _
      · by_cases hj1 : j.val = i + 1
        · have hRHS : convStepFun lam L' fi ((phiEquiv L i hi).toFun (convStepFun lam L fi u)) j =
              L.V.add (convStepFun lam L fi u fi) (L.V.add (u fi1) (L.V.neg (Ai1.toFun (u fi1)))) := by
            let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun (convStepFun lam L fi u)
            have hne_jf : j ≠ fi := fun h => hj0 (congrArg Fin.val h)
            have hstep : convStepFun lam L' fi w' j = w' j := by
              dsimp only [convStepFun]; rw [if_neg hne_jf]
            rw [hstep]
            dsimp only [w', phiEquiv]
            rw [if_neg hj0, if_pos hj1, hGu_ne fi1 hne_i1]
          rw [hRHS, hGiu_i]
          have hcancelR : L.V.add (L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi)))
                (L.V.add (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))) S_suff)))
              (L.V.add (u fi1) (L.V.neg (Ai1.toFun (u fi1)))) =
              L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi))) S_suff) := by
            rw [L.V.add_assoc S_pref, L.V.add_assoc (L.V.smul lam (Ai.toFun (u fi))),
                L.V.add_assoc (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))),
                L.V.add_comm S_suff, ← L.V.add_assoc (L.V.add (Ai1.toFun (u fi1)) (L.V.neg (u fi1))),
                L.V.add_assoc (Ai1.toFun (u fi1)) (L.V.neg (u fi1)),
                vec_neg_add_cancel_left, vec_add_right_neg, L.V.zero_add]
          rw [hcancelR]
          dsimp only [phiEquiv]
          rw [if_neg hj0, if_pos hj1]
          have hne_g : convStepFun lam L fi (convStepFun lam L fi1 u) fi1 = convStepFun lam L fi1 u fi1 := by
            dsimp only [convStepFun]; rw [if_neg hne_fi]
          rw [hne_g]
          have hGiGi1 : convStepFun lam L fi (convStepFun lam L fi1 u) fi =
              L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi)))
                (L.V.add (L.V.add (Ai1.toFun (convStepFun lam L fi1 u fi1)) (L.V.neg (convStepFun lam L fi1 u fi1))) S_suff)) := by
            let u1 : Fin m → L.V.Carrier := convStepFun lam L fi1 u
            change convStepFun lam L fi u1 fi =
              L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi)))
                (L.V.add (L.V.add (Ai1.toFun (u1 fi1)) (L.V.neg (u1 fi1))) S_suff))
            dsimp only [convStepFun]
            rw [if_pos rfl, hsp]
            simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
            have hp : vecSum L.V (pref.map fun r =>
                let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
                let diff := L.V.add (Ar.toFun (u1 r)) (L.V.neg (u1 r))
                if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (u1 r)) else diff) = S_pref := by
              apply vecSum_map_congr; intro r hr; have hlt := hpref r hr
              dsimp only [fi, u1]; rw [if_pos hlt, hGu1_ne r (by omega)]
            have hs : vecSum L.V (suff.map fun r =>
                let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
                let diff := L.V.add (Ar.toFun (u1 r)) (L.V.neg (u1 r))
                if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (u1 r)) else diff) = S_suff := by
              apply vecSum_map_congr; intro r hr; have hgt := hsuff r hr
              have h1 : ¬(r.val < i) := by omega
              have h2 : r ≠ fi := fun h => by have := congrArg Fin.val h; dsimp only [fi] at this; omega
              dsimp only [fi, u1]; rw [if_neg h1, if_neg h2, hGu1_ne r (by omega)]
            have hn1 : ¬(i < i) := Nat.lt_irrefl i
            have hn2 : ¬(i + 1 < i) := by omega
            have hne0 : u1 fi = u fi := hGu1_ne fi (by dsimp only [fi]; omega)
            rw [hp, hs]
            dsimp only [fi, fi1, Ai, Ai1]
            rw [if_neg hn1, if_pos rfl, if_neg hn2, if_neg hne_fi, vec_add_zero, L.V.add_assoc, L.V.add_assoc, hne0]
          rw [hGiGi1]
          let w1 := convStepFun lam L fi1 u fi1
          change L.V.add (L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (u fi)))
            (L.V.add (L.V.add (Ai1.toFun w1) (L.V.neg w1)) S_suff))) (L.V.add w1 (L.V.neg (Ai1.toFun w1))) = _
          rw [L.V.add_assoc S_pref, L.V.add_assoc (L.V.smul lam (Ai.toFun (u fi))),
              L.V.add_assoc (L.V.add (Ai1.toFun w1) (L.V.neg w1)),
              L.V.add_comm S_suff, ← L.V.add_assoc (L.V.add (Ai1.toFun w1) (L.V.neg w1)),
              L.V.add_assoc (Ai1.toFun w1) (L.V.neg w1),
              vec_neg_add_cancel_left, vec_add_right_neg, L.V.zero_add]
        · let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun (convStepFun lam L fi u)
          have hne_jf : j ≠ fi := fun h => hj0 (congrArg Fin.val h)
          have hL0 : (phiEquiv L i hi).toFun (convStepFun lam L fi (convStepFun lam L fi1 u)) j =
              convStepFun lam L fi (convStepFun lam L fi1 u) j := by
            dsimp only [phiEquiv]; rw [if_neg hj0, if_neg hj1]
          have hL1 : convStepFun lam L fi (convStepFun lam L fi1 u) j = convStepFun lam L fi1 u j := by
            dsimp only [convStepFun]; rw [if_neg hne_jf]
          have hL2 : convStepFun lam L fi1 u j = u j := hGu1_ne j hj1
          have hR1 : convStepFun lam L' fi w' j = w' j := by
            dsimp only [convStepFun]; rw [if_neg hne_jf]
          have hR2 : w' j = u j := by
            dsimp only [w', phiEquiv]; rw [if_neg hj0, if_neg hj1, hGu_ne j hj0]
          exact hL0.trans (hL1.trans (hL2.trans (hR1.trans hR2).symm))
    have hkf : k = fi := Fin.ext hki
    subst hkf
    dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef]
    rw [if_pos rfl, dif_pos (Nat.lt_of_succ_lt hi), dif_pos hi]
    dsimp only [KLinEquiv.comp, KLinEquiv.symm]
    have hinv := hsubst ((convOpEquiv lam hlam L fi).invFun v)
    have hright : convStepFun lam L fi ((convOpEquiv lam hlam L fi).invFun v) = v :=
      (convOpEquiv lam hlam L fi).right_inv v
    rw [hright] at hinv
    exact hinv
  · by_cases hki1 : k.val = i + 1
    · have hkf : k = fi1 := Fin.ext hki1
      subst hkf
      dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef]
      rw [if_neg hne_i1, if_pos rfl, dif_pos (Nat.lt_of_succ_lt hi)]
      dsimp only [convOpEquiv]
      funext j
      have hGv_ne : ∀ r : Fin m, r.val ≠ i → convStepFun lam L fi v r = v r := fun r hr => by
        dsimp only [convStepFun]; rw [if_neg (fun h => hr (congrArg Fin.val h))]
      by_cases hj0 : j.val = i
      · let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun v
        have hne_jf1 : j ≠ fi1 := fun h => hne_i1 ((congrArg Fin.val h).symm.trans hj0)
        have hL : (phiEquiv L i hi).toFun (convStepFun lam L fi v) j = Ai.toFun (v fi1) := by
          dsimp only [phiEquiv]; rw [if_pos hj0, hGv_ne fi1 hne_i1]
        have hR1 : convStepFun lam L' fi1 w' j = w' j := by
          dsimp only [convStepFun]; rw [if_neg hne_jf1]
        have hR2 : w' j = Ai.toFun (v fi1) := by
          dsimp only [w', phiEquiv]; rw [if_pos hj0]
        exact hL.trans (hR1.trans hR2).symm
      · by_cases hj1 : j.val = i + 1
        · have hjf : j = fi1 := Fin.ext hj1
          subst hjf
          rcases finRange_split_adj m i hi with ⟨pref, suff, hsp, hpref, hsuff⟩
          let S_pref := vecSum L.V (pref.map fun r =>
            L.V.smul lam (L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r))))
          let S_suff := vecSum L.V (suff.map fun r =>
            L.V.add ((L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r)) (L.V.neg (v r)))
          dsimp only [phiEquiv]
          rw [if_neg hne_i1, if_pos rfl, hGv_ne fi1 hne_i1]
          have hGiv_i : convStepFun lam L fi v fi =
              L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (v fi)))
                (L.V.add (L.V.add (Ai1.toFun (v fi1)) (L.V.neg (v fi1))) S_suff)) := by
            dsimp only [convStepFun]
            rw [if_pos rfl, hsp]
            simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
            have hp : vecSum L.V (pref.map fun r =>
                let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
                let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
                if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (v r)) else diff) = S_pref := by
              apply vecSum_map_congr; intro r hr; rw [if_pos (hpref r hr)]
            have hs : vecSum L.V (suff.map fun r =>
                let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
                let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
                if r.val < fi.val then L.V.smul lam diff else if r = fi then L.V.smul lam (Ar.toFun (v r)) else diff) = S_suff := by
              apply vecSum_map_congr; intro r hr; have hgt := hsuff r hr
              have h1 : ¬(r.val < i) := by omega
              have h2 : r ≠ fi := fun h => by have := congrArg Fin.val h; dsimp only [fi] at this; omega
              dsimp only [fi]; rw [if_neg h1, if_neg h2]
            have hn1 : ¬(i < i) := Nat.lt_irrefl i
            have hn2 : ¬(i + 1 < i) := by omega
            rw [hp, hs]
            dsimp only [fi, fi1, Ai, Ai1]
            rw [if_neg hn1, if_pos rfl, if_neg hn2, if_neg hne_fi, vec_add_zero, L.V.add_assoc, L.V.add_assoc]
          rw [hGiv_i]
          have hLHS : L.V.add (L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (v fi)))
                (L.V.add (L.V.add (Ai1.toFun (v fi1)) (L.V.neg (v fi1))) S_suff)))
              (L.V.add (v fi1) (L.V.neg (Ai1.toFun (v fi1)))) =
              L.V.add S_pref (L.V.add (L.V.smul lam (Ai.toFun (v fi))) S_suff) := by
            rw [L.V.add_assoc S_pref, L.V.add_assoc (L.V.smul lam (Ai.toFun (v fi))),
                L.V.add_assoc (L.V.add (Ai1.toFun (v fi1)) (L.V.neg (v fi1))),
                L.V.add_comm S_suff, ← L.V.add_assoc (L.V.add (Ai1.toFun (v fi1)) (L.V.neg (v fi1))),
                L.V.add_assoc (Ai1.toFun (v fi1)) (L.V.neg (v fi1)),
                vec_neg_add_cancel_left, vec_add_right_neg, L.V.zero_add]
          rw [hLHS]
          let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun v
          change _ = convStepFun lam L' fi1 w' fi1
          have hR_unfold : convStepFun lam L' fi1 w' fi1 =
              vecSum L.V ((List.finRange m).map fun r =>
                let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
                let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
                if r.val < fi1.val then L.V.smul lam diff
                else if r = fi1 then L.V.smul lam (Ar.toFun (w' r))
                else diff) := convStepFun_self lam L' fi1 w'
          rw [hR_unfold, hsp]
          simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
          have hpR : vecSum L.V (pref.map fun r =>
              let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
              let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
              if r.val < fi1.val then L.V.smul lam diff else if r = fi1 then L.V.smul lam (Ar.toFun (w' r)) else diff) = S_pref := by
            apply vecSum_map_congr; intro r hr; have hlt := hpref r hr
            dsimp only [fi1, L', hurwitzTwistDef, hurwitzMono, w', phiEquiv]
            rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hsR : vecSum L.V (suff.map fun r =>
              let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
              let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
              if r.val < fi1.val then L.V.smul lam diff else if r = fi1 then L.V.smul lam (Ar.toFun (w' r)) else diff) = S_suff := by
            apply vecSum_map_congr; intro r hr; have hgt := hsuff r hr
            have h1 : ¬(r.val < i + 1) := by omega
            have h2 : r ≠ fi1 := fun h => by have := congrArg Fin.val h; dsimp only [fi1] at this; omega
            dsimp only [fi1, L', hurwitzTwistDef, hurwitzMono, w', phiEquiv]
            rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hlt1 : i < i + 1 := Nat.lt_succ_self i
          have hn2 : ¬(i + 1 < i + 1) := Nat.lt_irrefl (i + 1)
          rw [hpR, hsR]
          change L.V.add S_pref _ = L.V.add (L.V.add S_pref _) S_suff
          dsimp only [fi1]
          rw [if_pos hlt1, if_neg hn2, if_pos rfl, vec_add_zero]
          have hti : (L'.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩).toFun
              ((phiEquiv L i hi).toFun v fi) = Ai.toFun (Ai1.toFun (v fi1)) := by
            dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv, fi]
            rw [if_pos rfl, if_pos rfl]
            dsimp only [KLinEquiv.comp, KLinEquiv.symm]
            rw [Ai.left_inv]
          have hpi : (phiEquiv L i hi).toFun v fi = Ai.toFun (v fi1) := by
            dsimp only [phiEquiv, fi]; rw [if_pos rfl]
          have hti1 : (L'.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩).toFun
              ((phiEquiv L i hi).toFun v fi1) =
              L.V.add (Ai.toFun (v fi)) (L.V.add (Ai.toFun (v fi1)) (L.V.neg (Ai.toFun (Ai1.toFun (v fi1))))) := by
            dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv, fi1]
            rw [if_neg hne_i1, if_pos rfl, if_neg hne_i1, if_pos rfl,
                Ai.map_add, Ai.map_add, linEquiv_map_neg]
          dsimp only [w']; rw [hti, hpi, hti1, ← L.V.smul_add, L.V.add_assoc S_pref]
          apply congrArg (L.V.add S_pref)
          rw [L.V.add_comm (L.V.add (Ai.toFun (Ai1.toFun (v fi1))) (L.V.neg (Ai.toFun (v fi1)))),
              L.V.add_assoc (Ai.toFun (v fi)), L.V.add_assoc (Ai.toFun (v fi1)),
              vec_neg_add_cancel_left, vec_add_right_neg, vec_add_zero]
        · let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun v
          have hne_jf1 : j ≠ fi1 := fun h => hj1 (congrArg Fin.val h)
          have hL : (phiEquiv L i hi).toFun (convStepFun lam L fi v) j = v j := by
            dsimp only [phiEquiv]; rw [if_neg hj0, if_neg hj1, hGv_ne j hj0]
          have hR1 : convStepFun lam L' fi1 w' j = w' j := by
            dsimp only [convStepFun]; rw [if_neg hne_jf1]
          have hR2 : w' j = v j := by
            dsimp only [w', phiEquiv]; rw [if_neg hj0, if_neg hj1]
          exact hL.trans (hR1.trans hR2).symm
    · dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef]
      rw [if_neg hki, if_neg hki1, dif_pos k.isLt]
      dsimp only [convOpEquiv]
      funext j
      let w' : Fin m → L'.V.Carrier := (phiEquiv L i hi).toFun v
      by_cases hjk : j = k
      · subst hjk
        have hji0 : j.val ≠ i := hki
        have hji1 : j.val ≠ i + 1 := hki1
        have hL0 : (phiEquiv L i hi).toFun (convStepFun lam L j v) j = convStepFun lam L j v j := by
          dsimp only [phiEquiv]; rw [if_neg hji0, if_neg hji1]
        rw [hL0]
        change convStepFun lam L j v j = convStepFun lam L' j w' j
        have hL_unfold : convStepFun lam L j v j =
            vecSum L.V ((List.finRange m).map fun r =>
              let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
              let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
              if r.val < j.val then L.V.smul lam diff
              else if r = j then L.V.smul lam (Ar.toFun (v r))
              else diff) := by
          dsimp only [convStepFun]; rw [if_pos rfl]
        have hR_unfold : convStepFun lam L' j w' j =
            vecSum L.V ((List.finRange m).map fun r =>
              let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
              let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
              if r.val < j.val then L.V.smul lam diff
              else if r = j then L.V.smul lam (Ar.toFun (w' r))
              else diff) := convStepFun_self lam L' j w'
        rw [hL_unfold, hR_unfold]
        rcases finRange_split_adj m i hi with ⟨pref, suff, hsp, hpref, hsuff⟩
        rw [hsp]
        simp only [List.map_append, List.map_cons, List.map_nil, vecSum_append, vecSum]
        have htriv : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 →
            w' r = v r ∧ (L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r) =
              (L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (v r) := by
          intro r hr0 hr1
          constructor
          · dsimp only [w', phiEquiv]; rw [if_neg hr0, if_neg hr1]
          · dsimp only [L', hurwitzTwistDef, hurwitzMono]; rw [if_neg hr0, if_neg hr1]
        have hp : vecSum L.V (pref.map fun r =>
            let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
            if r.val < j.val then L.V.smul lam diff else if r = j then L.V.smul lam (Ar.toFun (v r)) else diff) =
          vecSum L.V (pref.map fun r =>
            let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
            if r.val < j.val then L.V.smul lam diff else if r = j then L.V.smul lam (Ar.toFun (w' r)) else diff) := by
          apply vecSum_map_congr; intro r hr
          have hlt := hpref r hr
          rcases htriv r (by omega) (by omega) with ⟨hw_eq, hm_eq⟩
          dsimp only; rw [hw_eq, hm_eq]
        have hs : vecSum L.V (suff.map fun r =>
            let Ar := L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (v r)) (L.V.neg (v r))
            if r.val < j.val then L.V.smul lam diff else if r = j then L.V.smul lam (Ar.toFun (v r)) else diff) =
          vecSum L.V (suff.map fun r =>
            let Ar := L'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩
            let diff := L.V.add (Ar.toFun (w' r)) (L.V.neg (w' r))
            if r.val < j.val then L.V.smul lam diff else if r = j then L.V.smul lam (Ar.toFun (w' r)) else diff) := by
          apply vecSum_map_congr; intro r hr
          have hgt := hsuff r hr
          rcases htriv r (by omega) (by omega) with ⟨hw_eq, hm_eq⟩
          dsimp only; rw [hw_eq, hm_eq]
        rw [hp, hs, vec_add_zero, vec_add_zero]
        have hpair : L.V.add (L.V.add ((L'.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩).toFun (w' fi)) (L.V.neg (w' fi)))
              (L.V.add ((L'.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩).toFun (w' fi1)) (L.V.neg (w' fi1))) =
            L.V.add (L.V.add ((L.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩).toFun (v fi)) (L.V.neg (v fi)))
              (L.V.add ((L.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩).toFun (v fi1)) (L.V.neg (v fi1))) :=
          phi_pair_diff L i hi v
        by_cases hlt : i + 1 < j.val
        · rw [if_pos (by omega), if_pos hlt, if_pos (by omega), if_pos hlt,
              ← L.V.smul_add, ← L.V.smul_add, hpair]
        · have hgt : j.val < i := by omega
          have hn1 : ¬(i < j.val) := by omega
          have hn2 : ¬(i + 1 < j.val) := by omega
          have hn3 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) ≠ j := fun h => hji0 (congrArg Fin.val h).symm
          have hn4 : (⟨i + 1, hi⟩ : Fin m) ≠ j := fun h => hji1 (congrArg Fin.val h).symm
          rw [if_neg hn1, if_neg hn3, if_neg hn2, if_neg hn4,
              if_neg hn1, if_neg hn3, if_neg hn2, if_neg hn4, hpair]
      · have hR1 : convStepFun lam L' k w' j = w' j := by
          dsimp only [convStepFun]; rw [if_neg hjk]
        rw [hR1]
        have hne_i : fi ≠ k := fun h => hki (congrArg Fin.val h).symm
        have hne_i1' : fi1 ≠ k := fun h => hki1 (congrArg Fin.val h).symm
        have hG_ne : ∀ r : Fin m, r ≠ k → convStepFun lam L k v r = v r := fun r hr => by
          dsimp only [convStepFun]; rw [if_neg hr]
        dsimp only [w', phiEquiv]
        by_cases hj0 : j.val = i
        · rw [if_pos hj0, if_pos hj0, hG_ne fi1 hne_i1']
        · by_cases hj1 : j.val = i + 1
          · rw [if_neg hj0, if_pos hj1, if_neg hj0, if_pos hj1, hG_ne fi hne_i, hG_ne fi1 hne_i1']
          · rw [if_neg hj0, if_neg hj1, if_neg hj0, if_neg hj1, hG_ne j hjk]

private def phi_intertwines_all {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L : LocSys K (m + 1)) (i : Nat) (hi : i + 1 < m) :
    LocSysIso
      (hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) (convLocSysDef lam hlam L))
      (convLocSysDef lam hlam (hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L)) where
  equiv := phiEquiv L i hi
  comm := fun k v => by
    let C := convLocSysDef lam hlam L
    let L' := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L
    let C_tw := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) C
    let C' := convLocSysDef lam hlam L'
    by_cases hkm : k.val < m
    · exact phi_intertwines_affine lam hlam L i hi ⟨k.val, hkm⟩ v
    · have hkm_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change k.val = m; have := k.isLt; omega)
      subst hkm_eq
      let v' : (vecPow m L.V).Carrier := v
      have hprod : ∀ (l : List (Fin m)) (x : C_tw.V.Carrier),
          (phiEquiv L i hi).toFun
            ((compList (l.map fun r => C_tw.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).toFun x) =
          (compList (l.map fun r => C'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).toFun
            ((phiEquiv L i hi).toFun x) := by
        intro l
        induction l with
        | nil => intro x; rfl
        | cons r rs ih =>
          intro x
          simp only [List.map_cons, compList, KLinEquiv.comp]
          exact (phi_intertwines_affine lam hlam L i hi r _).trans
            (congrArg (C'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun (ih x))
      have h1 := congrArg (phiEquiv L i hi).toFun (C_tw.prod_eq_id v')
      rw [finRange_succ_split m, List.map_append, List.map_map, List.map_cons, List.map_nil, compList_append] at h1
      simp only [compList, KLinEquiv.comp, KLinEquiv.id, Function.comp_def] at h1
      rw [hprod (List.finRange m)] at h1
      let w' : C'.V.Carrier := (phiEquiv L i hi).toFun v'
      have h2 := C'.prod_eq_id w'
      rw [finRange_succ_split m, List.map_append, List.map_map, List.map_cons, List.map_nil, compList_append] at h2
      simp only [compList, KLinEquiv.comp, KLinEquiv.id, Function.comp_def] at h2
      let P := compList ((List.finRange m).map fun r =>
        C'.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)
      have h3 := congrArg P.invFun (h1.trans h2.symm)
      exact (P.left_inv ((phiEquiv L i hi).toFun ((C_tw.mono ⟨m, Nat.lt_succ_self m⟩).toFun v'))).symm.trans
        (h3.trans (P.left_inv ((C'.mono ⟨m, Nat.lt_succ_self m⟩).toFun w')))

private theorem phi_preserves_K {K : FieldK} {m : Nat} (L : LocSys K (m + 1))
    (i : Nat) (hi : i + 1 < m) (v : Fin m → L.V.Carrier) :
    convSubK L v ↔
    convSubK (hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L)
      ((phiEquiv L i hi).toFun v) := by
  let L' := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L
  let fi : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin m := ⟨i + 1, hi⟩
  let Ai := L.mono ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hi) (Nat.lt_succ_self m)⟩
  let Ai1 := L.mono ⟨i + 1, Nat.lt_trans hi (Nat.lt_succ_self m)⟩
  have hne : ¬(i + 1 = i) := by omega
  constructor
  · intro hv r
    by_cases h0 : r.val = i
    · dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv]
      rw [if_pos h0, if_pos h0]
      dsimp only [KLinEquiv.comp, KLinEquiv.symm]
      rw [Ai.left_inv, hv fi1]
    · by_cases h1 : r.val = i + 1
      · dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv]
        rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, hv fi1, vec_add_right_neg, vec_add_zero]
        exact hv fi
      · dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv]
        rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
        exact hv r
  · intro hw r
    have hwi : Ai.toFun (Ai1.toFun (v fi1)) = Ai.toFun (v fi1) := by
      have h := hw fi
      dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv, fi] at h
      rw [if_pos rfl, if_pos rfl] at h
      dsimp only [KLinEquiv.comp, KLinEquiv.symm] at h
      rw [Ai.left_inv] at h
      exact h
    have hv1 : Ai1.toFun (v fi1) = v fi1 := by
      have h := congrArg Ai.invFun hwi
      rw [Ai.left_inv, Ai.left_inv] at h
      exact h
    by_cases h0 : r.val = i
    · have hr : r = fi := Fin.ext h0
      subst hr
      have h := hw fi1
      dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv, fi1] at h
      rw [if_neg hne, if_pos rfl, if_neg hne, if_pos rfl, hv1,
          vec_add_right_neg, vec_add_zero] at h
      exact h
    · by_cases h1 : r.val = i + 1
      · have hr : r = fi1 := Fin.ext h1
        subst hr
        exact hv1
      · have h := hw r
        dsimp only [L', hurwitzTwistDef, hurwitzMono, phiEquiv] at h
        rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1] at h
        exact h

private theorem phi_preserves_L {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L : LocSys K (m + 1)) (i : Nat) (hi : i + 1 < m) (v : Fin m → L.V.Carrier) :
    convSubL lam L v ↔
    convSubL lam (hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L)
      ((phiEquiv L i hi).toFun v) := by
  let C := convLocSysDef lam hlam L
  let L' := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L
  let C_tw := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) C
  let fi : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin m := ⟨i + 1, hi⟩
  have hne : ¬(i + 1 = i) := by omega
  have htw_iff : (∀ k : Fin m, convStepFun lam L k v = v) ↔
      (∀ k : Fin m, (C_tw.mono ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩).toFun v = v) := by
    constructor
    · intro hv k
      dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef]
      by_cases h0 : k.val = i
      · rw [if_pos h0, dif_pos (Nat.lt_of_succ_lt hi), dif_pos hi]
        dsimp only [KLinEquiv.comp, KLinEquiv.symm]
        have hinv : (convOpEquiv lam hlam L fi).invFun v = v := by
          have h := congrArg (convOpEquiv lam hlam L fi).invFun (hv fi)
          exact h.symm.trans ((convOpEquiv lam hlam L fi).left_inv v)
        dsimp only [convOpEquiv] at hinv ⊢
        rw [hinv, hv fi1, hv fi]
      · by_cases h1 : k.val = i + 1
        · rw [if_neg h0, if_pos h1, dif_pos (Nat.lt_of_succ_lt hi)]
          exact hv fi
        · rw [if_neg h0, if_neg h1, dif_pos k.isLt]
          exact hv k
    · intro htw k
      have hGi : convStepFun lam L fi v = v := by
        have h := htw fi1
        dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef, fi1] at h
        rw [if_neg hne, if_pos rfl, dif_pos (Nat.lt_of_succ_lt hi)] at h
        exact h
      by_cases h0 : k.val = i
      · have hk : k = fi := Fin.ext h0; subst hk; exact hGi
      · by_cases h1 : k.val = i + 1
        · have hk : k = fi1 := Fin.ext h1; subst hk
          have h := htw fi
          dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef, fi] at h
          rw [if_pos rfl, dif_pos (Nat.lt_of_succ_lt hi), dif_pos hi] at h
          dsimp only [KLinEquiv.comp, KLinEquiv.symm] at h
          have hinv : (convOpEquiv lam hlam L fi).invFun v = v := by
            have h' := congrArg (convOpEquiv lam hlam L fi).invFun hGi
            exact h'.symm.trans ((convOpEquiv lam hlam L fi).left_inv v)
          rw [hinv] at h
          have h2 := congrArg (convOpEquiv lam hlam L fi).invFun h
          rw [(convOpEquiv lam hlam L fi).left_inv, hinv] at h2
          exact h2
        · have h := htw k
          dsimp only [C_tw, hurwitzTwistDef, hurwitzMono, C, convLocSysDef] at h
          rw [if_neg h0, if_neg h1, dif_pos k.isLt] at h
          exact h
  dsimp only [convSubL]
  rw [htw_iff]
  constructor
  · intro htw k
    have hint := phi_intertwines_affine lam hlam L i hi k v
    dsimp only [convLocSysDef] at hint
    rw [dif_pos k.isLt] at hint
    exact hint.symm.trans (congrArg (phiEquiv L i hi).toFun (htw k))
  · intro hw k
    have hint := phi_intertwines_affine lam hlam L i hi k v
    dsimp only [convLocSysDef] at hint
    rw [dif_pos k.isLt] at hint
    have h := congrArg (phiEquiv L i hi).invFun (hint.trans (hw k))
    exact ((phiEquiv L i hi).left_inv _).symm.trans (h.trans ((phiEquiv L i hi).left_inv v))

private theorem conv_iso_of_isConv {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    {L C : LocSys K (m + 1)} (hC : IsConvLocSys lam L C) :
    Nonempty (LocSysIso (convLocSysDef lam hlam L) C) := by
  rcases hC with ⟨e, he⟩
  refine ⟨⟨e, fun k v => ?_⟩⟩
  by_cases hkm : k.val < m
  · dsimp only [convLocSysDef]
    rw [dif_pos hkm]
    exact he ⟨k.val, hkm⟩ v
  · have hkm_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change k.val = m; have := k.isLt; omega)
    subst hkm_eq
    have hprod : ∀ (l : List (Fin m)) (x : (convLocSysDef lam hlam L).V.Carrier),
        e.toFun ((compList (l.map fun r => (convLocSysDef lam hlam L).mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).toFun x) =
        (compList (l.map fun r => C.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).toFun (e.toFun x) := by
      intro l
      induction l with
      | nil => intro x; rfl
      | cons r rs ih =>
        intro x
        simp only [List.map_cons, compList, KLinEquiv.comp]
        have hstep : e.toFun (((convLocSysDef lam hlam L).mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun
            ((compList (rs.map fun r => (convLocSysDef lam hlam L).mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).toFun x)) =
            (C.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun
            (e.toFun ((compList (rs.map fun r => (convLocSysDef lam hlam L).mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).toFun x)) := by
          dsimp only [convLocSysDef]
          rw [dif_pos r.isLt]
          exact he r _
        exact hstep.trans (congrArg (C.mono _).toFun (ih x))
    have h1 := congrArg e.toFun ((convLocSysDef lam hlam L).prod_eq_id v)
    rw [finRange_succ_split m, List.map_append, List.map_map, List.map_cons, List.map_nil, compList_append] at h1
    simp only [compList, KLinEquiv.comp, KLinEquiv.id, Function.comp_def] at h1
    rw [hprod (List.finRange m)] at h1
    have h2 := C.prod_eq_id (e.toFun v)
    rw [finRange_succ_split m, List.map_append, List.map_map, List.map_cons, List.map_nil, compList_append] at h2
    simp only [compList, KLinEquiv.comp, KLinEquiv.id, Function.comp_def] at h2
    have h3 := congrArg (compList ((List.finRange m).map fun r =>
      C.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)).invFun (h1.trans h2.symm)
    rw [(compList _).left_inv, (compList _).left_inv] at h3
    exact h3

private def vecPowIso {K : FieldK} {m : Nat} {V W : KVec K} (e : KLinEquiv V W) :
    KLinEquiv (vecPow m V) (vecPow m W) where
  toFun := fun u k => e.toFun (u k)
  invFun := fun w k => e.invFun (w k)
  left_inv := fun u => funext fun k => e.left_inv (u k)
  right_inv := fun w => funext fun k => e.right_inv (w k)
  map_add := fun u v => funext fun k => e.map_add (u k) (v k)
  map_smul := fun c u => funext fun k => e.map_smul c (u k)

private theorem conv_iso_transport {K : FieldK} {m : Nat} (lam : K.Carrier) (hlam : lam ≠ K.zero)
    {L₁ L₂ : LocSys K (m + 1)} (e : LocSysIso L₁ L₂) :
    Nonempty (LocSysIso (convLocSysDef lam hlam L₁) (convLocSysDef lam hlam L₂)) := by
  have hIs : IsConvLocSys lam L₁ (convLocSysDef lam hlam L₂) := by
    refine ⟨vecPowIso e.equiv, fun k v => funext fun j => ?_⟩
    dsimp only [convLocSysDef]
    rw [dif_pos k.isLt]
    dsimp only [vecPowIso, convOpEquiv, convStepFun]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk, vecSum_map_linEquiv e.equiv]
      apply vecSum_map_congr
      intro r _
      by_cases hlt : r.val < k.val
      · rw [if_pos hlt, if_pos hlt, e.equiv.map_smul, e.equiv.map_add,
            linEquiv_map_neg, e.comm]
      · by_cases heq : r = k
        · rw [if_neg hlt, if_pos heq, if_neg hlt, if_pos heq, e.equiv.map_smul, e.comm]
        · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq, e.equiv.map_add,
              linEquiv_map_neg, e.comm]
    · rw [if_neg hjk, if_neg hjk]
  exact conv_iso_of_isConv lam hlam hIs

private theorem conv_braid_equivariant {K : FieldK} {m i : Nat} (hi : i + 1 < m)
    (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L L' C C_tw C' : LocSys K (m + 1))
    (hL' : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) L L')
    (hC : IsConvLocSys lam L C)
    (hCtw : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) C C_tw)
    (hC' : IsConvLocSys lam L' C') :
    Nonempty (LocSysIso C_tw C') ∧
    ∃ Φ : KLinEquiv (vecPow m L.V) (vecPow m L'.V),
      (∀ v, convSubK L v ↔ convSubK L' (Φ.toFun v)) ∧
      (∀ v, convSubL lam L v ↔ convSubL lam L' (Φ.toFun v)) := by
  let L_def := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) L
  let C_def := convLocSysDef lam hlam L
  let C_tw_def := hurwitzTwistDef i (Nat.lt_trans hi (Nat.lt_succ_self m)) C_def
  let C'_def := convLocSysDef lam hlam L_def
  rcases hL' with ⟨eLeq, heLeq⟩
  let eL : LocSysIso L_def L' := ⟨eLeq, heLeq⟩
  rcases conv_iso_of_isConv lam hlam hC with ⟨eC⟩
  rcases hurwitz_iso_transport eC
    (⟨KLinEquiv.id _, fun _ _ => rfl⟩ : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) C_def C_tw_def)
    hCtw with ⟨eCtw'⟩
  let eCtw : LocSysIso C_tw C_tw_def := locSysIso_symm eCtw'
  let ePhi : LocSysIso C_tw_def C'_def := phi_intertwines_all lam hlam L i hi
  rcases conv_iso_transport lam hlam eL with ⟨eC'1⟩
  rcases conv_iso_of_isConv lam hlam hC' with ⟨eC'2⟩
  refine ⟨⟨locSysIso_trans (locSysIso_trans (locSysIso_trans eCtw ePhi) eC'1) eC'2⟩, ?_⟩
  refine ⟨(vecPowIso eL.equiv).comp (phiEquiv L i hi), ?_, ?_⟩
  · intro v
    rw [phi_preserves_K L i hi v]
    constructor
    · intro h r
      dsimp only [KLinEquiv.comp, vecPowIso]
      rw [← eL.comm, h r]
    · intro h r
      have hr := h r
      dsimp only [KLinEquiv.comp, vecPowIso] at hr
      rw [← eL.comm] at hr
      have hr' := congrArg eL.equiv.invFun hr
      rw [eL.equiv.left_inv, eL.equiv.left_inv] at hr'
      exact hr'
  · intro v
    rw [phi_preserves_L lam hlam L i hi v]
    have hcomm_step : ∀ (k : Fin m) (u : Fin m → L_def.V.Carrier),
        (vecPowIso eL.equiv).toFun (convStepFun lam L_def k u) =
        convStepFun lam L' k ((vecPowIso eL.equiv).toFun u) := by
      intro k u
      funext j
      dsimp only [vecPowIso, convStepFun]
      by_cases hjk : j = k
      · rw [if_pos hjk, if_pos hjk, vecSum_map_linEquiv eL.equiv]
        apply vecSum_map_congr
        intro r _
        by_cases hlt : r.val < k.val
        · rw [if_pos hlt, if_pos hlt, eL.equiv.map_smul, eL.equiv.map_add, linEquiv_map_neg, eL.comm]
        · by_cases heq : r = k
          · rw [if_neg hlt, if_pos heq, if_neg hlt, if_pos heq, eL.equiv.map_smul, eL.comm]
          · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq, eL.equiv.map_add, linEquiv_map_neg, eL.comm]
      · rw [if_neg hjk, if_neg hjk]
    constructor
    · intro h k
      exact (hcomm_step k ((phiEquiv L i hi).toFun v)).symm.trans
        (congrArg (vecPowIso eL.equiv).toFun (h k))
    · intro h k
      have hk := (hcomm_step k ((phiEquiv L i hi).toFun v)).trans (h k)
      have hk' := congrArg (vecPowIso eL.equiv).invFun hk
      exact ((vecPowIso eL.equiv).left_inv _).symm.trans
        (hk'.trans ((vecPowIso eL.equiv).left_inv ((phiEquiv L i hi).toFun v)))

theorem OMA.solution : type_of% @OMA.S_mo_446416.main :=
  ⟨fun _ _ i hi => ⟨pureGen_isPure i hi, hurwitz_exists_and_inv i hi, hurwitzInv_exists_and_inv i hi⟩,
   fun _ _ _ _ hi hj hfar L L₁ L₂ L₁₂ L₂₁ h1 h12 h2 h21 =>
     hurwitz_far_comm hi hj hfar L L₁ L₂ L₁₂ L₂₁ h1 h12 h2 h21,
   fun _ _ _ hi hi1 L A₁ A₂ A₃ B₁ B₂ B₃ ha1 ha2 ha3 hb1 hb2 hb3 =>
     hurwitz_braid_rel hi hi1 L A₁ A₂ A₃ B₁ B₂ B₃ ha1 ha2 ha3 hb1 hb2 hb3,
   fun _ _ L V => tensorRankOne_exists L V,
   fun _ _ L w hp V Vw Vt Vtw Vwt hVw hVwt hVt hVtw =>
     tensorRankOne_pure_comm L w hp V Vw Vt Vtw Vwt hVw hVwt hVt hVtw,
   tensorRankOne_nonpure_sep,
   fun _ _ τ w _ _ h => twistLocSys_braid_comm τ w h,
   twistLocSys_nontrivial,
   fun _ _ lam hlam L =>
     ⟨⟨convLocSysDef lam hlam L, ⟨KLinEquiv.id _, fun k v => by
         dsimp only [KLinEquiv.id, convLocSysDef]
         rw [dif_pos k.isLt]
         rfl⟩⟩,
      fun k v hv => convSubK_inv lam L k v hv,
      fun k v hv => convSubL_inv lam L k v hv⟩,
   fun _ _ _ hi lam hlam L L' C C_tw C' hL' hC hCtw hC' =>
     conv_braid_equivariant hi lam hlam L L' C C_tw C' hL' hC hCtw hC'⟩
