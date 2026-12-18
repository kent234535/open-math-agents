import OMAStatements.S_mo_302322

/-!
# Proof of `mo-302322`: Deducing Bernstein-Zelevinsky from Langlands Classification

Constructive, choice-free (`[propext, Quot.sound]`) proof of all five parts of
`OMA.S_mo_302322.main`.
-/

open OMA.S_mo_302322

private theorem listSumNat_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    listSumNat f l₁ = listSumNat f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSumNat, ih]
  | swap x y l => simp only [listSumNat]; omega
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

private theorem listMap_perm {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    Perm (l₁.map f) (l₂.map f) := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons (f x) ih
  | swap x y l => exact Perm.swap (f x) (f y) (l.map f)
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂

private theorem listAppend_perm_right {α : Type} (l : List α) {r₁ r₂ : List α} (h : Perm r₁ r₂) :
    Perm (l ++ r₁) (l ++ r₂) := by
  induction l with
  | nil => exact h
  | cons x _ ih => exact Perm.cons x ih

private theorem perm_refl {α : Type} (l : List α) : Perm l l := by
  induction l with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih

private theorem perm_mem {α : Type} {l₁ l₂ : List α} (h : Perm l₁ l₂) {x : α} :
    x ∈ l₁ ↔ x ∈ l₂ := by
  induction h with
  | nil => exact Iff.rfl
  | cons y _ ih =>
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hx')
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mpr hx')
  | swap y z l =>
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem y List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y (List.mem_cons_of_mem z hx'')
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem z List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z (List.mem_cons_of_mem y hx'')
  | trans _ _ ih₁ ih₂ => exact Iff.trans ih₁ ih₂

private theorem perm_middle {α : Type} (x : α) (l₁ l₂ : List α) :
    Perm (l₁ ++ x :: l₂) (x :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact perm_refl (x :: l₂)
  | cons y ys ih =>
      exact Perm.trans (Perm.cons y ih) (Perm.swap x y (ys ++ l₂))

private theorem perm_filter {α : Type} (p : α → Bool) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    Perm (l₁.filter p) (l₂.filter p) := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih =>
      simp only [List.filter]
      cases p x
      · exact ih
      · exact Perm.cons x ih
  | swap x y l =>
      simp only [List.filter]
      cases p y <;> cases p x
      · exact perm_refl _
      · exact perm_refl _
      · exact perm_refl _
      · exact Perm.swap x y _
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂

private theorem perm_filter_partition {α : Type} (p : α → Bool) (l : List α) :
    Perm (l.filter p ++ l.filter (fun x => !p x)) l := by
  induction l with
  | nil => exact Perm.nil
  | cons x xs ih =>
      simp only [List.filter]
      cases hx : p x
      · simp only [Bool.not_false]
        exact Perm.trans (perm_middle x _ _) (Perm.cons x ih)
      · simp only [Bool.not_true]
        exact Perm.cons x ih

private theorem listSumNat_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    listSumNat f (l₁ ++ l₂) = listSumNat f l₁ + listSumNat f l₂ := by
  induction l₁ with
  | nil => simp [listSumNat]
  | cons x xs ih =>
      simp only [List.cons_append, listSumNat, ih]
      omega

private theorem listSumNat_map {α β : Type} (f : β → Nat) (g : α → β) (l : List α) :
    listSumNat f (l.map g) = listSumNat (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSumNat, ih]

private theorem mset_sumNat_append {α : Type} (f : α → Nat) (m₁ m₂ : MSet α) :
    MSet.sumNat f (MSet.append m₁ m₂) = MSet.sumNat f m₁ + MSet.sumNat f m₂ := by
  induction m₁ using Quot.ind with
  | _ l₁ =>
    induction m₂ using Quot.ind with
    | _ l₂ => exact listSumNat_append f l₁ l₂

private theorem mset_sumNat_concat {α : Type} (f : α → Nat) (ms : List (MSet α)) :
    MSet.sumNat f (MSet.concat ms) = listSumNat (MSet.sumNat f) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [MSet.concat, listSumNat, mset_sumNat_append, ih]

private theorem mset_sumNat_map {α β : Type} (f : β → Nat) (g : α → β) (m : MSet α) :
    MSet.sumNat f (MSet.map g m) = MSet.sumNat (fun x => f (g x)) m := by
  induction m using Quot.ind with
  | _ l => exact listSumNat_map f g l

private theorem mset_map_append {α β : Type} (f : α → β) (m₁ m₂ : MSet α) :
    MSet.map f (MSet.append m₁ m₂) = MSet.append (MSet.map f m₁) (MSet.map f m₂) := by
  induction m₁ using Quot.ind with
  | _ l₁ =>
    induction m₂ using Quot.ind with
    | _ l₂ =>
      change MSet.ofList ((l₁ ++ l₂).map f) = MSet.ofList (l₁.map f ++ l₂.map f)
      rw [List.map_append]

private theorem mset_map_concat {α β : Type} (f : α → β) (ms : List (MSet α)) :
    MSet.map f (MSet.concat ms) = MSet.concat (ms.map (MSet.map f)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [MSet.concat, List.map_cons, mset_map_append, ih]

private theorem mset_map_map {α β γ : Type} (f : β → γ) (g : α → β) (m : MSet α) :
    MSet.map f (MSet.map g m) = MSet.map (fun x => f (g x)) m := by
  induction m using Quot.ind with
  | _ l =>
      change MSet.ofList ((l.map g).map f) = MSet.ofList (l.map (fun x => f (g x)))
      rw [List.map_map]
      rfl

private theorem listSumExp_append {α E : Type} (S : ExpSpec E) (f : α → E) (l₁ l₂ : List α) :
    listSumExp S f (l₁ ++ l₂) = S.add (listSumExp S f l₁) (listSumExp S f l₂) := by
  induction l₁ with
  | nil => simp [listSumExp, S.zero_add]
  | cons x xs ih =>
      simp only [List.cons_append, listSumExp, ih, S.add_assoc]

private theorem listSumExp_map {α β E : Type} (S : ExpSpec E) (f : β → E) (g : α → β) (l : List α) :
    listSumExp S f (l.map g) = listSumExp S (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSumExp, ih]

private theorem exp_scaleNat_add {E : Type} (S : ExpSpec E) (m n : Nat) (x : E) :
    S.scaleNat (m + n) x = S.add (S.scaleNat m x) (S.scaleNat n x) := by
  induction m with
  | zero => simp [ExpSpec.scaleNat, S.zero_add]
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [ExpSpec.scaleNat, ih, S.add_assoc]

private theorem listSumExp_const_scale {α E : Type} (S : ExpSpec E) (g : α → Nat) (a : E)
    (l : List α) :
    listSumExp S (fun x => S.scaleNat (g x) a) l = S.scaleNat (listSumNat g l) a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [listSumExp, listSumNat, ih, exp_scaleNat_add]

private theorem mset_sumExp_append {α E : Type} (S : ExpSpec E) (f : α → E) (m₁ m₂ : MSet α) :
    MSet.sumExp S f (MSet.append m₁ m₂) =
      S.add (MSet.sumExp S f m₁) (MSet.sumExp S f m₂) := by
  induction m₁ using Quot.ind with
  | _ l₁ =>
    induction m₂ using Quot.ind with
    | _ l₂ => exact listSumExp_append S f l₁ l₂

private theorem mset_sumExp_concat {α E : Type} (S : ExpSpec E) (f : α → E) (ms : List (MSet α)) :
    MSet.sumExp S f (MSet.concat ms) = listSumExp S (MSet.sumExp S f) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [MSet.concat, listSumExp, mset_sumExp_append, ih]

private theorem mset_sumExp_map {α β E : Type} (S : ExpSpec E) (f : β → E) (g : α → β)
    (m : MSet α) :
    MSet.sumExp S f (MSet.map g m) = MSet.sumExp S (fun x => f (g x)) m := by
  induction m using Quot.ind with
  | _ l => exact listSumExp_map S f g l

private theorem mset_sumExp_const_scale {α E : Type} (S : ExpSpec E) (g : α → Nat) (a : E)
    (m : MSet α) :
    MSet.sumExp S (fun x => S.scaleNat (g x) a) m = S.scaleNat (MSet.sumNat g m) a := by
  induction m using Quot.ind with
  | _ l => exact listSumExp_const_scale S g a l

private theorem mset_concat_ofList {α : Type} (ls : List (List α)) :
    MSet.concat (ls.map MSet.ofList) = MSet.ofList ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, MSet.concat, List.flatten_cons, ih]
      rfl

/-! ### Part 1: Endpoint ↔ Centered-Shift Bijection -/

private theorem exp_add_neg_cancel {E : Type} (S : ExpSpec E) (a b : E) :
    S.add (S.add a b) (S.neg b) = a := by
  rw [S.add_assoc, S.add_neg, S.add_zero]

private theorem exp_add_neg_cancel' {E : Type} (S : ExpSpec E) (a b : E) :
    S.add (S.add a (S.neg b)) b = a := by
  rw [S.add_assoc, S.add_comm (S.neg b) b, S.add_neg, S.add_zero]

private theorem part1_endpoint_roundtrip {C E : Type} (S : ExpSpec E) (s : EndpointSeg C E S) :
    segmentToEndpoint S (endpointToSegment S s) = s ∧
    S.add (endpointToSegment S s).center (endpointToSegment S s).center =
      S.add s.startExp s.endExp := by
  cases s with
  | mk cusp startExp endExp steps span_eq =>
    have h2 : (2 * (steps : Int)) = (steps : Int) + (steps : Int) := by omega
    have hstart : S.add (S.add startExp (S.half (steps : Int)))
        (S.neg (S.half (steps : Int))) = startExp :=
      exp_add_neg_cancel S startExp (S.half (steps : Int))
    have hend : S.add (S.add startExp (S.half (steps : Int)))
        (S.half (steps : Int)) = endExp := by
      rw [span_eq, h2, S.half_add, S.add_assoc]
    constructor
    · simp only [segmentToEndpoint, endpointToSegment]
      congr 1
    · simp only [endpointToSegment]
      rw [span_eq, h2, S.half_add]
      rw [S.add_assoc, S.add_comm (S.half (steps : Int)) (S.add startExp (S.half (steps : Int))),
          ← S.add_assoc, S.add_assoc startExp, S.add_assoc]

private theorem part1_segment_roundtrip {C E : Type} (S : ExpSpec E) (s : Segment C E) :
    endpointToSegment S (segmentToEndpoint S s) = s := by
  cases s with
  | mk core center =>
    cases core with
    | mk cusp steps =>
      simp only [endpointToSegment, segmentToEndpoint]
      congr 1
      exact exp_add_neg_cancel' S center (S.half (steps : Int))

/-! ### Strictly Decreasing Lists & `distinctExpsDesc` -/

private theorem strictlyDesc_tail {E : Type} (S : ExpSpec E) {a : E} {ys : List E}
    (h : StrictlyDesc S (a :: ys)) : StrictlyDesc S ys := by
  cases ys with
  | nil => trivial
  | cons b rest => exact h.2

private theorem strictlyDesc_gt_all {E : Type} (S : ExpSpec E) {a : E} {ys : List E}
    (h : StrictlyDesc S (a :: ys)) : ∀ b ∈ ys, S.lt b a := by
  induction ys generalizing a with
  | nil => intro b hb; cases hb
  | cons c rest ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact h.1
      · exact S.lt_trans b c a (ih h.2 b hb') h.1

private theorem strictlyDesc_ext {E : Type} (S : ExpSpec E) {l₁ l₂ : List E}
    (h₁ : StrictlyDesc S l₁) (h₂ : StrictlyDesc S l₂) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b _ =>
          have hb := (hmem b).mpr List.mem_cons_self
          cases hb
  | cons a xs ih =>
      cases l₂ with
      | nil =>
          have ha := (hmem a).mp List.mem_cons_self
          cases ha
      | cons b ys =>
          have hab : a = b := by
            have ha2 := (hmem a).mp List.mem_cons_self
            have hb1 := (hmem b).mpr List.mem_cons_self
            rcases List.mem_cons.mp ha2 with rfl | ha_ys
            · rfl
            · rcases List.mem_cons.mp hb1 with hba | hb_xs
              · exact hba.symm
              · exfalso
                exact S.lt_irrefl a (S.lt_trans a b a
                  (strictlyDesc_gt_all S h₂ a ha_ys)
                  (strictlyDesc_gt_all S h₁ b hb_xs))
          subst hab
          congr 1
          refine ih (strictlyDesc_tail S h₁) (strictlyDesc_tail S h₂) ?_
          intro x
          constructor
          · intro hx
            have hx2 := (hmem x).mp (List.mem_cons_of_mem a hx)
            rcases List.mem_cons.mp hx2 with rfl | hx_ys
            · exfalso; exact S.lt_irrefl x (strictlyDesc_gt_all S h₁ x hx)
            · exact hx_ys
          · intro hx
            have hx1 := (hmem x).mpr (List.mem_cons_of_mem a hx)
            rcases List.mem_cons.mp hx1 with rfl | hx_xs
            · exfalso; exact S.lt_irrefl x (strictlyDesc_gt_all S h₂ x hx)
            · exact hx_xs

private theorem insertDescUnique_mem {E : Type} (S : ExpSpec E) (x : E) (l : List E) (z : E) :
    z ∈ insertDescUnique S x l ↔ z = x ∨ z ∈ l := by
  let _ : DecidableEq E := S.decEq
  let _ : ∀ a b : E, Decidable (S.lt a b) := S.decLt
  induction l with
  | nil =>
      simp [insertDescUnique]
  | cons y ys ih =>
      simp only [insertDescUnique]
      split
      · rename_i hxy
        subst hxy
        constructor
        · intro hz; exact Or.inr hz
        · intro hz
          rcases hz with rfl | hz'
          · exact List.mem_cons_self
          · exact hz'
      · split
        · simp [List.mem_cons]
        · simp only [List.mem_cons, ih]
          constructor
          · intro hz
            rcases hz with rfl | hzx | hzys
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hzx
            · exact Or.inr (Or.inr hzys)
          · intro hz
            rcases hz with rfl | (rfl | hzys)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hzys)

private theorem insertDescUnique_strictlyDesc {E : Type} (S : ExpSpec E) (x : E) (l : List E)
    (h : StrictlyDesc S l) : StrictlyDesc S (insertDescUnique S x l) := by
  let _ : DecidableEq E := S.decEq
  let _ : ∀ a b : E, Decidable (S.lt a b) := S.decLt
  induction l with
  | nil => trivial
  | cons y ys ih =>
      simp only [insertDescUnique]
      split
      · exact h
      · split
        · rename_i _ hyx
          exact ⟨hyx, h⟩
        · rename_i hne hnotlt
          have hxy : S.lt x y := by
            rcases S.lt_total x y with hlt | heq | hgt
            · exact hlt
            · exact False.elim (hne heq)
            · exact False.elim (hnotlt hgt)
          have htail : StrictlyDesc S (insertDescUnique S x ys) :=
            ih (strictlyDesc_tail S h)
          cases hys : insertDescUnique S x ys with
          | nil => trivial
          | cons z zs =>
              have hz_mem : z ∈ insertDescUnique S x ys := by rw [hys]; exact List.mem_cons_self
              have hzy : S.lt z y := by
                rcases (insertDescUnique_mem S x ys z).mp hz_mem with rfl | hz_ys
                · exact hxy
                · exact strictlyDesc_gt_all S h z hz_ys
              rw [hys] at htail
              exact ⟨hzy, htail⟩

private theorem distinctExpsDesc_strictlyDesc {C E : Type} (S : ExpSpec E)
    (xs : List (Segment C E)) : StrictlyDesc S (distinctExpsDesc S xs) := by
  induction xs with
  | nil => trivial
  | cons s ss ih => exact insertDescUnique_strictlyDesc S s.center _ ih

private theorem distinctExpsDesc_mem {C E : Type} (S : ExpSpec E) (xs : List (Segment C E))
    (a : E) : a ∈ distinctExpsDesc S xs ↔ ∃ s ∈ xs, s.center = a := by
  induction xs with
  | nil =>
      constructor
      · intro h; cases h
      · intro ⟨_, hs, _⟩; cases hs
  | cons s ss ih =>
      simp only [distinctExpsDesc, insertDescUnique_mem, ih]
      constructor
      · intro h
        rcases h with rfl | ⟨t, ht, hta⟩
        · exact ⟨s, List.mem_cons_self, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem s ht, hta⟩
      · intro ⟨t, ht, hta⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hta.symm
        · exact Or.inr ⟨t, ht', hta⟩

private theorem distinctExpsDesc_perm {C E : Type} (S : ExpSpec E) {xs ys : List (Segment C E)}
    (h : Perm xs ys) : distinctExpsDesc S xs = distinctExpsDesc S ys := by
  refine strictlyDesc_ext S (distinctExpsDesc_strictlyDesc S xs)
    (distinctExpsDesc_strictlyDesc S ys) ?_
  intro a
  rw [distinctExpsDesc_mem, distinctExpsDesc_mem]
  constructor
  · intro ⟨s, hs, hsa⟩; exact ⟨s, (perm_mem h).mp hs, hsa⟩
  · intro ⟨s, hs, hsa⟩; exact ⟨s, (perm_mem h).mpr hs, hsa⟩

private theorem levelSetTemperedList_perm {C E : Type} (S : ExpSpec E) (a : E)
    {xs ys : List (Segment C E)} (h : Perm xs ys) :
    Perm (levelSetTemperedList S a xs) (levelSetTemperedList S a ys) := by
  let _ : DecidableEq E := S.decEq
  exact listMap_perm Segment.core (perm_filter (fun s => decide (s.center = a)) h)

private theorem bzListToLanglandsBlocks_perm {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    {xs ys : List (Segment C E)} (h : Perm xs ys) :
    bzListToLanglandsBlocks CS S xs = bzListToLanglandsBlocks CS S ys := by
  unfold bzListToLanglandsBlocks
  rw [distinctExpsDesc_perm S h]
  apply List.map_congr_left
  intro a _
  have hp := levelSetTemperedList_perm S a h
  dsimp only
  congr 1
  · exact listSumNat_perm (CenteredSeg.segDeg CS) hp
  · exact Quot.sound hp

private def bzToLanglandsBlocks {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) :
    MSet (Segment C E) → List (LanglandsBlock C E) :=
  Quot.lift (bzListToLanglandsBlocks CS S) (fun _ _ h => bzListToLanglandsBlocks_perm CS S h)

/-! ### Partitioning a List by Level Sets of `center` -/

private theorem filter_center_map_reconstruct {C E : Type} (S : ExpSpec E) (a : E)
    (xs : List (Segment C E)) :
    (levelSetTemperedList S a xs).map (fun c => ({ core := c, center := a } : Segment C E)) =
      let _ : DecidableEq E := S.decEq
      xs.filter (fun s => decide (s.center = a)) := by
  let _ : DecidableEq E := S.decEq
  induction xs with
  | nil => rfl
  | cons s ss ih =>
      simp only [levelSetTemperedList, List.filter] at ih ⊢
      cases h : decide (s.center = a)
      · exact ih
      · simp only [List.map_cons]
        have heq : s.center = a := of_decide_eq_true h
        cases s with
        | mk core center =>
          simp only at heq
          subst heq
          congr 1

private theorem filter_empty_of_not_mem {C E : Type} (S : ExpSpec E) (a : E)
    (xs : List (Segment C E)) (h : ∀ s ∈ xs, s.center ≠ a) :
    let _ : DecidableEq E := S.decEq
    xs.filter (fun s => decide (s.center = a)) = [] := by
  let _ : DecidableEq E := S.decEq
  induction xs with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.filter]
      have hne : s.center ≠ a := h s List.mem_cons_self
      have hdec : decide (s.center = a) = false := decide_eq_false hne
      rw [hdec]
      exact ih (fun t ht => h t (List.mem_cons_of_mem s ht))

private theorem filter_filter_disjoint {C E : Type} (S : ExpSpec E) (a b : E) (hne : b ≠ a)
    (xs : List (Segment C E)) :
    let _ : DecidableEq E := S.decEq
    (xs.filter (fun s => !decide (s.center = a))).filter (fun s => decide (s.center = b)) =
      xs.filter (fun s => decide (s.center = b)) := by
  let _ : DecidableEq E := S.decEq
  induction xs with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.filter]
      cases ha : decide (s.center = a)
      · simp only [Bool.not_false, List.filter]
        cases hb : decide (s.center = b)
        · exact ih
        · exact congrArg (List.cons s) ih
      · simp only [Bool.not_true]
        have hsa : s.center = a := of_decide_eq_true ha
        have hsb : s.center ≠ b := fun h => hne (h.symm.trans hsa)
        have hb : decide (s.center = b) = false := decide_eq_false hsb
        rw [hb]
        exact ih

private theorem perm_flatten_levelSets {C E : Type} (S : ExpSpec E) (es : List E)
    (hdesc : StrictlyDesc S es) (xs : List (Segment C E))
    (hcov : ∀ s ∈ xs, s.center ∈ es) :
    let _ : DecidableEq E := S.decEq
    Perm ((es.map (fun a => xs.filter (fun s => decide (s.center = a)))).flatten) xs := by
  let _ : DecidableEq E := S.decEq
  induction es generalizing xs with
  | nil =>
      cases xs with
      | nil => exact Perm.nil
      | cons s _ =>
          exfalso
          exact List.not_mem_nil (hcov s List.mem_cons_self)
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons]
      let xs_rem := xs.filter (fun s => !decide (s.center = a))
      have hcov_rem : ∀ s ∈ xs_rem, s.center ∈ rest := by
        intro s hs
        have hmem := List.mem_filter.mp hs
        have hne : s.center ≠ a := by
          intro heq
          have hd : decide (s.center = a) = true := decide_eq_true heq
          rw [hd] at hmem
          cases hmem.2
        rcases List.mem_cons.mp (hcov s hmem.1) with hca | hcrest
        · exact False.elim (hne hca)
        · exact hcrest
      have hmap_eq : rest.map (fun b => xs.filter (fun s => decide (s.center = b))) =
          rest.map (fun b => xs_rem.filter (fun s => decide (s.center = b))) := by
        apply List.map_congr_left
        intro b hb
        have hba : b ≠ a := fun h => S.lt_irrefl a (h ▸ strictlyDesc_gt_all S hdesc b hb)
        exact (filter_filter_disjoint S a b hba xs).symm
      rw [hmap_eq]
      have hih := ih (strictlyDesc_tail S hdesc) xs_rem hcov_rem
      exact Perm.trans (listAppend_perm_right _ hih)
        (perm_filter_partition (fun s => decide (s.center = a)) xs)

private theorem langlandsToBZRaw_bzListToLanglandsBlocks {C E : Type} (CS : CuspSpec C)
    (S : ExpSpec E) (xs : List (Segment C E)) :
    langlandsToBZRaw (bzListToLanglandsBlocks CS S xs) = MSet.ofList xs := by
  let _ : DecidableEq E := S.decEq
  unfold langlandsToBZRaw bzListToLanglandsBlocks
  rw [List.map_map]
  have hfn : (fun a => MSet.map (fun c => ({ core := c, center := a } : Segment C E))
      (MSet.ofList (levelSetTemperedList S a xs))) =
      (fun a => MSet.ofList (xs.filter (fun s => decide (s.center = a)))) := by
    funext a
    change MSet.ofList ((levelSetTemperedList S a xs).map
      (fun c => ({ core := c, center := a } : Segment C E))) = _
    rw [filter_center_map_reconstruct S a xs]
  change MSet.concat ((distinctExpsDesc S xs).map (fun a =>
    MSet.map (fun c => ({ core := c, center := a } : Segment C E))
      (MSet.ofList (levelSetTemperedList S a xs)))) = MSet.ofList xs
  rw [hfn]
  have hmm : (distinctExpsDesc S xs).map
      (fun a => MSet.ofList (xs.filter (fun s => decide (s.center = a)))) =
      ((distinctExpsDesc S xs).map (fun a => xs.filter (fun s => decide (s.center = a)))).map
        MSet.ofList := by
    rw [List.map_map]; rfl
  rw [hmm, mset_concat_ofList]
  apply Quot.sound
  exact perm_flatten_levelSets S (distinctExpsDesc S xs) (distinctExpsDesc_strictlyDesc S xs) xs
    (fun s hs => (distinctExpsDesc_mem S xs s.center).mpr ⟨s, hs, rfl⟩)

/-! ### Validity of Forward & Backward Maps -/

private theorem langlandsToBZRaw_deg {C E : Type} (CS : CuspSpec C)
    (blocks : List (LanglandsBlock C E))
    (hmatch : ∀ b ∈ blocks, temperedDeg CS b.tempered = b.blockDeg) :
    bzDeg CS (langlandsToBZRaw blocks) = listSumNat LanglandsBlock.blockDeg blocks := by
  unfold bzDeg langlandsToBZRaw
  rw [mset_sumNat_concat, listSumNat_map]
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
      simp only [listSumNat]
      have hb : MSet.sumNat (Segment.segDeg CS)
          (MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered) =
          b.blockDeg := by
        rw [mset_sumNat_map]
        exact hmatch b List.mem_cons_self
      rw [hb, ih (fun b' hb' => hmatch b' (List.mem_cons_of_mem b hb'))]

private theorem listSumNat_pos_of_nonempty {C : Type} (CS : CuspSpec C)
    (cs : List (CenteredSeg C)) (hne : cs ≠ []) :
    0 < listSumNat (CenteredSeg.segDeg CS) cs := by
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
      simp only [listSumNat, CenteredSeg.segDeg]
      have hpos : 0 < CS.deg c.cusp * (c.steps + 1) :=
        Nat.mul_pos (CS.deg_pos c.cusp) (Nat.succ_pos c.steps)
      omega

private theorem bzListToLanglandsBlocks_valid {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    (n : Nat) (xs : List (Segment C E)) (hdeg : bzDeg CS (MSet.ofList xs) = n) :
    ValidLanglands CS S n (bzListToLanglandsBlocks CS S xs) := by
  let _ : DecidableEq E := S.decEq
  have hpos : ∀ b ∈ bzListToLanglandsBlocks CS S xs, 0 < b.blockDeg := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    rcases (distinctExpsDesc_mem S xs a).mp ha with ⟨s, hs, hsa⟩
    have hmem_filt : s ∈ xs.filter (fun t => decide (t.center = a)) :=
      List.mem_filter.mpr ⟨hs, decide_eq_true hsa⟩
    have hmem_core : s.core ∈ levelSetTemperedList S a xs :=
      List.mem_map.mpr ⟨s, hmem_filt, rfl⟩
    have hne : levelSetTemperedList S a xs ≠ [] := by
      intro hemp
      rw [hemp] at hmem_core
      cases hmem_core
    exact listSumNat_pos_of_nonempty CS _ hne
  have hmatch : ∀ b ∈ bzListToLanglandsBlocks CS S xs, temperedDeg CS b.tempered = b.blockDeg := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
    rfl
  have htot : listSumNat LanglandsBlock.blockDeg (bzListToLanglandsBlocks CS S xs) = n := by
    rw [← langlandsToBZRaw_deg CS _ hmatch, langlandsToBZRaw_bzListToLanglandsBlocks CS S xs]
    exact hdeg
  have hstrict : StrictlyDesc S ((bzListToLanglandsBlocks CS S xs).map LanglandsBlock.exp) := by
    unfold bzListToLanglandsBlocks
    rw [List.map_map]
    have hid : (LanglandsBlock.exp ∘ fun a =>
        let cs := levelSetTemperedList S a xs
        ({ blockDeg := listSumNat (CenteredSeg.segDeg CS) cs
           tempered := MSet.ofList cs
           exp := a } : LanglandsBlock C E)) = id := rfl
    rw [hid, List.map_id]
    exact distinctExpsDesc_strictlyDesc S xs
  exact ⟨hpos, hmatch, htot, hstrict⟩

/-! ### Left Inverse: `toL (toBZ L) = L` -/

private theorem tempered_nonempty_list {C : Type} (CS : CuspSpec C) (cs : List (CenteredSeg C))
    (h : 0 < listSumNat (CenteredSeg.segDeg CS) cs) : cs ≠ [] := by
  intro hemp
  rw [hemp] at h
  cases h

private theorem levelSet_append {C E : Type} (S : ExpSpec E) (a : E)
    (xs ys : List (Segment C E)) :
    levelSetTemperedList S a (xs ++ ys) =
      levelSetTemperedList S a xs ++ levelSetTemperedList S a ys := by
  let _ : DecidableEq E := S.decEq
  simp only [levelSetTemperedList, List.filter_append, List.map_append]

private theorem levelSet_const_eq {C E : Type} (S : ExpSpec E) (a : E)
    (cs : List (CenteredSeg C)) :
    levelSetTemperedList S a (cs.map (fun c => ({ core := c, center := a } : Segment C E))) = cs := by
  let _ : DecidableEq E := S.decEq
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [levelSetTemperedList, List.map_cons, List.filter] at ih ⊢
      simp only [decide_true, List.map_cons]
      exact congrArg (List.cons c) ih

private theorem levelSet_const_ne {C E : Type} (S : ExpSpec E) (a b : E) (hne : b ≠ a)
    (cs : List (CenteredSeg C)) :
    levelSetTemperedList S a (cs.map (fun c => ({ core := c, center := b } : Segment C E))) = [] := by
  let _ : DecidableEq E := S.decEq
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [levelSetTemperedList, List.map_cons, List.filter] at ih ⊢
      have hd : decide (b = a) = false := decide_eq_false hne
      rw [hd]
      exact ih

private theorem langlandsToBZRaw_repr {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    (blocks : List (LanglandsBlock C E))
    (hpos : ∀ b ∈ blocks, 0 < temperedDeg CS b.tempered)
    (hstrict : StrictlyDesc S (blocks.map LanglandsBlock.exp)) :
    ∃ xs : List (Segment C E),
      langlandsToBZRaw blocks = MSet.ofList xs ∧
      (∀ s ∈ xs, s.center ∈ blocks.map LanglandsBlock.exp) ∧
      (∀ a ∈ blocks.map LanglandsBlock.exp, ∃ s ∈ xs, s.center = a) ∧
      (∀ b ∈ blocks, MSet.ofList (levelSetTemperedList S b.exp xs) = b.tempered) := by
  induction blocks with
  | nil =>
      refine ⟨[], rfl, ?_, ?_, ?_⟩
      · intro s hs; cases hs
      · intro a ha; cases ha
      · intro b hb; cases hb
  | cons b rest ih =>
      have hpos_b : 0 < temperedDeg CS b.tempered := hpos b List.mem_cons_self
      have hpos_rest : ∀ b' ∈ rest, 0 < temperedDeg CS b'.tempered :=
        fun b' hb' => hpos b' (List.mem_cons_of_mem b hb')
      have hstrict_rest : StrictlyDesc S (rest.map LanglandsBlock.exp) :=
        strictlyDesc_tail S hstrict
      rcases ih hpos_rest hstrict_rest with ⟨xs_rest, hraw_rest, hsub_rest, hsup_rest, hlev_rest⟩
      rcases Quot.exists_rep b.tempered with ⟨cs, hcs⟩
      have hcs_ne : cs ≠ [] := by
        apply tempered_nonempty_list CS cs
        rw [← hcs] at hpos_b
        exact hpos_b
      let xs_head : List (Segment C E) :=
        cs.map (fun c => ({ core := c, center := b.exp } : Segment C E))
      refine ⟨xs_head ++ xs_rest, ?_, ?_, ?_, ?_⟩
      · change MSet.append (MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E))
          b.tempered) (langlandsToBZRaw rest) = MSet.ofList (xs_head ++ xs_rest)
        rw [← hcs, hraw_rest]
        rfl
      · intro s hs
        rcases List.mem_append.mp hs with hs_h | hs_r
        · rcases List.mem_map.mp hs_h with ⟨c, _, rfl⟩
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem b.exp (hsub_rest s hs_r)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha_rest
        · cases hcs_eq : cs with
          | nil => exact False.elim (hcs_ne hcs_eq)
          | cons c _ =>
              refine ⟨{ core := c, center := b.exp }, ?_, rfl⟩
              apply List.mem_append_left
              dsimp only [xs_head]
              rw [hcs_eq]
              exact List.mem_cons_self
        · rcases hsup_rest a ha_rest with ⟨s, hs, hsa⟩
          exact ⟨s, List.mem_append_right _ hs, hsa⟩
      · intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'_rest
        · rw [levelSet_append, levelSet_const_eq]
          have hrest_empty : levelSetTemperedList S b'.exp xs_rest = [] := by
            let _ : DecidableEq E := S.decEq
            unfold levelSetTemperedList
            rw [filter_empty_of_not_mem S b'.exp xs_rest]
            · rfl
            · intro s hs
              have hmem_rest := hsub_rest s hs
              exact fun heq => S.lt_irrefl b'.exp
                (heq ▸ strictlyDesc_gt_all S hstrict s.center hmem_rest)
          rw [hrest_empty, List.append_nil]; exact hcs
        · have hne : b.exp ≠ b'.exp := by
            intro heq
            have hmem : b'.exp ∈ rest.map LanglandsBlock.exp :=
              List.mem_map.mpr ⟨b', hb'_rest, rfl⟩
            exact S.lt_irrefl b.exp (heq ▸ strictlyDesc_gt_all S hstrict b'.exp hmem)
          rw [levelSet_append, levelSet_const_ne S b'.exp b.exp hne, List.nil_append]
          exact hlev_rest b' hb'_rest

private theorem bzToLanglandsBlocks_langlandsToBZRaw {C E : Type} (CS : CuspSpec C)
    (S : ExpSpec E) {n : Nat} (L : LanglandsDatum CS S n) :
    bzToLanglandsBlocks CS S (langlandsToBZRaw L.1) = L.1 := by
  have hpos : ∀ b ∈ L.1, 0 < temperedDeg CS b.tempered := by
    intro b hb
    rw [L.2.deg_match b hb]
    exact L.2.pos_deg b hb
  rcases langlandsToBZRaw_repr CS S L.1 hpos L.2.strict_exp with
    ⟨xs, hraw, hsub, hsup, hlev⟩
  rw [hraw]
  change bzListToLanglandsBlocks CS S xs = L.1
  unfold bzListToLanglandsBlocks
  have hexps : distinctExpsDesc S xs = L.1.map LanglandsBlock.exp := by
    refine strictlyDesc_ext S (distinctExpsDesc_strictlyDesc S xs) L.2.strict_exp ?_
    intro a
    rw [distinctExpsDesc_mem]
    constructor
    · intro ⟨s, hs, hsa⟩; exact hsa ▸ hsub s hs
    · intro ha; exact hsup a ha
  rw [hexps, List.map_map]
  refine Eq.trans ?_ (List.map_id L.1)
  apply List.map_congr_left
  intro b hb
  have htemp : MSet.ofList (levelSetTemperedList S b.exp xs) = b.tempered := hlev b hb
  have hdeg : listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S b.exp xs) = b.blockDeg := by
    change temperedDeg CS (MSet.ofList (levelSetTemperedList S b.exp xs)) = b.blockDeg
    rw [htemp]
    exact L.2.deg_match b hb
  cases b with
  | mk blockDeg tempered exp =>
    simp only [Function.comp_apply, id_eq] at htemp hdeg ⊢
    congr 1

/-! ### Part 3: Central Character & Refined Partition Conservation -/

private theorem langlands_centralExp_eq {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    {n : Nat} (L : LanglandsDatum CS S n) :
    langlandsCentralExp L = bzCentralExp CS S (langlandsToBZRaw L.1) := by
  rcases L with ⟨blocks, hval⟩
  unfold langlandsCentralExp bzCentralExp langlandsToBZRaw
  rw [mset_sumExp_concat, listSumExp_map]
  have hmatch := hval.deg_match
  have hmap : ∀ bs : List (LanglandsBlock C E),
      (∀ b ∈ bs, temperedDeg CS b.tempered = b.blockDeg) →
      listSumExp S (fun b => S.scaleNat b.blockDeg b.exp) bs =
      listSumExp S (fun b => MSet.sumExp S (fun s => S.scaleNat (s.segDeg CS) s.center)
        (MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered)) bs := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b rest ih =>
        intro hm
        simp only [listSumExp]
        have hb : MSet.sumExp S (fun s => S.scaleNat (s.segDeg CS) s.center)
            (MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered) =
            S.scaleNat b.blockDeg b.exp := by
          rw [mset_sumExp_map]
          change MSet.sumExp S (fun c => S.scaleNat (c.segDeg CS) b.exp) b.tempered = _
          rw [mset_sumExp_const_scale S (CenteredSeg.segDeg CS) b.exp b.tempered]
          exact congrArg (fun k => S.scaleNat k b.exp) (hm b List.mem_cons_self)
        rw [hb, ih (fun b' hb' => hm b' (List.mem_cons_of_mem b hb'))]
  exact hmap blocks hmatch

private theorem langlands_refinedPartition_eq {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    {n : Nat} (L : LanglandsDatum CS S n) :
    langlandsRefinedPartition L = bzSegmentDegrees CS (langlandsToBZRaw L.1) := by
  unfold langlandsRefinedPartition bzSegmentDegrees langlandsToBZRaw innerPartition
  rw [mset_map_concat, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  exact (mset_map_map (Segment.segDeg CS)
    (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered).symm

/-! ### Part 4: Parabolic Coarsening by Weakly Dominant `a` -/

private theorem coarsenByExp_head_exp {E : Type} (S : ExpSpec E) (m : Nat) (a : E)
    (rest : List (Nat × E)) :
    ∃ n tail, coarsenByExp S ((m, a) :: rest) = (n, a) :: tail := by
  let _ : DecidableEq E := S.decEq
  cases h : coarsenByExp S rest with
  | nil =>
      simp only [coarsenByExp, h]
      exact ⟨m, [], rfl⟩
  | cons hd tl =>
      rcases hd with ⟨n, b⟩
      simp only [coarsenByExp, h]
      split
      · rename_i hab
        subst hab
        exact ⟨m + n, tl, rfl⟩
      · exact ⟨m, (n, b) :: tl, rfl⟩

private theorem part4_coarsen {E : Type} (S : ExpSpec E) (xs : List (Nat × E))
    (hpos : ∀ p ∈ xs, 0 < p.1) (hweak : WeaklyDesc S (xs.map Prod.snd)) :
    (∀ p ∈ coarsenByExp S xs, 0 < p.1) ∧
    listSumNat Prod.fst (coarsenByExp S xs) = listSumNat Prod.fst xs ∧
    StrictlyDesc S ((coarsenByExp S xs).map Prod.snd) ∧
    (coarsenByExp S xs).length ≤ xs.length := by
  let _ : DecidableEq E := S.decEq
  induction xs with
  | nil =>
      refine ⟨(fun _ h => by cases h), rfl, trivial, Nat.le_refl 0⟩
  | cons hd rest ih =>
      rcases hd with ⟨m, a⟩
      have hm : 0 < m := hpos (m, a) List.mem_cons_self
      have hpos_rest : ∀ p ∈ rest, 0 < p.1 :=
        fun p hp => hpos p (List.mem_cons_of_mem (m, a) hp)
      have hweak_rest : WeaklyDesc S (rest.map Prod.snd) := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hweak.2
      rcases ih hpos_rest hweak_rest with ⟨ih_pos, ih_sum, ih_strict, ih_len⟩
      cases hrest : coarsenByExp S rest with
      | nil =>
          simp only [coarsenByExp, hrest]
          refine ⟨?_, ?_, trivial, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hm
            · cases hp'
          · rw [hrest] at ih_sum
            simp only [listSumNat] at ih_sum ⊢
            omega
          · simp
      | cons hd' tl =>
          rcases hd' with ⟨n, b⟩
          have hb_pos : 0 < n := ih_pos (n, b) (by rw [hrest]; exact List.mem_cons_self)
          have hrest_ne : rest ≠ [] := by
            intro hemp
            rw [hemp] at hrest
            cases hrest
          have hba_weak : S.lt b a ∨ b = a := by
            cases hrest_eq : rest with
            | nil => exact False.elim (hrest_ne hrest_eq)
            | cons r0 rtail =>
                rcases r0 with ⟨m0, a0⟩
                rw [hrest_eq] at hrest hweak
                rcases coarsenByExp_head_exp S m0 a0 rtail with ⟨n0, tl0, hhd⟩
                rw [hhd] at hrest
                injection hrest with hpair _
                injection hpair with _ ha0b
                subst ha0b
                exact hweak.1
          rw [hrest] at ih_pos ih_sum ih_strict ih_len
          simp only [coarsenByExp, hrest]
          split
          · rename_i hab
            subst hab
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · omega
              · exact ih_pos p (List.mem_cons_of_mem (n, a) hp')
            · simp only [listSumNat] at ih_sum ⊢
              omega
            · exact ih_strict
            · simp only [List.length_cons] at ih_len ⊢
              omega
          · rename_i hne
            have hlt : S.lt b a := by
              rcases hba_weak with hlt | heq
              · exact hlt
              · exact False.elim (hne heq.symm)
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hm
              · exact ih_pos p hp'
            · simp only [listSumNat] at ih_sum ⊢
              omega
            · exact ⟨hlt, ih_strict⟩
            · simp only [List.length_cons] at ih_len ⊢
              omega

/-! ### Part 5: Explicit Separation Theorem (`steinbergBZ` vs `principalBZ`) -/

private theorem listSumNat_replicate_one (n : Nat) :
    listSumNat (CenteredSeg.segDeg unitCuspSpec)
      (List.replicate n ({ cusp := (), steps := 0 } : CenteredSeg Unit)) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, listSumNat]
      rw [ih]
      simp only [CenteredSeg.segDeg, unitCuspSpec]
      omega

private theorem part5_separation (n : Nat) (hn : 2 ≤ n) :
    ∃ (L_st L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n),
      langlandsToBZRaw L_st.1 = steinbergBZRaw n ∧
      langlandsToBZRaw L_ps.1 = principalBZRaw n ∧
      langlandsParabolic L_st = [n] ∧
      langlandsParabolic L_ps = [n] ∧
      langlandsExps L_st = [0] ∧
      langlandsExps L_ps = [0] ∧
      MSet.card (langlandsRefinedPartition L_st) = 1 ∧
      MSet.card (langlandsRefinedPartition L_ps) = n ∧
      L_st ≠ L_ps := by
  have hn_pos : 0 < n := by omega
  let b_st : LanglandsBlock Unit Int :=
    { blockDeg := n
      tempered := MSet.ofList [{ cusp := (), steps := n - 1 }]
      exp := 0 }
  let b_ps : LanglandsBlock Unit Int :=
    { blockDeg := n
      tempered := MSet.ofList (List.replicate n { cusp := (), steps := 0 })
      exp := 0 }
  have hval_st : ValidLanglands unitCuspSpec halfIntExpSpec n [b_st] := by
    refine ⟨?_, ?_, ?_, trivial⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hn_pos
      · cases hb'
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · change listSumNat (CenteredSeg.segDeg unitCuspSpec) [{ cusp := (), steps := n - 1 }] = n
        simp only [listSumNat, CenteredSeg.segDeg, unitCuspSpec]
        omega
      · cases hb'
    · simp only [listSumNat, b_st]
      omega
  have hval_ps : ValidLanglands unitCuspSpec halfIntExpSpec n [b_ps] := by
    refine ⟨?_, ?_, ?_, trivial⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hn_pos
      · cases hb'
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact listSumNat_replicate_one n
      · cases hb'
    · simp only [listSumNat, b_ps]
      omega
  let L_st : LanglandsDatum unitCuspSpec halfIntExpSpec n := ⟨[b_st], hval_st⟩
  let L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n := ⟨[b_ps], hval_ps⟩
  have hraw_st : langlandsToBZRaw L_st.1 = steinbergBZRaw n := by
    change MSet.ofList ([{ core := { cusp := (), steps := n - 1 }, center := (0 : Int) }] ++ []) =
      steinbergBZRaw n
    rw [List.append_nil]
    rfl
  have hraw_ps : langlandsToBZRaw L_ps.1 = principalBZRaw n := by
    change MSet.ofList ((List.replicate n ({ cusp := (), steps := 0 } : CenteredSeg Unit)).map
        (fun c => ({ core := c, center := (0 : Int) } : Segment Unit Int)) ++ []) =
      principalBZRaw n
    rw [List.append_nil, List.map_replicate]
    rfl
  have hcard_st : MSet.card (langlandsRefinedPartition L_st) = 1 := rfl
  have hcard_ps : MSet.card (langlandsRefinedPartition L_ps) = n := by
    change ((List.replicate n ({ cusp := (), steps := 0 } : CenteredSeg Unit)).map
      (CenteredSeg.segDeg unitCuspSpec) ++ []).length = n
    rw [List.append_nil, List.length_map, List.length_replicate]
  have hne : L_st ≠ L_ps := by
    intro heq
    have h1 : MSet.card (langlandsRefinedPartition L_st) =
        MSet.card (langlandsRefinedPartition L_ps) := by rw [heq]
    rw [hcard_st, hcard_ps] at h1
    omega
  exact ⟨L_st, L_ps, hraw_st, hraw_ps, rfl, rfl, rfl, rfl, hcard_st, hcard_ps, hne⟩

/-- Complete proof of `OMA.S_mo_302322.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_302322.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C E S s
    exact part1_endpoint_roundtrip S s
  · intro C E S s
    exact part1_segment_roundtrip S s
  · intro C E CS S n
    let toBZ : LanglandsDatum CS S n → BZMultisegment CS E n := fun L =>
      ⟨langlandsToBZRaw L.1, by
        rw [langlandsToBZRaw_deg CS L.1 L.2.deg_match]
        exact L.2.total_deg⟩
    let toL : BZMultisegment CS E n → LanglandsDatum CS S n := fun M =>
      ⟨bzToLanglandsBlocks CS S M.1, by
        rcases M with ⟨m, hm⟩
        induction m using Quot.ind with
        | _ xs => exact bzListToLanglandsBlocks_valid CS S n xs hm⟩
    refine ⟨toBZ, toL, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L; rfl
    · intro xs h; rfl
    · intro L
      apply Subtype.ext
      exact bzToLanglandsBlocks_langlandsToBZRaw CS S L
    · intro M
      apply Subtype.ext
      rcases M with ⟨m, hm⟩
      induction m using Quot.ind with
      | _ xs => exact langlandsToBZRaw_bzListToLanglandsBlocks CS S xs
    · intro L
      exact langlands_centralExp_eq CS S L
    · intro L
      exact langlands_refinedPartition_eq CS S L
  · intro E S xs hpos hweak
    exact part4_coarsen S xs hpos hweak
  · intro n hn
    exact part5_separation n hn

