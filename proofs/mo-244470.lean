import OMAStatements.S_mo_244470
import Mathlib.Init

/-!
# Proof of MathOverflow 244470: Schema Category for Baas Hyperstructures

All four parts of `OMA.S_mo_244470.main` are proved constructively (zero `Classical.choice`):
1. Full/faithful embeddings of `SimplexCat`, `GlobeCat`, `CubeCat`, and `TreeCat` into `FinPosCat`.
2. Explicit constructive pushout `gluePoset` for downward-closed sub-poset gluing in `FinPosCat`
   (with downward-closed separated legs), plus the 2-element collapse counterexample when
   downward-closure/order-reflection is dropped.
3. Yoneda lemma for `FinPosPresheaf` and realization of `baasTriadPoset` as `incidencePoset`
   of a 2-level `BaasHyperstructure`.
4. Non-isomorphism of `baasTriadPoset` with any simplex (totality), any globe (no 3-antichain),
   or any cube (minimum element).
-/

namespace OMA.P_mo_244470

open OMA.S_mo_244470

private theorem posetHom_ext {P Q : FinPos} {f g : PosetHom P Q}
    (h : ∀ x : Fin P.card, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk tf mf =>
    cases g with
    | mk tg mg =>
      have hfg : tf = tg := funext h
      subst hfg; rfl

/-! ## Part 1: Embeddings of Classical Shape Categories into `FinPosCat` -/

private theorem deltaToFinPos_full_faithful :
    IsFull deltaToFinPos ∧ IsFaithful deltaToFinPos :=
  ⟨fun h => ⟨h, rfl⟩, fun _ _ h => h⟩

private theorem cubeToFinPos_full_faithful :
    IsFull cubeToFinPos ∧ IsFaithful cubeToFinPos :=
  ⟨fun h => ⟨h, rfl⟩, fun _ _ h => h⟩

private theorem treeToFinPos_full_faithful :
    IsFull treeToFinPos ∧ IsFaithful treeToFinPos :=
  ⟨fun h => ⟨h, rfl⟩, fun _ _ h => h⟩

private theorem globeToFinPos_faithful_aux :
    ∀ {m n : Nat} (f g : GlobeHom m n), globeMapFin f = globeMapFin g → f = g := by
  intro m n f g hfg
  cases f with
  | id =>
    cases g with
    | id => rfl
    | face h _ => exact False.elim (Nat.lt_irrefl _ h)
  | face h1 s1 =>
    cases g with
    | id => exact False.elim (Nat.lt_irrefl _ h1)
    | face h2 s2 =>
      have htop : (globeMapFin (GlobeHom.face h1 s1)).toFun ⟨2 * m, by dsimp [globePoset]; omega⟩ =
          (globeMapFin (GlobeHom.face h2 s2)).toFun ⟨2 * m, by dsimp [globePoset]; omega⟩ :=
        congrFun (congrArg PosetHom.toFun hfg) ⟨2 * m, by dsimp [globePoset]; omega⟩
      have hval := congrArg Fin.val htop
      dsimp [globeMapFin] at hval
      have hnot : ¬ (2 * m < 2 * m) := Nat.lt_irrefl _
      simp only [hnot, dite_false] at hval
      have hs : s1 = s2 := by
        cases s1 <;> cases s2 <;> simp at hval <;> rfl
      subst hs; rfl

private theorem globeToFinPos_faithful : IsFaithful globeToFinPos :=
  fun f g h => globeToFinPos_faithful_aux f g h

/-! ## Part 2: Constructive Pushouts Along Downward-Closed Embeddings in `FinPosCat` -/

/-- Decidable preimage search in `Fin A.card` for an embedding `e : DownClosedEmb A P`. -/
private def findPreImg {A P : FinPos} (e : DownClosedEmb A P) (x : Fin P.card) :
    Option (Fin A.card) :=
  (List.finRange A.card).find? (fun a => decide (e.toHom.toFun a = x))

private theorem findPreImg_some {A P : FinPos} (e : DownClosedEmb A P)
    {x : Fin P.card} {a : Fin A.card} (h : findPreImg e x = some a) :
    e.toHom.toFun a = x := by
  dsimp [findPreImg] at h
  have hp := List.find?_some h
  exact of_decide_eq_true hp

private theorem findPreImg_none {A P : FinPos} (e : DownClosedEmb A P)
    {x : Fin P.card} (h : findPreImg e x = none) (a : Fin A.card) :
    e.toHom.toFun a ≠ x := by
  intro heq
  dsimp [findPreImg] at h
  exact List.find?_eq_none.mp h a (List.mem_finRange a) (decide_eq_true heq)

private theorem findPreImg_of_img {A P : FinPos} (e : DownClosedEmb A P) (a : Fin A.card) :
    findPreImg e (e.toHom.toFun a) = some a := by
  cases h : findPreImg e (e.toHom.toFun a) with
  | none => exact False.elim (findPreImg_none e h a rfl)
  | some a' =>
    have heq : e.toHom.toFun a' = e.toHom.toFun a := findPreImg_some e h
    rw [e.injective a' a heq]

/-- Elements of `Q` outside the image of `j : DownClosedEmb A Q`. -/
private def extraQ {A Q : FinPos} (j : DownClosedEmb A Q) : List (Fin Q.card) :=
  (List.finRange Q.card).filter (fun q => (findPreImg j q).isNone)

private theorem mem_extraQ_iff {A Q : FinPos} (j : DownClosedEmb A Q) (q : Fin Q.card) :
    q ∈ extraQ j ↔ findPreImg j q = none := by
  dsimp [extraQ]
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩
    cases hf : findPreImg j q with
    | none => rfl
    | some _ => rw [hf] at h; cases h
  · intro h
    exact ⟨List.mem_finRange q, by rw [h]; rfl⟩

private theorem extraQ_nodup {A Q : FinPos} (j : DownClosedEmb A Q) : (extraQ j).Nodup :=
  (List.nodup_finRange Q.card).filter _

/-- Locate the index of `x` inside a list `l` given `x ∈ l`. -/
private def listIdxOf {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => False.elim (by cases h)
  | hd :: tl, x, h =>
    if hx : x = hd then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      let k := listIdxOf tl x (by cases h with | head => exact False.elim (hx rfl) | tail _ ht => exact ht)
      ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

private theorem listIdxOf_get {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (h : x ∈ l), l[(listIdxOf l x h).val]'(listIdxOf l x h).isLt = x
  | [], _, h => False.elim (by cases h)
  | hd :: tl, x, h => by
    dsimp [listIdxOf]
    by_cases hx : x = hd
    · simp only [hx, dite_true]; rfl
    · simp only [hx, dite_false]
      exact listIdxOf_get tl x _

private theorem nodup_get_inj {α : Type} :
    ∀ {l : List α} (_ : l.Nodup) {i j : Fin l.length},
      l[i.val]'i.isLt = l[j.val]'j.isLt → i = j
  | [], _, i, _, _ => False.elim (Nat.not_lt_zero _ i.isLt)
  | hd :: tl, hnd, i, j, hij => by
    cases hnd with
    | cons hnotmem htl =>
      cases i with
      | mk iv hilt =>
        cases j with
        | mk jv hjlt =>
          cases iv with
          | zero =>
            cases jv with
            | zero => rfl
            | succ jv' =>
              have hmem : tl[jv']'(Nat.lt_of_succ_lt_succ hjlt) ∈ tl := List.getElem_mem _
              have heq : hd = tl[jv']'(Nat.lt_of_succ_lt_succ hjlt) := hij
              rw [← heq] at hmem
              exact False.elim (hnotmem hd hmem rfl)
          | succ iv' =>
            cases jv with
            | zero =>
              have hmem : tl[iv']'(Nat.lt_of_succ_lt_succ hilt) ∈ tl := List.getElem_mem _
              have heq : tl[iv']'(Nat.lt_of_succ_lt_succ hilt) = hd := hij
              rw [heq] at hmem
              exact False.elim (hnotmem hd hmem rfl)
            | succ jv' =>
              have hrec := nodup_get_inj htl
                (i := ⟨iv', Nat.lt_of_succ_lt_succ hilt⟩)
                (j := ⟨jv', Nat.lt_of_succ_lt_succ hjlt⟩) hij
              exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hrec))

/-- Split an element of `Fin (P.card + (extraQ j).length)` into `P` or `extraQ j`. -/
private def glueSplit {A P Q : FinPos} (j : DownClosedEmb A Q)
    (x : Fin (P.card + (extraQ j).length)) : Sum (Fin P.card) (Fin (extraQ j).length) :=
  if h : x.val < P.card then
    Sum.inl ⟨x.val, h⟩
  else
    Sum.inr ⟨x.val - P.card, by omega⟩

private theorem glueSplit_inj {A P Q : FinPos} (j : DownClosedEmb A Q)
    {x y : Fin (P.card + (extraQ j).length)} (h : glueSplit j x = glueSplit j y) : x = y := by
  dsimp [glueSplit] at h
  by_cases hx : x.val < P.card <;> by_cases hy : y.val < P.card
  · simp only [hx, hy, dite_true] at h
    injection h with h'
    have hval := congrArg Fin.val h'
    dsimp at hval
    exact Fin.ext hval
  · simp only [hx, hy, dite_true, dite_false] at h; cases h
  · simp only [hx, hy, dite_true, dite_false] at h; cases h
  · simp only [hx, hy, dite_false] at h
    injection h with h'
    have hval := congrArg Fin.val h'
    dsimp at hval
    exact Fin.ext (by omega)

/-- Partial order on the glued finite poset `P ∪_A Q`. -/
private def glueLe {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q)
    (x y : Fin (P.card + (extraQ j).length)) : Bool :=
  match glueSplit j x, glueSplit j y with
  | Sum.inl p₁, Sum.inl p₂ => P.le p₁ p₂
  | Sum.inr k₁, Sum.inr k₂ => Q.le ((extraQ j)[k₁.val]'k₁.isLt) ((extraQ j)[k₂.val]'k₂.isLt)
  | Sum.inl p, Sum.inr k =>
    match findPreImg i p with
    | none => false
    | some a => Q.le (j.toHom.toFun a) ((extraQ j)[k.val]'k.isLt)
  | Sum.inr _, Sum.inl _ => false

/-- The glued finite poset `P ∪_A Q` along downward-closed embeddings `i : A ↪ P`, `j : A ↪ Q`. -/
private def gluePoset {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) : FinPos where
  card := P.card + (extraQ j).length
  le := glueLe i j
  le_refl := fun x => by
    dsimp [glueLe]
    cases glueSplit j x with
    | inl p => exact P.le_refl p
    | inr k => exact Q.le_refl _
  le_antisymm := fun x y hxy hyx => by
    dsimp [glueLe] at hxy hyx
    apply glueSplit_inj j
    cases hx : glueSplit j x with
    | inl p₁ =>
      rw [hx] at hxy hyx
      cases hy : glueSplit j y with
      | inl p₂ =>
        rw [hy] at hxy hyx
        exact congrArg Sum.inl (P.le_antisymm p₁ p₂ hxy hyx)
      | inr k₂ =>
        rw [hy] at hyx; cases hyx
    | inr k₁ =>
      rw [hx] at hxy hyx
      cases hy : glueSplit j y with
      | inl p₂ =>
        rw [hy] at hxy; cases hxy
      | inr k₂ =>
        rw [hy] at hxy hyx
        have hq := Q.le_antisymm _ _ hxy hyx
        exact congrArg Sum.inr (nodup_get_inj (extraQ_nodup j) hq)
  le_trans := fun x y z hxy hyz => by
    dsimp [glueLe] at hxy hyz ⊢
    cases hx : glueSplit j x with
    | inl p₁ =>
      rw [hx] at hxy
      cases hy : glueSplit j y with
      | inl p₂ =>
        rw [hy] at hxy hyz
        cases hz : glueSplit j z with
        | inl p₃ =>
          rw [hz] at hyz
          dsimp only at hxy hyz ⊢
          exact P.le_trans p₁ p₂ p₃ hxy hyz
        | inr k₃ =>
          rw [hz] at hyz
          dsimp only at hxy hyz ⊢
          cases hf2 : findPreImg i p₂ with
          | none => rw [hf2] at hyz; cases hyz
          | some a₂ =>
            rw [hf2] at hyz
            dsimp only at hyz
            have hp2 : i.toHom.toFun a₂ = p₂ := findPreImg_some i hf2
            rw [← hp2] at hxy
            obtain ⟨a₁, hp1⟩ := i.downClosed a₂ p₁ hxy
            rw [← hp1, findPreImg_of_img i a₁]
            dsimp only
            rw [← hp1] at hxy
            have ha12 : A.le a₁ a₂ = true := i.reflects a₁ a₂ hxy
            have hj12 : Q.le (j.toHom.toFun a₁) (j.toHom.toFun a₂) = true :=
              j.toHom.monotone a₁ a₂ ha12
            exact Q.le_trans _ _ _ hj12 hyz
      | inr k₂ =>
        rw [hy] at hxy hyz
        cases hz : glueSplit j z with
        | inl p₃ => rw [hz] at hyz; cases hyz
        | inr k₃ =>
          rw [hz] at hyz
          dsimp only at hxy hyz ⊢
          cases hf1 : findPreImg i p₁ with
          | none => rw [hf1] at hxy; cases hxy
          | some a₁ =>
            rw [hf1] at hxy
            dsimp only at hxy ⊢
            exact Q.le_trans _ _ _ hxy hyz
    | inr k₁ =>
      rw [hx] at hxy
      cases hy : glueSplit j y with
      | inl p₂ => rw [hy] at hxy; cases hxy
      | inr k₂ =>
        rw [hy] at hxy hyz
        cases hz : glueSplit j z with
        | inl p₃ => rw [hz] at hyz; cases hyz
        | inr k₃ =>
          rw [hz] at hyz
          dsimp only at hxy hyz ⊢
          exact Q.le_trans _ _ _ hxy hyz

/-- Left leg `P ↪ gluePoset i j`. -/
private def glueInl {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    DownClosedEmb P (gluePoset i j) where
  toHom :=
    { toFun := fun p => ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
      monotone := fun p₁ p₂ h => by
        dsimp [gluePoset, glueLe, glueSplit]
        simp only [p₁.isLt, p₂.isLt, dite_true]
        exact h }
  injective := fun p₁ p₂ h => by dsimp at h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
  reflects := fun p₁ p₂ h => by
    dsimp [gluePoset, glueLe, glueSplit] at h
    simp only [p₁.isLt, p₂.isLt, dite_true] at h
    exact h
  downClosed := fun p x hx => by
    dsimp [gluePoset, glueLe] at hx
    have hp : glueSplit j ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩ = Sum.inl p := by
      dsimp [glueSplit]; simp only [p.isLt, dite_true]
    rw [hp] at hx
    cases hxs : glueSplit j x with
    | inl p' =>
      refine ⟨p', ?_⟩
      apply glueSplit_inj j
      rw [hxs]
      dsimp [glueSplit]; simp only [p'.isLt, dite_true]
    | inr _ =>
      rw [hxs] at hx; cases hx

/-- Right leg `Q ↪ gluePoset i j`. -/
private def glueInrFun {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q)
    (q : Fin Q.card) : Fin (gluePoset i j).card :=
  match h : findPreImg j q with
  | some a => (glueInl i j).toHom.toFun (i.toHom.toFun a)
  | none =>
    let k := listIdxOf (extraQ j) q ((mem_extraQ_iff j q).mpr h)
    ⟨P.card + k.val, Nat.add_lt_add_left k.isLt P.card⟩

private theorem glueSplit_inr_some {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q)
    {q : Fin Q.card} {a : Fin A.card} (h : findPreImg j q = some a) :
    glueSplit j (glueInrFun i j q) = Sum.inl (i.toHom.toFun a) := by
  dsimp [glueInrFun]
  split
  · rename_i a' ha'
    rw [h] at ha'; injection ha' with hae; subst hae
    dsimp [glueInl, glueSplit]
    simp only [(i.toHom.toFun a).isLt, dite_true]
  · rename_i hnone; rw [h] at hnone; cases hnone

private theorem glueSplit_inr_none {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q)
    {q : Fin Q.card} (h : findPreImg j q = none) :
    ∃ k : Fin (extraQ j).length,
      glueSplit j (glueInrFun i j q) = Sum.inr k ∧ (extraQ j)[k.val]'k.isLt = q := by
  dsimp [glueInrFun]
  split
  · rename_i a ha; rw [h] at ha; cases ha
  · rename_i hnone
    let k := listIdxOf (extraQ j) q ((mem_extraQ_iff j q).mpr hnone)
    refine ⟨k, ?_, listIdxOf_get (extraQ j) q _⟩
    dsimp [gluePoset, glueSplit]
    have hnot : ¬ (P.card + k.val < P.card) := by omega
    rw [dif_neg hnot]
    congr 1; apply Fin.ext; dsimp; omega

private def glueInr {A P Q : FinPos} (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    DownClosedEmb Q (gluePoset i j) where
  toHom :=
    { toFun := glueInrFun i j
      monotone := fun q₁ q₂ hq => by
        dsimp [gluePoset, glueLe]
        cases h1 : findPreImg j q₁ with
        | some a₁ =>
          rw [glueSplit_inr_some i j h1]
          have hq1 : j.toHom.toFun a₁ = q₁ := findPreImg_some j h1
          cases h2 : findPreImg j q₂ with
          | some a₂ =>
            rw [glueSplit_inr_some i j h2]
            have hq2 : j.toHom.toFun a₂ = q₂ := findPreImg_some j h2
            rw [← hq1, ← hq2] at hq
            exact i.toHom.monotone a₁ a₂ (j.reflects a₁ a₂ hq)
          | none =>
            obtain ⟨k₂, hk2, hget2⟩ := glueSplit_inr_none i j h2
            rw [hk2]; dsimp only
            rw [findPreImg_of_img i a₁]; dsimp only
            rw [hget2, hq1]
            exact hq
        | none =>
          obtain ⟨k₁, hk1, hget1⟩ := glueSplit_inr_none i j h1
          rw [hk1]
          cases h2 : findPreImg j q₂ with
          | some a₂ =>
            have hq2 : j.toHom.toFun a₂ = q₂ := findPreImg_some j h2
            rw [← hq2] at hq
            obtain ⟨a₁, ha1⟩ := j.downClosed a₂ q₁ hq
            exact False.elim (findPreImg_none j h1 a₁ ha1)
          | none =>
            obtain ⟨k₂, hk2, hget2⟩ := glueSplit_inr_none i j h2
            rw [hk2]; dsimp only
            rw [hget1, hget2]
            exact hq }
  injective := fun q₁ q₂ h => by
    have hs := congrArg (glueSplit j) h
    cases h1 : findPreImg j q₁ with
    | some a₁ =>
      rw [glueSplit_inr_some i j h1] at hs
      cases h2 : findPreImg j q₂ with
      | some a₂ =>
        rw [glueSplit_inr_some i j h2] at hs
        injection hs with hi
        have ha : a₁ = a₂ := i.injective a₁ a₂ hi
        rw [← findPreImg_some j h1, ← findPreImg_some j h2, ha]
      | none =>
        obtain ⟨k₂, hk2, _⟩ := glueSplit_inr_none i j h2
        rw [hk2] at hs; cases hs
    | none =>
      obtain ⟨k₁, hk1, hget1⟩ := glueSplit_inr_none i j h1
      rw [hk1] at hs
      cases h2 : findPreImg j q₂ with
      | some a₂ =>
        rw [glueSplit_inr_some i j h2] at hs; cases hs
      | none =>
        obtain ⟨k₂, hk2, hget2⟩ := glueSplit_inr_none i j h2
        rw [hk2] at hs
        injection hs with hk
        rw [← hget1, ← hget2, hk]
  reflects := fun q₁ q₂ h => by
    dsimp [gluePoset, glueLe] at h
    cases h1 : findPreImg j q₁ with
    | some a₁ =>
      rw [glueSplit_inr_some i j h1] at h
      have hq1 : j.toHom.toFun a₁ = q₁ := findPreImg_some j h1
      cases h2 : findPreImg j q₂ with
      | some a₂ =>
        rw [glueSplit_inr_some i j h2] at h
        have hq2 : j.toHom.toFun a₂ = q₂ := findPreImg_some j h2
        rw [← hq1, ← hq2]
        exact j.toHom.monotone a₁ a₂ (i.reflects a₁ a₂ h)
      | none =>
        obtain ⟨k₂, hk2, hget2⟩ := glueSplit_inr_none i j h2
        rw [hk2] at h; dsimp only at h
        rw [findPreImg_of_img i a₁] at h; dsimp only at h
        rw [hget2, hq1] at h
        exact h
    | none =>
      obtain ⟨k₁, hk1, hget1⟩ := glueSplit_inr_none i j h1
      rw [hk1] at h
      cases h2 : findPreImg j q₂ with
      | some a₂ =>
        rw [glueSplit_inr_some i j h2] at h; cases h
      | none =>
        obtain ⟨k₂, hk2, hget2⟩ := glueSplit_inr_none i j h2
        rw [hk2] at h; dsimp only at h
        rw [hget1, hget2] at h
        exact h
  downClosed := fun q x hx => by
    dsimp [gluePoset, glueLe] at hx
    cases hq : findPreImg j q with
    | some a =>
      rw [glueSplit_inr_some i j hq] at hx
      cases hxs : glueSplit j x with
      | inl p =>
        rw [hxs] at hx
        obtain ⟨a', ha'⟩ := i.downClosed a p hx
        refine ⟨j.toHom.toFun a', ?_⟩
        apply glueSplit_inj j
        rw [hxs, glueSplit_inr_some i j (findPreImg_of_img j a'), ha']
      | inr _ =>
        rw [hxs] at hx; cases hx
    | none =>
      obtain ⟨k, hk, _⟩ := glueSplit_inr_none i j hq
      rw [hk] at hx
      cases hxs : glueSplit j x with
      | inl p =>
        rw [hxs] at hx; dsimp only at hx
        cases hp : findPreImg i p with
        | none => rw [hp] at hx; cases hx
        | some a' =>
          refine ⟨j.toHom.toFun a', ?_⟩
          apply glueSplit_inj j
          rw [hxs, glueSplit_inr_some i j (findPreImg_of_img j a'), findPreImg_some i hp]
      | inr k' =>
        let q' := (extraQ j)[k'.val]'k'.isLt
        have hq'mem : q' ∈ extraQ j := List.getElem_mem _
        have hq'none : findPreImg j q' = none := (mem_extraQ_iff j q').mp hq'mem
        obtain ⟨k'', hk'', hget''⟩ := glueSplit_inr_none i j hq'none
        have hkk : k'' = k' := nodup_get_inj (extraQ_nodup j) hget''
        refine ⟨q', ?_⟩
        apply glueSplit_inj j
        rw [hxs, hk'', hkk]

private theorem glue_pushout_and_separated (A P Q : FinPos)
    (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    ∃ (R : FinPos) (inl : DownClosedEmb P R) (inr : DownClosedEmb Q R),
      IsPushout (C := FinPosCat) i.toHom j.toHom inl.toHom inr.toHom ∧
      ∀ (p : Fin P.card) (q : Fin Q.card),
        (∀ a : Fin A.card, i.toHom.toFun a ≠ p) →
        (∀ a : Fin A.card, j.toHom.toFun a ≠ q) →
        R.le (inl.toHom.toFun p) (inr.toHom.toFun q) = false ∧
        R.le (inr.toHom.toFun q) (inl.toHom.toFun p) = false := by
  refine ⟨gluePoset i j, glueInl i j, glueInr i j, ⟨?_, ?_⟩, ?_⟩
  · -- Commutativity: inl ∘ i = inr ∘ j
    apply posetHom_ext
    intro a
    apply glueSplit_inj j
    dsimp [FinPosCat, glueInl, glueInr]
    rw [glueSplit_inr_some i j (findPreImg_of_img j a)]
    dsimp [glueSplit]
    simp only [(i.toHom.toFun a).isLt, dite_true]
  · -- Universal property
    intro (Z : FinPos) (u : PosetHom P Z) (v : PosetHom Q Z) huv
    let w : PosetHom (gluePoset i j) Z :=
      { toFun := fun x =>
          match glueSplit j x with
          | Sum.inl p => u.toFun p
          | Sum.inr k => v.toFun ((extraQ j)[k.val]'k.isLt)
        monotone := fun x y hxy => by
          dsimp [gluePoset, glueLe] at hxy ⊢
          cases hx : glueSplit j x with
          | inl p₁ =>
            rw [hx] at hxy
            cases hy : glueSplit j y with
            | inl p₂ =>
              rw [hy] at hxy
              dsimp only at hxy ⊢
              exact u.monotone p₁ p₂ hxy
            | inr k₂ =>
              rw [hy] at hxy
              dsimp only at hxy ⊢
              cases hf : findPreImg i p₁ with
              | none => rw [hf] at hxy; cases hxy
              | some a =>
                rw [hf] at hxy; dsimp only at hxy
                have hp1 : i.toHom.toFun a = p₁ := findPreImg_some i hf
                have huva : u.toFun (i.toHom.toFun a) = v.toFun (j.toHom.toFun a) :=
                  congrFun (congrArg PosetHom.toFun huv) a
                rw [← hp1, huva]
                exact v.monotone _ _ hxy
          | inr k₁ =>
            rw [hx] at hxy
            cases hy : glueSplit j y with
            | inl p₂ => rw [hy] at hxy; cases hxy
            | inr k₂ =>
              rw [hy] at hxy
              dsimp only at hxy ⊢
              exact v.monotone _ _ hxy }
    refine ⟨w, ?_, ?_, ?_⟩
    · apply posetHom_ext
      intro p
      dsimp [FinPosCat, w, glueInl, glueSplit]
      simp only [p.isLt, dite_true]
    · apply posetHom_ext
      intro q
      dsimp [FinPosCat, w, glueInr]
      cases hq : findPreImg j q with
      | some a =>
        rw [glueSplit_inr_some i j hq]; dsimp only
        have huva : u.toFun (i.toHom.toFun a) = v.toFun (j.toHom.toFun a) :=
          congrFun (congrArg PosetHom.toFun huv) a
        rw [huva, findPreImg_some j hq]
      | none =>
        obtain ⟨k, hk, hget⟩ := glueSplit_inr_none i j hq
        rw [hk]; dsimp only; rw [hget]
    · intro w' hw'l hw'r
      apply posetHom_ext
      intro x
      dsimp [w]
      cases hxs : glueSplit j x with
      | inl p =>
        have hx : x = (glueInl i j).toHom.toFun p := by
          apply glueSplit_inj j
          rw [hxs]; dsimp [glueInl, glueSplit]; simp only [p.isLt, dite_true]
        rw [hx]
        exact congrFun (congrArg PosetHom.toFun hw'l) p
      | inr k =>
        let q := (extraQ j)[k.val]'k.isLt
        have hqnone : findPreImg j q = none := (mem_extraQ_iff j q).mp (List.getElem_mem _)
        obtain ⟨k', hk', hget'⟩ := glueSplit_inr_none i j hqnone
        have hkk : k' = k := nodup_get_inj (extraQ_nodup j) hget'
        have hx : x = (glueInr i j).toHom.toFun q := by
          apply glueSplit_inj j
          dsimp [glueInr]
          rw [hxs, hk', hkk]
        rw [hx]
        exact congrFun (congrArg PosetHom.toFun hw'r) q
  · -- Separation of P \ A and Q \ A
    intro p q hp hq
    have hfp : findPreImg i p = none := by
      cases h : findPreImg i p with
      | none => rfl
      | some a => exact False.elim (hp a (findPreImg_some i h))
    have hfq : findPreImg j q = none := by
      cases h : findPreImg j q with
      | none => rfl
      | some a => exact False.elim (hq a (findPreImg_some j h))
    obtain ⟨k, hk, _⟩ := glueSplit_inr_none i j hfq
    have hsp : glueSplit j ((glueInl i j).toHom.toFun p) = Sum.inl p := by
      dsimp [glueInl, glueSplit]; simp only [p.isLt, dite_true]
    constructor
    · dsimp [gluePoset, glueLe, glueInr]
      rw [hsp, hk]; dsimp only; rw [hfp]
    · dsimp [gluePoset, glueLe, glueInr]
      rw [hsp, hk]

/-- Discrete 2-element antichain `{0, 1}`. -/
private def discrete2Poset : FinPos where
  card := 2
  le := fun x y => decide (x = y)
  le_refl := fun _ => decide_eq_true rfl
  le_antisymm := fun _ _ h _ => of_decide_eq_true h
  le_trans := fun _ _ _ h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))

private theorem non_downclosed_collapse :
    ∃ (A P Q : FinPos) (i : PosetHom A P) (j : PosetHom A Q),
      (∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂) ∧
      (∀ a₁ a₂, j.toFun a₁ = j.toFun a₂ → a₁ = a₂) ∧
      ∀ (Z : FinPos) (u : PosetHom P Z) (v : PosetHom Q Z),
        FinPosCat.comp u i = FinPosCat.comp v j →
        ∃ p₁ p₂ : Fin P.card, p₁ ≠ p₂ ∧ u.toFun p₁ = u.toFun p₂ := by
  let i : PosetHom discrete2Poset (simplexPoset 1) :=
    { toFun := fun x => x
      monotone := fun x y h => by
        have hxy : x = y := of_decide_eq_true h
        rw [hxy]; exact (simplexPoset 1).le_refl y }
  let j : PosetHom discrete2Poset (simplexPoset 1) :=
    { toFun := fun x => ⟨1 - x.val, by dsimp [simplexPoset]; omega⟩
      monotone := fun x y h => by
        have hxy : x = y := of_decide_eq_true h
        rw [hxy]; exact (simplexPoset 1).le_refl _ }
  refine ⟨discrete2Poset, simplexPoset 1, simplexPoset 1, i, j,
    fun _ _ h => h,
    fun a₁ a₂ h => by
      have hv := congrArg Fin.val h
      dsimp [j] at hv
      have h1 : a₁.val < 2 := a₁.isLt
      have h2 : a₂.val < 2 := a₂.isLt
      exact Fin.ext (by omega),
    ?_⟩
  intro Z u v huv
  let p0 : Fin (simplexPoset 1).card := ⟨0, by decide⟩
  let p1 : Fin (simplexPoset 1).card := ⟨1, by decide⟩
  have hle1 : Z.le (u.toFun p0) (u.toFun p1) = true :=
    u.monotone p0 p1 (by decide)
  have h0 : u.toFun p0 = v.toFun p1 :=
    congrFun (congrArg PosetHom.toFun huv) ⟨0, by decide⟩
  have h1 : u.toFun p1 = v.toFun p0 :=
    congrFun (congrArg PosetHom.toFun huv) ⟨1, by decide⟩
  have hle2 : Z.le (u.toFun p1) (u.toFun p0) = true := by
    rw [h0, h1]
    exact v.monotone p0 p1 (by decide)
  exact ⟨p0, p1, by decide, Z.le_antisymm _ _ hle1 hle2⟩

/-! ## Part 3: Yoneda Lemma and Baas Hyperstructure Realizing `baasTriadPoset` -/

private theorem finPosPShHom_ext {F G : FinPosPresheaf} {α β : FinPosPShHom F G}
    (h : ∀ P x, α.app P x = β.app P x) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have hab : a = b := funext fun P => funext (h P)
      subst hab; rfl

private theorem yoneda_finPos (P : FinPos) (F : FinPosPresheaf) :
    ∃ (toVal : FinPosPShHom (yonedaFinPos P) F → F.obj P)
      (ofVal : F.obj P → FinPosPShHom (yonedaFinPos P) F),
      (∀ α, ofVal (toVal α) = α) ∧ (∀ x, toVal (ofVal x) = x) := by
  let toVal : FinPosPShHom (yonedaFinPos P) F → F.obj P :=
    fun α => α.app P (FinPosCat.id P)
  let ofVal : F.obj P → FinPosPShHom (yonedaFinPos P) F :=
    fun x =>
      { app := fun _ f => F.map f x
        nat := fun {Q R} f g => F.map_comp g f x }
  refine ⟨toVal, ofVal, ?_, ?_⟩
  · intro α
    apply finPosPShHom_ext
    intro Q f
    dsimp [toVal, ofVal]
    exact (α.nat f (FinPosCat.id P)).symm
  · intro x
    dsimp [toVal, ofVal]
    exact F.map_id P x

/-- Explicit 2-level Baas hyperstructure with 3 base cells (`0, 1, 2`, level 0) bound into
    1 top bond (`3`, level 1). -/
private def baasTriadHyper : BaasHyperstructure where
  card := 4
  level := fun x => if x.val = 3 then 1 else 0
  inc := fun x y => decide (x.val < 3 ∧ y.val = 3)
  inc_level := fun x y h => by
    have ⟨hx, hy⟩ := of_decide_eq_true h
    have hxne : x.val ≠ 3 := by omega
    simp only [hxne, hy, ite_false, ite_true]
    decide

private theorem baasTriad_is_incidencePoset :
    ∃ H : BaasHyperstructure, IsIsoObj (C := FinPosCat) (incidencePoset H) baasTriadPoset := by
  have hmax : maxLevel baasTriadHyper = 1 := by decide
  have hle_eq : ∀ x y : Fin 4,
      (incidencePoset baasTriadHyper).le x y = baasTriadPoset.le x y := by
    intro x y
    dsimp [incidencePoset]
    rw [hmax]
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    match x, y with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  refine ⟨baasTriadHyper,
    ⟨fun x => x, fun x y h => Eq.trans (hle_eq x y).symm h⟩,
    ⟨fun x => x, fun x y h => Eq.trans (hle_eq x y) h⟩,
    rfl, rfl⟩

/-! ## Part 4: Strict Generality — `baasTriadPoset` is Not a Simplex, Globe, or Cube -/

private theorem baasTriad_not_simplex (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (deltaToFinPos.obj n) := by
  intro ⟨f, g, hgf, _⟩
  let a : Fin baasTriadPoset.card := ⟨0, by decide⟩
  let b : Fin baasTriadPoset.card := ⟨1, by decide⟩
  have htot : (simplexPoset n).le (f.toFun a) (f.toFun b) = true ∨
      (simplexPoset n).le (f.toFun b) (f.toFun a) = true := by
    dsimp [simplexPoset]
    cases Nat.le_total (f.toFun a).val (f.toFun b).val with
    | inl h => exact Or.inl (decide_eq_true h)
    | inr h => exact Or.inr (decide_eq_true h)
  have ha : g.toFun (f.toFun a) = a := congrFun (congrArg PosetHom.toFun hgf) a
  have hb : g.toFun (f.toFun b) = b := congrFun (congrArg PosetHom.toFun hgf) b
  cases htot with
  | inl h =>
    have h' := g.monotone _ _ h
    rw [ha, hb] at h'
    cases h'
  | inr h =>
    have h' := g.monotone _ _ h
    rw [ha, hb] at h'
    cases h'

private theorem baasTriad_not_globe (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (globeToFinPos.obj n) := by
  intro ⟨f, g, hgf, _⟩
  let a : Fin baasTriadPoset.card := ⟨0, by decide⟩
  let b : Fin baasTriadPoset.card := ⟨1, by decide⟩
  let c : Fin baasTriadPoset.card := ⟨2, by decide⟩
  have ha : g.toFun (f.toFun a) = a := congrFun (congrArg PosetHom.toFun hgf) a
  have hb : g.toFun (f.toFun b) = b := congrFun (congrArg PosetHom.toFun hgf) b
  have hc : g.toFun (f.toFun c) = c := congrFun (congrArg PosetHom.toFun hgf) c
  have hne_ab : (f.toFun a).val ≠ (f.toFun b).val := by
    intro h; have h' := congrArg (fun z => (g.toFun z).val) (Fin.ext h); rw [ha, hb] at h'; cases h'
  have hne_ac : (f.toFun a).val ≠ (f.toFun c).val := by
    intro h; have h' := congrArg (fun z => (g.toFun z).val) (Fin.ext h); rw [ha, hc] at h'; cases h'
  have hne_bc : (f.toFun b).val ≠ (f.toFun c).val := by
    intro h; have h' := congrArg (fun z => (g.toFun z).val) (Fin.ext h); rw [hb, hc] at h'; cases h'
  have hdiv : ∀ {x y : Fin baasTriadPoset.card},
      baasTriadPoset.le x y = false → baasTriadPoset.le y x = false →
      g.toFun (f.toFun x) = x → g.toFun (f.toFun y) = y →
      (f.toFun x).val / 2 = (f.toFun y).val / 2 := by
    intro x y hxy hyx hx hy
    by_cases hlt1 : (f.toFun x).val / 2 < (f.toFun y).val / 2
    · have hle : (globePoset n).le (f.toFun x) (f.toFun y) = true :=
        decide_eq_true (Or.inr hlt1)
      have h' := g.monotone _ _ hle
      rw [hx, hy, hxy] at h'; cases h'
    · by_cases hlt2 : (f.toFun y).val / 2 < (f.toFun x).val / 2
      · have hle : (globePoset n).le (f.toFun y) (f.toFun x) = true :=
          decide_eq_true (Or.inr hlt2)
        have h' := g.monotone _ _ hle
        rw [hx, hy, hyx] at h'; cases h'
      · omega
  have hab := hdiv (x := a) (y := b) rfl rfl ha hb
  have hac := hdiv (x := a) (y := c) rfl rfl ha hc
  omega

private theorem bitLe_zero_left : ∀ k b, bitLe k 0 b = true := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih => intro b; dsimp [bitLe]; rw [ih (b / 2)]; rfl

private theorem baasTriad_not_cube (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (cubeToFinPos.obj n) := by
  intro ⟨f, g, hgf, _⟩
  let bot : Fin (cubePoset n).card := ⟨0, Nat.two_pow_pos n⟩
  let m : Fin baasTriadPoset.card := g.toFun bot
  let a : Fin baasTriadPoset.card := ⟨0, by decide⟩
  let b : Fin baasTriadPoset.card := ⟨1, by decide⟩
  have ha : g.toFun (f.toFun a) = a := congrFun (congrArg PosetHom.toFun hgf) a
  have hb : g.toFun (f.toFun b) = b := congrFun (congrArg PosetHom.toFun hgf) b
  have hma : baasTriadPoset.le m a = true := by
    rw [← ha]
    exact g.monotone bot (f.toFun a) (bitLe_zero_left n (f.toFun a).val)
  have hmb : baasTriadPoset.le m b = true := by
    rw [← hb]
    exact g.monotone bot (f.toFun b) (bitLe_zero_left n (f.toFun b).val)
  have hma' := of_decide_eq_true hma
  have hmb' := of_decide_eq_true hmb
  dsimp [a, b] at hma' hmb'
  omega

end OMA.P_mo_244470

/-! ## Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_244470.main :=
  ⟨⟨OMA.P_mo_244470.deltaToFinPos_full_faithful,
    OMA.P_mo_244470.globeToFinPos_faithful,
    OMA.P_mo_244470.cubeToFinPos_full_faithful,
    OMA.P_mo_244470.treeToFinPos_full_faithful⟩,
   ⟨OMA.P_mo_244470.glue_pushout_and_separated,
    OMA.P_mo_244470.non_downclosed_collapse⟩,
   ⟨OMA.P_mo_244470.yoneda_finPos,
    OMA.P_mo_244470.baasTriad_is_incidencePoset⟩,
   ⟨OMA.P_mo_244470.baasTriad_not_simplex,
    OMA.P_mo_244470.baasTriad_not_globe,
    OMA.P_mo_244470.baasTriad_not_cube⟩⟩
