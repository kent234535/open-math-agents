import OMAStatements.S_mo_431739

/-!
# Proof of `mo-431739`: Presentation Complexes and Arbitrary Finite 2-Dimensional CW-Complexes

Constructive proof (zero `Classical.choice`, zero extra imports) of all five parts of
`OMA.S_mo_431739.main`:

1. **Spanning-tree contraction**: Given a finite 2-CW complex `Y` with a rooted spanning tree `T`
   at `v₀`, contracting the `|V| - 1` tree edges produces a finite presentation `P` with
   `P.numGen = |E| - (|V| - 1)` and `P.relators.length = |F|`, an explicit isomorphism
   `PathGroup Y v₀ ≃* PresentedGroup P`, and `eulerChar (presComplex P) = eulerChar Y`.
2. **Wedging with `m` copies of $S^2$**: Adding `m` trivial relators preserves `PresentedGroup`
   and shifts `eulerChar` by `+m`.
3. **Fixed-presentation wedge obstruction**: `wedgeS2 P 1` has the same fundamental group as
   `presComplex P`, yet `eulerChar (presComplex (wedgeS2 (wedgeS2 P 1) m)) > eulerChar (presComplex P)`.
4. **Elementary Tietze relator addition**: Adding a derivable relator `r = 1` preserves
   `PresentedGroup` and increases `eulerChar` by `+1`.
5. **Elementary Tietze generator expansion**: Adjoining a new generator `g'` with defining
   relator `g' w⁻¹` preserves both `PresentedGroup` and `eulerChar`.
-/

namespace OMA.P_mo_431739

open OMA.S_mo_431739

private lemma bijective_of_inverses {α β : Type} {f : α → β} (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Function.Bijective f := by
  refine ⟨fun x₁ x₂ h => ?_, fun y => ⟨g y, hr y⟩⟩
  calc x₁ = g (f x₁) := (hl x₁).symm
    _ = g (f x₂) := by rw [h]
    _ = x₂ := hl x₂

private lemma invWord_append {m : Nat} (w₁ w₂ : Word m) :
    invWord (w₁ ++ w₂) = invWord w₂ ++ invWord w₁ := by
  simp [invWord]

private lemma invWord_invWord {m : Nat} (w : Word m) :
    invWord (invWord w) = w := by
  simp [invWord, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]

private lemma mul_inv_cancel_gen {G : Type} [Group G] (a : G) : a * a⁻¹ = 1 := by
  have ha : (a⁻¹)⁻¹ * a⁻¹ = 1 := inv_mul_cancel a⁻¹
  have hb : (a⁻¹)⁻¹ = a := by
    calc (a⁻¹)⁻¹ = (a⁻¹)⁻¹ * 1 := (mul_one _).symm
      _ = (a⁻¹)⁻¹ * (a⁻¹ * a) := by rw [inv_mul_cancel]
      _ = ((a⁻¹)⁻¹ * a⁻¹) * a := (mul_assoc _ _ _).symm
      _ = a := by rw [ha, one_mul]
  rwa [hb] at ha

private def evalWord {m : Nat} {G : Type} [Group G] (f : Fin m → G) : Word m → G
  | [] => 1
  | (g, true) :: rest => f g * evalWord f rest
  | (g, false) :: rest => (f g)⁻¹ * evalWord f rest

private lemma evalWord_append {m : Nat} {G : Type} [Group G] (f : Fin m → G)
    (w₁ w₂ : Word m) : evalWord f (w₁ ++ w₂) = evalWord f w₁ * evalWord f w₂ := by
  induction w₁ with
  | nil => simp [evalWord]
  | cons s rest ih =>
    rcases s with ⟨g, b⟩
    cases b <;> simp [evalWord, ih, mul_assoc]

private lemma evalWord_cancel {m : Nat} {G : Type} [Group G] (f : Fin m → G)
    (g : Fin m) (b : Bool) : evalWord f [(g, b), (g, !b)] = 1 := by
  cases b
  · simp [evalWord, inv_mul_cancel]
  · simp only [evalWord, Bool.not_true, mul_one]
    exact mul_inv_cancel_gen (f g)

private lemma evalWord_invWord {m : Nat} {G : Type} [Group G] (f : Fin m → G) (w : Word m) :
    evalWord f (invWord w) = (evalWord f w)⁻¹ := by
  have hmul : evalWord f (invWord w) * evalWord f w = 1 := by
    rw [← evalWord_append]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      have h1 : invWord ((g, b) :: rest) ++ ((g, b) :: rest) =
          invWord rest ++ [(g, !b), (g, b)] ++ rest := by
        simp [invWord, List.append_assoc]
      rw [h1, evalWord_append, evalWord_append]
      have hc : evalWord f [(g, !b), (g, b)] = 1 := by
        have := evalWord_cancel f g (!b)
        simpa [Bool.not_not] using this
      rw [hc, mul_one, ← evalWord_append]
      exact ih
  calc evalWord f (invWord w)
      = evalWord f (invWord w) * 1 := (mul_one _).symm
    _ = evalWord f (invWord w) * (evalWord f w * (evalWord f w)⁻¹) := by
        rw [mul_inv_cancel_gen]
    _ = (evalWord f (invWord w) * evalWord f w) * (evalWord f w)⁻¹ := (mul_assoc _ _ _).symm
    _ = (evalWord f w)⁻¹ := by rw [hmul, one_mul]

private def liftWordHom (P : FinPresentation) {G : Type} [Group G]
    (f : Fin P.numGen → G) (hrel : ∀ r ∈ P.relators, evalWord f r = 1) :
    PresentedGroup P →* G where
  toFun := Quot.lift (evalWord f) (by
    intro w₁ w₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel a b g s =>
      rw [evalWord_append, evalWord_append, evalWord_cancel, mul_one, evalWord_append]
    | rel a b r hr =>
      rw [evalWord_append, evalWord_append, hrel r hr, mul_one, evalWord_append])
  map_one' := rfl
  map_mul' := by
    intro a b
    induction a using Quot.ind with | _ wa =>
    induction b using Quot.ind with | _ wb =>
    exact evalWord_append f wa wb

private lemma evalWord_mk_self (P : FinPresentation) (w : Word P.numGen) :
    evalWord (fun g : Fin P.numGen => Quot.mk (PresRel P) [(g, true)]) w =
      Quot.mk (PresRel P) w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨g, b⟩
    cases b
    · change (Quot.mk (PresRel P) [(g, true)])⁻¹ * _ = _
      rw [ih]
      rfl
    · change Quot.mk (PresRel P) [(g, true)] * _ = _
      rw [ih]
      rfl

private lemma presGroup_rel_eq_one (P : FinPresentation) {r : Word P.numGen} (hr : r ∈ P.relators) :
    (Quot.mk (PresRel P) r : PresentedGroup P) = 1 := by
  have h := PresRel.rel (P := P) [] [] r hr
  simp only [List.nil_append, List.append_nil] at h
  exact Quot.sound h

-- Path utilities for FinCW2
private lemma isPath_append {Y : FinCW2} {u v w : Fin Y.numVert}
    {p q : List (Fin Y.numEdge × Bool)}
    (hp : IsPath Y.src Y.tgt u v p) (hq : IsPath Y.src Y.tgt v w q) :
    IsPath Y.src Y.tgt u w (p ++ q) := by
  induction p generalizing u with
  | nil => cases hp; exact hq
  | cons s rest ih => exact ⟨hp.1, ih hp.2⟩

private lemma isPath_inv {Y : FinCW2} {u v : Fin Y.numVert}
    {p : List (Fin Y.numEdge × Bool)} (hp : IsPath Y.src Y.tgt u v p) :
    IsPath Y.src Y.tgt v u (invWord p) := by
  induction p generalizing u with
  | nil => cases hp; rfl
  | cons s rest ih =>
    have hrest := ih hp.2
    have hstep : IsPath Y.src Y.tgt (stepTgt Y.src Y.tgt s) u [(s.1, !s.2)] := by
      rcases s with ⟨e, b⟩
      cases b <;> simp [IsPath, stepSrc, stepTgt] at hp ⊢ <;> exact hp.1
    simpa [invWord] using isPath_append hrest hstep

private lemma pathGroup_mul_mk {Y : FinCW2} {v₀ : Fin Y.numVert}
    (p₁ p₂ : ClosedPath Y v₀) :
    (Quot.mk (PathRel Y v₀) p₁ : PathGroup Y v₀) * Quot.mk (PathRel Y v₀) p₂ =
      Quot.mk (PathRel Y v₀) ⟨p₁.1 ++ p₂.1, isPath_append p₁.2 p₂.2⟩ :=
  rfl

private lemma pathGroup_inv_mk {Y : FinCW2} {v₀ : Fin Y.numVert}
    (p : ClosedPath Y v₀) :
    (Quot.mk (PathRel Y v₀) p : PathGroup Y v₀)⁻¹ =
      Quot.mk (PathRel Y v₀) ⟨invWord p.1, isPath_inv p.2⟩ :=
  rfl

private lemma isPath_step_back {Y : FinCW2} {u w : Fin Y.numVert} (s : Fin Y.numEdge × Bool)
    (hsrc : stepSrc Y.src Y.tgt s = u) (htgt : stepTgt Y.src Y.tgt s = w) :
    IsPath Y.src Y.tgt u u [s, (s.1, !s.2)] := by
  rcases s with ⟨e, b⟩
  cases b <;> simp [IsPath, stepSrc, stepTgt] at hsrc htgt ⊢ <;> exact hsrc

private lemma pathGroup_cancel_mid {Y : FinCW2} {v₀ u w : Fin Y.numVert}
    {p₁ p₂ : List (Fin Y.numEdge × Bool)} (s : Fin Y.numEdge × Bool)
    (hp₁ : IsPath Y.src Y.tgt v₀ u p₁)
    (hsrc : stepSrc Y.src Y.tgt s = u) (htgt : stepTgt Y.src Y.tgt s = w)
    (hp₂ : IsPath Y.src Y.tgt u v₀ p₂) :
    (Quot.mk (PathRel Y v₀) ⟨p₁ ++ [s, (s.1, !s.2)] ++ p₂,
        isPath_append (isPath_append hp₁ (isPath_step_back s hsrc htgt)) hp₂⟩ : PathGroup Y v₀) =
      Quot.mk (PathRel Y v₀) ⟨p₁ ++ p₂, isPath_append hp₁ hp₂⟩ :=
  Quot.sound (PathRel.cancel p₁ p₂ s.1 s.2
    (isPath_append (isPath_append hp₁ (isPath_step_back s hsrc htgt)) hp₂)
    (isPath_append hp₁ hp₂))

private lemma pathGroup_inv_cancel_left {Y : FinCW2} {v₀ u : Fin Y.numVert}
    (q : List (Fin Y.numEdge × Bool)) (hq : IsPath Y.src Y.tgt u v₀ q) :
    (Quot.mk (PathRel Y v₀) ⟨invWord q ++ q, isPath_append (isPath_inv hq) hq⟩ : PathGroup Y v₀) =
      1 := by
  induction q generalizing u with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨e, b⟩
    have hrest : IsPath Y.src Y.tgt (stepTgt Y.src Y.tgt (e, b)) v₀ rest := hq.2
    have hconcat : invWord ((e, b) :: rest) ++ ((e, b) :: rest) =
        invWord rest ++ [(e, !b), (e, b)] ++ rest := by
      simp [invWord, List.append_assoc]
    have hvalid1 : IsPath Y.src Y.tgt v₀ v₀ (invWord rest ++ [(e, !b), (e, b)] ++ rest) := by
      rw [← hconcat]; exact isPath_append (isPath_inv hq) hq
    have hvalid2 : IsPath Y.src Y.tgt v₀ v₀ (invWord rest ++ rest) :=
      isPath_append (isPath_inv hrest) hrest
    have hstep : (Quot.mk (PathRel Y v₀) ⟨invWord ((e, b) :: rest) ++ ((e, b) :: rest),
        isPath_append (isPath_inv hq) hq⟩ : PathGroup Y v₀) =
        Quot.mk (PathRel Y v₀) ⟨invWord rest ++ rest, hvalid2⟩ := by
      have hcast : (⟨invWord ((e, b) :: rest) ++ ((e, b) :: rest),
          isPath_append (isPath_inv hq) hq⟩ : ClosedPath Y v₀) =
          ⟨invWord rest ++ [(e, !b), (e, b)] ++ rest, hvalid1⟩ := Subtype.ext hconcat
      rw [hcast]
      apply Quot.sound
      have hraw := PathRel.cancel (Y := Y) (v₀ := v₀) (invWord rest) rest e (!b)
        (by simpa [Bool.not_not] using hvalid1) hvalid2
      simpa [Bool.not_not] using hraw
    exact hstep.trans (ih hrest)

private lemma pathGroup_inv_cancel_open {Y : FinCW2} {v₀ u : Fin Y.numVert}
    (p : List (Fin Y.numEdge × Bool)) (hp : IsPath Y.src Y.tgt v₀ u p) :
    (Quot.mk (PathRel Y v₀) ⟨p ++ invWord p, isPath_append hp (isPath_inv hp)⟩ : PathGroup Y v₀) =
      1 := by
  have h1 : (Quot.mk (PathRel Y v₀) ⟨p ++ invWord p, isPath_append hp (isPath_inv hp)⟩ :
      PathGroup Y v₀) =
      Quot.mk (PathRel Y v₀) ⟨invWord (invWord p) ++ invWord p,
        isPath_append (isPath_inv (isPath_inv hp)) (isPath_inv hp)⟩ := by
    congr 1; exact Subtype.ext (by dsimp; rw [invWord_invWord])
  rw [h1]
  exact pathGroup_inv_cancel_left (invWord p) (isPath_inv hp)

private lemma pathGroup_cancel_r_inv {Y : FinCW2} {v₀ x : Fin Y.numVert}
    (r : List (Fin Y.numEdge × Bool)) (hr : IsPath Y.src Y.tgt x v₀ r)
    (a b : List (Fin Y.numEdge × Bool))
    (ha : IsPath Y.src Y.tgt v₀ x a) (hb : IsPath Y.src Y.tgt x v₀ b) :
    (Quot.mk (PathRel Y v₀) ⟨a ++ (r ++ invWord r) ++ b,
      isPath_append (isPath_append ha (isPath_append hr (isPath_inv hr))) hb⟩ : PathGroup Y v₀) =
    Quot.mk (PathRel Y v₀) ⟨a ++ b, isPath_append ha hb⟩ := by
  induction r generalizing x a b with
  | nil =>
    cases hr
    congr 1; exact Subtype.ext (by simp [invWord])
  | cons t rt ihr =>
    have hrt : IsPath Y.src Y.tgt (stepTgt Y.src Y.tgt t) v₀ rt := hr.2
    have hconcat : a ++ ((t :: rt) ++ invWord (t :: rt)) ++ b =
        (a ++ [t]) ++ (rt ++ invWord rt) ++ ([(t.1, !t.2)] ++ b) := by
      simp [invWord, List.append_assoc]
    have ha' : IsPath Y.src Y.tgt v₀ (stepTgt Y.src Y.tgt t) (a ++ [t]) :=
      isPath_append ha ⟨hr.1, rfl⟩
    have hb' : IsPath Y.src Y.tgt (stepTgt Y.src Y.tgt t) v₀ ([(t.1, !t.2)] ++ b) := by
      have hstep : IsPath Y.src Y.tgt (stepTgt Y.src Y.tgt t) x [(t.1, !t.2)] := by
        rcases t with ⟨et, bt⟩
        cases bt <;> simp [IsPath, stepSrc, stepTgt] at hr ⊢ <;> exact hr.1
      exact isPath_append hstep hb
    have h1 :
        (Quot.mk (PathRel Y v₀) ⟨a ++ ((t :: rt) ++ invWord (t :: rt)) ++ b,
          isPath_append (isPath_append ha (isPath_append hr (isPath_inv hr))) hb⟩ :
          PathGroup Y v₀) =
        Quot.mk (PathRel Y v₀) ⟨(a ++ [t]) ++ (rt ++ invWord rt) ++ ([(t.1, !t.2)] ++ b),
          isPath_append (isPath_append ha' (isPath_append hrt (isPath_inv hrt))) hb'⟩ := by
      congr 1; exact Subtype.ext hconcat
    have h2 := ihr hrt (a ++ [t]) ([(t.1, !t.2)] ++ b) ha' hb'
    have h3 :
        (Quot.mk (PathRel Y v₀) ⟨(a ++ [t]) ++ ([(t.1, !t.2)] ++ b), isPath_append ha' hb'⟩ :
          PathGroup Y v₀) =
        Quot.mk (PathRel Y v₀) ⟨a ++ [t, (t.1, !t.2)] ++ b,
          isPath_append (isPath_append ha (isPath_step_back t hr.1 rfl)) hb⟩ := by
      congr 1; exact Subtype.ext (by simp [List.append_assoc])
    have h4 := pathGroup_cancel_mid (Y := Y) (v₀ := v₀) t ha hr.1 rfl hb
    exact h1.trans (h2.trans (h3.trans h4))

-- List counting helpers for spanning-tree edge partition
private lemma filter_not_mem_length_add {α : Type} [BEq α] [LawfulBEq α]
    (A B : List α) (hA : A.Nodup) (hB : B.Nodup) (hsub : ∀ x ∈ B, x ∈ A) :
    (A.filter fun x => !B.contains x).length + B.length = A.length := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b _ => exfalso; exact List.not_mem_nil (hsub b (List.mem_cons_self ..))
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    dsimp [List.filter]
    cases hc : B.contains a with
    | false =>
      have haB : a ∉ B := by
        intro hmem
        have : B.contains a = true := List.contains_iff_mem.mpr hmem
        rw [hc] at this; cases this
      have hsub' : ∀ x ∈ B, x ∈ rest := fun x hx => by
        rcases List.mem_cons.mp (hsub x hx) with rfl | hrest
        · exact absurd hx haB
        · exact hrest
      have := ih B hA.2 hB hsub'
      simp only [Bool.not_false, List.length_cons]
      omega
    | true =>
      have haB : a ∈ B := List.contains_iff_mem.mp hc
      let B' := B.erase a
      have hB'nodup : B'.Nodup := hB.erase a
      have hB'len : B'.length + 1 = B.length := by
        rw [List.length_erase_of_mem haB]
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      have hsub' : ∀ x ∈ B', x ∈ rest := fun x hx => by
        have hxB : x ∈ B := List.mem_of_mem_erase hx
        have hxa : x ≠ a := fun h => by
          subst h
          exact (List.Nodup.not_mem_erase hB) hx
        rcases List.mem_cons.mp (hsub x hxB) with rfl | hrest
        · exact absurd rfl hxa
        · exact hrest
      have hfilt : (rest.filter fun x => !B.contains x) =
          (rest.filter fun x => !B'.contains x) := by
        apply List.filter_congr
        intro x hx
        have hxa : x ≠ a := fun h => hA.1 (h ▸ hx)
        have hmem : x ∈ B ↔ x ∈ B' := by
          constructor
          · intro hxb; exact (List.mem_erase_of_ne hxa).mpr hxb
          · intro hxb'; exact List.mem_of_mem_erase hxb'
        cases h1 : B.contains x <;> cases h2 : B'.contains x
        · rfl
        · exfalso
          have := hmem.mpr (List.contains_iff_mem.mp h2)
          rw [List.contains_iff_mem.mpr this] at h1; cases h1
        · exfalso
          have := hmem.mp (List.contains_iff_mem.mp h1)
          rw [List.contains_iff_mem.mpr this] at h2; cases h2
        · rfl
      have := ih B' hA.2 hB'nodup hsub'
      simp only [Bool.not_true, hfilt]
      omega

private def findIdxOpt {α : Type} [DecidableEq α] (x : α) :
    (L : List α) → Option (Fin L.length)
  | [] => none
  | a :: rest =>
      if x = a then some ⟨0, Nat.zero_lt_succ _⟩
      else (findIdxOpt x rest).map fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private lemma findIdxOpt_some_get {α : Type} [DecidableEq α] {x : α} {L : List α}
    {i : Fin L.length} (h : findIdxOpt x L = some i) : L[i] = x := by
  induction L with
  | nil => cases h
  | cons a rest ih =>
    dsimp [findIdxOpt] at h
    split at h
    · next hxa =>
      cases h
      exact hxa.symm
    · cases hopt : findIdxOpt x rest with
      | none => rw [hopt] at h; cases h
      | some j =>
        rw [hopt] at h
        cases h
        exact ih hopt

private lemma findIdxOpt_get {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (i : Fin L.length) : findIdxOpt L[i] L = some i := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      change (if a = a then some (⟨0, Nat.zero_lt_succ _⟩ : Fin (a :: rest).length)
        else (findIdxOpt a rest).map
          fun k => (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (a :: rest).length)) =
        some ⟨0, hidx⟩
      rw [if_pos rfl]
    | succ j =>
      have hjlt : j < rest.length := Nat.lt_of_succ_lt_succ hidx
      have hne : rest[j]'hjlt ≠ a := fun h =>
        hnd.1 (h ▸ List.getElem_mem hjlt)
      change (if rest[j]'hjlt = a then some (⟨0, Nat.zero_lt_succ _⟩ : Fin (a :: rest).length)
        else (findIdxOpt (rest[j]'hjlt) rest).map
          fun k => (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (a :: rest).length)) =
        some ⟨j + 1, hidx⟩
      rw [if_neg hne]
      have hj : findIdxOpt (rest[j]'hjlt) rest = some ⟨j, hjlt⟩ := ih hnd.2 ⟨j, hjlt⟩
      rw [hj]
      rfl

private lemma findIdxOpt_eq_none_iff {α : Type} [DecidableEq α] {x : α} {L : List α} :
    findIdxOpt x L = none ↔ x ∉ L := by
  induction L with
  | nil => simp [findIdxOpt]
  | cons a rest ih =>
    dsimp [findIdxOpt]
    by_cases hxa : x = a
    · rw [if_pos hxa]; simp [hxa]
    · rw [if_neg hxa, List.mem_cons]
      cases hopt : findIdxOpt x rest with
      | none =>
        have hxrest : x ∉ rest := ih.mp hopt
        simp [hxa, hxrest]
      | some j =>
        have hxrest : x ∈ rest := by
          have := findIdxOpt_some_get hopt
          exact this ▸ List.getElem_mem j.isLt
        simp [hxrest]

-- Part 1: Spanning-tree contraction
private def treeEdgeList {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    List (Fin Y.numEdge) :=
  (List.finRange Y.numVert).filterMap fun v =>
    if hv : v = v₀ then none else some (T.parentEdge v hv).1

private lemma parentEdge_inj {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀)
    {v₁ v₂ : Fin Y.numVert} (hv₁ : v₁ ≠ v₀) (hv₂ : v₂ ≠ v₀)
    (heq : (T.parentEdge v₁ hv₁).1 = (T.parentEdge v₂ hv₂).1) : v₁ = v₂ := by
  have ht₁ := T.parentEdge_tgt v₁ hv₁
  have hd₁ := T.parentEdge_depth v₁ hv₁
  have ht₂ := T.parentEdge_tgt v₂ hv₂
  have hd₂ := T.parentEdge_depth v₂ hv₂
  rcases h1 : T.parentEdge v₁ hv₁ with ⟨e₁, b₁⟩
  rcases h2 : T.parentEdge v₂ hv₂ with ⟨e₂, b₂⟩
  rw [h1] at heq ht₁ hd₁
  rw [h2] at heq ht₂ hd₂
  dsimp at heq
  subst heq
  cases b₁ <;> cases b₂ <;> simp [stepSrc, stepTgt] at ht₁ hd₁ ht₂ hd₂
  · rw [← ht₁, ← ht₂]
  · rw [ht₂] at hd₁; rw [ht₁] at hd₂; omega
  · rw [ht₂] at hd₁; rw [ht₁] at hd₂; omega
  · rw [← ht₁, ← ht₂]

private lemma mem_treeEdgeList_iff {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀)
    (e : Fin Y.numEdge) :
    e ∈ treeEdgeList T ↔ ∃ (v : Fin Y.numVert) (hv : v ≠ v₀), (T.parentEdge v hv).1 = e := by
  dsimp [treeEdgeList]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hvopt⟩
    split at hvopt
    · cases hvopt
    · next hne =>
      cases hvopt
      exact ⟨v, hne, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, List.mem_finRange v, ?_⟩
    rw [dif_neg hv]

private lemma nodup_treeEdgeList {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    (treeEdgeList T).Nodup := by
  dsimp [treeEdgeList]
  have hgen : ∀ L : List (Fin Y.numVert), L.Nodup →
      (L.filterMap fun v => if hv : v = v₀ then none else some (T.parentEdge v hv).1).Nodup := by
    intro L hnd
    induction L with
    | nil => exact List.nodup_nil
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      dsimp [List.filterMap]
      by_cases ha : a = v₀
      · rw [dif_pos ha]
        exact ih hnd.2
      · rw [dif_neg ha, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨v, hvrest, hvopt⟩
        by_cases hv : v = v₀
        · rw [dif_pos hv] at hvopt; cases hvopt
        · rw [dif_neg hv] at hvopt
          have heq := Option.some.inj hvopt
          have hveq : v = a := parentEdge_inj T hv ha heq
          exact hnd.1 (hveq ▸ hvrest)
  exact hgen (List.finRange Y.numVert) (List.nodup_finRange Y.numVert)

private lemma length_treeEdgeList {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    (treeEdgeList T).length = Y.numVert - 1 := by
  dsimp [treeEdgeList]
  have hgen : ∀ L : List (Fin Y.numVert), L.Nodup →
      (L.filterMap fun v => if hv : v = v₀ then none else some (T.parentEdge v hv).1).length =
        if v₀ ∈ L then L.length - 1 else L.length := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      dsimp [List.filterMap]
      by_cases ha : a = v₀
      · subst ha
        rw [dif_pos rfl, ih hnd.2, if_neg hnd.1, if_pos (List.mem_cons_self ..)]
      · rw [dif_neg ha, List.length_cons, ih hnd.2]
        by_cases hr : v₀ ∈ rest
        · rw [if_pos hr, if_pos (List.mem_cons_of_mem a hr)]
          have hpos : 0 < rest.length := List.length_pos_of_mem hr
          omega
        · have hnot : v₀ ∉ a :: rest := fun hm => by
            rcases List.mem_cons.mp hm with rfl | hrest
            · exact ha rfl
            · exact hr hrest
          rw [if_neg hr, if_neg hnot]
  rw [hgen _ (List.nodup_finRange Y.numVert), if_pos (List.mem_finRange v₀), List.length_finRange]

private def treePathAux {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    (d : Nat) → (v : Fin Y.numVert) → T.depth v ≤ d → List (Fin Y.numEdge × Bool)
  | 0, _, _ => []
  | d + 1, v, hd =>
      if hv : v = v₀ then []
      else
        have hlt : T.depth (stepSrc Y.src Y.tgt (T.parentEdge v hv)) ≤ d := by
          have := T.parentEdge_depth v hv; omega
        treePathAux T d (stepSrc Y.src Y.tgt (T.parentEdge v hv)) hlt ++ [T.parentEdge v hv]

private lemma treePathAux_valid {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    ∀ (d : Nat) (v : Fin Y.numVert) (hd : T.depth v ≤ d),
      IsPath Y.src Y.tgt v₀ v (treePathAux T d v hd)
  | 0, v, hd => by
    dsimp [treePathAux, IsPath]
    by_cases hv : v = v₀
    · exact hv.symm
    · exfalso; have := T.parentEdge_depth v hv; omega
  | d + 1, v, hd => by
    dsimp [treePathAux]
    split
    · next hv => exact hv.symm
    · next hv =>
      have hlt : T.depth (stepSrc Y.src Y.tgt (T.parentEdge v hv)) ≤ d := by
        have := T.parentEdge_depth v hv; omega
      have ih := treePathAux_valid T d (stepSrc Y.src Y.tgt (T.parentEdge v hv)) hlt
      have hstep : IsPath Y.src Y.tgt (stepSrc Y.src Y.tgt (T.parentEdge v hv)) v
          [T.parentEdge v hv] := ⟨rfl, T.parentEdge_tgt v hv⟩
      exact isPath_append ih hstep

private lemma treePathAux_irrel {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    ∀ (d₁ d₂ : Nat) (v : Fin Y.numVert) (h₁ : T.depth v ≤ d₁) (h₂ : T.depth v ≤ d₂),
      treePathAux T d₁ v h₁ = treePathAux T d₂ v h₂
  | 0, 0, _, _, _ => rfl
  | 0, d₂ + 1, v, h₁, _ => by
    dsimp [treePathAux]
    have hv : v = v₀ := by
      by_cases h : v = v₀
      · exact h
      · exfalso; have := T.parentEdge_depth v h; omega
    rw [dif_pos hv]
  | d₁ + 1, 0, v, _, h₂ => by
    dsimp [treePathAux]
    have hv : v = v₀ := by
      by_cases h : v = v₀
      · exact h
      · exfalso; have := T.parentEdge_depth v h; omega
    rw [dif_pos hv]
  | d₁ + 1, d₂ + 1, v, h₁, h₂ => by
    dsimp [treePathAux]
    split
    · rfl
    · next hv =>
      have hl₁ : T.depth (stepSrc Y.src Y.tgt (T.parentEdge v hv)) ≤ d₁ := by
        have := T.parentEdge_depth v hv; omega
      have hl₂ : T.depth (stepSrc Y.src Y.tgt (T.parentEdge v hv)) ≤ d₂ := by
        have := T.parentEdge_depth v hv; omega
      rw [treePathAux_irrel T d₁ d₂ _ hl₁ hl₂]

private def treePath {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀)
    (v : Fin Y.numVert) : List (Fin Y.numEdge × Bool) :=
  treePathAux T (T.depth v) v (Nat.le_refl _)

private lemma treePath_root {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    treePath T v₀ = [] := by
  dsimp [treePath]
  rw [treePathAux_irrel T (T.depth v₀) 0 v₀ (Nat.le_refl _) (by rw [T.depth_root]; exact Nat.le_refl 0)]
  rfl

private lemma treePath_valid {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀)
    (v : Fin Y.numVert) : IsPath Y.src Y.tgt v₀ v (treePath T v) :=
  treePathAux_valid T (T.depth v) v (Nat.le_refl _)

private lemma treePath_step {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀)
    (v : Fin Y.numVert) (hv : v ≠ v₀) :
    treePath T v = treePath T (stepSrc Y.src Y.tgt (T.parentEdge v hv)) ++ [T.parentEdge v hv] := by
  have hd : 0 < T.depth v := by have := T.parentEdge_depth v hv; omega
  have hlt : T.depth (stepSrc Y.src Y.tgt (T.parentEdge v hv)) ≤ T.depth v - 1 := by
    have := T.parentEdge_depth v hv; omega
  dsimp [treePath]
  rw [treePathAux_irrel T (T.depth v) ((T.depth v - 1) + 1) v (Nat.le_refl _) (by omega)]
  dsimp [treePathAux]
  rw [dif_neg hv]
  congr 1
  exact treePathAux_irrel T (T.depth v - 1) (T.depth (stepSrc Y.src Y.tgt (T.parentEdge v hv)))
    (stepSrc Y.src Y.tgt (T.parentEdge v hv)) hlt (Nat.le_refl _)

private lemma treePath_edges_in_tree {Y : FinCW2} {v₀ : Fin Y.numVert} (T : SpanningTree Y v₀) :
    ∀ (d : Nat) (v : Fin Y.numVert) (hd : T.depth v ≤ d) (s : Fin Y.numEdge × Bool),
      s ∈ treePathAux T d v hd → s.1 ∈ treeEdgeList T
  | 0, _, _, _, hs => nomatch hs
  | d + 1, v, hd, s, hs => by
    dsimp [treePathAux] at hs
    split at hs
    · cases hs
    · next hv =>
      rcases List.mem_append.mp hs with hleft | hright
      · exact treePath_edges_in_tree T d _ _ s hleft
      · rcases List.mem_singleton.mp hright with rfl
        exact (mem_treeEdgeList_iff T _).mpr ⟨v, hv, rfl⟩

private lemma spanning_tree_contraction (Y : FinCW2) (v₀ : Fin Y.numVert)
    (T : SpanningTree Y v₀) :
    ∃ P : FinPresentation,
      (∃ e : PathGroup Y v₀ →* PresentedGroup P, Function.Bijective e) ∧
      eulerChar (presComplex P) = eulerChar Y ∧
      P.numGen + (Y.numVert - 1) = Y.numEdge ∧
      P.relators.length = Y.cells2.length := by
  let nonTree : List (Fin Y.numEdge) :=
    (List.finRange Y.numEdge).filter fun e => !(treeEdgeList T).contains e
  have hnonTree_nodup : nonTree.Nodup := (List.nodup_finRange Y.numEdge).filter _
  have hnonTree_len : nonTree.length + (Y.numVert - 1) = Y.numEdge := by
    rw [← length_treeEdgeList T]
    have h := filter_not_mem_length_add (List.finRange Y.numEdge) (treeEdgeList T)
      (List.nodup_finRange Y.numEdge) (nodup_treeEdgeList T) (fun e _ => List.mem_finRange e)
    simpa [nonTree, List.length_finRange] using h
  let contractStep : Fin Y.numEdge × Bool → Word nonTree.length := fun s =>
    match findIdxOpt s.1 nonTree with
    | some idx => [(idx, s.2)]
    | none => []
  let contractPath : List (Fin Y.numEdge × Bool) → Word nonTree.length :=
    fun p => p.flatMap contractStep
  let P : FinPresentation :=
    { numGen := nonTree.length
      relators := Y.cells2.map fun c => contractPath c.2 }
  have hcontract_append : ∀ p₁ p₂ : List (Fin Y.numEdge × Bool),
      contractPath (p₁ ++ p₂) = contractPath p₁ ++ contractPath p₂ :=
    fun p₁ p₂ => List.flatMap_append
  have hflat_nil : ∀ L : List (Fin Y.numEdge × Bool),
      (∀ s ∈ L, contractStep s = []) → contractPath L = [] := by
    intro L hL
    induction L with
    | nil => rfl
    | cons s rest ih =>
      dsimp [contractPath]
      rw [List.flatMap_cons, hL s (List.mem_cons_self ..), List.nil_append]
      exact ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
  have hcontract_treePath : ∀ v : Fin Y.numVert, contractPath (treePath T v) = [] := by
    intro v
    apply hflat_nil
    intro s hs
    have htree : s.1 ∈ treeEdgeList T :=
      treePath_edges_in_tree T (T.depth v) v (Nat.le_refl _) s hs
    have hnot : s.1 ∉ nonTree := by
      dsimp [nonTree]
      rw [List.mem_filter]
      intro ⟨_, hc⟩
      rw [List.contains_iff_mem.mpr htree] at hc
      cases hc
    have hnone : findIdxOpt s.1 nonTree = none := findIdxOpt_eq_none_iff.mpr hnot
    dsimp [contractStep]
    rw [hnone]
  have hcontract_inv_treePath : ∀ v : Fin Y.numVert, contractPath (invWord (treePath T v)) = [] := by
    intro v
    apply hflat_nil
    intro s hs
    dsimp [invWord] at hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    have ht' : t ∈ treePath T v := List.mem_reverse.mp ht
    have htree : t.1 ∈ treeEdgeList T :=
      treePath_edges_in_tree T (T.depth v) v (Nat.le_refl _) t ht'
    have hnot : t.1 ∉ nonTree := by
      dsimp [nonTree]
      rw [List.mem_filter]
      intro ⟨_, hc⟩
      rw [List.contains_iff_mem.mpr htree] at hc
      cases hc
    have hnone : findIdxOpt t.1 nonTree = none := findIdxOpt_eq_none_iff.mpr hnot
    dsimp [contractStep]
    rw [hnone]
  let : Group (PresentedGroup P) := instGroupPresentedGroup P
  let Φ : PathGroup Y v₀ →* PresentedGroup P :=
    { toFun :=
        Quot.lift (fun p => Quot.mk (PresRel P) (contractPath p.1)) (by
          intro p₁ p₂ h
          induction h with
          | refl _ => rfl
          | symm _ ih => exact ih.symm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          | cancel a b e s _ _ =>
            dsimp only
            rw [hcontract_append, hcontract_append, hcontract_append]
            change Quot.mk (PresRel P)
              (contractPath a ++ (contractStep (e, s) ++ (contractStep (e, !s) ++ [])) ++ contractPath b) = _
            dsimp [contractStep]
            cases findIdxOpt e nonTree with
            | none => simp
            | some idx =>
              simp only [List.append_nil, List.cons_append, List.nil_append]
              exact Quot.sound (PresRel.cancel (P := P) (contractPath a) (contractPath b) idx s)
          | cell a b c hc _ _ =>
            dsimp only
            rw [hcontract_append, hcontract_append, hcontract_append]
            exact Quot.sound (PresRel.rel (P := P) (contractPath a) (contractPath b) (contractPath c.2)
              (List.mem_map.mpr ⟨c, hc, rfl⟩)))
      map_one' := rfl
      map_mul' := by
        intro a b
        induction a using Quot.ind with | _ pa =>
        induction b using Quot.ind with | _ pb =>
        show Quot.mk (PresRel P) (contractPath (pa.1 ++ pb.1)) =
          Quot.mk (PresRel P) (contractPath pa.1 ++ contractPath pb.1)
        rw [hcontract_append] }
  let genLoop : Fin P.numGen → PathGroup Y v₀ := fun idx =>
    let e := nonTree[idx]
    let p : List (Fin Y.numEdge × Bool) :=
      treePath T (Y.src e) ++ [(e, true)] ++ invWord (treePath T (Y.tgt e))
    have hp : IsPath Y.src Y.tgt v₀ v₀ p :=
      isPath_append
        (isPath_append (treePath_valid T (Y.src e)) ⟨rfl, rfl⟩)
        (isPath_inv (treePath_valid T (Y.tgt e)))
    Quot.mk (PathRel Y v₀) ⟨p, hp⟩
  have heval_step : ∀ (u w : Fin Y.numVert) (s : Fin Y.numEdge × Bool)
      (hsrc : stepSrc Y.src Y.tgt s = u) (htgt : stepTgt Y.src Y.tgt s = w),
      let hloop : IsPath Y.src Y.tgt v₀ v₀ (treePath T u ++ [s] ++ invWord (treePath T w)) :=
        isPath_append (isPath_append (treePath_valid T u) ⟨hsrc, htgt⟩)
          (isPath_inv (treePath_valid T w))
      evalWord genLoop (contractStep s) =
        Quot.mk (PathRel Y v₀) ⟨treePath T u ++ [s] ++ invWord (treePath T w), hloop⟩ := by
    intro u w s hsrc htgt hloop
    rcases s with ⟨e, b⟩
    dsimp [contractStep]
    cases hopt : findIdxOpt e nonTree with
    | some idx =>
      have he : nonTree[idx.val] = e := findIdxOpt_some_get hopt
      cases b
      · simp only [evalWord, mul_one]
        change (genLoop idx)⁻¹ = _
        dsimp [genLoop]
        rw [pathGroup_inv_mk]
        congr 1
        apply Subtype.ext
        simp only [stepSrc, stepTgt, Bool.false_eq_true, ↓reduceIte] at hsrc htgt
        subst hsrc; subst htgt
        dsimp only
        rw [he]
        rw [invWord_append, invWord_append, invWord_invWord]; simp [invWord, List.append_assoc]
      · simp only [evalWord, mul_one]
        dsimp [genLoop]
        congr 1
        apply Subtype.ext
        simp only [stepSrc, stepTgt, ↓reduceIte] at hsrc htgt
        subst hsrc; subst htgt
        dsimp only
        rw [he]
    | none =>
      have hnot : e ∉ nonTree := findIdxOpt_eq_none_iff.mp hopt
      have htree : e ∈ treeEdgeList T := by
        dsimp [nonTree] at hnot
        rw [List.mem_filter] at hnot
        cases hc : (treeEdgeList T).contains e with
        | true => exact List.contains_iff_mem.mp hc
        | false =>
          exfalso
          apply hnot
          exact ⟨List.mem_finRange e, by rw [hc]; rfl⟩
      rcases (mem_treeEdgeList_iff T e).mp htree with ⟨vc, hvc, hevc⟩
      dsimp [evalWord]
      rcases hpe : T.parentEdge vc hvc with ⟨e', b'⟩
      rw [hpe] at hevc
      dsimp at hevc
      subst hevc
      have hptgt : stepTgt Y.src Y.tgt (e', b') = vc := hpe ▸ T.parentEdge_tgt vc hvc
      have hstep_vc : treePath T vc = treePath T (stepSrc Y.src Y.tgt (e', b')) ++ [(e', b')] := by
        have := treePath_step T vc hvc
        rwa [hpe] at this
      by_cases hb : b = b'
      · subst hb
        have hweq : w = vc := htgt.symm.trans hptgt
        have hueq : u = stepSrc Y.src Y.tgt (e', b) := hsrc.symm
        have heqpath : treePath T u ++ [(e', b)] ++ invWord (treePath T w) =
            treePath T vc ++ invWord (treePath T vc) := by
          rw [hueq, hweq, ← hstep_vc]
        have hcast :
            (Quot.mk (PathRel Y v₀) ⟨treePath T u ++ [(e', b)] ++ invWord (treePath T w), hloop⟩ :
              PathGroup Y v₀) =
            Quot.mk (PathRel Y v₀) ⟨treePath T vc ++ invWord (treePath T vc),
              isPath_append (treePath_valid T vc) (isPath_inv (treePath_valid T vc))⟩ := by
          congr 1; exact Subtype.ext heqpath
        exact (hcast.trans (pathGroup_inv_cancel_open (treePath T vc) (treePath_valid T vc))).symm
      · have hbn : b = !b' := by cases b <;> cases b' <;> simp at hb ⊢
        subst hbn
        have hsrc_flip : stepSrc Y.src Y.tgt (e', !b') = stepTgt Y.src Y.tgt (e', b') := by
          cases b' <;> rfl
        have htgt_flip : stepTgt Y.src Y.tgt (e', !b') = stepSrc Y.src Y.tgt (e', b') := by
          cases b' <;> rfl
        have hueq : u = vc := hsrc.symm.trans (hsrc_flip.trans hptgt)
        have hweq : w = stepSrc Y.src Y.tgt (e', b') := htgt.symm.trans htgt_flip
        have heqpath : treePath T u ++ [(e', !b')] ++ invWord (treePath T w) =
            treePath T w ++ [(e', b'), (e', !b')] ++ invWord (treePath T w) := by
          rw [hueq, hstep_vc, ← hweq]; simp [List.append_assoc]
        have hcancel := pathGroup_cancel_mid (Y := Y) (v₀ := v₀) (u := w) (w := vc) (e', b')
          (treePath_valid T w) hweq.symm hptgt (isPath_inv (treePath_valid T w))
        have hcast :
            (Quot.mk (PathRel Y v₀) ⟨treePath T u ++ [(e', !b')] ++ invWord (treePath T w), hloop⟩ :
              PathGroup Y v₀) =
            Quot.mk (PathRel Y v₀)
              ⟨treePath T w ++ [(e', b'), (e', !b')] ++ invWord (treePath T w),
                isPath_append (isPath_append (treePath_valid T w)
                  (isPath_step_back (e', b') hweq.symm hptgt))
                  (isPath_inv (treePath_valid T w))⟩ := by
          congr 1; exact Subtype.ext heqpath
        exact (hcast.trans (hcancel.trans (pathGroup_inv_cancel_open (treePath T w) (treePath_valid T w)))).symm
  have heval_path : ∀ (u v : Fin Y.numVert) (p : List (Fin Y.numEdge × Bool))
      (hp : IsPath Y.src Y.tgt u v p),
      evalWord genLoop (contractPath p) =
        Quot.mk (PathRel Y v₀) ⟨treePath T u ++ p ++ invWord (treePath T v),
          isPath_append (isPath_append (treePath_valid T u) hp) (isPath_inv (treePath_valid T v))⟩ := by
    intro u v p hp
    induction p generalizing u with
    | nil =>
      cases hp
      dsimp [contractPath, evalWord]
      have hcast :
          (Quot.mk (PathRel Y v₀) ⟨treePath T v ++ [] ++ invWord (treePath T v),
            isPath_append (isPath_append (treePath_valid T v) rfl) (isPath_inv (treePath_valid T v))⟩ :
            PathGroup Y v₀) =
          Quot.mk (PathRel Y v₀) ⟨treePath T v ++ invWord (treePath T v),
            isPath_append (treePath_valid T v) (isPath_inv (treePath_valid T v))⟩ := by
        congr 1; exact Subtype.ext (by simp)
      exact (hcast.trans (pathGroup_inv_cancel_open (treePath T v) (treePath_valid T v))).symm
    | cons s rest ih =>
      have hcons : contractPath (s :: rest) = contractStep s ++ contractPath rest := rfl
      rw [hcons, evalWord_append, heval_step u (stepTgt Y.src Y.tgt s) s hp.1 rfl,
          ih (stepTgt Y.src Y.tgt s) hp.2, pathGroup_mul_mk]
      let w := stepTgt Y.src Y.tgt s
      have hmid :
          (Quot.mk (PathRel Y v₀) ⟨(treePath T u ++ [s] ++ invWord (treePath T w)) ++
              (treePath T w ++ rest ++ invWord (treePath T v)),
            isPath_append
              (isPath_append (isPath_append (treePath_valid T u) ⟨hp.1, rfl⟩)
                (isPath_inv (treePath_valid T w)))
              (isPath_append (isPath_append (treePath_valid T w) hp.2)
                (isPath_inv (treePath_valid T v)))⟩ : PathGroup Y v₀) =
          Quot.mk (PathRel Y v₀) ⟨(treePath T u ++ [s]) ++
              (invWord (treePath T w) ++ invWord (invWord (treePath T w))) ++
              (rest ++ invWord (treePath T v)),
            isPath_append
              (isPath_append (isPath_append (treePath_valid T u) ⟨hp.1, rfl⟩)
                (isPath_append (isPath_inv (treePath_valid T w))
                  (isPath_inv (isPath_inv (treePath_valid T w)))))
              (isPath_append hp.2 (isPath_inv (treePath_valid T v)))⟩ := by
        congr 1; exact Subtype.ext (by dsimp; rw [invWord_invWord]; simp [List.append_assoc])
      have hres := pathGroup_cancel_r_inv (invWord (treePath T w))
        (isPath_inv (treePath_valid T w))
        (treePath T u ++ [s]) (rest ++ invWord (treePath T v))
        (isPath_append (treePath_valid T u) ⟨hp.1, rfl⟩)
        (isPath_append hp.2 (isPath_inv (treePath_valid T v)))
      have hfinal :
          (Quot.mk (PathRel Y v₀) ⟨(treePath T u ++ [s]) ++ (rest ++ invWord (treePath T v)),
            isPath_append (isPath_append (treePath_valid T u) ⟨hp.1, rfl⟩)
              (isPath_append hp.2 (isPath_inv (treePath_valid T v)))⟩ : PathGroup Y v₀) =
          Quot.mk (PathRel Y v₀) ⟨treePath T u ++ (s :: rest) ++ invWord (treePath T v),
            isPath_append (isPath_append (treePath_valid T u) hp)
              (isPath_inv (treePath_valid T v))⟩ := by
        congr 1; exact Subtype.ext (by simp [List.append_assoc])
      exact hmid.trans (hres.trans hfinal)
  let Ψ : PresentedGroup P →* PathGroup Y v₀ :=
    liftWordHom P genLoop (by
      intro r hr
      rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
      rw [heval_path c.1 c.1 c.2 (Y.cells2_valid c hc)]
      have hcell :
          (Quot.mk (PathRel Y v₀) ⟨treePath T c.1 ++ c.2 ++ invWord (treePath T c.1),
            isPath_append (isPath_append (treePath_valid T c.1) (Y.cells2_valid c hc))
              (isPath_inv (treePath_valid T c.1))⟩ : PathGroup Y v₀) =
          Quot.mk (PathRel Y v₀) ⟨treePath T c.1 ++ invWord (treePath T c.1),
            isPath_append (treePath_valid T c.1) (isPath_inv (treePath_valid T c.1))⟩ :=
        Quot.sound (PathRel.cell (treePath T c.1) (invWord (treePath T c.1)) c hc _ _)
      exact hcell.trans (pathGroup_inv_cancel_open (treePath T c.1) (treePath_valid T c.1)))
  refine ⟨P, ⟨Φ, bijective_of_inverses Ψ ?_ ?_⟩, ?_, hnonTree_len, List.length_map _⟩
  · intro x
    induction x using Quot.ind with | _ p =>
    change evalWord genLoop (contractPath p.1) = Quot.mk (PathRel Y v₀) p
    rw [heval_path v₀ v₀ p.1 p.2]
    congr 1
    apply Subtype.ext
    simp [treePath_root T, invWord]
  · intro y
    induction y using Quot.ind with | _ w =>
    rw [← evalWord_mk_self P w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨idx, b⟩
      have hgen : Φ (Ψ (Quot.mk (PresRel P) [(idx, true)])) = Quot.mk (PresRel P) [(idx, true)] := by
        have hψ : Ψ (Quot.mk (PresRel P) [(idx, true)]) = genLoop idx := by
          show evalWord genLoop [(idx, true)] = genLoop idx
          dsimp [evalWord]
          exact mul_one _
        rw [hψ]
        change Quot.mk (PresRel P)
          (contractPath (treePath T (Y.src nonTree[idx]) ++ [(nonTree[idx], true)] ++
            invWord (treePath T (Y.tgt nonTree[idx])))) = _
        rw [hcontract_append, hcontract_append, hcontract_treePath, hcontract_inv_treePath]
        simp only [List.nil_append, List.append_nil]
        change Quot.mk (PresRel P) (contractStep (nonTree[idx], true) ++ []) = _
        dsimp [contractStep]
        have hfind : findIdxOpt nonTree[idx.val] nonTree = some idx := findIdxOpt_get hnonTree_nodup idx
        rw [hfind]
        simp
      cases b
      · dsimp [evalWord]
        rw [map_mul, map_mul, map_inv, map_inv, hgen, ih]
      · dsimp [evalWord]
        rw [map_mul, map_mul, hgen, ih]
  · dsimp [eulerChar, presComplex, P]
    rw [List.length_map, List.length_map]
    have hv : 0 < Y.numVert := v₀.pos
    omega

-- Part 2: Wedging with m copies of S²
private lemma wedgeS2_equiv_and_euler (P : FinPresentation) (m : Nat) :
    (∃ e : PresentedGroup P →* PresentedGroup (wedgeS2 P m), Function.Bijective e) ∧
    eulerChar (presComplex (wedgeS2 P m)) = eulerChar (presComplex P) + (m : Int) := by
  let Φ : PresentedGroup P →* PresentedGroup (wedgeS2 P m) :=
    liftWordHom P (fun g => Quot.mk (PresRel (wedgeS2 P m)) [(g, true)]) (by
      intro r hr
      exact (evalWord_mk_self (wedgeS2 P m) r).trans
        (presGroup_rel_eq_one (wedgeS2 P m) (List.mem_append_right _ hr)))
  let Ψ : PresentedGroup (wedgeS2 P m) →* PresentedGroup P :=
    liftWordHom (wedgeS2 P m) (fun g => Quot.mk (PresRel P) [(g, true)]) (by
      intro r hr
      refine (evalWord_mk_self P r).trans ?_
      rcases List.mem_append.mp hr with hrep | hrel
      · have hnil : r = [] := List.eq_of_mem_replicate hrep
        subst hnil; rfl
      · exact presGroup_rel_eq_one P hrel)
  refine ⟨⟨Φ, bijective_of_inverses Ψ ?_ ?_⟩, ?_⟩
  · intro x
    induction x using Quot.ind with | _ w =>
    rw [← evalWord_mk_self P w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
      · rw [map_mul, map_mul, ih]; rfl
  · intro y
    induction y using Quot.ind with | _ w =>
    rw [← evalWord_mk_self (wedgeS2 P m) w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
      · rw [map_mul, map_mul, ih]; rfl
  · dsimp [eulerChar, presComplex, wedgeS2]
    rw [List.length_map, List.length_map, List.length_append, List.length_replicate]
    omega

-- Part 3: PresComplex fundamental group equals PresentedGroup + fixed-presentation wedge obstruction
private lemma presComplex_isPath_all (P : FinPresentation) (w : Word P.numGen) :
    IsPath (presComplex P).src (presComplex P).tgt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨g, b⟩
    cases b <;> exact ⟨rfl, ih⟩

private lemma presComplex_pi1_iso (P : FinPresentation) :
    ∃ e : PresentedGroup P →* PathGroup (presComplex P) ⟨0, Nat.zero_lt_one⟩,
      Function.Bijective e := by
  let v0 : Fin (presComplex P).numVert := ⟨0, Nat.zero_lt_one⟩
  let Φ : PresentedGroup P →* PathGroup (presComplex P) v0 :=
    liftWordHom P (fun g => Quot.mk (PathRel (presComplex P) v0) ⟨[(g, true)], presComplex_isPath_all P _⟩) (by
      intro r hr
      have hmk : ∀ w : Word P.numGen,
          evalWord (fun g => Quot.mk (PathRel (presComplex P) v0)
            ⟨[(g, true)], presComplex_isPath_all P _⟩) w =
          Quot.mk (PathRel (presComplex P) v0) ⟨w, presComplex_isPath_all P w⟩ := by
        intro w
        induction w with
        | nil => rfl
        | cons s rest ih =>
          rcases s with ⟨g, b⟩
          cases b
          · dsimp [evalWord]
            rw [ih, pathGroup_inv_mk, pathGroup_mul_mk]
            rfl
          · dsimp [evalWord]
            rw [ih, pathGroup_mul_mk]
            rfl
      refine (hmk r).trans ?_
      have hpr : IsPath (presComplex P).src (presComplex P).tgt v0 v0 ([] ++ (v0, r).2 ++ []) :=
        presComplex_isPath_all P ([] ++ (v0, r).2 ++ [])
      have hnil : IsPath (presComplex P).src (presComplex P).tgt v0 v0 ([] ++ []) := rfl
      have hcell := PathRel.cell (Y := presComplex P) (v₀ := v0) [] [] (v0, r)
        (List.mem_map.mpr ⟨r, hr, rfl⟩) hpr hnil
      have hcast :
          (⟨[] ++ (v0, r).2 ++ [], hpr⟩ : ClosedPath (presComplex P) v0) =
          ⟨r, presComplex_isPath_all P r⟩ := Subtype.ext (List.append_nil r)
      exact (congrArg (Quot.mk (PathRel (presComplex P) v0)) hcast.symm).trans (Quot.sound hcell))
  let Ψ : PathGroup (presComplex P) v0 →* PresentedGroup P :=
    @MonoidHom.mk (PathGroup (presComplex P) v0) (PresentedGroup P) _ _
      (@OneHom.mk (PathGroup (presComplex P) v0) (PresentedGroup P) _ _
        (Quot.lift (fun p => Quot.mk (PresRel P) p.1) (by
          intro p₁ p₂ h
          induction h with
          | refl _ => rfl
          | symm _ ih => exact ih.symm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          | cancel a b e s _ _ => exact Quot.sound (PresRel.cancel a b e s)
          | cell a b c hc _ _ =>
            rcases List.mem_map.mp hc with ⟨r, hr, rfl⟩
            exact Quot.sound (PresRel.rel a b r hr)))
        rfl)
      (by
        intro a b
        induction a using Quot.ind with | _ pa =>
        induction b using Quot.ind with | _ pb => rfl)
  refine ⟨Φ, bijective_of_inverses Ψ ?_ ?_⟩
  · intro x
    induction x using Quot.ind with | _ w =>
    rw [← evalWord_mk_self P w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
      · rw [map_mul, map_mul, ih]; rfl
  · intro y
    induction y using Quot.ind with | _ p =>
    rcases p with ⟨w, hw⟩
    change Φ (Quot.mk (PresRel P) w) = Quot.mk (PathRel (presComplex P) v0) ⟨w, hw⟩
    rw [← evalWord_mk_self P w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_inv, ih (presComplex_isPath_all P rest)]
        change (Quot.mk (PathRel (presComplex P) v0) ⟨[(g, true)], _⟩)⁻¹ * _ = _
        rw [pathGroup_inv_mk, pathGroup_mul_mk]
        rfl
      · rw [map_mul, ih (presComplex_isPath_all P rest)]
        change Quot.mk (PathRel (presComplex P) v0) ⟨[(g, true)], _⟩ * _ = _
        rw [pathGroup_mul_mk]
        rfl

private lemma fixed_wedge_obstruction (P : FinPresentation) :
    (∃ e : PresentedGroup (wedgeS2 P 1) →* PathGroup (presComplex P) ⟨0, Nat.zero_lt_one⟩,
      Function.Bijective e) ∧
    ∀ m : Nat,
      eulerChar (presComplex (wedgeS2 (wedgeS2 P 1) m)) ≠ eulerChar (presComplex P) := by
  constructor
  · rcases presComplex_pi1_iso P with ⟨e₂, he₂⟩
    let e₁ : PresentedGroup P →* PresentedGroup (wedgeS2 P 1) :=
      liftWordHom P (fun g => Quot.mk (PresRel (wedgeS2 P 1)) [(g, true)]) (by
        intro r hr
        exact (evalWord_mk_self (wedgeS2 P 1) r).trans
          (presGroup_rel_eq_one (wedgeS2 P 1) (List.mem_append_right _ hr)))
    let Ψ : PresentedGroup (wedgeS2 P 1) →* PresentedGroup P :=
      liftWordHom (wedgeS2 P 1) (fun g => Quot.mk (PresRel P) [(g, true)]) (by
        intro r hr
        refine (evalWord_mk_self P r).trans ?_
        rcases List.mem_append.mp hr with hrep | hrel
        · have hnil : r = [] := List.eq_of_mem_replicate hrep
          subst hnil; rfl
        · exact presGroup_rel_eq_one P hrel)
    have hΨ_bij : Function.Bijective Ψ := by
      refine bijective_of_inverses e₁ ?_ ?_
      · intro y
        induction y using Quot.ind with | _ w =>
        rw [← evalWord_mk_self (wedgeS2 P 1) w]
        induction w with
        | nil => rfl
        | cons s rest ih =>
          rcases s with ⟨g, b⟩
          cases b <;> dsimp [evalWord]
          · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
          · rw [map_mul, map_mul, ih]; rfl
      · intro x
        induction x using Quot.ind with | _ w =>
        rw [← evalWord_mk_self P w]
        induction w with
        | nil => rfl
        | cons s rest ih =>
          rcases s with ⟨g, b⟩
          cases b <;> dsimp [evalWord]
          · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
          · rw [map_mul, map_mul, ih]; rfl
    exact ⟨e₂.comp Ψ, he₂.comp hΨ_bij⟩
  · intro m
    have h1 := (wedgeS2_equiv_and_euler (wedgeS2 P 1) m).2
    have h2 := (wedgeS2_equiv_and_euler P 1).2
    omega

-- Part 4: Elementary Tietze relator addition
private lemma tietze_add_relator (P : FinPresentation) (r : Word P.numGen)
    (hr : Quot.mk (PresRel P) r = (1 : PresentedGroup P)) :
    let P' : FinPresentation := ⟨P.numGen, r :: P.relators⟩
    (∃ e : PresentedGroup P →* PresentedGroup P', Function.Bijective e) ∧
    eulerChar (presComplex P') = eulerChar (presComplex P) + 1 := by
  intro P'
  let Φ : PresentedGroup P →* PresentedGroup P' :=
    liftWordHom P (fun g => Quot.mk (PresRel P') [(g, true)]) (by
      intro u hu
      exact (evalWord_mk_self P' u).trans (presGroup_rel_eq_one P' (List.mem_cons_of_mem r hu)))
  let Ψ : PresentedGroup P' →* PresentedGroup P :=
    liftWordHom P' (fun g => Quot.mk (PresRel P) [(g, true)]) (by
      intro u hu
      refine (evalWord_mk_self P u).trans ?_
      rcases List.mem_cons.mp hu with hru | hmem
      · rw [hru]; exact hr
      · exact presGroup_rel_eq_one P hmem)
  refine ⟨⟨Φ, bijective_of_inverses Ψ ?_ ?_⟩, ?_⟩
  · intro x
    induction x using Quot.ind with | _ w =>
    rw [← evalWord_mk_self P w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
      · rw [map_mul, map_mul, ih]; rfl
  · intro y
    induction y using Quot.ind with | _ w =>
    rw [← evalWord_mk_self P' w]
    induction w with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, ih]; rfl
      · rw [map_mul, map_mul, ih]; rfl
  · dsimp [eulerChar, presComplex, P']
    rw [List.length_map, List.length_map, List.length_cons]
    omega

-- Part 5: Elementary Tietze generator expansion
private lemma evalWord_map {m₁ m₂ : Nat} {G : Type} [Group G]
    (h : Fin m₁ → Fin m₂) (f : Fin m₂ → G) (w : Word m₁) :
    evalWord f (w.map fun s => (h s.1, s.2)) = evalWord (fun g => f (h g)) w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨g, b⟩
    cases b <;> simp [evalWord, ih]

private lemma tietze_add_generator (P : FinPresentation) (w : Word P.numGen) :
    (∃ e : PresentedGroup P →* PresentedGroup (addGenWithDef P w), Function.Bijective e) ∧
    eulerChar (presComplex (addGenWithDef P w)) = eulerChar (presComplex P) := by
  let liftGen : Fin P.numGen → Fin (addGenWithDef P w).numGen :=
    fun g => ⟨g.val, Nat.lt_succ_of_lt g.isLt⟩
  let newGen : Fin (addGenWithDef P w).numGen := ⟨P.numGen, Nat.lt_succ_self P.numGen⟩
  let Φ : PresentedGroup P →* PresentedGroup (addGenWithDef P w) :=
    liftWordHom P (fun g => Quot.mk (PresRel (addGenWithDef P w)) [(liftGen g, true)]) (by
      intro r hr
      change evalWord (fun g => Quot.mk (PresRel (addGenWithDef P w)) [(liftGen g, true)]) r = 1
      rw [← evalWord_map liftGen (fun g => Quot.mk (PresRel (addGenWithDef P w)) [(g, true)]) r,
          evalWord_mk_self (addGenWithDef P w)]
      have hmem : r.map (fun s => (liftGen s.1, s.2)) ∈ (addGenWithDef P w).relators :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact presGroup_rel_eq_one (addGenWithDef P w) hmem)
  let evalBack : Fin (addGenWithDef P w).numGen → PresentedGroup P := fun g =>
    if hlt : g.val < P.numGen then Quot.mk (PresRel P) [(⟨g.val, hlt⟩, true)]
    else Quot.mk (PresRel P) w
  have hevalBack_lift : ∀ g : Fin P.numGen,
      evalBack (liftGen g) = Quot.mk (PresRel P) [(g, true)] := by
    intro g
    dsimp only [evalBack, liftGen]
    rw [dif_pos g.isLt]
  have hevalBack_new : evalBack newGen = Quot.mk (PresRel P) w := by
    dsimp only [evalBack, newGen]
    rw [dif_neg (Nat.lt_irrefl P.numGen)]
  let Ψ : PresentedGroup (addGenWithDef P w) →* PresentedGroup P :=
    liftWordHom (addGenWithDef P w) evalBack (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · change evalWord evalBack ([(newGen, true)] ++
            (invWord w).map fun s => (liftGen s.1, s.2)) = 1
        rw [evalWord_append, evalWord_map]
        have hf : (fun g : Fin P.numGen => evalBack (liftGen g)) =
            (fun g : Fin P.numGen => Quot.mk (PresRel P) [(g, true)]) :=
          funext hevalBack_lift
        rw [hf, evalWord_invWord, evalWord_mk_self]
        dsimp [evalWord]
        rw [mul_one, hevalBack_new, mul_inv_cancel_gen]
      · rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩
        change evalWord evalBack (u.map fun s => (liftGen s.1, s.2)) = 1
        rw [evalWord_map]
        have hf : (fun g : Fin P.numGen => evalBack (liftGen g)) =
            (fun g : Fin P.numGen => Quot.mk (PresRel P) [(g, true)]) :=
          funext hevalBack_lift
        rw [hf, evalWord_mk_self]
        exact presGroup_rel_eq_one P hu)
  refine ⟨⟨Φ, bijective_of_inverses Ψ ?_ ?_⟩, ?_⟩
  · intro x
    induction x using Quot.ind with | _ u =>
    rw [← evalWord_mk_self P u]
    induction u with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      have hg : Ψ (Φ (Quot.mk (PresRel P) [(g, true)])) = Quot.mk (PresRel P) [(g, true)] := by
        change evalWord evalBack [(liftGen g, true)] = _
        dsimp [evalWord]
        rw [mul_one, hevalBack_lift]
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, hg, ih]
      · rw [map_mul, map_mul, hg, ih]
  · intro y
    induction y using Quot.ind with | _ u =>
    rw [← evalWord_mk_self (addGenWithDef P w) u]
    induction u with
    | nil => rfl
    | cons s rest ih =>
      rcases s with ⟨g, b⟩
      have hg : Φ (Ψ (Quot.mk (PresRel (addGenWithDef P w)) [(g, true)])) =
          Quot.mk (PresRel (addGenWithDef P w)) [(g, true)] := by
        change Φ (evalBack g * 1) = _
        rw [mul_one]
        by_cases hlt : g.val < P.numGen
        · have hbg : evalBack g = Quot.mk (PresRel P) [(⟨g.val, hlt⟩, true)] := by
            dsimp only [evalBack]; rw [dif_pos hlt]
          rw [hbg]
          change Quot.mk (PresRel (addGenWithDef P w)) [(liftGen ⟨g.val, hlt⟩, true)] * 1 = _
          rw [mul_one]
        · have hge : g = newGen := by
            apply Fin.ext
            have hglt : g.val < P.numGen + 1 := g.isLt
            dsimp only [newGen]
            omega
          subst hge
          rw [hevalBack_new]
          have hΦw : Φ (Quot.mk (PresRel P) w) =
              Quot.mk (PresRel (addGenWithDef P w)) (w.map fun t => (liftGen t.1, t.2)) := by
            change evalWord (fun t => Quot.mk (PresRel (addGenWithDef P w)) [(liftGen t, true)]) w = _
            rw [← evalWord_map liftGen
                (fun t => Quot.mk (PresRel (addGenWithDef P w)) [(t, true)]) w,
                evalWord_mk_self (addGenWithDef P w)]
          rw [hΦw]
          let w' : Word (addGenWithDef P w).numGen := w.map fun t => (liftGen t.1, t.2)
          have hrel_def :
              (Quot.mk (PresRel (addGenWithDef P w)) [(newGen, true)] :
                PresentedGroup (addGenWithDef P w)) *
                (Quot.mk (PresRel (addGenWithDef P w)) w')⁻¹ = 1 := by
            have hinv : invWord w' = (invWord w).map fun t => (liftGen t.1, t.2) := by
              simp only [w', invWord, List.map_reverse, List.map_map]
              rfl
            change Quot.mk (PresRel (addGenWithDef P w)) ([(newGen, true)] ++ invWord w') = 1
            rw [hinv]
            have hmem : ([(newGen, true)] ++
                (invWord w).map fun t => (liftGen t.1, t.2)) ∈ (addGenWithDef P w).relators :=
              List.mem_cons_self ..
            exact presGroup_rel_eq_one (addGenWithDef P w) hmem
          calc (Quot.mk (PresRel (addGenWithDef P w)) w' : PresentedGroup (addGenWithDef P w))
              = 1 * Quot.mk (PresRel (addGenWithDef P w)) w' := (one_mul _).symm
            _ = (Quot.mk (PresRel (addGenWithDef P w)) [(newGen, true)] *
                  (Quot.mk (PresRel (addGenWithDef P w)) w')⁻¹) *
                Quot.mk (PresRel (addGenWithDef P w)) w' := by rw [hrel_def]
            _ = Quot.mk (PresRel (addGenWithDef P w)) [(newGen, true)] *
                  ((Quot.mk (PresRel (addGenWithDef P w)) w')⁻¹ *
                    Quot.mk (PresRel (addGenWithDef P w)) w') := mul_assoc _ _ _
            _ = Quot.mk (PresRel (addGenWithDef P w)) [(newGen, true)] := by
                rw [inv_mul_cancel, mul_one]
      cases b <;> dsimp [evalWord]
      · rw [map_mul, map_mul, map_inv, map_inv, hg, ih]
      · rw [map_mul, map_mul, hg, ih]
  · dsimp [eulerChar, presComplex, addGenWithDef]
    rw [List.length_map, List.length_map, List.length_cons, List.length_map]
    omega

end OMA.P_mo_431739

theorem OMA.solution : type_of% @OMA.S_mo_431739.main :=
  ⟨OMA.P_mo_431739.spanning_tree_contraction,
    OMA.P_mo_431739.wedgeS2_equiv_and_euler,
    OMA.P_mo_431739.fixed_wedge_obstruction,
    OMA.P_mo_431739.tietze_add_relator,
    OMA.P_mo_431739.tietze_add_generator⟩
