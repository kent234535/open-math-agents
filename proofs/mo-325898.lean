import OMAStatements.S_mo_325898

namespace OMA.P_mo_325898

open OMA.S_mo_325898

section StratumDeformationRetract

private lemma part1_deformRetract (R : Type) [CommRing R] (d : Nat) (G : DualGraph) :
    (∀ p : StratumSpace R d G, deformRetract d G 0 p = p) ∧
    (∀ p : StratumSpace R d G,
      deformRetract d G 1 p = embedGraph d G (retractToGraph d G p)) ∧
    (∀ (s : R) (g : DualGraphSpace R G),
      deformRetract d G s (embedGraph d G g) = embedGraph d G g) ∧
    (∀ g : DualGraphSpace R G,
      retractToGraph d G (embedGraph d G g) = g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    induction p using Quot.ind with
    | _ raw =>
        cases raw with
        | cellD v x =>
            change Quot.mk _ (RawStratumPoint.cellD v (fun i => (1 - (0 : R)) * x i)) = Quot.mk _ (RawStratumPoint.cellD v x)
            have hx : (fun i => (1 - (0 : R)) * x i) = x := by
              funext i
              have h10 : (1 : R) - 0 = 1 := by
                rw [sub_eq_add_neg]
                have hz : -(0 : R) = 0 := by
                  rw [← zero_add (-(0 : R)), add_neg_cancel]
                rw [hz, add_zero]
              rw [h10, one_mul]
            rw [hx]
        | cellCodim1 e t y =>
            change Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun i => (1 - (0 : R)) * y i)) =
              Quot.mk _ (RawStratumPoint.cellCodim1 e t y)
            have hy : (fun i => (1 - (0 : R)) * y i) = y := by
              funext i
              have h10 : (1 : R) - 0 = 1 := by
                rw [sub_eq_add_neg]
                have hz : -(0 : R) = 0 := by
                  rw [← zero_add (-(0 : R)), add_neg_cancel]
                rw [hz, add_zero]
              rw [h10, one_mul]
            rw [hy]
  · intro p
    induction p using Quot.ind with
    | _ raw =>
        cases raw with
        | cellD v x =>
            change Quot.mk _ (RawStratumPoint.cellD v (fun i => (1 - (1 : R)) * x i)) =
              Quot.mk _ (RawStratumPoint.cellD v (fun _ => 0))
            have hx : (fun i => (1 - (1 : R)) * x i) = (fun _ => 0) := by
              funext i
              rw [sub_self, zero_mul]
            rw [hx]
        | cellCodim1 e t y =>
            change Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun i => (1 - (1 : R)) * y i)) =
              Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun _ => 0))
            have hy : (fun i => (1 - (1 : R)) * y i) = (fun _ => 0) := by
              funext i
              rw [sub_self, zero_mul]
            rw [hy]
  · intro s g
    induction g using Quot.ind with
    | _ raw =>
        cases raw with
        | vertex v =>
            change Quot.mk _ (RawStratumPoint.cellD v (fun _ => (1 - s) * (0 : R))) =
              Quot.mk _ (RawStratumPoint.cellD v (fun _ => 0))
            have hx : (fun _ : Fin d => (1 - s) * (0 : R)) = (fun _ => 0) :=
              funext (fun _ => mul_zero _)
            rw [hx]
        | edgePt e t =>
            change Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun _ => (1 - s) * (0 : R))) =
              Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun _ => 0))
            have hy : (fun _ : Fin (d - 1) => (1 - s) * (0 : R)) = (fun _ => 0) :=
              funext (fun _ => mul_zero _)
            rw [hy]
  · intro g
    induction g using Quot.ind with
    | _ raw =>
        cases raw with
        | vertex _ => rfl
        | edgePt _ _ => rfl

end StratumDeformationRetract

section PathHomotopyTheory

private lemma rev_rev {G : DualGraph} (e : OrientedEdge G) : e.rev.rev = e := by
  cases e with
  | mk _ fwd => cases fwd <;> rfl

private lemma start_rev {G : DualGraph} (e : OrientedEdge G) : e.rev.start = e.finish := by
  cases e with
  | mk _ fwd => cases fwd <;> rfl

private lemma finish_rev {G : DualGraph} (e : OrientedEdge G) : e.rev.finish = e.start := by
  cases e with
  | mk _ fwd => cases fwd <;> rfl

private lemma isWalk_append {G : DualGraph} {u w v : Fin G.numV}
    {p q : List (OrientedEdge G)} (hp : IsWalk G u w p) (hq : IsWalk G w v q) :
    IsWalk G u v (p ++ q) := by
  induction p generalizing u with
  | nil => cases hp; exact hq
  | cons e rest ih => exact ⟨hp.1, ih hp.2⟩

private lemma revPath_cons {G : DualGraph} (e : OrientedEdge G) (rest : List (OrientedEdge G)) :
    revPath (e :: rest) = revPath rest ++ [e.rev] := by
  simp [revPath]

private lemma revPath_append {G : DualGraph} (p q : List (OrientedEdge G)) :
    revPath (p ++ q) = revPath q ++ revPath p := by
  simp [revPath]

private lemma isWalk_rev {G : DualGraph} {u v : Fin G.numV} {p : List (OrientedEdge G)}
    (hp : IsWalk G u v p) : IsWalk G v u (revPath p) := by
  induction p generalizing u with
  | nil => cases hp; rfl
  | cons e rest ih =>
      rw [revPath_cons]
      exact isWalk_append (ih hp.2) ⟨start_rev e, by rw [finish_rev, hp.1]; rfl⟩

private lemma consReduce_isReduced {G : DualGraph} (e : OrientedEdge G)
    (p : List (OrientedEdge G)) (hp : IsReduced p) :
    IsReduced (consReduce e p) := by
  cases p with
  | nil => trivial
  | cons e' rest =>
      simp only [consReduce]
      split
      · cases rest with
        | nil => trivial
        | cons _ _ => exact hp.2
      · exact ⟨‹e' ≠ e.rev›, hp⟩

private lemma reducePath_isReduced {G : DualGraph} (p : List (OrientedEdge G)) :
    IsReduced (reducePath p) := by
  induction p with
  | nil => trivial
  | cons e rest ih => exact consReduce_isReduced e (reducePath rest) ih

private lemma consReduce_rev_cancel {G : DualGraph} (e : OrientedEdge G)
    (p : List (OrientedEdge G)) (hp : IsReduced p) :
    consReduce e (consReduce e.rev p) = p := by
  cases p with
  | nil => simp [consReduce]
  | cons c tl =>
      simp only [consReduce]
      rcases Decidable.em (c = e) with hc | hc
      · subst hc
        simp only [rev_rev, ↓reduceIte]
        cases tl with
        | nil => rfl
        | cons d tl2 =>
            have hne : d ≠ c.rev := hp.1
            simp [hne]
      · have hc' : c ≠ e.rev.rev := by rwa [rev_rev]
        simp [hc']

private lemma reducePath_of_isReduced {G : DualGraph} (p : List (OrientedEdge G))
    (hp : IsReduced p) : reducePath p = p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl =>
          have hih : reducePath (b :: tl) = b :: tl := ih hp.2
          change consReduce a (reducePath (b :: tl)) = a :: b :: tl
          rw [hih]
          have hne : b ≠ a.rev := hp.1
          simp [consReduce, hne]

private lemma pathHomotopic_append_left {G : DualGraph} {a₁ a₂ b : List (OrientedEdge G)}
    (h : PathHomotopic G a₁ a₂) : PathHomotopic G (a₁ ++ b) (a₂ ++ b) := by
  induction h with
  | rel hxy =>
      cases hxy with
      | cancel p q e =>
          have h1 : (p ++ e :: e.rev :: q) ++ b = p ++ e :: e.rev :: (q ++ b) := by
            simp [List.append_assoc]
          have h2 : (p ++ q) ++ b = p ++ (q ++ b) := List.append_assoc p q b
          rw [h1, h2]
          exact PathHomotopic.rel (.cancel p (q ++ b) e)
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

private lemma pathHomotopic_append_right {G : DualGraph} {a b₁ b₂ : List (OrientedEdge G)}
    (h : PathHomotopic G b₁ b₂) : PathHomotopic G (a ++ b₁) (a ++ b₂) := by
  induction h with
  | rel hxy =>
      cases hxy with
      | cancel p q e =>
          have h1 : a ++ (p ++ e :: e.rev :: q) = (a ++ p) ++ e :: e.rev :: q := by
            simp [List.append_assoc]
          have h2 : a ++ (p ++ q) = (a ++ p) ++ q := (List.append_assoc a p q).symm
          rw [h1, h2]
          exact PathHomotopic.rel (.cancel (a ++ p) q e)
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

private lemma pathHomotopic_append {G : DualGraph} {a₁ a₂ b₁ b₂ : List (OrientedEdge G)}
    (ha : PathHomotopic G a₁ a₂) (hb : PathHomotopic G b₁ b₂) :
    PathHomotopic G (a₁ ++ b₁) (a₂ ++ b₂) :=
  PathHomotopic.trans (pathHomotopic_append_left ha) (pathHomotopic_append_right hb)

private lemma pathHomotopic_consReduce {G : DualGraph} (e : OrientedEdge G)
    (p : List (OrientedEdge G)) : PathHomotopic G (e :: p) (consReduce e p) := by
  cases p with
  | nil => exact PathHomotopic.refl _
  | cons e' rest =>
      simp only [consReduce]
      split
      · rename_i heq
        subst heq
        exact PathHomotopic.rel (.cancel [] rest e)
      · exact PathHomotopic.refl _

private lemma pathHomotopic_reducePath {G : DualGraph} (p : List (OrientedEdge G)) :
    PathHomotopic G p (reducePath p) := by
  induction p with
  | nil => exact PathHomotopic.refl []
  | cons e rest ih =>
      have h1 : PathHomotopic G (e :: rest) (e :: reducePath rest) :=
        pathHomotopic_append_right (a := [e]) ih
      exact PathHomotopic.trans h1 (pathHomotopic_consReduce e (reducePath rest))

private lemma reducePath_eq_of_step {G : DualGraph} {p q : List (OrientedEdge G)}
    (h : EdgeHomotopyStep G p q) : reducePath p = reducePath q := by
  cases h with
  | cancel pre suf e =>
      induction pre with
      | nil =>
          simp only [List.nil_append, reducePath]
          exact consReduce_rev_cancel e (reducePath suf) (reducePath_isReduced suf)
      | cons z zs ih =>
          simp [reducePath, ih]

private lemma reducePath_eq_of_pathHomotopic {G : DualGraph} {p q : List (OrientedEdge G)}
    (h : PathHomotopic G p q) : reducePath p = reducePath q := by
  induction h with
  | rel hxy => exact reducePath_eq_of_step hxy
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma pathHomotopic_of_reducePath_eq {G : DualGraph} {p q : List (OrientedEdge G)}
    (h : reducePath p = reducePath q) : PathHomotopic G p q := by
  have hp : PathHomotopic G p (reducePath p) := pathHomotopic_reducePath p
  have hq : PathHomotopic G q (reducePath q) := pathHomotopic_reducePath q
  rw [h] at hp
  exact PathHomotopic.trans hp (PathHomotopic.symm hq)

private lemma pathHomotopic_rev_append_self {G : DualGraph} (p : List (OrientedEdge G)) :
    PathHomotopic G (revPath p ++ p) [] := by
  induction p with
  | nil => exact PathHomotopic.refl []
  | cons e rest ih =>
      rw [revPath_cons]
      have h1 : revPath rest ++ [e.rev] ++ e :: rest =
          revPath rest ++ e.rev :: e.rev.rev :: rest := by
        simp [rev_rev, List.append_assoc]
      rw [h1]
      exact PathHomotopic.trans (PathHomotopic.rel (.cancel (revPath rest) rest e.rev)) ih

private lemma pathHomotopic_self_append_rev {G : DualGraph} (p : List (OrientedEdge G)) :
    PathHomotopic G (p ++ revPath p) [] := by
  induction p with
  | nil => exact PathHomotopic.refl []
  | cons e rest ih =>
      rw [revPath_cons]
      have h1 : (e :: rest) ++ (revPath rest ++ [e.rev]) =
          [e] ++ (rest ++ revPath rest) ++ [e.rev] := by
        simp [List.append_assoc]
      rw [h1]
      have h2 : PathHomotopic G ([e] ++ (rest ++ revPath rest) ++ [e.rev])
          ([e] ++ [] ++ [e.rev]) :=
        pathHomotopic_append_left (pathHomotopic_append_right ih)
      exact PathHomotopic.trans h2 (PathHomotopic.rel (.cancel [] [] e))

private lemma pi1_isGroup (G : DualGraph) (v₀ : Fin G.numV) :
    IsGroup (Pi1 G v₀) (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
            apply Quot.sound
            dsimp only
            rw [List.append_assoc]
            exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        dsimp only
        rw [List.append_nil]
        exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        exact pathHomotopic_rev_append_self a.path
  · intro x
    induction x using Quot.ind with
    | _ a =>
        apply Quot.sound
        exact pathHomotopic_self_append_rev a.path

end PathHomotopyTheory

section FreeGroupTheory

private lemma sgen_inv_inv {S : Type} (g : SignedGen S) : g.inv.inv = g := by
  cases g with
  | mk _ p => cases p <;> rfl

private lemma consReduceWord_isReduced {S : Type} [DecidableEq S] (a : SignedGen S)
    (w : List (SignedGen S)) (hw : IsReducedWord w) :
    IsReducedWord (consReduceWord a w) := by
  cases w with
  | nil => trivial
  | cons b rest =>
      simp only [consReduceWord]
      split
      · cases rest with
        | nil => trivial
        | cons _ _ => exact hw.2
      · exact ⟨‹b ≠ a.inv›, hw⟩

private lemma reduceWord_isReduced {S : Type} [DecidableEq S] (w : List (SignedGen S)) :
    IsReducedWord (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons a rest ih => exact consReduceWord_isReduced a (reduceWord rest) ih

private lemma consReduceWord_inv_cancel {S : Type} [DecidableEq S] (a : SignedGen S)
    (w : List (SignedGen S)) (hw : IsReducedWord w) :
    consReduceWord a (consReduceWord a.inv w) = w := by
  cases w with
  | nil => simp [consReduceWord]
  | cons b tl =>
      simp only [consReduceWord]
      rcases Decidable.em (b = a) with hb | hb
      · subst hb
        simp only [sgen_inv_inv, ↓reduceIte]
        cases tl with
        | nil => rfl
        | cons c tl2 =>
            have hne : c ≠ b.inv := hw.1
            simp [hne]
      · have hb' : b ≠ a.inv.inv := by rwa [sgen_inv_inv]
        simp [hb']

private lemma reduceWord_of_isReduced {S : Type} [DecidableEq S] (w : List (SignedGen S))
    (hw : IsReducedWord w) : reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl =>
          have hih : reduceWord (b :: tl) = b :: tl := ih hw.2
          change consReduceWord a (reduceWord (b :: tl)) = a :: b :: tl
          rw [hih]
          have hne : b ≠ a.inv := hw.1
          simp [consReduceWord, hne]

private lemma reduceWord_append_right {S : Type} [DecidableEq S] (u v : List (SignedGen S)) :
    reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil =>
      simp only [List.nil_append]
      exact reduceWord_of_isReduced (reduceWord v) (reduceWord_isReduced v)
  | cons a rest ih =>
      simp [reduceWord, ih]

private lemma reduceWord_consReduceWord {S : Type} [DecidableEq S]
    (a : SignedGen S) (u v : List (SignedGen S)) (hu : IsReducedWord u) :
    reduceWord (consReduceWord a u ++ v) = reduceWord (a :: u ++ v) := by
  cases u with
  | nil => rfl
  | cons b rest =>
      simp only [consReduceWord]
      split
      · rename_i heq
        subst heq
        simp only [List.cons_append, reduceWord]
        exact (consReduceWord_inv_cancel a (reduceWord (rest ++ v)) (reduceWord_isReduced _)).symm
      · rfl

private lemma reduceWord_append_left {S : Type} [DecidableEq S] (u v : List (SignedGen S)) :
    reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
      simp only [reduceWord]
      rw [reduceWord_consReduceWord a (reduceWord rest) v (reduceWord_isReduced rest)]
      simp only [List.cons_append, reduceWord, ih]

private lemma reduceWord_cancel {S : Type} [DecidableEq S]
    (p q : List (SignedGen S)) (a : SignedGen S) :
    reduceWord (p ++ a :: a.inv :: q) = reduceWord (p ++ q) := by
  induction p with
  | nil =>
      simp only [List.nil_append, reduceWord]
      exact consReduceWord_inv_cancel a (reduceWord q) (reduceWord_isReduced q)
  | cons z zs ih =>
      simp [reduceWord, ih]

private lemma reduceWord_rev_append_self {S : Type} [DecidableEq S] (w : List (SignedGen S)) :
    reduceWord (revWord w ++ w) = [] := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      have hrev : revWord (a :: rest) = revWord rest ++ [a.inv] := by simp [revWord]
      rw [hrev]
      have h1 : revWord rest ++ [a.inv] ++ a :: rest =
          revWord rest ++ a.inv :: a.inv.inv :: rest := by
        simp [sgen_inv_inv, List.append_assoc]
      rw [h1, reduceWord_cancel]
      exact ih

private lemma reduceWord_self_append_rev {S : Type} [DecidableEq S] (w : List (SignedGen S)) :
    reduceWord (w ++ revWord w) = [] := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      have hrev : revWord (a :: rest) = revWord rest ++ [a.inv] := by simp [revWord]
      rw [hrev]
      have h1 : (a :: rest) ++ (revWord rest ++ [a.inv]) =
          [a] ++ (rest ++ revWord rest) ++ [a.inv] := by
        simp [List.append_assoc]
      rw [h1, ← reduceWord_append_left ([a] ++ (rest ++ revWord rest)) [a.inv],
          ← reduceWord_append_right [a] (rest ++ revWord rest), ih]
      simp [reduceWord, consReduceWord]

private lemma freeGroup_ext {S : Type} [DecidableEq S] {x y : FreeGroup S}
    (h : x.word = y.word) : x = y := by
  cases x; cases y; cases h; rfl

private def evalGen {S H : Type} (invH : H → H) (f : S → H) (g : SignedGen S) : H :=
  if g.pos then f g.gen else invH (f g.gen)

private def evalWord {S H : Type} (eH : H) (mulH : H → H → H) (invH : H → H) (f : S → H) :
    List (SignedGen S) → H
  | [] => eH
  | g :: rest => mulH (evalGen invH f g) (evalWord eH mulH invH f rest)

private lemma group_inv_inv {H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (x : H) : invH (invH x) = x := by
  rcases hG with ⟨hassoc, honeL, honeR, hinvL, hinvR⟩
  have h1 : mulH (invH (invH x)) (mulH (invH x) x) = invH (invH x) := by
    rw [hinvL, honeR]
  have h2 : mulH (invH (invH x)) (mulH (invH x) x) = x := by
    rw [← hassoc, hinvL, honeL]
  exact h1.symm.trans h2

private lemma group_inv_mul {H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (x y : H) :
    invH (mulH x y) = mulH (invH y) (invH x) := by
  rcases hG with ⟨hassoc, honeL, honeR, hinvL, hinvR⟩
  have h1 : mulH (mulH (invH y) (invH x)) (mulH x y) = eH := by
    rw [hassoc, ← hassoc (invH x) x y, hinvL, honeL, hinvL]
  have h2 : mulH (mulH (invH y) (invH x)) (mulH (mulH x y) (invH (mulH x y))) =
      mulH (invH y) (invH x) := by
    rw [hinvR, honeR]
  rw [← hassoc, h1, honeL] at h2
  exact h2

private lemma evalGen_inv {S H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (f : S → H) (g : SignedGen S) :
    evalGen invH f g.inv = invH (evalGen invH f g) := by
  cases g with
  | mk s p =>
      cases p
      · simp [evalGen, SignedGen.inv, group_inv_inv hG]
      · simp [evalGen, SignedGen.inv]

private lemma evalWord_append {S H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (f : S → H) (u v : List (SignedGen S)) :
    evalWord eH mulH invH f (u ++ v) =
      mulH (evalWord eH mulH invH f u) (evalWord eH mulH invH f v) := by
  induction u with
  | nil => simp [evalWord, hG.2.1]
  | cons g rest ih => simp [evalWord, ih, hG.1]

private lemma evalWord_consReduceWord {S H : Type} [DecidableEq S]
    {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (f : S → H) (a : SignedGen S) (w : List (SignedGen S)) :
    evalWord eH mulH invH f (consReduceWord a w) =
      mulH (evalGen invH f a) (evalWord eH mulH invH f w) := by
  cases w with
  | nil => rfl
  | cons b rest =>
      simp only [consReduceWord]
      split
      · rename_i heq
        subst heq
        simp only [evalWord, evalGen_inv hG, ← hG.1, hG.2.2.2.2, hG.2.1]
      · rfl

private lemma evalWord_reduceWord {S H : Type} [DecidableEq S]
    {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (f : S → H) (w : List (SignedGen S)) :
    evalWord eH mulH invH f (reduceWord w) = evalWord eH mulH invH f w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      simp only [reduceWord, evalWord_consReduceWord hG, ih, evalWord]

private lemma evalWord_revWord {S H : Type} {eH : H} {mulH : H → H → H} {invH : H → H}
    (hG : IsGroup H eH mulH invH) (f : S → H) (w : List (SignedGen S)) :
    evalWord eH mulH invH f (revWord w) = invH (evalWord eH mulH invH f w) := by
  induction w with
  | nil =>
      simp only [revWord, List.map_nil, List.reverse_nil, evalWord]
      have h1 : mulH eH (invH eH) = eH := hG.2.2.2.2 eH
      rw [hG.2.1] at h1
      exact h1.symm
  | cons a rest ih =>
      have hrev : revWord (a :: rest) = revWord rest ++ [a.inv] := by simp [revWord]
      rw [hrev, evalWord_append hG, ih, evalWord, evalWord, evalGen_inv hG, hG.2.2.1]
      exact (group_inv_mul hG _ _).symm

private lemma freeGroup_universal {S : Type} [DecidableEq S]
    (H : Type) (eH : H) (mulH : H → H → H) (invH : H → H)
    (hG : IsGroup H eH mulH invH) (f : S → H) :
    ∃ ext : FreeGroup S → H,
      (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext ∧
       ∀ s, ext (FreeGroup.of s) = f s) ∧
      ∀ ext' : FreeGroup S → H,
        (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext' ∧
         ∀ s, ext' (FreeGroup.of s) = f s) →
        ext' = ext := by
  let ext : FreeGroup S → H := fun x => evalWord eH mulH invH f x.word
  refine ⟨ext, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rfl
  · intro x y
    change evalWord eH mulH invH f (reduceWord (x.word ++ y.word)) =
      mulH (evalWord eH mulH invH f x.word) (evalWord eH mulH invH f y.word)
    rw [evalWord_reduceWord hG, evalWord_append hG]
  · intro x
    change evalWord eH mulH invH f (reduceWord (revWord x.word)) =
      invH (evalWord eH mulH invH f x.word)
    rw [evalWord_reduceWord hG, evalWord_revWord hG]
  · intro s
    simp [ext, FreeGroup.of, evalWord, evalGen, hG.2.2.1]
  · intro ext' ⟨⟨hone', hmul', hinv'⟩, hof'⟩
    funext x
    rcases x with ⟨w, hw⟩
    change ext' ⟨w, hw⟩ = evalWord eH mulH invH f w
    induction w with
    | nil => exact hone'
    | cons a rest ih =>
        have hrest : IsReducedWord rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hw.2
        have hsplit : (⟨a :: rest, hw⟩ : FreeGroup S) =
            FreeGroup.mul ⟨[a], trivial⟩ ⟨rest, hrest⟩ := by
          apply freeGroup_ext
          change a :: rest = reduceWord (a :: rest)
          exact (reduceWord_of_isReduced (a :: rest) hw).symm
        rw [hsplit, hmul', ih hrest]
        congr 1
        cases a with
        | mk s p =>
            cases p
            · have hinvOf : (⟨[⟨s, false⟩], trivial⟩ : FreeGroup S) =
                  FreeGroup.inv (FreeGroup.of s) := by
                apply freeGroup_ext
                rfl
              rw [hinvOf, hinv', hof']
              rfl
            · exact hof' s

end FreeGroupTheory

section SpanningTreeBuilder

private structure TreeState (G : DualGraph) where
  visited : Fin G.numV → Bool
  inTree : Fin G.numE → Bool
  parent : Fin G.numV → Option (OrientedEdge G)
  depth : Fin G.numV → Nat

private def initTreeState (G : DualGraph) (v₀ : Fin G.numV) : TreeState G :=
  { visited := fun v => decide (v = v₀)
    inTree := fun _ => false
    parent := fun _ => none
    depth := fun _ => 0 }

private def findCrossingEdge (G : DualGraph) (st : TreeState G) : Option (Fin G.numE) :=
  (List.finRange G.numE).find? (fun e => st.visited (G.src e) != st.visited (G.tgt e))

private def stepTree (G : DualGraph) (st : TreeState G) : TreeState G :=
  match findCrossingEdge G st with
  | none => st
  | some e =>
      if st.visited (G.src e) then
        let w := G.tgt e
        let u := G.src e
        let oe : OrientedEdge G := ⟨e, false⟩
        { visited := fun v => if v = w then true else st.visited v
          inTree := fun e' => if e' = e then true else st.inTree e'
          parent := fun v => if v = w then some oe else st.parent v
          depth := fun v => if v = w then st.depth u + 1 else st.depth v }
      else
        let w := G.src e
        let u := G.tgt e
        let oe : OrientedEdge G := ⟨e, true⟩
        { visited := fun v => if v = w then true else st.visited v
          inTree := fun e' => if e' = e then true else st.inTree e'
          parent := fun v => if v = w then some oe else st.parent v
          depth := fun v => if v = w then st.depth u + 1 else st.depth v }

private def iterStepTree (G : DualGraph) : Nat → TreeState G → TreeState G
  | 0, st => st
  | n + 1, st => iterStepTree G n (stepTree G st)

private structure TreeInv (G : DualGraph) (v₀ : Fin G.numV) (st : TreeState G) : Prop where
  rootVisited : st.visited v₀ = true
  rootParent : st.parent v₀ = none
  rootDepth : st.depth v₀ = 0
  unvisitedParent : ∀ v, st.visited v = false → st.parent v = none
  visitedParent : ∀ v, st.visited v = true → v ≠ v₀ → ∃ oe, st.parent v = some oe
  parentProps : ∀ v oe, st.parent v = some oe →
      oe.start = v ∧ st.visited oe.finish = true ∧ st.depth oe.finish < st.depth v ∧
      st.inTree oe.edge = true
  treeEdgeParent : ∀ e, st.inTree e = true →
      ∃ v oe, st.parent v = some oe ∧ oe.edge = e
  countEq : countTrue G.numE st.inTree + 1 = countTrue G.numV st.visited

private lemma countP_update_true {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (x : α) (hmem : x ∈ l) (hfalse : p x = false) :
    l.countP (fun y => if y = x then true else p y) = l.countP p + 1 := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.countP_cons]
      rcases Decidable.em (a = x) with hax | hax
      · subst hax
        simp only [↓reduceIte, hfalse, Bool.false_eq_true]
        have hrest : rest.countP (fun y => if y = a then true else p y) = rest.countP p := by
          apply List.countP_congr
          intro y hy
          have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
          simp [hne]
        rw [hrest]
      · have hxrest : x ∈ rest := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hax
          | inr h => exact h
        simp only [hax, ↓reduceIte]
        rw [ih hnd.2 hxrest]
        cases p a <;> omega

private lemma countTrue_update_true {n : Nat} (p : Fin n → Bool) (x : Fin n)
    (hfalse : p x = false) :
    countTrue n (fun y => if y = x then true else p y) = countTrue n p + 1 :=
  countP_update_true (List.finRange n) (List.nodup_finRange n) p x (List.mem_finRange x) hfalse

private lemma countTrue_le (n : Nat) (p : Fin n → Bool) : countTrue n p ≤ n := by
  unfold countTrue
  have h := List.countP_le_length (p := p) (l := List.finRange n)
  rw [List.length_finRange] at h
  exact h

private lemma countTrue_add_countFalse (n : Nat) (p : Fin n → Bool) :
    countTrue n p + countFalse n p = n := by
  unfold countTrue countFalse
  have h : ∀ (l : List (Fin n)), l.countP p + l.countP (fun i => !p i) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
        simp only [List.countP_cons, List.length_cons]
        cases p a <;> simp <;> omega
  rw [h, List.length_finRange]

private lemma countTrue_eq_all {n : Nat} (p : Fin n → Bool) (h : countTrue n p = n) :
    ∀ x : Fin n, p x = true := by
  intro x
  cases hpx : p x
  · exfalso
    have hlt : countTrue n p + 1 ≤ n := by
      rw [← countTrue_update_true p x hpx]
      exact countTrue_le n _
    omega
  · rfl

private lemma initTreeState_inv (G : DualGraph) (v₀ : Fin G.numV) :
    TreeInv G v₀ (initTreeState G v₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initTreeState]
  · rfl
  · rfl
  · intro _ _; rfl
  · intro v hv hne
    simp [initTreeState, hne] at hv
  · intro _ _ h; cases h
  · intro _ h; cases h
  · have hE : countTrue G.numE (fun _ => false) = 0 := by
      unfold countTrue
      rw [List.countP_eq_zero]
      intro _ _
      simp
    have hV : countTrue G.numV (fun v => decide (v = v₀)) = 1 := by
      have hupd := countTrue_update_true (fun _ : Fin G.numV => false) v₀ rfl
      have h0 : countTrue G.numV (fun _ => false) = 0 := by
        unfold countTrue
        rw [List.countP_eq_zero]
        intro _ _
        simp
      have heq : (fun v : Fin G.numV => decide (v = v₀)) =
          (fun y => if y = v₀ then true else false) := by
        funext v
        rcases Decidable.em (v = v₀) with h | h <;> simp [h]
      rw [heq, hupd, h0]
    simp [initTreeState, hE, hV]

private lemma crossing_edge_not_inTree {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (e : Fin G.numE)
    (hcross : st.visited (G.src e) != st.visited (G.tgt e)) :
    st.inTree e = false := by
  cases hin : st.inTree e
  · rfl
  · exfalso
    rcases hinv.treeEdgeParent e hin with ⟨v, oe, hpv, hedge⟩
    have hprops := hinv.parentProps v oe hpv
    have hvvis : st.visited v = true := by
      cases hv : st.visited v
      · have hnone := hinv.unvisitedParent v hv
        rw [hnone] at hpv
        cases hpv
      · rfl
    have hstart : st.visited oe.start = true := by rw [hprops.1]; exact hvvis
    have hfin : st.visited oe.finish = true := hprops.2.1
    cases oe with
    | mk ed fwd =>
        simp only at hedge
        subst hedge
        cases fwd
        · simp only [OrientedEdge.start, OrientedEdge.finish, Bool.false_eq_true, ↓reduceIte] at hstart hfin
          rw [hstart, hfin] at hcross
          cases hcross
        · simp only [OrientedEdge.start, OrientedEdge.finish, ↓reduceIte] at hstart hfin
          rw [hstart, hfin] at hcross
          cases hcross

private lemma extendTree_inv {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (e : Fin G.numE) (w u : Fin G.numV) (oe : OrientedEdge G)
    (hnotIn : st.inTree e = false) (hu : st.visited u = true) (hw : st.visited w = false)
    (hoe_edge : oe.edge = e) (hoe_start : oe.start = w) (hoe_fin : oe.finish = u) :
    TreeInv G v₀
      { visited := fun v => if v = w then true else st.visited v
        inTree := fun e' => if e' = e then true else st.inTree e'
        parent := fun v => if v = w then some oe else st.parent v
        depth := fun v => if v = w then st.depth u + 1 else st.depth v } := by
  have hwne : w ≠ v₀ := by
    intro heq
    rw [heq, hinv.rootVisited] at hw
    cases hw
  have hune : u ≠ w := by
    intro heq
    rw [heq, hw] at hu
    cases hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hwne.symm, hinv.rootVisited]
  · simp [hwne.symm, hinv.rootParent]
  · simp [hwne.symm, hinv.rootDepth]
  · intro v hv
    rcases Decidable.em (v = w) with hvw | hvw
    · subst hvw; simp at hv
    · simp only [hvw, ↓reduceIte] at hv ⊢
      exact hinv.unvisitedParent v hv
  · intro v hv hne
    rcases Decidable.em (v = w) with hvw | hvw
    · subst hvw; exact ⟨oe, by simp⟩
    · simp only [hvw, ↓reduceIte] at hv ⊢
      exact hinv.visitedParent v hv hne
  · intro v oe' hpv
    rcases Decidable.em (v = w) with hvw | hvw
    · subst hvw
      simp only [↓reduceIte, Option.some.injEq] at hpv
      subst hpv
      refine ⟨hoe_start, ?_, ?_, ?_⟩
      · simp [hoe_fin, hune, hu]
      · simp [hoe_fin, hune]
      · simp [hoe_edge]
    · simp only [hvw, ↓reduceIte] at hpv
      have hp := hinv.parentProps v oe' hpv
      have hfinNe : oe'.finish ≠ w := by
        intro h; rw [h, hw] at hp; cases hp.2.1
      refine ⟨hp.1, ?_, ?_, ?_⟩
      · simp [hfinNe, hp.2.1]
      · simp [hfinNe, hvw, hp.2.2.1]
      · rcases Decidable.em (oe'.edge = e) with hee | hee <;> simp [hee, hp.2.2.2]
  · intro e' he'
    rcases Decidable.em (e' = e) with hee | hee
    · subst hee; exact ⟨w, oe, by simp, hoe_edge⟩
    · simp only [hee, ↓reduceIte] at he'
      rcases hinv.treeEdgeParent e' he' with ⟨v, oe', hpv, hedge⟩
      have hvne : v ≠ w := by
        intro h; rw [h, hinv.unvisitedParent w hw] at hpv; cases hpv
      exact ⟨v, oe', by simp [hvne, hpv], hedge⟩
  · dsimp only
    rw [countTrue_update_true st.inTree e hnotIn,
        countTrue_update_true st.visited w hw, ← hinv.countEq]

private lemma stepTree_inv {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) : TreeInv G v₀ (stepTree G st) := by
  unfold stepTree
  cases hfind : findCrossingEdge G st with
  | none => exact hinv
  | some e =>
      dsimp only
      have hcross : (st.visited (G.src e) != st.visited (G.tgt e)) = true :=
        List.find?_some (p := fun e => st.visited (G.src e) != st.visited (G.tgt e))
          (by unfold findCrossingEdge at hfind; exact hfind)
      have hnotIn : st.inTree e = false := crossing_edge_not_inTree hinv e hcross
      cases hsrc : st.visited (G.src e)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htgt : st.visited (G.tgt e) = true := by
          cases h : st.visited (G.tgt e)
          · rw [hsrc, h] at hcross; cases hcross
          · rfl
        exact extendTree_inv hinv e (G.src e) (G.tgt e) ⟨e, true⟩ hnotIn htgt hsrc rfl rfl rfl
      · simp only [↓reduceIte]
        have htgt : st.visited (G.tgt e) = false := by
          cases h : st.visited (G.tgt e)
          · rfl
          · rw [hsrc, h] at hcross; cases hcross
        exact extendTree_inv hinv e (G.tgt e) (G.src e) ⟨e, false⟩ hnotIn hsrc htgt rfl rfl rfl

private lemma iterStepTree_inv {G : DualGraph} {v₀ : Fin G.numV} (k : Nat) {st : TreeState G}
    (hinv : TreeInv G v₀ st) : TreeInv G v₀ (iterStepTree G k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ n ih => exact ih (stepTree_inv hinv)

private lemma exists_crossing_of_connected {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hconn : G.Connected) (hinv : TreeInv G v₀ st)
    (u : Fin G.numV) (hu : st.visited u = false) :
    ∃ e : Fin G.numE, (st.visited (G.src e) != st.visited (G.tgt e)) = true := by
  rcases hconn v₀ u with ⟨p, hp⟩
  have hwalk : ∀ {a b : Fin G.numV} (q : List (OrientedEdge G)),
      IsWalk G a b q → st.visited a = true → st.visited b = false →
      ∃ e : Fin G.numE, (st.visited (G.src e) != st.visited (G.tgt e)) = true := by
    intro a b q hq ha hb
    induction q generalizing a with
    | nil =>
        cases hq
        rw [ha] at hb
        cases hb
    | cons oe rest ih =>
        cases hfin : st.visited oe.finish
        · refine ⟨oe.edge, ?_⟩
          have hst : st.visited oe.start = true := by rw [hq.1]; exact ha
          cases oe with
          | mk ed fwd =>
              cases fwd
              · simp only [OrientedEdge.start, OrientedEdge.finish, Bool.false_eq_true, ↓reduceIte] at hst hfin
                simp [hst, hfin]
              · simp only [OrientedEdge.start, OrientedEdge.finish, ↓reduceIte] at hst hfin
                simp [hst, hfin]
        · exact ih hq.2 hfin
  exact hwalk p hp hinv.rootVisited hu

private lemma stepTree_count_progress {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hconn : G.Connected) (hinv : TreeInv G v₀ st) :
    countTrue G.numV (stepTree G st).visited = G.numV ∨
    countTrue G.numV (stepTree G st).visited = countTrue G.numV st.visited + 1 := by
  unfold stepTree
  cases hfind : findCrossingEdge G st with
  | none =>
      left
      have hall : ∀ u : Fin G.numV, st.visited u = true := by
        intro u
        cases hu : st.visited u
        · exfalso
          rcases exists_crossing_of_connected hconn hinv u hu with ⟨e, he⟩
          have hnone := List.find?_eq_none.mp hfind e (List.mem_finRange e)
          exact hnone he
        · rfl
      unfold countTrue
      have hcnt : (List.finRange G.numV).countP st.visited = (List.finRange G.numV).length :=
        List.countP_eq_length.mpr (fun x _ => hall x)
      rw [hcnt, List.length_finRange]
  | some e =>
      right
      dsimp only
      have hcross : (st.visited (G.src e) != st.visited (G.tgt e)) = true :=
        List.find?_some (p := fun e => st.visited (G.src e) != st.visited (G.tgt e))
          (by unfold findCrossingEdge at hfind; exact hfind)
      cases hsrc : st.visited (G.src e)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact countTrue_update_true st.visited (G.src e) hsrc
      · simp only [↓reduceIte]
        have htgt : st.visited (G.tgt e) = false := by
          cases h : st.visited (G.tgt e)
          · rfl
          · rw [hsrc, h] at hcross; cases hcross
        exact countTrue_update_true st.visited (G.tgt e) htgt

private lemma iterStepTree_all_visited {G : DualGraph} {v₀ : Fin G.numV}
    (hconn : G.Connected) (k : Nat) (st : TreeState G) (hinv : TreeInv G v₀ st) :
    countTrue G.numV (iterStepTree G k st).visited = G.numV ∨
    countTrue G.numV st.visited + k ≤ countTrue G.numV (iterStepTree G k st).visited := by
  induction k generalizing st with
  | zero => right; exact Nat.le_refl _
  | succ n ih =>
      have hstep := stepTree_count_progress hconn hinv
      have hnext := ih (stepTree G st) (stepTree_inv hinv)
      simp only [iterStepTree]
      rcases hnext with hdone | hge
      · left; exact hdone
      · rcases hstep with hdone1 | hinc
        · left
          have hle := countTrue_le G.numV (iterStepTree G n (stepTree G st)).visited
          omega
        · right
          omega

private def buildSpanningTree (G : DualGraph) (v₀ : Fin G.numV) : TreeState G :=
  iterStepTree G G.numV (initTreeState G v₀)

private lemma buildSpanningTree_complete {G : DualGraph} {v₀ : Fin G.numV}
    (hconn : G.Connected) :
    let st := buildSpanningTree G v₀
    TreeInv G v₀ st ∧
    (∀ v : Fin G.numV, st.visited v = true) ∧
    countTrue G.numE st.inTree + 1 = G.numV ∧
    countFalse G.numE st.inTree + G.numV = G.numE + 1 := by
  have hinv0 := initTreeState_inv G v₀
  have hinv := iterStepTree_inv G.numV hinv0
  have hprog := iterStepTree_all_visited hconn G.numV (initTreeState G v₀) hinv0
  have hcntV : countTrue G.numV (buildSpanningTree G v₀).visited = G.numV := by
    unfold buildSpanningTree
    rcases hprog with hdone | hge
    · exact hdone
    · have hle := countTrue_le G.numV (iterStepTree G G.numV (initTreeState G v₀)).visited
      have h0 : 1 ≤ countTrue G.numV (initTreeState G v₀).visited := by
        rw [← hinv0.countEq]; omega
      omega
  have hall : ∀ v, (buildSpanningTree G v₀).visited v = true :=
    countTrue_eq_all _ hcntV
  have hT : countTrue G.numE (buildSpanningTree G v₀).inTree + 1 = G.numV := by
    unfold buildSpanningTree at hcntV ⊢
    rw [hinv.countEq, hcntV]
  have hNT : countFalse G.numE (buildSpanningTree G v₀).inTree + G.numV = G.numE + 1 := by
    have hsum := countTrue_add_countFalse G.numE (buildSpanningTree G v₀).inTree
    omega
  exact ⟨hinv, hall, hT, hNT⟩

private def treePathAux {G : DualGraph} (st : TreeState G) :
    Nat → Fin G.numV → List (OrientedEdge G)
  | 0, _ => []
  | fuel + 1, v =>
      match st.parent v with
      | none => []
      | some oe => treePathAux st fuel oe.finish ++ [oe.rev]

private def treePath {G : DualGraph} (st : TreeState G) (v : Fin G.numV) :
    List (OrientedEdge G) :=
  treePathAux st (st.depth v) v

private lemma treePathAux_eq_of_ge {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (v : Fin G.numV) (k₁ k₂ : Nat)
    (hk₁ : st.depth v ≤ k₁) (hk₂ : st.depth v ≤ k₂) :
    treePathAux st k₁ v = treePathAux st k₂ v := by
  induction k₁ generalizing v k₂ with
  | zero =>
      have hd0 : st.depth v = 0 := Nat.le_zero.mp hk₁
      cases hp : st.parent v with
      | none =>
          cases k₂ with
          | zero => rfl
          | succ m => simp [treePathAux, hp]
      | some oe =>
          have hlt := (hinv.parentProps v oe hp).2.2.1
          omega
  | succ m₁ ih =>
      cases k₂ with
      | zero =>
          have hd0 : st.depth v = 0 := Nat.le_zero.mp hk₂
          cases hp : st.parent v with
          | none => simp [treePathAux, hp]
          | some oe =>
              have hlt := (hinv.parentProps v oe hp).2.2.1
              omega
      | succ m₂ =>
          simp only [treePathAux]
          cases hp : st.parent v with
          | none => rfl
          | some oe =>
              have hlt := (hinv.parentProps v oe hp).2.2.1
              have hsub := ih oe.finish m₂ (by omega) (by omega)
              dsimp only
              rw [hsub]

private lemma treePath_root {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) : treePath st v₀ = [] := by
  simp [treePath, hinv.rootDepth, treePathAux]

private lemma treePath_parent {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) {v : Fin G.numV} {oe : OrientedEdge G}
    (hp : st.parent v = some oe) :
    treePath st v = treePath st oe.finish ++ [oe.rev] := by
  have hlt := (hinv.parentProps v oe hp).2.2.1
  have hpos : 0 < st.depth v := by omega
  cases hd : st.depth v with
  | zero => omega
  | succ m =>
      unfold treePath
      rw [hd]
      simp only [treePathAux, hp]
      rw [treePathAux_eq_of_ge hinv oe.finish m (st.depth oe.finish) (by omega) (Nat.le_refl _)]

private lemma treePath_isWalk {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (hall : ∀ v, st.visited v = true) (v : Fin G.numV) :
    IsWalk G v₀ v (treePath st v) := by
  have haux : ∀ (d : Nat) (u : Fin G.numV), st.depth u ≤ d → IsWalk G v₀ u (treePath st u) := by
    intro d
    induction d with
    | zero =>
        intro u hu
        rcases Decidable.em (u = v₀) with huv | huv
        · subst huv; rw [treePath_root hinv]; rfl
        · rcases hinv.visitedParent u (hall u) huv with ⟨oe, hp⟩
          have hlt := (hinv.parentProps u oe hp).2.2.1
          omega
    | succ m ih =>
        intro u hu
        rcases Decidable.em (u = v₀) with huv | huv
        · subst huv; rw [treePath_root hinv]; rfl
        · rcases hinv.visitedParent u (hall u) huv with ⟨oe, hp⟩
          have hprops := hinv.parentProps u oe hp
          rw [treePath_parent hinv hp]
          exact isWalk_append (ih oe.finish (by omega))
            ⟨start_rev oe, by rw [finish_rev, hprops.1]; rfl⟩
  exact haux (st.depth v) v (Nat.le_refl _)

private lemma treePath_inTree {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (v : Fin G.numV) :
    ∀ oe ∈ treePath st v, st.inTree oe.edge = true := by
  have haux : ∀ (d : Nat) (u : Fin G.numV), st.depth u ≤ d →
      ∀ oe ∈ treePath st u, st.inTree oe.edge = true := by
    intro d
    induction d with
    | zero =>
        intro u hu oe hoe
        cases hp : st.parent u with
        | none =>
            have hd0 : st.depth u = 0 := Nat.le_zero.mp hu
            simp [treePath, hd0, treePathAux] at hoe
        | some pe =>
            have hlt := (hinv.parentProps u pe hp).2.2.1
            omega
    | succ m ih =>
        intro u hu oe hoe
        cases hp : st.parent u with
        | none =>
            unfold treePath at hoe
            cases hd : st.depth u with
            | zero => simp [hd, treePathAux] at hoe
            | succ k => simp [hd, treePathAux, hp] at hoe
        | some pe =>
            have hprops := hinv.parentProps u pe hp
            rw [treePath_parent hinv hp, List.mem_append] at hoe
            rcases hoe with hleft | hright
            · exact ih pe.finish (by omega) oe hleft
            · simp only [List.mem_singleton] at hright
              rw [hright]
              exact hprops.2.2.2
  exact haux (st.depth v) v (Nat.le_refl _)

private lemma treeEdge_loop_trivial {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (oe : OrientedEdge G) (hin : st.inTree oe.edge = true) :
    PathHomotopic G (treePath st oe.start ++ [oe] ++ revPath (treePath st oe.finish)) [] := by
  rcases hinv.treeEdgeParent oe.edge hin with ⟨v, pe, hpv, hedge⟩
  have hprops := hinv.parentProps v pe hpv
  have htp : treePath st v = treePath st pe.finish ++ [pe.rev] := treePath_parent hinv hpv
  have hcases : oe = pe ∨ oe = pe.rev := by
    cases oe with
    | mk ed1 f1 =>
      cases pe with
      | mk ed2 f2 =>
        simp only at hedge
        subst hedge
        cases f1 <;> cases f2
        · left; rfl
        · right; rfl
        · right; rfl
        · left; rfl
  rcases hcases with h1 | h2
  · subst h1
    rw [hprops.1, htp]
    have hEq : treePath st oe.finish ++ [oe.rev] ++ [oe] ++ revPath (treePath st oe.finish) =
        treePath st oe.finish ++ oe.rev :: oe.rev.rev :: revPath (treePath st oe.finish) := by
      simp [rev_rev, List.append_assoc]
    rw [hEq]
    exact PathHomotopic.trans
      (PathHomotopic.rel (.cancel (treePath st oe.finish) (revPath (treePath st oe.finish)) oe.rev))
      (pathHomotopic_self_append_rev (treePath st oe.finish))
  · subst h2
    rw [start_rev, finish_rev, hprops.1, htp]
    have hEq : treePath st pe.finish ++ [pe.rev] ++ revPath (treePath st pe.finish ++ [pe.rev]) =
        (treePath st pe.finish ++ [pe.rev]) ++ revPath (treePath st pe.finish ++ [pe.rev]) := rfl
    rw [hEq]
    exact pathHomotopic_self_append_rev (treePath st pe.finish ++ [pe.rev])

end SpanningTreeBuilder

section FundamentalGroupIso

private def phiEdge {G : DualGraph} (inTree : Fin G.numE → Bool) (oe : OrientedEdge G) :
    List (SignedGen (NonTreeEdge G inTree)) :=
  if h : inTree oe.edge = false then [⟨⟨oe.edge, h⟩, oe.forward⟩] else []

private def phiList {G : DualGraph} (inTree : Fin G.numE → Bool)
    (p : List (OrientedEdge G)) : List (SignedGen (NonTreeEdge G inTree)) :=
  p.flatMap (phiEdge inTree)

private lemma phiList_append {G : DualGraph} (inTree : Fin G.numE → Bool)
    (p q : List (OrientedEdge G)) :
    phiList inTree (p ++ q) = phiList inTree p ++ phiList inTree q :=
  List.flatMap_append

private lemma phiEdge_rev {G : DualGraph} (inTree : Fin G.numE → Bool) (oe : OrientedEdge G) :
    phiEdge inTree oe.rev = revWord (phiEdge inTree oe) := by
  unfold phiEdge
  rcases Decidable.em (inTree oe.edge = false) with h | h
  · simp [h, revWord, SignedGen.inv, OrientedEdge.rev]
  · simp [h, revWord, OrientedEdge.rev]

private lemma phiList_rev {G : DualGraph} (inTree : Fin G.numE → Bool)
    (p : List (OrientedEdge G)) :
    phiList inTree (revPath p) = revWord (phiList inTree p) := by
  induction p with
  | nil => rfl
  | cons e rest ih =>
      rw [revPath_cons, phiList_append, ih]
      have h1 : phiList inTree [e.rev] = revWord (phiEdge inTree e) := by
        simp [phiList, phiEdge_rev]
      have h2 : phiList inTree (e :: rest) = phiEdge inTree e ++ phiList inTree rest := rfl
      rw [h1, h2]
      simp [revWord]

private lemma reduceWord_phiList_step {G : DualGraph} (inTree : Fin G.numE → Bool)
    {p q : List (OrientedEdge G)} (h : EdgeHomotopyStep G p q) :
    reduceWord (phiList inTree p) = reduceWord (phiList inTree q) := by
  cases h with
  | cancel pre suf e =>
      simp only [phiList_append]
      have hmid : phiList inTree (e :: e.rev :: suf) =
          phiEdge inTree e ++ phiEdge inTree e.rev ++ phiList inTree suf := by
        simp [phiList, List.append_assoc]
      rw [hmid]
      unfold phiEdge
      rcases Decidable.em (inTree e.edge = false) with ht | ht
      · have hre : inTree e.rev.edge = false := ht
        simp only [ht, hre, ↓reduceDIte, List.cons_append, List.nil_append]
        have hinv : (⟨⟨e.rev.edge, hre⟩, e.rev.forward⟩ : SignedGen (NonTreeEdge G inTree)) =
            (⟨⟨e.edge, ht⟩, e.forward⟩ : SignedGen (NonTreeEdge G inTree)).inv := rfl
        rw [hinv, reduceWord_cancel]
      · have hre : ¬(inTree e.rev.edge = false) := ht
        simp [ht, hre]

private lemma reduceWord_phiList_homotopic {G : DualGraph} (inTree : Fin G.numE → Bool)
    {p q : List (OrientedEdge G)} (h : PathHomotopic G p q) :
    reduceWord (phiList inTree p) = reduceWord (phiList inTree q) := by
  induction h with
  | rel hxy => exact reduceWord_phiList_step inTree hxy
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def phiMap (G : DualGraph) (v₀ : Fin G.numV) (inTree : Fin G.numE → Bool) :
    Pi1 G v₀ → FreeGroup (NonTreeEdge G inTree) :=
  Quot.lift
    (fun a => FreeGroup.mkReduced (phiList inTree a.path))
    (fun _ _ hab => freeGroup_ext (reduceWord_phiList_homotopic inTree hab))

private def psiGen {G : DualGraph} (st : TreeState G)
    (g : SignedGen (NonTreeEdge G st.inTree)) : List (OrientedEdge G) :=
  let oe : OrientedEdge G := ⟨g.gen.val, g.pos⟩
  treePath st oe.start ++ [oe] ++ revPath (treePath st oe.finish)

private def psiList {G : DualGraph} (st : TreeState G)
    (w : List (SignedGen (NonTreeEdge G st.inTree))) : List (OrientedEdge G) :=
  w.flatMap (psiGen st)

private lemma psiList_append {G : DualGraph} (st : TreeState G)
    (u v : List (SignedGen (NonTreeEdge G st.inTree))) :
    psiList st (u ++ v) = psiList st u ++ psiList st v :=
  List.flatMap_append

private lemma psiList_isWalk {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (hall : ∀ v, st.visited v = true)
    (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    IsWalk G v₀ v₀ (psiList st w) := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      have hgen : IsWalk G v₀ v₀ (psiGen st g) := by
        let oe : OrientedEdge G := ⟨g.gen.val, g.pos⟩
        exact isWalk_append
          (isWalk_append (treePath_isWalk hinv hall oe.start) ⟨rfl, rfl⟩)
          (isWalk_rev (treePath_isWalk hinv hall oe.finish))
      exact isWalk_append hgen ih

private lemma psiGen_inv {G : DualGraph} (st : TreeState G)
    (g : SignedGen (NonTreeEdge G st.inTree)) :
    psiGen st g.inv = revPath (psiGen st g) := by
  unfold psiGen
  dsimp only
  have hoe : (⟨g.inv.gen.val, g.inv.pos⟩ : OrientedEdge G) =
      (⟨g.gen.val, g.pos⟩ : OrientedEdge G).rev := rfl
  rw [hoe, start_rev, finish_rev]
  have hrev_rev : revPath (revPath (treePath st (⟨g.gen.val, g.pos⟩ : OrientedEdge G).finish)) =
      treePath st (⟨g.gen.val, g.pos⟩ : OrientedEdge G).finish := by
    simp [revPath, List.map_reverse, List.map_map, Function.comp_def, rev_rev]
  simp only [revPath_append, hrev_rev, List.append_assoc]
  rfl

private lemma psiList_revWord {G : DualGraph} (st : TreeState G)
    (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    psiList st (revWord w) = revPath (psiList st w) := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      have hrev : revWord (g :: rest) = revWord rest ++ [g.inv] := by simp [revWord]
      rw [hrev, psiList_append, ih]
      have h1 : psiList st [g.inv] = revPath (psiGen st g) := by
        simp [psiList, psiGen_inv]
      have h2 : psiList st (g :: rest) = psiGen st g ++ psiList st rest := rfl
      rw [h1, h2, revPath_append]

private lemma psiList_consReduceWord {G : DualGraph} (st : TreeState G)
    (a : SignedGen (NonTreeEdge G st.inTree))
    (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    PathHomotopic G (psiList st (consReduceWord a w)) (psiList st (a :: w)) := by
  cases w with
  | nil => exact PathHomotopic.refl _
  | cons b rest =>
      simp only [consReduceWord]
      split
      · rename_i heq
        subst heq
        have h1 : psiList st (a :: a.inv :: rest) =
            (psiGen st a ++ revPath (psiGen st a)) ++ psiList st rest := by
          simp [psiList, psiGen_inv, List.append_assoc]
        rw [h1]
        exact PathHomotopic.symm
          (pathHomotopic_append_left (pathHomotopic_self_append_rev (psiGen st a)))
      · exact PathHomotopic.refl _

private lemma psiList_reduceWord {G : DualGraph} (st : TreeState G)
    (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    PathHomotopic G (psiList st (reduceWord w)) (psiList st w) := by
  induction w with
  | nil => exact PathHomotopic.refl []
  | cons a rest ih =>
      simp only [reduceWord]
      have h1 := psiList_consReduceWord st a (reduceWord rest)
      have h2 : PathHomotopic G (psiList st (a :: reduceWord rest)) (psiList st (a :: rest)) :=
        pathHomotopic_append_right ih
      exact PathHomotopic.trans h1 h2

private def psiMap {G : DualGraph} {v₀ : Fin G.numV} (st : TreeState G)
    (hinv : TreeInv G v₀ st) (hall : ∀ v, st.visited v = true) :
    FreeGroup (NonTreeEdge G st.inTree) → Pi1 G v₀ :=
  fun y => Quot.mk _ ⟨psiList st y.word, psiList_isWalk hinv hall y.word⟩

private lemma phiList_treePath {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (v : Fin G.numV) :
    phiList st.inTree (treePath st v) = [] := by
  have hmem := treePath_inTree hinv v
  have hgen : ∀ (l : List (OrientedEdge G)),
      (∀ oe ∈ l, st.inTree oe.edge = true) → phiList st.inTree l = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons oe rest ih =>
        have hoe : st.inTree oe.edge = true := hl oe (List.mem_cons_self ..)
        have hrest : phiList st.inTree rest = [] :=
          ih (fun x hx => hl x (List.mem_cons_of_mem oe hx))
        change phiEdge st.inTree oe ++ phiList st.inTree rest = []
        rw [hrest, List.append_nil]
        unfold phiEdge
        have hnf : ¬(st.inTree oe.edge = false) := by rw [hoe]; decide
        simp [hnf]
  exact hgen (treePath st v) hmem

private lemma phiList_psiGen {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (g : SignedGen (NonTreeEdge G st.inTree)) :
    phiList st.inTree (psiGen st g) = [g] := by
  unfold psiGen
  let oe : OrientedEdge G := ⟨g.gen.val, g.pos⟩
  rw [phiList_append, phiList_append, phiList_treePath hinv oe.start,
      phiList_rev, phiList_treePath hinv oe.finish]
  simp only [revWord, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]
  change phiEdge st.inTree oe ++ [] = [g]
  rw [List.append_nil]
  unfold phiEdge
  have hfalse : st.inTree oe.edge = false := g.gen.property
  simp only [hfalse, ↓reduceDIte]
  rfl

private lemma phiList_psiList {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) (w : List (SignedGen (NonTreeEdge G st.inTree))) :
    phiList st.inTree (psiList st w) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      change phiList st.inTree (psiGen st g ++ psiList st rest) = g :: rest
      rw [phiList_append, phiList_psiGen hinv g, ih]
      rfl

private lemma psi_phi_walk {G : DualGraph} {v₀ : Fin G.numV} {st : TreeState G}
    (hinv : TreeInv G v₀ st) {u v : Fin G.numV} (p : List (OrientedEdge G))
    (hp : IsWalk G u v p) :
    PathHomotopic G (treePath st u ++ p ++ revPath (treePath st v))
      (psiList st (phiList st.inTree p)) := by
  induction p generalizing u with
  | nil =>
      cases hp
      simpa [psiList, phiList] using pathHomotopic_self_append_rev (treePath st v)
  | cons oe rest ih =>
      have hstart : oe.start = u := hp.1
      have hrest : IsWalk G oe.finish v rest := hp.2
      have hih := ih hrest
      have hsplit : PathHomotopic G
          (treePath st u ++ (oe :: rest) ++ revPath (treePath st v))
          ((treePath st oe.start ++ [oe] ++ revPath (treePath st oe.finish)) ++
           (treePath st oe.finish ++ rest ++ revPath (treePath st v))) := by
        rw [hstart]
        have hmid : PathHomotopic G ([] : List (OrientedEdge G))
            (revPath (treePath st oe.finish) ++ treePath st oe.finish) :=
          PathHomotopic.symm (pathHomotopic_rev_append_self (treePath st oe.finish))
        have h1 : treePath st u ++ (oe :: rest) ++ revPath (treePath st v) =
            (treePath st u ++ [oe]) ++ [] ++ (rest ++ revPath (treePath st v)) := by
          simp [List.append_assoc]
        have h2 : (treePath st u ++ [oe] ++ revPath (treePath st oe.finish)) ++
            (treePath st oe.finish ++ rest ++ revPath (treePath st v)) =
            (treePath st u ++ [oe]) ++ (revPath (treePath st oe.finish) ++ treePath st oe.finish) ++
            (rest ++ revPath (treePath st v)) := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact pathHomotopic_append_left (pathHomotopic_append_right hmid)
      have hstep : PathHomotopic G
          ((treePath st oe.start ++ [oe] ++ revPath (treePath st oe.finish)) ++
           (treePath st oe.finish ++ rest ++ revPath (treePath st v)))
          (psiList st (phiEdge st.inTree oe) ++ psiList st (phiList st.inTree rest)) := by
        apply pathHomotopic_append _ hih
        unfold phiEdge
        rcases Decidable.em (st.inTree oe.edge = false) with ht | ht
        · simp only [ht, ↓reduceDIte, psiList, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, psiGen]
          exact PathHomotopic.refl _
        · simp only [ht, psiList]
          have htrue : st.inTree oe.edge = true := by
            cases hval : st.inTree oe.edge
            · exact absurd hval ht
            · rfl
          exact treeEdge_loop_trivial hinv oe htrue
      have hrhs : psiList st (phiEdge st.inTree oe) ++ psiList st (phiList st.inTree rest) =
          psiList st (phiList st.inTree (oe :: rest)) := by
        change psiList st (phiEdge st.inTree oe) ++ psiList st (phiList st.inTree rest) =
          psiList st (phiEdge st.inTree oe ++ phiList st.inTree rest)
        rw [psiList_append]
      rw [hrhs] at hstep
      exact PathHomotopic.trans hsplit hstep

private lemma pi1_iso_freeGroup (G : DualGraph) (v₀ : Fin G.numV) (hconn : G.Connected) :
    ∃ (inTree : Fin G.numE → Bool),
      countTrue G.numE inTree + 1 = G.numV ∧
      countFalse G.numE inTree + G.numV = G.numE + 1 ∧
      ∃ (φ : Pi1 G v₀ → FreeGroup (NonTreeEdge G inTree))
        (ψ : FreeGroup (NonTreeEdge G inTree) → Pi1 G v₀),
        IsGroupIso (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀)
          FreeGroup.one FreeGroup.mul FreeGroup.inv φ ψ ∧
        (∀ (H : Type) (eH : H) (mulH : H → H → H) (invH : H → H),
          IsGroup H eH mulH invH →
          ∀ f : NonTreeEdge G inTree → H,
            ∃ ext : FreeGroup (NonTreeEdge G inTree) → H,
              (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext ∧
               ∀ s, ext (FreeGroup.of s) = f s) ∧
              ∀ ext' : FreeGroup (NonTreeEdge G inTree) → H,
                (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext' ∧
                 ∀ s, ext' (FreeGroup.of s) = f s) →
                ext' = ext) := by
  have hcomp := buildSpanningTree_complete (G := G) (v₀ := v₀) hconn
  rcases hcomp with ⟨hinv, hall, hT, hNT⟩
  let st := buildSpanningTree G v₀
  refine ⟨st.inTree, hT, hNT, phiMap G v₀ st.inTree, psiMap st hinv hall, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rfl
    · intro x y
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b =>
            apply freeGroup_ext
            change reduceWord (phiList st.inTree (a.path ++ b.path)) =
              reduceWord (reduceWord (phiList st.inTree a.path) ++
                reduceWord (phiList st.inTree b.path))
            rw [phiList_append, reduceWord_append_left, reduceWord_append_right]
    · intro x
      induction x using Quot.ind with
      | _ a =>
          apply freeGroup_ext
          change reduceWord (phiList st.inTree (revPath a.path)) =
            reduceWord (revWord (reduceWord (phiList st.inTree a.path)))
          rw [phiList_rev]
          have hhom : reduceWord (phiList st.inTree a.path ++ revWord (reduceWord (phiList st.inTree a.path))) = [] := by
            rw [← reduceWord_append_left, reduceWord_self_append_rev]
          have h1 : reduceWord (revWord (phiList st.inTree a.path) ++
              (phiList st.inTree a.path ++ revWord (reduceWord (phiList st.inTree a.path)))) =
              reduceWord (revWord (phiList st.inTree a.path)) := by
            rw [← reduceWord_append_right, hhom, List.append_nil]
          have h2 : reduceWord (revWord (phiList st.inTree a.path) ++
              (phiList st.inTree a.path ++ revWord (reduceWord (phiList st.inTree a.path)))) =
              reduceWord (revWord (reduceWord (phiList st.inTree a.path))) := by
            rw [← List.append_assoc, ← reduceWord_append_left, reduceWord_rev_append_self,
                List.nil_append]
          exact h1.symm.trans h2
    · rfl
    · intro x y
      apply Quot.sound
      change PathHomotopic G (psiList st (reduceWord (x.word ++ y.word)))
        (psiList st x.word ++ psiList st y.word)
      rw [← psiList_append]
      exact psiList_reduceWord st (x.word ++ y.word)
    · intro x
      apply Quot.sound
      change PathHomotopic G (psiList st (reduceWord (revWord x.word))) (revPath (psiList st x.word))
      rw [← psiList_revWord]
      exact psiList_reduceWord st (revWord x.word)
    · intro x
      induction x using Quot.ind with
      | _ a =>
          apply Quot.sound
          change PathHomotopic G (psiList st (reduceWord (phiList st.inTree a.path))) a.path
          have h1 := psiList_reduceWord st (phiList st.inTree a.path)
          have h2 := psi_phi_walk hinv a.path a.isWalk
          rw [treePath_root hinv] at h2
          simp only [revPath, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil] at h2
          exact PathHomotopic.trans h1 (PathHomotopic.symm h2)
    · intro y
      apply freeGroup_ext
      change reduceWord (phiList st.inTree (psiList st y.word)) = y.word
      rw [phiList_psiList hinv y.word]
      exact reduceWord_of_isReduced y.word y.reduced
  · intro H eH mulH invH hG f
    exact freeGroup_universal H eH mulH invH hG f

end FundamentalGroupIso

section UniversalCoveringTree

private lemma univVert_ext {G : DualGraph} {v₀ : Fin G.numV} {x y : UnivCoverVert G v₀}
    (he : x.endpoint = y.endpoint) (hp : x.path = y.path) : x = y := by
  cases x; cases y; cases he; cases hp; rfl

private lemma reducePath_append_right {G : DualGraph} (p q : List (OrientedEdge G)) :
    reducePath (p ++ reducePath q) = reducePath (p ++ q) :=
  reducePath_eq_of_pathHomotopic (pathHomotopic_append_right (PathHomotopic.symm (pathHomotopic_reducePath q)))

private lemma iterateContract_zero_path {G : DualGraph} {v₀ : Fin G.numV}
    (x : UnivCoverVert G v₀) (h : x.path = []) : x = univRoot G v₀ := by
  apply univVert_ext
  · have hw := x.isWalk
    rw [h] at hw
    exact hw.symm
  · exact h

private lemma part2b_universalCover (G : DualGraph) (v₀ : Fin G.numV) :
    (∀ x : UnivCoverVert G v₀,
      liftWalk G v₀ (univRoot G v₀) x.path x.isWalk = x) ∧
    (∀ (x : UnivCoverVert G v₀) (w : List (OrientedEdge G))
      (hw : IsWalk G x.endpoint x.endpoint w),
      liftWalk G v₀ x w hw = x → PathHomotopic G w []) ∧
    (∀ x : UnivCoverVert G v₀,
      iterateContract G v₀ x.path.length x = univRoot G v₀) ∧
    (contractStep G v₀ (univRoot G v₀) = univRoot G v₀) ∧
    (∀ (g : Pi1 G v₀) (x : UnivCoverVert G v₀),
      (deckAction G v₀ g x).endpoint = x.endpoint) ∧
    (∀ x : UnivCoverVert G v₀, deckAction G v₀ (Pi1.one G v₀) x = x) ∧
    (∀ (g h : Pi1 G v₀) (x : UnivCoverVert G v₀),
      deckAction G v₀ (Pi1.mul G v₀ g h) x =
        deckAction G v₀ g (deckAction G v₀ h x)) ∧
    (∀ (g : Pi1 G v₀) (x : UnivCoverVert G v₀),
      deckAction G v₀ g x = x → g = Pi1.one G v₀) ∧
    (∀ x : UnivCoverVert G v₀, x.endpoint = v₀ →
      ∃ g : Pi1 G v₀,
        deckAction G v₀ g (univRoot G v₀) = x ∧
        ∀ g' : Pi1 G v₀, deckAction G v₀ g' (univRoot G v₀) = x → g' = g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply univVert_ext
    · rfl
    · change reducePath ([] ++ x.path) = x.path
      exact reducePath_of_isReduced x.path x.isReduced
  · intro x w hw hEq
    have hpath : reducePath (x.path ++ w) = x.path := congrArg UnivCoverVert.path hEq
    have hhom1 : PathHomotopic G (x.path ++ w) x.path := by
      have hr := pathHomotopic_reducePath (x.path ++ w)
      rwa [hpath] at hr
    have hhom2 : PathHomotopic G (revPath x.path ++ (x.path ++ w)) (revPath x.path ++ x.path) :=
      pathHomotopic_append_right hhom1
    have hleft : PathHomotopic G (revPath x.path ++ (x.path ++ w)) w := by
      rw [← List.append_assoc]
      exact pathHomotopic_append_left (pathHomotopic_rev_append_self x.path)
    exact PathHomotopic.trans (PathHomotopic.symm hleft)
      (PathHomotopic.trans hhom2 (pathHomotopic_rev_append_self x.path))
  · intro x
    have hgen : ∀ (n : Nat) (y : UnivCoverVert G v₀),
        y.path.length = n → iterateContract G v₀ n y = univRoot G v₀ := by
      intro n
      induction n with
      | zero =>
          intro y hy
          exact iterateContract_zero_path y (List.eq_nil_of_length_eq_zero hy)
      | succ m ih =>
          intro y hy
          change iterateContract G v₀ m (contractStep G v₀ y) = univRoot G v₀
          apply ih
          change y.path.dropLast.length = m
          rw [List.length_dropLast, hy]
          rfl
    exact hgen x.path.length x rfl
  · rfl
  · intro g x
    induction g using Quot.ind with
    | _ a => rfl
  · intro x
    apply univVert_ext
    · rfl
    · change reducePath ([] ++ x.path) = x.path
      exact reducePath_of_isReduced x.path x.isReduced
  · intro g h x
    induction g using Quot.ind with
    | _ a =>
      induction h using Quot.ind with
      | _ b =>
          apply univVert_ext
          · rfl
          · change reducePath ((a.path ++ b.path) ++ x.path) =
              reducePath (a.path ++ reducePath (b.path ++ x.path))
            rw [reducePath_append_right, List.append_assoc]
  · intro g x hEq
    induction g using Quot.ind with
    | _ a =>
        have hpath : reducePath (a.path ++ x.path) = x.path := congrArg UnivCoverVert.path hEq
        have hhom1 : PathHomotopic G (a.path ++ x.path) x.path := by
          have hr := pathHomotopic_reducePath (a.path ++ x.path)
          rwa [hpath] at hr
        have hhom2 : PathHomotopic G ((a.path ++ x.path) ++ revPath x.path) (x.path ++ revPath x.path) :=
          pathHomotopic_append_left hhom1
        have hleft : PathHomotopic G ((a.path ++ x.path) ++ revPath x.path) a.path := by
          rw [List.append_assoc]
          have h := pathHomotopic_append_right (a := a.path) (pathHomotopic_self_append_rev x.path)
          rwa [List.append_nil] at h
        apply Quot.sound
        exact PathHomotopic.trans (PathHomotopic.symm hleft)
          (PathHomotopic.trans hhom2 (pathHomotopic_self_append_rev x.path))
  · intro x hx
    have hloop : IsWalk G v₀ v₀ x.path := by
      cases x with
      | mk ep p iw _ =>
          dsimp only at hx ⊢
          subst hx
          exact iw
    let g : Pi1 G v₀ := Quot.mk _ ⟨x.path, hloop⟩
    refine ⟨g, ?_, ?_⟩
    · apply univVert_ext
      · exact hx.symm
      · change reducePath (x.path ++ []) = x.path
        rw [List.append_nil]
        exact reducePath_of_isReduced x.path x.isReduced
    · intro g' hg'
      induction g' using Quot.ind with
      | _ a =>
          have hpath : reducePath (a.path ++ []) = x.path := congrArg UnivCoverVert.path hg'
          rw [List.append_nil] at hpath
          apply Quot.sound
          apply pathHomotopic_of_reducePath_eq
          rw [hpath, reducePath_of_isReduced x.path x.isReduced]

end UniversalCoveringTree

end OMA.P_mo_325898

theorem OMA.solution : type_of% @OMA.S_mo_325898.main := by
  refine ⟨?_, ?_⟩
  · intro R _ d G
    exact OMA.P_mo_325898.part1_deformRetract R d G
  · intro G v₀ hconn
    exact ⟨OMA.P_mo_325898.pi1_isGroup G v₀,
           OMA.P_mo_325898.pi1_iso_freeGroup G v₀ hconn,
           OMA.P_mo_325898.part2b_universalCover G v₀⟩
