import OMAStatements.S_mo_404337
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Relation

open OMA.S_mo_404337

namespace OMA.P_mo_404337

universe u v

private theorem satisfies_boundedMorphism {F₁ : KripkeFrame.{u}} {F₂ : KripkeFrame.{v}}
    (f : BoundedMorphism F₁ F₂) (V : Nat → F₂.World → Prop) (w : F₁.World)
    (φ : ModalFormula) :
    satisfies F₁ (fun n x => V n (f.toFun x)) w φ ↔ satisfies F₂ V (f.toFun w) φ := by
  induction φ generalizing w with
  | var n => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ w) (ihψ w)
  | box φ ih =>
    constructor
    · intro h v' hv'
      rcases f.back w v' hv' with ⟨v, hv, rfl⟩
      exact (ih v).mp (h v hv)
    · intro h v hv
      exact (ih v).mpr (h (f.toFun v) (f.forth w v hv))

private theorem frameValid_of_surjective_boundedMorphism {F₁ : KripkeFrame.{u}}
    {F₂ : KripkeFrame.{v}} (f : BoundedMorphism F₁ F₂)
    (hsurj : Function.Surjective f.toFun) (φ : ModalFormula)
    (hvalid : frameValid F₁ φ) : frameValid F₂ φ := by
  intro V w'
  rcases hsurj w' with ⟨w, rfl⟩
  exact (satisfies_boundedMorphism f V w φ).mp (hvalid (fun n x => V n (f.toFun x)) w)

private def genSubframeInclusion (F : KripkeFrame.{u}) (w : F.World) :
    BoundedMorphism (genSubframe F w) F where
  toFun x := x.1
  forth _ _ h := h
  back x y' h := ⟨⟨y', Relation.ReflTransGen.tail x.2 h⟩, h, rfl⟩

private theorem part1a :
    ∀ (F : KripkeFrame.{1}) (φ : ModalFormula),
      frameValid F φ ↔ ∀ w : F.World, frameValid (genSubframe F w) φ := by
  intro F φ
  constructor
  · intro hvalid w V' x
    let V : Nat → F.World → Prop :=
      fun n y => ∃ h : Relation.ReflTransGen F.rel w y, V' n ⟨y, h⟩
    have hV : (fun n (z : (genSubframe F w).World) => V n z.1) = V' := by
      funext n z
      apply propext
      constructor
      · rintro ⟨_, hz⟩
        exact hz
      · intro hz
        exact ⟨z.2, hz⟩
    have hsat := (satisfies_boundedMorphism (genSubframeInclusion F w) V x φ).mpr (hvalid V x.1)
    dsimp only [genSubframeInclusion] at hsat
    rw [hV] at hsat
    exact hsat
  · intro hgen V w
    have hsat := hgen w (fun n z => V n z.1) ⟨w, Relation.ReflTransGen.refl⟩
    exact (satisfies_boundedMorphism (genSubframeInclusion F w) V
      ⟨w, Relation.ReflTransGen.refl⟩ φ).mp hsat

private def disjointUnionInclusion {I : Type v} (F : I → KripkeFrame.{u}) (i : I) :
    BoundedMorphism (F i) (disjointUnion F) where
  toFun x := ⟨i, x⟩
  forth _ _ h := ⟨rfl, h⟩
  back _ y' h := by
    rcases y' with ⟨j, y⟩
    rcases h with ⟨hji, hrel⟩
    cases hji
    exact ⟨y, hrel, rfl⟩

private theorem part1b :
    ∀ (I : Type) (F : I → KripkeFrame.{0}) (φ : ModalFormula),
      frameValid (disjointUnion F) φ ↔ ∀ i : I, frameValid (F i) φ := by
  intro I F φ
  constructor
  · intro hvalid i V' x
    let V : Nat → (disjointUnion F).World → Prop :=
      fun n p => ∃ h : p.1 = i, V' n (h ▸ p.2)
    have hV : (fun n (z : (F i).World) => V n ⟨i, z⟩) = V' := by
      funext n z
      apply propext
      constructor
      · rintro ⟨h, hz⟩
        cases h
        exact hz
      · intro hz
        exact ⟨rfl, hz⟩
    have hsat := (satisfies_boundedMorphism (disjointUnionInclusion F i) V x φ).mpr
      (hvalid V ⟨i, x⟩)
    dsimp only [disjointUnionInclusion] at hsat
    rw [hV] at hsat
    exact hsat
  · intro hcomp V p
    rcases p with ⟨i, x⟩
    have hsat := hcomp i (fun n z => V n ⟨i, z⟩) x
    exact (satisfies_boundedMorphism (disjointUnionInclusion F i) V x φ).mp hsat

private theorem part2 :
    ∀ (F₁ : KripkeFrame.{1}) (F₂ : KripkeFrame.{0}) (f : BoundedMorphism F₁ F₂),
      Function.Surjective f.toFun →
      ∀ φ : ModalFormula, frameValid F₁ φ → frameValid F₂ φ := by
  intro F₁ F₂ f hsurj φ hvalid
  exact frameValid_of_surjective_boundedMorphism f hsurj φ hvalid

private def pathIter (F : KripkeFrame.{1}) (w : F.World) :
    Nat → Σ A : Type 1, (A → F.World)
  | 0 => ⟨PUnit, fun _ => w⟩
  | n + 1 =>
    let prev := pathIter F w n
    ⟨Σ a : prev.1, {y : F.World // F.rel (prev.2 a) y}, fun p => p.2.1⟩

private theorem pathIter_small (F : KripkeFrame.{1})
    (hsmall : ∀ x : F.World, Small.{0} {y : F.World // F.rel x y})
    (w : F.World) (n : Nat) : Small.{0} (pathIter F w n).1 := by
  induction n with
  | zero =>
    exact ⟨Unit, ⟨Equiv.punitEquivPUnit⟩⟩
  | succ n ih =>
    exact @small_sigma _ (fun a => {y : F.World // F.rel ((pathIter F w n).2 a) y})
      ih (fun a => hsmall ((pathIter F w n).2 a))

private theorem pathIter_reachable (F : KripkeFrame.{1}) (w : F.World) :
    ∀ (n : Nat) (p : (pathIter F w n).1), Relation.ReflTransGen F.rel w ((pathIter F w n).2 p)
  | 0, _ => Relation.ReflTransGen.refl
  | n + 1, p => Relation.ReflTransGen.tail (pathIter_reachable F w n p.1) p.2.2

private theorem genSubframe_small (F : KripkeFrame.{1})
    (hsmall : ∀ x : F.World, Small.{0} {y : F.World // F.rel x y})
    (w : F.World) : Small.{0} (genSubframe F w).World := by
  have hdom : Small.{0} (Σ n : Nat, (pathIter F w n).1) :=
    @small_sigma Nat (fun n => (pathIter F w n).1) inferInstance
      (fun n => pathIter_small F hsmall w n)
  let f : (Σ n : Nat, (pathIter F w n).1) → (genSubframe F w).World :=
    fun p => ⟨(pathIter F w p.1).2 p.2, pathIter_reachable F w p.1 p.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    induction hx with
    | refl =>
      exact ⟨⟨0, PUnit.unit⟩, rfl⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨⟨n, p⟩, hp⟩
      have heq : (pathIter F w n).2 p = b := congrArg Subtype.val hp
      have hrel : F.rel ((pathIter F w n).2 p) c := by
        rw [heq]
        exact hstep
      exact ⟨⟨n + 1, ⟨p, ⟨c, hrel⟩⟩⟩, rfl⟩
  exact @small_of_surjective _ _ hdom f hsurj

private noncomputable def shrinkFrame (H : KripkeFrame.{1}) [Small.{0} H.World] :
    KripkeFrame.{0} where
  World := Shrink.{0} H.World
  rel x y := H.rel ((equivShrink H.World).symm x) ((equivShrink H.World).symm y)

private theorem frameValid_shrinkFrame_iff (H : KripkeFrame.{1}) [Small.{0} H.World]
    (φ : ModalFormula) :
    frameValid (shrinkFrame H) φ ↔ frameValid H φ := by
  let e := equivShrink H.World
  let f1 : BoundedMorphism H (shrinkFrame H) :=
    { toFun := e
      forth := fun x y h => by
        show H.rel (e.symm (e x)) (e.symm (e y))
        simpa using h
      back := fun x y' h =>
        ⟨e.symm y', by
          have hx : e.symm (e x) = x := e.symm_apply_apply x
          rw [← hx]
          exact h, e.apply_symm_apply y'⟩ }
  let f2 : BoundedMorphism (shrinkFrame H) H :=
    { toFun := e.symm
      forth := fun _ _ h => h
      back := fun x y' h =>
        ⟨e y', by
          show H.rel (e.symm x) (e.symm (e y'))
          simpa using h, e.symm_apply_apply y'⟩ }
  constructor
  · exact frameValid_of_surjective_boundedMorphism f2 e.symm.surjective φ
  · exact frameValid_of_surjective_boundedMorphism f1 e.surjective φ

private theorem part3 :
    ∀ (F : KripkeFrame.{1}),
      (∀ w : F.World, Small.{0} {x : F.World // F.rel w x}) →
      ∃ G : KripkeFrame.{0}, ∀ φ : ModalFormula, frameValid G φ ↔ frameValid F φ := by
  intro F hsmall
  let I : Type := {φ : ModalFormula // ¬ frameValid F φ}
  have hex : ∀ q : I, ∃ w : F.World, ¬ frameValid (genSubframe F w) q.1 := by
    intro q
    have hnot : ¬ ∀ w : F.World, frameValid (genSubframe F w) q.1 := by
      intro hall
      exact q.2 ((part1a F q.1).mpr hall)
    exact Classical.not_forall.mp hnot
  let Gfam : I → KripkeFrame.{0} := fun q =>
    @shrinkFrame (genSubframe F (Classical.choose (hex q)))
      (genSubframe_small F hsmall (Classical.choose (hex q)))
  refine ⟨disjointUnion Gfam, fun φ => ?_⟩
  rw [part1b I Gfam φ]
  constructor
  · intro hall
    by_contra hnot
    let q : I := ⟨φ, hnot⟩
    have hq := hall q
    dsimp only [Gfam] at hq
    have hvalid_sub := (@frameValid_shrinkFrame_iff (genSubframe F (Classical.choose (hex q)))
      (genSubframe_small F hsmall (Classical.choose (hex q))) φ).mp hq
    exact Classical.choose_spec (hex q) hvalid_sub
  · intro hvalid q
    dsimp only [Gfam]
    exact (@frameValid_shrinkFrame_iff (genSubframe F (Classical.choose (hex q)))
      (genSubframe_small F hsmall (Classical.choose (hex q))) φ).mpr
      ((part1a F φ).mp hvalid (Classical.choose (hex q)))

end OMA.P_mo_404337

theorem OMA.solution : type_of% @OMA.S_mo_404337.main :=
  ⟨OMA.P_mo_404337.part1a, OMA.P_mo_404337.part1b, OMA.P_mo_404337.part2, OMA.P_mo_404337.part3⟩
