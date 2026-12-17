import OMAStatements.S_mo_403999

/-!
# Proof for MathOverflow #403999: From semi-categories to categories via pro-categories

For every semi-category `C`:
1. In `indSemiCat C`, every object `X = (I, D)` has a canonical identity morphism
   `indId X : i ↦ [i, D.map (le_refl i)]`. Left identity follows immediately from `f.compat (le_refl i)`,
   and right identity follows from `IndColimRel` with `k = j` and `D.map_comp`.
2. In `strictIndSemiCat C`, every object `X = (I, D)` has a canonical identity morphism
   `strictIndId X : i ↦ [j, D.map (i < j)]` for any `j > i` chosen from `I.directed i i`.
   Left identity follows from `f.compat (i < j)`, and right identity follows from `StrictColimRel`
   using `I.directed j' j'` for a strict successor `k > j'`.
3. Duality (`hasIdentities_op`) transfers both results immediately to `proSemiCat C` and
   `strictProSemiCat C`.
-/

namespace OMA.S_mo_403999_Proof

open OMA.S_mo_403999

universe u v

private lemma indHom_ext {C : SemiCat.{u, v}} {X Y : IndObj C} {f g : IndHom X Y}
    (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

private lemma strictIndHom_ext {C : SemiCat.{u, v}} {X Y : StrictIndObj C}
    {f g : StrictIndHom X Y} (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

private lemma hasIdentities_op {C : SemiCat.{u, v}} (h : HasIdentities C) :
    HasIdentities C.op := by
  rcases h with ⟨idC, hleft, hright⟩
  exact ⟨idC, fun f => hright f, fun f => hleft f⟩

private def indId {C : SemiCat.{u, v}} (X : IndObj C) : IndHom X X where
  app i := Quot.mk _ ⟨i, X.map (X.idx.le_refl i)⟩
  compat {i₁ i₂} h := by
    apply Quot.sound
    refine ⟨i₂, X.idx.le_refl i₂, h, ?_⟩
    rw [X.map_comp, X.map_comp, X.map_comp]

private lemma indSemiCat_hasIdentities (C : SemiCat.{u, v}) :
    HasIdentities (indSemiCat C) := by
  refine ⟨fun X => indId X, ?_, ?_⟩
  · intro X Y f
    have happ : ((indSemiCat C).comp (indId X) f).app = f.app := funext fun i =>
      f.compat (X.idx.le_refl i)
    exact indHom_ext happ
  · intro X Y f
    have happ : ((indSemiCat C).comp f (indId Y)).app = f.app := by
      funext i
      dsimp only [indSemiCat, indComp, indId]
      induction f.app i using Quot.ind with
      | _ p =>
        dsimp only [indPrecomp]
        apply Quot.sound
        refine ⟨p.1, Y.idx.le_refl p.1, Y.idx.le_refl p.1, ?_⟩
        rw [C.assoc, Y.map_comp]
    exact indHom_ext happ

private noncomputable def strictIndId {C : SemiCat.{u, v}} (X : StrictIndObj C) :
    StrictIndHom X X where
  app i :=
    let j := Classical.choose (X.idx.directed i i)
    let hj : X.idx.lt i j := (Classical.choose_spec (X.idx.directed i i)).1
    Quot.mk _ ⟨j, X.map hj⟩
  compat {i₁ i₂} h := by
    let j₁ := Classical.choose (X.idx.directed i₁ i₁)
    have hj₁ : X.idx.lt i₁ j₁ := (Classical.choose_spec (X.idx.directed i₁ i₁)).1
    let j₂ := Classical.choose (X.idx.directed i₂ i₂)
    have hj₂ : X.idx.lt i₂ j₂ := (Classical.choose_spec (X.idx.directed i₂ i₂)).1
    obtain ⟨k, hk₂, hk₁⟩ := X.idx.directed j₂ j₁
    dsimp only [strictPrecomp]
    apply Quot.sound
    refine ⟨k, hk₂, hk₁, ?_⟩
    rw [C.assoc, X.map_comp, X.map_comp, X.map_comp]

private lemma strictIndSemiCat_hasIdentities (C : SemiCat.{u, v}) :
    HasIdentities (strictIndSemiCat C) := by
  refine ⟨fun X => strictIndId X, ?_, ?_⟩
  · intro X Y f
    have happ : ((strictIndSemiCat C).comp (strictIndId X) f).app = f.app := funext fun i =>
      f.compat (Classical.choose_spec (X.idx.directed i i)).1
    exact strictIndHom_ext happ
  · intro X Y f
    have happ : ((strictIndSemiCat C).comp f (strictIndId Y)).app = f.app := by
      funext i
      dsimp only [strictIndSemiCat, strictIndComp, strictIndId]
      induction f.app i using Quot.ind with
      | _ p =>
        dsimp only [strictPrecomp]
        let j' := Classical.choose (Y.idx.directed p.1 p.1)
        have hj' : Y.idx.lt p.1 j' := (Classical.choose_spec (Y.idx.directed p.1 p.1)).1
        obtain ⟨k, hk, _⟩ := Y.idx.directed j' j'
        apply Quot.sound
        refine ⟨k, hk, Y.idx.lt_trans hj' hk, ?_⟩
        rw [C.assoc, Y.map_comp]
    exact strictIndHom_ext happ

theorem proof_main (C : SemiCat.{u, v}) :
    HasIdentities (indSemiCat C) ∧
    HasIdentities (proSemiCat C) ∧
    HasIdentities (strictIndSemiCat C) ∧
    HasIdentities (strictProSemiCat C) :=
  ⟨indSemiCat_hasIdentities C,
   hasIdentities_op (indSemiCat_hasIdentities C.op),
   strictIndSemiCat_hasIdentities C,
   hasIdentities_op (strictIndSemiCat_hasIdentities C.op)⟩

end OMA.S_mo_403999_Proof

theorem OMA.solution : type_of% @OMA.S_mo_403999.main :=
  OMA.S_mo_403999_Proof.proof_main
