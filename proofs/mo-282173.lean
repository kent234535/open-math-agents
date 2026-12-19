import OMAStatements.S_mo_282173
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.FormalCoproduct
open OMA.S_mo_282173

private def points (C : Type) [Groupoid.{0} C] :
    GrothendieckTopology (FormalCoproduct.{0} C) where
  sieves X := {S | ∀ (Y : C) (f : (incl C).obj Y ⟶ X), S f}
  top_mem' _ _ _ := trivial
  pullback_stable' _ _ _ f h Y g := h Y (g ≫ f)
  transitive' _ _ h R hR Y g := by
    have a : R (𝟙 _ ≫ g) := hR (h Y g) Y (𝟙 _)
    simpa using a

private theorem onFamilies (C : Type) [Groupoid.{0} C]
    (X : FormalCoproduct.{0} C) (S : Sieve X) :
    S ∈ points C X ↔
    ∀ i : X.I, ∃ (Y : FormalCoproduct.{0} C) (f : Y ⟶ X) (j : Y.I), S f ∧ f.f j = i := by
  constructor
  · intro h i
    let f : (incl C).obj (X.obj i) ⟶ X := Hom.fromIncl i (𝟙 _)
    exact ⟨_, f, PUnit.unit, h _ f, rfl⟩
  · intro h Z g
    have one (i : X.I) (a : Z ⟶ X.obj i) :
        S (Hom.fromIncl i a : (incl C).obj Z ⟶ X) := by
      obtain ⟨Y, f, j, hf, rfl⟩ := h i
      let k : (incl C).obj Z ⟶ Y := Hom.fromIncl j (a ≫ inv (f.φ j))
      have hk : k ≫ f = Hom.fromIncl (f.f j) a := by
        refine FormalCoproduct.hom_ext rfl ?_
        intro x
        change ((a ≫ inv (f.φ j)) ≫ f.φ j) ≫ 𝟙 (X.obj (f.f j)) = a
        simp
      rw [← hk]
      exact S.downward_closed hf k
    rw [← Hom.fromIncl_asSigma g]
    exact one _ _

private theorem familyEquiv (C : Type) [Groupoid.{0} C]
    (A : Type 1) [Category.{0} A] [HasLimits A] :
    Nonempty ((C ⥤ A) ≌ Sheaf (points C) A) := by
  let F := incl.{0} C
  have : F.IsCoverDense (points C) := ⟨fun _ _ f => Presieve.in_coverByImage F f⟩
  have eq : F.inducedTopology (points C) = ⊥ := by
    refine GrothendieckTopology.ext (funext fun X => Set.ext fun S => ?_)
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense, GrothendieckTopology.bot_covering]
    constructor
    · intro h
      rw [← Sieve.id_mem_iff_eq_top]
      exact (Sieve.mem_functorPushforward_iff_of_full_of_faithful F S (𝟙 X)).mp
        (h X (F.map (𝟙 X)))
    · rintro rfl
      rw [Sieve.functorPushforward_top]
      exact (points C).top_mem _
  have e := F.sheafInducedTopologyEquivOfIsCoverDense (points C) A
  rw [eq] at e
  exact ⟨(Groupoid.invEquivalence C).congrLeft.trans ((sheafBotEquivalence A).symm.trans e)⟩

theorem OMA.solution : type_of% @OMA.S_mo_282173.main := by
  intro G g B b hb
  have : (inducedFunctor b).IsEquivalence := by
    refine { essSurj := ⟨?_⟩ }
    intro x
    obtain ⟨i,⟨p⟩⟩ := hb x
    exact ⟨i,⟨asIso p⟩⟩
  refine ⟨points (InducedCategory G b), onFamilies _, ?_⟩
  intro A _ _
  obtain ⟨e⟩ := familyEquiv (InducedCategory G b) A
  exact ⟨(inducedFunctor b).asEquivalence.symm.congrLeft.trans e⟩
