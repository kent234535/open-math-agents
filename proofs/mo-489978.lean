import OMAStatements.S_mo_489978
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Proof of MathOverflow 489978: Borel–Moore Homology of Classifying Stacks

We prove `OMA.S_mo_489978.main` in three parts:
1. Six-functor / shifted-adjunction derivation of the Borel–Moore–cohomology shift isomorphism
   `H_i^{BM}(BG) ≃+ H^{-2g - i}(BG)`, together with vanishing above `-2g` and identification at `-2g`.
2. Derived-category `t`-structure realization in `DerivedCategory (ModuleCat.{u} k)` for any
   `C : CochainComplex (ModuleCat.{u} k) ℤ` with `[C.IsStrictlyGE 0]`.
3. Simplicial bar-resolution model of `BG` via `groupCohomology.inhomogeneousCochains`,
   computing `H^0(BG, k) ≅ k` and exhibiting infinitely many non-trivial negative Borel–Moore
   terms for `G = Multiplicative (ZMod 2)` over `ZMod 2`.
-/

namespace OMA.P_mo_489978

open CategoryTheory Limits

universe u

/-! ### Part 1: Six-Functor / Shifted-Adjunction Derivation -/

/-- Post-composition with an isomorphism in a preadditive category induces an `AddEquiv` on Hom. -/
private def homAddEquivOfIsoRight {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞]
    {X Y Z : 𝒞} (e : Y ≅ Z) : (X ⟶ Y) ≃+ (X ⟶ Z) where
  toFun f := f ≫ e.hom
  invFun g := g ≫ e.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- For an adjunction `aStar ⊣ aLowerStar` with `aLowerStar` additive, the adjunction bijection
is an additive equivalence. -/
private def adjHomAddEquiv {𝒟S 𝒟X : Type (u + 1)} [Category.{u} 𝒟S] [Category.{u} 𝒟X]
    [Preadditive 𝒟S] [Preadditive 𝒟X]
    {aStar : 𝒟S ⥤ 𝒟X} {aLowerStar : 𝒟X ⥤ 𝒟S}
    (adj : aStar ⊣ aLowerStar) [aLowerStar.Additive]
    (X : 𝒟S) (Y : 𝒟X) : (aStar.obj X ⟶ Y) ≃+ (X ⟶ aLowerStar.obj Y) where
  toEquiv := adj.homEquiv X Y
  map_add' f g := by
    change adj.homEquiv X Y (f + g) = adj.homEquiv X Y f + adj.homEquiv X Y g
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      Functor.map_add, Preadditive.comp_add]

private lemma six_functor_bm_shift
    {𝒟S 𝒟X : Type (u + 1)} [Category.{u} 𝒟S] [Category.{u} 𝒟X]
    [Preadditive 𝒟S] [Preadditive 𝒟X] [HasShift 𝒟S ℤ] [HasShift 𝒟X ℤ]
    (aStar : 𝒟S ⥤ 𝒟X) (aLowerStar : 𝒟X ⥤ 𝒟S) (aShriek : 𝒟S ⥤ 𝒟X)
    (adj : aStar ⊣ aLowerStar) [aLowerStar.Additive] [aLowerStar.CommShift ℤ]
    (Λ : 𝒟S) (g : ℕ)
    (hω : Nonempty (aShriek.obj Λ ≅ (aStar.obj Λ)⟦-(2 * (g : ℤ))⟧)) :
    (∀ i : ℤ,
      Nonempty ((aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-i⟧) ≃+
        (Λ ⟶ (aLowerStar.obj (aStar.obj Λ))⟦-(2 * (g : ℤ)) - i⟧))) ∧
    Nonempty ((aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-(-(2 * (g : ℤ)))⟧) ≃+
      (Λ ⟶ aLowerStar.obj (aStar.obj Λ))) ∧
    ((∀ n : ℤ, n < 0 → ∀ f : Λ ⟶ (aLowerStar.obj (aStar.obj Λ))⟦n⟧, f = 0) →
      ∀ i : ℤ, -(2 * (g : ℤ)) < i → ∀ f : aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-i⟧, f = 0) := by
  obtain ⟨ω⟩ := hω
  have hshift : ∀ i : ℤ,
      Nonempty ((aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-i⟧) ≃+
        (Λ ⟶ (aLowerStar.obj (aStar.obj Λ))⟦-(2 * (g : ℤ)) - i⟧)) := by
    intro i
    let n : ℤ := -(2 * (g : ℤ)) - i
    have hadd : -(2 * (g : ℤ)) + (-i) = n := by dsimp [n]; ring
    let e1 : (aShriek.obj Λ)⟦-i⟧ ≅ ((aStar.obj Λ)⟦-(2 * (g : ℤ))⟧)⟦-i⟧ :=
      (shiftFunctor 𝒟X (-i)).mapIso ω
    let e2 : ((aStar.obj Λ)⟦-(2 * (g : ℤ))⟧)⟦-i⟧ ≅ (aStar.obj Λ)⟦n⟧ :=
      (shiftFunctorAdd' 𝒟X (-(2 * (g : ℤ))) (-i) n hadd).symm.app (aStar.obj Λ)
    let e3 : aLowerStar.obj ((aStar.obj Λ)⟦n⟧) ≅ (aLowerStar.obj (aStar.obj Λ))⟦n⟧ :=
      (aLowerStar.commShiftIso n).app (aStar.obj Λ)
    exact ⟨((homAddEquivOfIsoRight (e1 ≪≫ e2)).trans
      (adjHomAddEquiv adj Λ ((aStar.obj Λ)⟦n⟧))).trans (homAddEquivOfIsoRight e3)⟩
  refine ⟨hshift, ?_, ?_⟩
  · obtain ⟨e⟩ := hshift (-(2 * (g : ℤ)))
    have h0 : -(2 * (g : ℤ)) - -(2 * (g : ℤ)) = 0 := by ring
    let ez : (aLowerStar.obj (aStar.obj Λ))⟦-(2 * (g : ℤ)) - -(2 * (g : ℤ))⟧ ≅
        aLowerStar.obj (aStar.obj Λ) :=
      eqToIso (congrArg (fun m => (shiftFunctor 𝒟S m).obj (aLowerStar.obj (aStar.obj Λ))) h0) ≪≫
        (shiftFunctorZero 𝒟S ℤ).app (aLowerStar.obj (aStar.obj Λ))
    exact ⟨e.trans (homAddEquivOfIsoRight ez)⟩
  · intro hvan i hi f
    obtain ⟨e⟩ := hshift i
    have hneg : -(2 * (g : ℤ)) - i < 0 := by omega
    have h0 : e f = 0 := hvan (-(2 * (g : ℤ)) - i) hneg (e f)
    exact e.injective (h0.trans (map_zero e).symm)

/-! ### Part 2: Derived-Category `t`-Structure Realization -/

private lemma derived_category_bm_tstructure
    {k : Type u} [CommRing k] [HasDerivedCategory (ModuleCat.{u} k)]
    (C : CochainComplex (ModuleCat.{u} k) ℤ) [C.IsStrictlyGE 0] (g : ℕ) :
    let Λ₀ : DerivedCategory (ModuleCat.{u} k) :=
      (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
    let ω : DerivedCategory (ModuleCat.{u} k) :=
      (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ))⟧
    (∀ i : ℤ,
      Nonempty ((Λ₀ ⟶ ω⟦-i⟧) ≃+
        (Λ₀ ⟶ (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ)) - i⟧))) ∧
    (∀ i : ℤ, -(2 * (g : ℤ)) < i →
      (∀ f : Λ₀ ⟶ ω⟦-i⟧, f = 0) ∧
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) (-(2 * (g : ℤ)) - i)).obj
        (DerivedCategory.Q.obj C))) ∧
    (Nonempty ((Λ₀ ⟶ ω⟦-(-(2 * (g : ℤ)))⟧) ≃+ (Λ₀ ⟶ DerivedCategory.Q.obj C)) ∧
      Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} k)
        (-(2 * (g : ℤ)) - (-(2 * (g : ℤ))))).obj (DerivedCategory.Q.obj C) ≅
          C.homology 0)) := by
  intro Λ₀ ω
  have hXge : (DerivedCategory.Q.obj C).IsGE 0 := by
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have hshift : ∀ i : ℤ,
      Nonempty ((Λ₀ ⟶ ω⟦-i⟧) ≃+
        (Λ₀ ⟶ (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ)) - i⟧)) := by
    intro i
    have hadd : -(2 * (g : ℤ)) + (-i) = -(2 * (g : ℤ)) - i := by ring
    let e : ω⟦-i⟧ ≅ (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ)) - i⟧ :=
      (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} k))
        (-(2 * (g : ℤ))) (-i) (-(2 * (g : ℤ)) - i) hadd).symm.app (DerivedCategory.Q.obj C)
    exact ⟨homAddEquivOfIsoRight e⟩
  refine ⟨hshift, ?_, ?_⟩
  · intro i hi
    have hneg : -(2 * (g : ℤ)) - i < 0 := by omega
    refine ⟨?_, ?_⟩
    · intro f
      obtain ⟨e⟩ := hshift i
      have hle : DerivedCategory.TStructure.t.IsLE Λ₀ 0 := by
        dsimp only [Λ₀]
        infer_instance
      have hge_shift : DerivedCategory.TStructure.t.IsGE
          ((DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ)) - i⟧) (i + 2 * (g : ℤ)) :=
        DerivedCategory.TStructure.t.isGE_shift (DerivedCategory.Q.obj C) 0
          (-(2 * (g : ℤ)) - i) (i + 2 * (g : ℤ)) (by omega)
      have h0 : e f = 0 :=
        DerivedCategory.TStructure.t.zero_of_isLE_of_isGE (e f) 0 (i + 2 * (g : ℤ))
          (by omega) hle hge_shift
      exact e.injective (h0.trans (map_zero e).symm)
    · exact DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj C) 0 (-(2 * (g : ℤ)) - i) hneg
  · constructor
    · obtain ⟨e⟩ := hshift (-(2 * (g : ℤ)))
      have h0 : -(2 * (g : ℤ)) - -(2 * (g : ℤ)) = 0 := by ring
      let ez : (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ)) - -(2 * (g : ℤ))⟧ ≅
          DerivedCategory.Q.obj C :=
        eqToIso (congrArg (fun m =>
          (shiftFunctor (DerivedCategory (ModuleCat.{u} k)) m).obj (DerivedCategory.Q.obj C)) h0) ≪≫
          (shiftFunctorZero (DerivedCategory (ModuleCat.{u} k)) ℤ).app (DerivedCategory.Q.obj C)
      exact ⟨e.trans (homAddEquivOfIsoRight ez)⟩
    · have h0 : -(2 * (g : ℤ)) - -(2 * (g : ℤ)) = 0 := by ring
      let e1 : (DerivedCategory.homologyFunctor (ModuleCat.{u} k)
          (-(2 * (g : ℤ)) - -(2 * (g : ℤ)))).obj (DerivedCategory.Q.obj C) ≅
          (DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).obj (DerivedCategory.Q.obj C) :=
        eqToIso (congrArg (fun m =>
          (DerivedCategory.homologyFunctor (ModuleCat.{u} k) m).obj (DerivedCategory.Q.obj C)) h0)
      let e2 : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).obj (DerivedCategory.Q.obj C) ≅
          C.homology 0 :=
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) 0).app C
      exact ⟨e1 ≪≫ e2⟩

/-! ### Part 3: Simplicial Bar-Resolution Model of `BG` and Non-Trivial Lower Terms -/

private lemma simplicial_bg_bm
    {k : Type u} [CommRing k] [HasDerivedCategory (ModuleCat.{u} k)]
    (G : Type u) [Group G] (g : ℕ) :
    let C_BG : CochainComplex (ModuleCat.{u} k) ℤ :=
      (groupCohomology.inhomogeneousCochains (Rep.trivial k G k)).extend
        ComplexShape.embeddingUpNat
    let Λ₀ : DerivedCategory (ModuleCat.{u} k) :=
      (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
    (∀ i : ℤ, -(2 * (g : ℤ)) < i →
      ∀ f : Λ₀ ⟶ ((DerivedCategory.Q.obj C_BG)⟦-(2 * (g : ℤ))⟧)⟦-i⟧, f = 0) ∧
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} k)
      (-(2 * (g : ℤ)) - (-(2 * (g : ℤ))))).obj (DerivedCategory.Q.obj C_BG) ≅
        ModuleCat.of k k) := by
  intro C_BG Λ₀
  have hpart2 := derived_category_bm_tstructure C_BG g
  refine ⟨fun i hi => (hpart2.2.1 i hi).1, ?_⟩
  obtain ⟨e1⟩ := hpart2.2.2.2
  let e2 : C_BG.homology 0 ≅
      (groupCohomology.inhomogeneousCochains (Rep.trivial k G k)).homology 0 :=
    HomologicalComplex.extendHomologyIso
      (groupCohomology.inhomogeneousCochains (Rep.trivial k G k))
      ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl
  let e3 : groupCohomology (Rep.trivial k G k) 0 ≅ ModuleCat.of k k :=
    groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)
  exact ⟨e1 ≪≫ e2 ≪≫ e3⟩

private lemma zmod2_even_cohomology_nontrivial (g r : ℕ) (hr : 1 ≤ r) :
    let i : ℤ := -(2 * (g : ℤ)) - (2 * (r : ℤ))
    i < -(2 * (g : ℤ)) ∧
    (-(2 * (g : ℤ)) - i = ((2 * r : ℕ) : ℤ)) ∧
    Nonempty (groupCohomology
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) (2 * r) ≅
      ModuleCat.of (ZMod 2) (ZMod 2)) ∧
    ¬ IsZero (groupCohomology
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) (2 * r)) := by
  intro i
  have hlt : i < -(2 * (g : ℤ)) := by dsimp [i]; omega
  have hdeg : -(2 * (g : ℤ)) - i = ((2 * r : ℕ) : ℤ) := by dsimp [i]; ring
  let G := Multiplicative (ZMod 2)
  let A : Rep (ZMod 2) G := Rep.trivial (ZMod 2) G (ZMod 2)
  let gen : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers gen := by
    intro x
    have hall : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hall (Multiplicative.toAdd x) with h0 | h1
    · refine ⟨0, ?_⟩
      change 1 = x
      apply Multiplicative.toAdd.injective
      simpa using h0.symm
    · refine ⟨1, ?_⟩
      change gen = x
      apply Multiplicative.toAdd.injective
      simpa [gen] using h1.symm
  have : NeZero (2 * r) := ⟨by omega⟩
  let S : ShortComplex (ModuleCat (ZMod 2)) := Rep.FiniteCyclicGroup.normHomCompSub A gen
  let eEven : groupCohomology A (2 * r) ≅ S.homology :=
    Rep.FiniteCyclicGroup.groupCohomologyIsoEven A gen hgen (2 * r) (even_two_mul r)
  have hf0 : S.f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (∑ y : G, A.ρ y x) = 0
    have hsum : (∑ y : G, A.ρ y x) = (Fintype.card G : ZMod 2) • x := by
      simp [A]
    rw [hsum]
    have hcard : Fintype.card G = 2 := by
      change Fintype.card (Multiplicative (ZMod 2)) = 2
      exact ZMod.card 2
    rw [hcard]
    have h2 : (2 : ZMod 2) = 0 := by decide
    change (2 : ZMod 2) * x = 0
    rw [h2, zero_mul]
  have hg0 : S.g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change A.ρ gen x - x = 0
    simp [A]
  have : IsIso S.iCycles := ShortComplex.isIso_iCycles _ hg0
  have : IsIso S.homologyπ := ShortComplex.isIso_homologyπ _ hf0
  let eHom : S.homology ≅ ModuleCat.of (ZMod 2) (ZMod 2) :=
    (asIso S.homologyπ).symm ≪≫ asIso S.iCycles
  let eTotal : groupCohomology A (2 * r) ≅ ModuleCat.of (ZMod 2) (ZMod 2) :=
    eEven ≪≫ eHom
  refine ⟨hlt, hdeg, ⟨eTotal⟩, ?_⟩
  intro hzero
  have hz2 : IsZero (ModuleCat.of (ZMod 2) (ZMod 2)) := hzero.of_iso eTotal.symm
  have hsub : Subsingleton (ZMod 2) := ModuleCat.isZero_iff_subsingleton.mp hz2
  have h01 : (0 : ZMod 2) = 1 := hsub.elim 0 1
  exact zero_ne_one h01

end OMA.P_mo_489978

/-- Complete proof of `OMA.S_mo_489978.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_489978.main :=
  ⟨fun aStar aLowerStar aShriek adj _ _ Λ g hω =>
      OMA.P_mo_489978.six_functor_bm_shift aStar aLowerStar aShriek adj Λ g hω,
   fun C _ g => OMA.P_mo_489978.derived_category_bm_tstructure C g,
   ⟨fun G _ g => OMA.P_mo_489978.simplicial_bg_bm G g,
    fun g r hr => OMA.P_mo_489978.zmod2_even_cohomology_nontrivial g r hr⟩⟩
