import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Center.Localization
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Topology.Basic

/-! Central characters and higher extensions in the category of smooth representations.
Source: https://mathoverflow.net/questions/457137 -/

namespace OMA.S_mo_457137

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v w

variable (k : Type u) [Field k] (G : Type v) [Group G] [TopologicalSpace G]

/-- A representation is smooth when each vector is fixed on an open neighborhood of the identity. -/
def smooth : ObjectProperty (Rep.{w} k G) := fun X =>
  ∀ x : X, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g ∈ U, X.ρ g x = x

abbrev SmoothRep := (smooth k G).FullSubcategory

private abbrev forgetModule : Rep.{w} k G ⥤ ModuleCat.{w} k := forget₂ _ _

instance : (smooth.{u,v,w} k G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h x := by
    obtain ⟨U, hU, h1, hfix⟩ := h (f.hom x)
    refine ⟨U, hU, h1, ?_⟩
    intro g hg
    have hf := (ModuleCat.mono_iff_injective ((forgetModule k G).map f)).mp inferInstance
    apply hf
    change f.hom (X.ρ g x) = f.hom x
    rw [Rep.hom_comm_apply, hfix g hg]

instance : (smooth.{u,v,w} k G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h y := by
    have hf := (ModuleCat.epi_iff_surjective ((forgetModule k G).map f)).mp inferInstance
    obtain ⟨x, hx⟩ := hf y
    change f.hom x = y at hx
    obtain ⟨U, hU, h1, hfix⟩ := h x
    refine ⟨U, hU, h1, ?_⟩
    intro g hg
    rw [← hx, ← Rep.hom_comm_apply, hfix g hg]

instance : (smooth.{u,v,w} k G).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape (fun (J : Type) _ => by
    classical
    constructor
    rintro X ⟨p⟩ x
    have hfix : ∀ j : J, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
        ∀ g ∈ U, (p.diag.obj ⟨j⟩).ρ g ((p.π.app ⟨j⟩).hom x) =
          (p.π.app ⟨j⟩).hom x :=
      fun j => p.prop_diag_obj ⟨j⟩ ((p.π.app ⟨j⟩).hom x)
    choose U ho h1 hU using hfix
    refine ⟨⋂ j, U j, isOpen_iInter_of_finite ho, Set.mem_iInter.mpr h1, ?_⟩
    intro g hg
    let F := forgetModule.{u,v,w} k G ⋙ forget (ModuleCat.{w} k)
    let l : IsLimit (F.mapCone p.toLimitPresentation.cone) := isLimitOfPreserves F p.isLimit
    apply (Types.isLimitEquivSections l).injective
    apply Subtype.ext
    funext j
    obtain ⟨j⟩ := j
    change (p.π.app ⟨j⟩).hom (X.ρ g x) = (p.π.app ⟨j⟩).hom x
    exact (Rep.hom_comm_apply (p.π.app ⟨j⟩) g x).trans
      (hU j g (Set.mem_iInter.mp hg j)))

noncomputable instance : Abelian (SmoothRep.{u,v,w} k G) := by
  let P := smooth.{u,v,w} k G
  letI : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) :=
    fun {X Y} f => by
      let := P.preservesKernels_ι f
      let := P.preservesCokernels_ι f
      let := P.preservesKernels_ι (cokernel.π f)
      let := P.preservesCokernels_ι (kernel.ι f)
      let e := Abelian.PreservesCoimageImageComparison.iso P.ι f
      have he : IsIso (P.ι.map (Abelian.coimageImageComparison f)) := by
        exact (Arrow.isIso_iff_isIso_of_isIso e.hom).mpr inferInstance
      exact P.fullyFaithfulι.isIso_of_isIso_map _
  exact Abelian.ofCoimageImageComparisonIsIso

instance : CategoryTheory.Linear k (SmoothRep.{u,v,w} k G) :=
  inferInstanceAs (CategoryTheory.Linear k (InducedCategory (Rep.{w} k G)
    (ObjectProperty.FullSubcategory.obj (P := smooth.{u,v,w} k G))))

instance : HasExt.{max u v (w + 1)} (SmoothRep.{u,v,w} k G) := HasExt.standard _

/-- A central character acts by its scalar on every vector. -/
def HasCentralCharacter (X : SmoothRep.{u,v,w} k G) (χ : Subgroup.center G →* kˣ) : Prop :=
  ∀ z : Subgroup.center G, ∀ x : X.obj, X.obj.ρ z.1 x = (χ z : k) • x

/-- For every degree, a nonzero extension between smooth representations with central
characters forces those characters to coincide. The result is uniform in the field and the
topological group, so it applies to the smooth admissible representations in the source question. -/
theorem main :
    ∀ (X Y : SmoothRep.{u,v,w} k G) (χ ψ : Subgroup.center G →* kˣ),
      HasCentralCharacter k G X χ → HasCentralCharacter k G Y ψ →
      ∀ n : ℕ, (∃ e : Ext X Y n, e ≠ 0) → χ = ψ := by sorry

end OMA.S_mo_457137
