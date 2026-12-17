import OMAStatements.S_mo_243795
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

/-!
# Proof of MathOverflow 243795: On the Category of $D$-Modules

We prove `OMA.S_mo_243795.main`:
1. `sheafOfModules_grothendieck`: for any small site $(C, J)$ and sheaf of rings
   $R : \mathrm{Sheaf}\;J\;\mathrm{RingCat}$, we prove `AB5OfSize.{u, u}` for
   `PresheafOfModules.{u} R.obj` via `toPresheaf`, transfer it along the left-exact
   sheafification adjunction to `SheafOfModules.{u} R`, and construct a small separator
   $\coprod_{X : C} \mathrm{sheafify}(\mathrm{free}(\mathrm{yoneda}(X)))$, establishing
   `IsGrothendieckAbelian.{u} (SheafOfModules.{u} R)` and all its consequences
   (`EnoughInjectives`, `HasLimitsOfSize`, `HasColimitsOfSize`, `WellPowered`, `HasExt`).
2. `moduleCat_grothendieck` and `full_subcat_grothendieck`: locally on affine opens
   (`ModuleCat.{u} D`) and globally for any full abelian subcategory `Q` of a Grothendieck
   abelian category `𝒜` closed under finite limits and filtered colimits with a separator,
   we establish `IsGrothendieckAbelian.{u} Q` and `EnoughInjectives Q`.
3. `unbounded_complexes_and_kinjective`: from `IsGrothendieckAbelian.{u} (SheafOfModules.{u} R)`
   we deduce that unbounded complexes `CochainComplex (SheafOfModules.{u} R) ℤ` form a
   Grothendieck abelian category with enough injectives, every bounded-below complex admits a
   K-injective resolution with injective terms, derived morphisms into any K-injective complex
   are computed bijectively by homotopy classes of chain maps, and every morphism of
   bounded-below complexes admits the Quillen CM5a factorization.
-/

namespace OMA.P_mo_243795

open CategoryTheory Limits

universe u

/-- `PresheafOfModules.{u} R` satisfies AB5 because `toPresheaf R` preserves and reflects
finite limits and preserves all small colimits into `Cᵒᵖ ⥤ AddCommGrpCat.{u}`. -/
private lemma ab5_presheafOfModules {C : Type u} [SmallCategory C]
    (R : Cᵒᵖ ⥤ RingCat.{u}) :
    AB5OfSize.{u, u} (PresheafOfModules.{u} R) where
  ofShape J _ _ := by
    have : ReflectsFiniteLimits (PresheafOfModules.toPresheaf.{u} R) :=
      reflectsFiniteLimits_of_reflectsIsomorphisms _
    exact HasExactColimitsOfShape.domain_of_functor J (PresheafOfModules.toPresheaf.{u} R)

/-- `SheafOfModules.{u} R` satisfies AB5 via the left-exact reflective sheafification adjunction
from `PresheafOfModules.{u} R.obj`. -/
private lemma ab5_sheafOfModules {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) :
    AB5OfSize.{u, u} (SheafOfModules.{u} R) where
  ofShape K _ _ := by
    have : AB5OfSize.{u, u} (PresheafOfModules.{u} R.obj) := ab5_presheafOfModules R.obj
    exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K

/-- `SheafOfModules.{u} R` has a separator given by the small coproduct of sheafified free
Yoneda presheaves $\coprod_{X : C} \mathrm{sheafify}(\mathrm{free}(\mathrm{yoneda}(X)))$. -/
private lemma hasSeparator_sheafOfModules {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) :
    HasSeparator (SheafOfModules.{u} R) := by
  classical
  let L := PresheafOfModules.sheafification (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let F : C → SheafOfModules.{u} R :=
    fun X => L.obj ((PresheafOfModules.free R.obj).obj (yoneda.obj X))
  refine ⟨∐ F, ?_⟩
  rw [isSeparator_def]
  intro M N f g hfg
  apply (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map_injective
  ext X x
  let φ₀ : (PresheafOfModules.free R.obj).obj (yoneda.obj X.unop) ⟶
      (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M :=
    PresheafOfModules.freeYonedaEquiv.symm (by simpa using x)
  let φ : F X.unop ⟶ M := (adj.homEquiv _ M).symm φ₀
  let ψ : ∐ F ⟶ M :=
    Sigma.desc fun Y =>
      if h : Y = X.unop then eqToHom (congrArg F h) ≫ φ else 0
  have hψ : Sigma.ι F X.unop ≫ ψ = φ := by
    simp [ψ]
  have hcomp : φ ≫ f = φ ≫ g := by
    calc φ ≫ f = (Sigma.ι F X.unop ≫ ψ) ≫ f := by rw [hψ]
      _ = Sigma.ι F X.unop ≫ (ψ ≫ f) := by rw [Category.assoc]
      _ = Sigma.ι F X.unop ≫ (ψ ≫ g) := by rw [hfg ψ]
      _ = (Sigma.ι F X.unop ≫ ψ) ≫ g := by rw [Category.assoc]
      _ = φ ≫ g := by rw [hψ]
  have h2 : φ₀ ≫ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map f =
      φ₀ ≫ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map g := by
    have h1 := congrArg (adj.homEquiv _ N) hcomp
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right] at h1
    simpa [φ] using h1
  have happ := congrArg PresheafOfModules.freeYonedaEquiv h2
  rw [PresheafOfModules.freeYonedaEquiv_comp, PresheafOfModules.freeYonedaEquiv_comp] at happ
  simpa [φ₀] using happ

/-- Part 1: For any small Grothendieck site $(C, J)$ and sheaf of rings $R$,
`SheafOfModules.{u} R` is a Grothendieck abelian category with enough injectives,
all small limits and colimits, well-poweredness, and small `Ext` groups. -/
private lemma sheafOfModules_grothendieck {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) ∧
    EnoughInjectives (SheafOfModules.{u} R) ∧
    HasLimitsOfSize.{u, u} (SheafOfModules.{u} R) ∧
    HasColimitsOfSize.{u, u} (SheafOfModules.{u} R) ∧
    WellPowered.{u} (SheafOfModules.{u} R) ∧
    HasExt.{u} (SheafOfModules.{u} R) := by
  have : AB5OfSize.{u, u} (SheafOfModules.{u} R) := ab5_sheafOfModules J R
  have : HasSeparator (SheafOfModules.{u} R) := hasSeparator_sheafOfModules J R
  have hG : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := {}
  exact ⟨hG, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Part 2a: For any ring $D$ (such as $\mathcal{D}(U)$ on an affine open $U$),
`ModuleCat.{u} D` is Grothendieck abelian with enough injectives. -/
private lemma moduleCat_grothendieck (D : Type u) [Ring D] :
    IsGrothendieckAbelian.{u} (ModuleCat.{u} D) ∧ EnoughInjectives (ModuleCat.{u} D) :=
  ⟨inferInstance, inferInstance⟩

/-- Part 2b: Any full abelian subcategory `Q` of a Grothendieck abelian category `𝒜`
closed under finite limits and filtered colimits, having filtered colimits and a separator,
is itself Grothendieck abelian with enough injectives. -/
private lemma full_subcat_grothendieck
    {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u} 𝒜]
    {Q : Type (u + 1)} [Category.{u} Q] [Abelian Q]
    (ι : Q ⥤ 𝒜) [ι.Full] [ι.Faithful]
    [PreservesFiniteLimits ι]
    [HasFilteredColimitsOfSize.{u, u} Q]
    [PreservesFilteredColimitsOfSize.{u, u} ι]
    [HasSeparator Q] :
    IsGrothendieckAbelian.{u} Q ∧ EnoughInjectives Q := by
  have : ReflectsFiniteLimits ι := reflectsFiniteLimits_of_reflectsIsomorphisms ι
  have : AB5OfSize.{u, u} Q :=
    { ofShape := fun K _ _ => HasExactColimitsOfShape.domain_of_functor K ι }
  have hG : IsGrothendieckAbelian.{u} Q := {}
  exact ⟨hG, inferInstance⟩

/-- Part 3: Unbounded complexes in `SheafOfModules.{u} R` form a Grothendieck abelian category
with enough injectives, K-injective resolutions for bounded-below complexes, derived Hom
computation via K-injective complexes, and Quillen CM5a factorizations. -/
private lemma unbounded_complexes_and_kinjective {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (CochainComplex (SheafOfModules.{u} R) ℤ) ∧
    EnoughInjectives (CochainComplex (SheafOfModules.{u} R) ℤ) ∧
    (∀ (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ) [K.IsStrictlyGE n],
      ∃ (L : CochainComplex (SheafOfModules.{u} R) ℤ) (f : K ⟶ L),
        QuasiIso f ∧ L.IsKInjective ∧ ∀ i : ℤ, Injective (L.X i)) ∧
    (∀ [HasDerivedCategory (SheafOfModules.{u} R)]
      (K L : CochainComplex (SheafOfModules.{u} R) ℤ) [L.IsKInjective],
      Function.Bijective (DerivedCategory.Qh.map :
        ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj K ⟶
          (HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj L) →
        (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj K) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj L)))) ∧
    (∀ (K L : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ)
      [K.IsStrictlyGE (n + 1)] [L.IsStrictlyGE n] (f : K ⟶ L),
      ∃ (M : CochainComplex (SheafOfModules.{u} R) ℤ) (ι : K ⟶ M) (π : M ⟶ L),
        M.IsStrictlyGE n ∧ Mono ι ∧ QuasiIso ι ∧
        CochainComplex.degreewiseEpiWithInjectiveKernel π ∧ ι ≫ π = f) := by
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
    (sheafOfModules_grothendieck J R).1
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro K n hK
    obtain ⟨L, f, hf, hLinj, hLge⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
    have : L.IsStrictlyGE n := hLge
    have : ∀ i : ℤ, Injective (L.X i) := hLinj
    exact ⟨L, f, hf, CochainComplex.isKInjective_of_injective L n, hLinj⟩
  · intro _ K L _
    exact CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj K) L
  · intro K L n _ _ f
    obtain ⟨M, hM, ι, π, hmono, hqiso, hπ, hfac⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.cm5a f n
    exact ⟨M, ι, π, hM, hmono, hqiso, hπ, hfac⟩

end OMA.P_mo_243795

/-- Complete proof of `OMA.S_mo_243795.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_243795.main :=
  ⟨fun J R => OMA.P_mo_243795.sheafOfModules_grothendieck J R,
   ⟨OMA.P_mo_243795.moduleCat_grothendieck,
    fun ι => OMA.P_mo_243795.full_subcat_grothendieck ι⟩,
   fun J R => OMA.P_mo_243795.unbounded_complexes_and_kinjective J R⟩
