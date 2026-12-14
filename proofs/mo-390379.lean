import OMAStatements.S_mo_390379
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Endomorphism

/-!
# Proof for MO 390379 (Automorphism of a stack morphism)
-/

namespace OMA.P_mo_390379

open CategoryTheory
open OMA.S_mo_390379

universe v₁ u₁ v₂ u₂

private lemma isHomLift_of_aut {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) {S : 𝒮} (s : p.Fiber S) (ψ : Aut s.1) :
    p.IsHomLift (eqToIso s.2.symm ≪≫ p.mapIso ψ ≪≫ eqToIso s.2).hom ψ.hom := by
  refine IsHomLift.of_fac p _ ψ.hom s.2 s.2 ?_
  dsimp
  rfl

private def stackAutEquivAut {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : StackAut p S s ≃* Aut s.1 where
  toFun g := g.1.2
  invFun ψ := ⟨(eqToIso s.2.symm ≪≫ p.mapIso ψ ≪≫ eqToIso s.2, ψ), isHomLift_of_aut p s ψ⟩
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · apply Iso.ext
      have hfac := @IsHomLift.fac' _ _ _ _ p _ _ _ _ g.1.1.hom g.1.2.hom g.2
      change eqToHom s.2.symm ≫ p.map g.1.2.hom ≫ eqToHom s.2 = g.1.1.hom
      rw [hfac]
      simp
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def projBaseHom {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : StackAut p S s →* Aut S where
  toFun g := g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

private def inclVerticalHom {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) : VerticalAut p S s →* StackAut p S s where
  toFun α :=
    ⟨(1, Functor.Fiber.fiberInclusion.mapIso α), by
      have : p.IsHomLift (𝟙 S) α.hom.1 := α.hom.2
      exact this⟩
  map_one' := Subtype.ext (Prod.ext rfl (Iso.ext rfl))
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm (Iso.ext rfl))

private lemma inclVerticalHom_injective {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S) :
    Function.Injective (inclVerticalHom p S s) := by
  intro α₁ α₂ h
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  exact congrArg (fun g : StackAut p S s => g.1.2.hom) h

private lemma projBase_eq_one_iff {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S)
    (g : StackAut p S s) :
    projBaseHom p S s g = 1 ↔ ∃ α, inclVerticalHom p S s α = g := by
  constructor
  · intro hg
    have hg1 : g.1.1 = 1 := hg
    have hhom : p.IsHomLift (𝟙 S) g.1.2.hom := by
      have h := g.2
      rw [hg1] at h
      exact h
    have hinv : p.IsHomLift (𝟙 S) g.1.2.inv := by
      have h : p.IsHomLift (1 : Aut S).inv g.1.2.inv := by
        rw [← hg1]
        exact @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _ g.1.1 g.1.2 g.2
      exact h
    refine ⟨{ hom := ⟨g.1.2.hom, hhom⟩, inv := ⟨g.1.2.inv, hinv⟩,
              hom_inv_id := Functor.Fiber.hom_ext g.1.2.hom_inv_id,
              inv_hom_id := Functor.Fiber.hom_ext g.1.2.inv_hom_id }, ?_⟩
    exact Subtype.ext (Prod.ext hg1.symm (Iso.ext rfl))
  · rintro ⟨α, rfl⟩
    rfl

private lemma liftOver_torsor {𝒮 : Type u₁} [Category.{v₁} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮)
    (hiso : ∀ {R S : 𝒮} {a b : 𝒳} (φ : R ≅ S) (ψ : a ⟶ b), p.IsHomLift φ.hom ψ → IsIso ψ)
    (S : 𝒮) (s : p.Fiber S) (φ : Aut S) (ψ₁ ψ₂ : LiftOver p S s φ) :
    ∃! α : VerticalAut p S s, α.hom.1 ≫ ψ₁.1 = ψ₂.1 := by
  have h1 : IsIso ψ₁.1 := hiso φ ψ₁.1 ψ₁.2
  let ψ₁Iso : s.1 ≅ s.1 := asIso ψ₁.1
  have hψ₁Lift : p.IsHomLift φ.hom ψ₁Iso.hom := ψ₁.2
  have hinvLift : p.IsHomLift φ.inv (inv ψ₁.1) := by
    change p.IsHomLift φ.inv ψ₁Iso.inv
    exact @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _ φ ψ₁Iso hψ₁Lift
  have hψ₂Lift : p.IsHomLift φ.hom ψ₂.1 := ψ₂.2
  have hcompLift : p.IsHomLift (𝟙 S) (ψ₂.1 ≫ inv ψ₁.1) := by
    have hcomp : p.IsHomLift (φ.hom ≫ φ.inv) (ψ₂.1 ≫ inv ψ₁.1) :=
      @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ φ.hom φ.inv ψ₂.1 (inv ψ₁.1) hψ₂Lift hinvLift
    rw [φ.hom_inv_id] at hcomp
    exact hcomp
  have hfIso : IsIso (ψ₂.1 ≫ inv ψ₁.1) := hiso (Iso.refl S) (ψ₂.1 ≫ inv ψ₁.1) hcompLift
  let fIso : s.1 ≅ s.1 := asIso (ψ₂.1 ≫ inv ψ₁.1)
  have hfInvLift : p.IsHomLift (𝟙 S) fIso.inv :=
    @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _ (Iso.refl S) fIso hcompLift
  let α : VerticalAut p S s :=
    { hom := ⟨ψ₂.1 ≫ inv ψ₁.1, hcompLift⟩
      inv := ⟨fIso.inv, hfInvLift⟩
      hom_inv_id := Functor.Fiber.hom_ext fIso.hom_inv_id
      inv_hom_id := Functor.Fiber.hom_ext fIso.inv_hom_id }
  refine ⟨α, ?_, ?_⟩
  · change (ψ₂.1 ≫ inv ψ₁.1) ≫ ψ₁.1 = ψ₂.1
    simp
  · intro α' hα'
    apply Iso.ext
    apply Functor.Fiber.hom_ext
    have hcancel : α'.hom.1 ≫ ψ₁.1 = α.hom.1 ≫ ψ₁.1 := by
      rw [hα']
      change ψ₂.1 = (ψ₂.1 ≫ inv ψ₁.1) ≫ ψ₁.1
      simp
    exact (cancel_mono ψ₁.1).mp hcancel

end OMA.P_mo_390379

open CategoryTheory OMA.S_mo_390379 OMA.P_mo_390379 in
theorem OMA.solution : type_of% @OMA.S_mo_390379.main := by
  intro 𝒮 _ 𝒳 _ p hiso S s
  refine ⟨⟨stackAutEquivAut p S s⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨projBaseHom p S s, fun _ => rfl, inclVerticalHom p S s,
      inclVerticalHom_injective p S s, projBase_eq_one_iff p S s⟩
  · intro φ ψ
    exact hiso φ ψ.1 ψ.2
  · intro φ ψ₁ ψ₂
    exact liftOver_torsor p hiso S s φ ψ₁ ψ₂
  · intro T t U
    let instPt : MulAction (StackAut p S s) (FiberProdPt p s t U) :=
      { smul := fun g pt => ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩
        one_smul := fun pt => by
          refine Sigma.ext rfl ?_
          simp only [heq_eq_eq]
          ext
          · change pt.2.1 ≫ 𝟙 s.1 = pt.2.1
            exact Category.comp_id _
          · rfl
        mul_smul := fun g h pt => by
          refine Sigma.ext rfl ?_
          simp only [heq_eq_eq]
          ext
          · change pt.2.1 ≫ (h.1.2.hom ≫ g.1.2.hom) = (pt.2.1 ≫ h.1.2.hom) ≫ g.1.2.hom
            exact (Category.assoc _ _ _).symm
          · rfl }
    let instQuot : MulAction (StackAut p S s) (Quotient (fiberProdSetoid p s t U)) :=
      letI := instPt
      { smul := fun g =>
          Quotient.lift (fun pt => Quotient.mk (fiberProdSetoid p s t U) (g • pt)) (by
            intro pt₁ pt₂ hrel
            apply Quotient.sound
            rcases hrel with ⟨ι, h₁, h₂⟩
            refine ⟨ι, ?_, h₂⟩
            change ι.hom.1 ≫ (pt₂.2.1 ≫ g.1.2.hom) = pt₁.2.1 ≫ g.1.2.hom
            rw [← Category.assoc, h₁])
        one_smul := fun q => Quotient.inductionOn q (fun pt => by
          change Quotient.mk (fiberProdSetoid p s t U) ((1 : StackAut p S s) • pt) =
            Quotient.mk (fiberProdSetoid p s t U) pt
          rw [one_smul])
        mul_smul := fun g h q => Quotient.inductionOn q (fun pt => by
          change Quotient.mk (fiberProdSetoid p s t U) ((g * h) • pt) =
            Quotient.mk (fiberProdSetoid p s t U) (g • (h • pt))
          rw [mul_smul]) }
    refine ⟨instPt, ?_, ⟨instQuot, fun _ _ => rfl⟩⟩
    intro g pt
    refine ⟨rfl, ?_⟩
    have hfac := @IsHomLift.fac' _ _ _ _ p _ _ _ _ g.1.1.hom g.1.2.hom g.2
    rw [p.map_comp, hfac]
    simp
