import OMAStatements.S_mo_403014

open OMA.S_mo_403014
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

private theorem biprod_add_comm
    (C : Type) [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (X Y : C) (f g : Y ⟶ X) :
    biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) = f + g ∧
    biprod.lift g f ≫ biprod.desc (𝟙 X) (𝟙 X) = biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) := by
  have hfg : biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) = f + g := by
    simp only [biprod.lift_desc, Category.comp_id]
  have hgf : biprod.lift g f ≫ biprod.desc (𝟙 X) (𝟙 X) = g + f := by
    simp only [biprod.lift_desc, Category.comp_id]
  exact ⟨hfg, by rw [hfg, hgf, add_comm]⟩

private theorem globalMul_ring_axioms
    (C : Type) [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    (R : C) [MonObj R] (f g h : 𝟙_ C ⟶ R) :
    globalMul R (globalMul R f g) h = globalMul R f (globalMul R g h) ∧
    globalMul R η[R] f = f ∧
    globalMul R f η[R] = f ∧
    globalMul R (f + g) h = globalMul R f h + globalMul R g h ∧
    globalMul R f (g + h) = globalMul R f g + globalMul R f h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold globalMul
    have hunit :
        (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
          (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by
      calc (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom
          = (λ_ (𝟙_ C)).inv ≫ ((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom := by
            rw [unitors_inv_equal]
        _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by
            rw [← triangle_assoc_comp_right_inv]
    have htensorL : (((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ μ[R]) ⊗ₘ h) =
        ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (μ[R] ▷ R) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
    have htensorR : (f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h) ≫ μ[R])) =
        (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (R ◁ μ[R]) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
    rw [htensorL, htensorR]
    calc (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (μ[R] ▷ R)) ≫ μ[R]
        = ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C)) ≫
            (((f ⊗ₘ g) ⊗ₘ h) ≫ ((μ[R] ▷ R) ≫ μ[R])) := by
          simp only [Category.assoc]
      _ = ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C)) ≫
            (((f ⊗ₘ g) ⊗ₘ h) ≫ ((α_ R R R).hom ≫ (R ◁ μ[R]) ≫ μ[R])) := by
          rw [MonObj.mul_assoc]
      _ = ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom) ≫
            (f ⊗ₘ (g ⊗ₘ h)) ≫ (R ◁ μ[R]) ≫ μ[R] := by
          simp only [Category.assoc, associator_naturality_assoc]
      _ = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (R ◁ μ[R])) ≫ μ[R] := by
          rw [hunit]
          simp only [Category.assoc]
  · unfold globalMul
    calc (λ_ (𝟙_ C)).inv ≫ (η[R] ⊗ₘ f) ≫ μ[R]
        = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C ◁ f) ≫ (η[R] ▷ R)) ≫ μ[R] := by
          rw [tensorHom_def']
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (η[R] ▷ R) ≫ μ[R] := by
          simp only [Category.assoc]
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ R).hom := by
          rw [MonObj.one_mul]
      _ = f := by
          rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  · unfold globalMul
    calc (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ η[R]) ≫ μ[R]
        = (λ_ (𝟙_ C)).inv ≫ ((f ▷ 𝟙_ C) ≫ (R ◁ η[R])) ≫ μ[R] := by
          rw [tensorHom_def]
      _ = (λ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (R ◁ η[R]) ≫ μ[R] := by
          simp only [Category.assoc]
      _ = (λ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (ρ_ R).hom := by
          rw [MonObj.mul_one]
      _ = f := by
          rw [unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  · unfold globalMul
    simp only [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
  · unfold globalMul
    simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]

private theorem biprod_distrib_mul
    (C : Type) [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [HasBinaryBiproducts C] (R X Y : C) [MonObj R]
    (f g : X ⟶ R) (h : Y ⟶ R) :
    ((biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R)) ⊗ₘ h) ≫ μ[R] =
      (f ⊗ₘ h) ≫ μ[R] + (g ⊗ₘ h) ≫ μ[R] ∧
    (h ⊗ₘ (biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R))) ≫ μ[R] =
      (h ⊗ₘ f) ≫ μ[R] + (h ⊗ₘ g) ≫ μ[R] := by
  have hadd : biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R) = f + g := by
    simp only [biprod.lift_desc, Category.comp_id]
  rw [hadd]
  exact ⟨by simp only [MonoidalPreadditive.add_tensor, Preadditive.add_comp],
         by simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp]⟩

private theorem eckmann_hilton_monObj
    (C : Type) [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C)
    (m₁ m₂ : MonObj X)
    (hone : @MonObj.one _ _ _ X m₁ = @MonObj.one _ _ _ X m₂)
    (hinter : (@MonObj.mul _ _ _ X m₁ ⊗ₘ @MonObj.mul _ _ _ X m₁) ≫ @MonObj.mul _ _ _ X m₂ =
      tensorμ X X X X ≫ (@MonObj.mul _ _ _ X m₂ ⊗ₘ @MonObj.mul _ _ _ X m₂) ≫
        @MonObj.mul _ _ _ X m₁) :
    @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₂ ∧
    (β_ X X).hom ≫ @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₁ := by
  let η₁ : 𝟙_ C ⟶ X := @MonObj.one _ _ _ X m₁
  let μ₁ : X ⊗ X ⟶ X := @MonObj.mul _ _ _ X m₁
  let μ₂ : X ⊗ X ⟶ X := @MonObj.mul _ _ _ X m₂
  have hμ₁_r : (𝟙 X ⊗ₘ η₁) ≫ μ₁ = (ρ_ X).hom := by
    rw [id_tensorHom]; exact @MonObj.mul_one _ _ _ X m₁
  have hμ₁_l : (η₁ ⊗ₘ 𝟙 X) ≫ μ₁ = (λ_ X).hom := by
    rw [tensorHom_id]; exact @MonObj.one_mul _ _ _ X m₁
  have hμ₂_r : (𝟙 X ⊗ₘ η₁) ≫ μ₂ = (ρ_ X).hom := by
    rw [id_tensorHom]
    change X ◁ (@MonObj.one _ _ _ X m₁) ≫ μ₂ = (ρ_ X).hom
    rw [hone]
    exact @MonObj.mul_one _ _ _ X m₂
  have hμ₂_l : (η₁ ⊗ₘ 𝟙 X) ≫ μ₂ = (λ_ X).hom := by
    rw [tensorHom_id]
    change (@MonObj.one _ _ _ X m₁) ▷ X ≫ μ₂ = (λ_ X).hom
    rw [hone]
    exact @MonObj.one_mul _ _ _ X m₂
  have h12 : μ₁ = μ₂ := by
    have hcomp := congrArg (fun k => ((𝟙 X ⊗ₘ η₁) ⊗ₘ (η₁ ⊗ₘ 𝟙 X)) ≫ k) hinter
    have hL : ((𝟙 X ⊗ₘ η₁) ⊗ₘ (η₁ ⊗ₘ 𝟙 X)) ≫ (μ₁ ⊗ₘ μ₁) ≫ μ₂ =
        ((ρ_ X).hom ⊗ₘ (λ_ X).hom) ≫ μ₂ := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, hμ₁_r, hμ₁_l]
    have hR : ((𝟙 X ⊗ₘ η₁) ⊗ₘ (η₁ ⊗ₘ 𝟙 X)) ≫ tensorμ X X X X ≫ (μ₂ ⊗ₘ μ₂) ≫ μ₁ =
        tensorμ X (𝟙_ C) (𝟙_ C) X ≫ ((ρ_ X).hom ⊗ₘ (λ_ X).hom) ≫ μ₁ := by
      rw [tensorμ_natural_assoc, ← Category.assoc _ (μ₂ ⊗ₘ μ₂) μ₁,
          tensorHom_comp_tensorHom, hμ₂_r, hμ₂_l]
    have hcoh : tensorμ X (𝟙_ C) (𝟙_ C) X = 𝟙 ((X ⊗ 𝟙_ C) ⊗ (𝟙_ C ⊗ X)) := by
      dsimp only [tensorμ]
      have hbb : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
        apply (cancel_mono (λ_ (𝟙_ C)).hom).mp
        rw [Category.id_comp, braiding_leftUnitor, unitors_equal]
      simp [hbb]
    rw [hL, hR, hcoh, Category.id_comp] at hcomp
    have : IsIso ((ρ_ X).hom ⊗ₘ (λ_ X).hom) := inferInstance
    exact ((cancel_epi ((ρ_ X).hom ⊗ₘ (λ_ X).hom)).mp hcomp).symm
  refine ⟨h12, ?_⟩
  have hcomp := congrArg (fun k => ((η₁ ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ η₁)) ≫ k) hinter
  have hL : ((η₁ ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ η₁)) ≫ (μ₁ ⊗ₘ μ₁) ≫ μ₂ =
      ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ μ₁ := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, hμ₁_l, hμ₁_r, h12]
  have hR : ((η₁ ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ η₁)) ≫ tensorμ X X X X ≫ (μ₂ ⊗ₘ μ₂) ≫ μ₁ =
      tensorμ (𝟙_ C) X X (𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ μ₁ := by
    rw [tensorμ_natural_assoc, ← Category.assoc _ (μ₂ ⊗ₘ μ₂) μ₁,
        tensorHom_comp_tensorHom, hμ₂_l, hμ₂_r]
  have hbraid : tensorμ (𝟙_ C) X X (𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) =
      ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom := by
    dsimp only [tensorμ]
    rw [tensorHom_def']
    have h1 : (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).inv ≫ ((𝟙_ C ⊗ X) ◁ (ρ_ X).hom) =
        (𝟙_ C ◁ (X ◁ (ρ_ X).hom)) ≫ (α_ (𝟙_ C) X X).inv := by
      rw [associator_inv_naturality_right]
    have h2 : (α_ X X (𝟙_ C)).hom ≫ (X ◁ (ρ_ X).hom) = (ρ_ (X ⊗ X)).hom :=
      (rightUnitor_tensor_hom X X).symm
    have h3 : (α_ (𝟙_ C) X X).inv ≫ ((λ_ X).hom ▷ X) = (λ_ (X ⊗ X)).hom :=
      (leftUnitor_tensor_hom X X).symm
    calc ((α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).inv) ≫
          (𝟙_ C ◁ (β_ X X).hom ▷ 𝟙_ C) ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).hom) ≫
          (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).inv) ≫ (((𝟙_ C ⊗ X) ◁ (ρ_ X).hom) ≫ ((λ_ X).hom ▷ X))
        = (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).inv) ≫
            (𝟙_ C ◁ (β_ X X).hom ▷ 𝟙_ C) ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).hom) ≫
            (𝟙_ C ◁ (X ◁ (ρ_ X).hom)) ≫ (α_ (𝟙_ C) X X).inv ≫ ((λ_ X).hom ▷ X) := by
          simp only [Category.assoc, reassoc_of% h1]
      _ = (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).inv) ≫
            (𝟙_ C ◁ (β_ X X).hom ▷ 𝟙_ C) ≫ (𝟙_ C ◁ (ρ_ (X ⊗ X)).hom) ≫ (λ_ (X ⊗ X)).hom := by
          rw [h3, ← Category.assoc (𝟙_ C ◁ (α_ X X (𝟙_ C)).hom),
              ← MonoidalCategory.whiskerLeft_comp, h2]
      _ = (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).inv) ≫
            (𝟙_ C ◁ (ρ_ (X ⊗ X)).hom) ≫ (𝟙_ C ◁ (β_ X X).hom) ≫ (λ_ (X ⊗ X)).hom := by
          simp only [← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_naturality]
      _ = (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (X ◁ (ρ_ X).hom)) ≫
            (λ_ (X ⊗ X)).hom ≫ (β_ X X).hom := by
          rw [leftUnitor_naturality]
          simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← h2,
                     Iso.inv_hom_id_assoc]
      _ = (((𝟙_ C ⊗ X) ◁ (ρ_ X).hom) ≫ ((λ_ X).hom ▷ X)) ≫ (β_ X X).hom := by
          have h1' : (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (X ◁ (ρ_ X).hom)) ≫
              (α_ (𝟙_ C) X X).inv = (𝟙_ C ⊗ X) ◁ (ρ_ X).hom := by
            rw [← h1, Iso.hom_inv_id_assoc]
          rw [← h3]
          simp only [Category.assoc, reassoc_of% h1']
  rw [hL, hR, ← Category.assoc, hbraid, Category.assoc] at hcomp
  have : IsIso ((λ_ X).hom ⊗ₘ (ρ_ X).hom) := inferInstance
  exact ((cancel_epi ((λ_ X).hom ⊗ₘ (ρ_ X).hom)).mp hcomp).symm

theorem OMA.solution : type_of% @OMA.S_mo_403014.main :=
  ⟨biprod_add_comm, globalMul_ring_axioms, biprod_distrib_mul, eckmann_hilton_monObj⟩
