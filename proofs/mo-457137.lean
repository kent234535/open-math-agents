import OMAStatements.S_mo_457137

/-! The central actions agree by naturality after localization at quasi-isomorphisms. -/

namespace OMA.S_mo_457137

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

/-- A natural endomorphism acts termwise on a cochain complex. -/
private def cochainCenter {C : Type u} [Category.{v} C] [Abelian C]
    (t : CatCenter C) : CatCenter (CochainComplex C ℤ) where
  app K := { f := fun j => t.app (K.X j), comm' := fun i j _ => (t.naturality (K.d i j)).symm }
  naturality {K L} f := by
    ext j
    exact t.naturality (f.f j)

private theorem cochainCenter_single {C : Type u} [Category.{v} C] [Abelian C]
    (t : CatCenter C) (j : ℤ) (X : C) :
    (cochainCenter t).app ((CochainComplex.singleFunctor C j).obj X) =
      (CochainComplex.singleFunctor C j).map (t.app X) := by
  ext i
  change t.app (((HomologicalComplex.single C (.up ℤ) j).obj X).X i) =
    ((HomologicalComplex.single C (.up ℤ) j).map (t.app X)).f i
  by_cases h : i = j
  · subst i
    rw [HomologicalComplex.single_map_f_self]
    rw [t.naturality_assoc]
    simp
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) j X i h).eq_of_src _ _

private theorem scalar_eq_of_nonzero_ext {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [CategoryTheory.Linear k C] [HasExt C]
    (t : CatCenter C) {X Y : C} {a b : k} (hX : t.app X = a • 𝟙 X)
    (hY : t.app Y = b • 𝟙 Y) {n : ℕ} (x : Ext X Y n) (hx : x ≠ 0) : a = b := by
  let := HasDerivedCategory.standard C
  let S := DerivedCategory.singleFunctor C
  let tD : CatCenter (DerivedCategory C) :=
    (cochainCenter t).localization DerivedCategory.Q
      (HomologicalComplex.quasiIso C (.up ℤ))
  have happ (i : ℤ) (Z : C) : tD.app ((S i).obj Z) = (S i).map (t.app Z) := by
    change tD.app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj Z)) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor C i).map (t.app Z))
    dsimp only [tD]
    rw [CatCenter.localization_app, cochainCenter_single]
  let iso := ((DerivedCategory.singleFunctors C).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (add_neg_cancel _)).app Y
  let f : (S 0).obj X ⟶ (S (-(n : ℤ))).obj Y := x.hom ≫ iso.hom
  have hf : f ≠ 0 := by
    intro h
    apply hx
    apply Ext.homEquiv.injective
    have h' := congrArg (fun q => q ≫ iso.inv) h
    simpa [f] using h'
  have he := tD.naturality f
  rw [happ, happ, hX, hY] at he
  have he' : b • f = a • f := by
    simpa [Functor.map_smul, Linear.comp_smul, Linear.smul_comp] using he
  exact (smul_left_injective k hf) he'.symm

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]

/-- The group center acts on the identity functor of smooth representations. -/
private def groupCenter (z : Subgroup.center G) : CatCenter (SmoothRep.{u,v,w} k G) where
  app X := ObjectProperty.homMk (Rep.ofHom ⟨X.obj.ρ z.1, fun g => by
    change X.obj.ρ z.1 ∘ₗ X.obj.ρ g = X.obj.ρ g ∘ₗ X.obj.ρ z.1
    rw [← Rep.ρ_mul, ← Rep.ρ_mul]
    congr 1
    exact (Subgroup.mem_center_iff.mp z.property g).symm⟩)
  naturality {X Y} f := by
    apply ObjectProperty.hom_ext
    ext x
    change Y.obj.ρ z.1 (f.hom.hom x) = f.hom.hom (X.obj.ρ z.1 x)
    exact (Rep.hom_comm_apply f.hom z.1 x).symm

private theorem groupCenter_scalar (X : SmoothRep.{u,v,w} k G) (χ : Subgroup.center G →* kˣ)
    (hX : HasCentralCharacter k G X χ) (z : Subgroup.center G) :
    (groupCenter z).app X = (χ z : k) • 𝟙 X := by
  apply ObjectProperty.hom_ext
  ext x
  exact hX z x

end OMA.S_mo_457137

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_457137

theorem OMA.solution : type_of% @OMA.S_mo_457137.main := by
  intro k _ G _ _ X Y χ ψ hX hY n h
  obtain ⟨e, he⟩ := h
  apply MonoidHom.ext
  intro z
  apply Units.ext
  exact scalar_eq_of_nonzero_ext (groupCenter z) (groupCenter_scalar X χ hX z)
    (groupCenter_scalar Y ψ hY z) e he
