import OMAStatements.S_mo_417504
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

open CategoryTheory CategoryTheory.Limits OMA.S_mo_417504

namespace Abelian2CatProof

section Strict2Cats

private local instance exactFunctorCat (A B : AbelianCat) : Category.{0} (ExactFunctor A B) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp α β := α ≫ β

private def exactFunctorId (A : AbelianCat) : ExactFunctor A A where
  functor := 𝟭 A.obj
  presFinLim := inferInstance
  presFinColim := inferInstance

private def exactFunctorComp {A B C : AbelianCat}
    (F : ExactFunctor A B) (G : ExactFunctor B C) : ExactFunctor A C where
  functor := F.functor ⋙ G.functor
  presFinLim := @comp_preservesFiniteLimits _ _ _ _ _ _ F.functor G.functor F.presFinLim G.presFinLim
  presFinColim := @comp_preservesFiniteColimits _ _ _ _ _ _ F.functor G.functor F.presFinColim G.presFinColim

private abbrev bicatAbelianCat : Bicategory.{0, 0} AbelianCat where
  Hom := ExactFunctor
  homCategory := exactFunctorCat
  id := exactFunctorId
  comp := exactFunctorComp
  whiskerLeft F _ _ η := Functor.whiskerLeft F.functor η
  whiskerRight η H := Functor.whiskerRight η H.functor
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := NatTrans.ext (funext fun _ => rfl)
  whiskerLeft_comp _ _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)
  id_whiskerRight _ G := NatTrans.ext (funext fun X => G.functor.map_id _)
  comp_whiskerRight _ _ H := NatTrans.ext (funext fun X => H.functor.map_comp _ _)
  whisker_exchange θ η := NatTrans.ext (funext fun X => (η.naturality (θ.app X)).symm)
  id_whiskerLeft η := NatTrans.ext (funext fun X => by
    change η.app X = 𝟙 _ ≫ η.app X ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
  comp_whiskerLeft f g _ _ η := NatTrans.ext (funext fun X => by
    change η.app (g.functor.obj (f.functor.obj X)) =
      𝟙 _ ≫ η.app (g.functor.obj (f.functor.obj X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  whiskerRight_id η := NatTrans.ext (funext fun X => by
    change η.app X = 𝟙 _ ≫ η.app X ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
  whiskerRight_comp η g h := NatTrans.ext (funext fun X => by
    change h.functor.map (g.functor.map (η.app X)) =
      𝟙 _ ≫ h.functor.map (g.functor.map (η.app X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  whisker_assoc f _ _ η h := NatTrans.ext (funext fun X => by
    change h.functor.map (η.app (f.functor.obj X)) =
      𝟙 _ ≫ h.functor.map (η.app (f.functor.obj X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  pentagon _ _ _ G := NatTrans.ext (funext fun _ => by
    change G.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp)
  triangle _ G := NatTrans.ext (funext fun _ => by
    change 𝟙 _ ≫ 𝟙 _ = G.functor.map (𝟙 _)
    simp)

private theorem strictAbelianCat : @Bicategory.Strict AbelianCat bicatAbelianCat := by
  let : Bicategory AbelianCat := bicatAbelianCat
  refine
    { id_comp := fun F => by cases F; rfl
      comp_id := fun F => by cases F; rfl
      assoc := fun F G H => by cases F; cases G; cases H; rfl
      leftUnitor_eqToIso := fun F => by cases F; exact Iso.ext (eqToHom_refl _ rfl).symm
      rightUnitor_eqToIso := fun F => by cases F; exact Iso.ext (eqToHom_refl _ rfl).symm
      associator_eqToIso := fun F G H => by
        cases F; cases G; cases H; exact Iso.ext (eqToHom_refl _ rfl).symm }

private local instance ab3FunctorCat (A B : AB3Cat) : Category.{0} (AB3Functor A B) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp α β := α ≫ β

private def ab3FunctorId (A : AB3Cat) : AB3Functor A A where
  functor := 𝟭 A.toAbelian.obj
  presFinLim := inferInstance
  presFinColim := inferInstance
  presCoprod := fun _ => inferInstance

private def ab3FunctorComp {A B C : AB3Cat}
    (F : AB3Functor A B) (G : AB3Functor B C) : AB3Functor A C where
  functor := F.functor ⋙ G.functor
  presFinLim := @comp_preservesFiniteLimits _ _ _ _ _ _ F.functor G.functor F.presFinLim G.presFinLim
  presFinColim := @comp_preservesFiniteColimits _ _ _ _ _ _ F.functor G.functor F.presFinColim G.presFinColim
  presCoprod := fun J =>
    letI := F.presCoprod J
    letI := G.presCoprod J
    inferInstance

private abbrev bicatAB3Cat : Bicategory.{0, 0} AB3Cat where
  Hom := AB3Functor
  homCategory := ab3FunctorCat
  id := ab3FunctorId
  comp := ab3FunctorComp
  whiskerLeft F _ _ η := Functor.whiskerLeft F.functor η
  whiskerRight η H := Functor.whiskerRight η H.functor
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := NatTrans.ext (funext fun _ => rfl)
  whiskerLeft_comp _ _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)
  id_whiskerRight _ G := NatTrans.ext (funext fun X => G.functor.map_id _)
  comp_whiskerRight _ _ H := NatTrans.ext (funext fun X => H.functor.map_comp _ _)
  whisker_exchange θ η := NatTrans.ext (funext fun X => (η.naturality (θ.app X)).symm)
  id_whiskerLeft η := NatTrans.ext (funext fun X => by
    change η.app X = 𝟙 _ ≫ η.app X ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
  comp_whiskerLeft f g _ _ η := NatTrans.ext (funext fun X => by
    change η.app (g.functor.obj (f.functor.obj X)) =
      𝟙 _ ≫ η.app (g.functor.obj (f.functor.obj X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  whiskerRight_id η := NatTrans.ext (funext fun X => by
    change η.app X = 𝟙 _ ≫ η.app X ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
  whiskerRight_comp η g h := NatTrans.ext (funext fun X => by
    change h.functor.map (g.functor.map (η.app X)) =
      𝟙 _ ≫ h.functor.map (g.functor.map (η.app X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  whisker_assoc f _ _ η h := NatTrans.ext (funext fun X => by
    change h.functor.map (η.app (f.functor.obj X)) =
      𝟙 _ ≫ h.functor.map (η.app (f.functor.obj X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  pentagon _ _ _ G := NatTrans.ext (funext fun _ => by
    change G.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp)
  triangle _ G := NatTrans.ext (funext fun _ => by
    change 𝟙 _ ≫ 𝟙 _ = G.functor.map (𝟙 _)
    simp)

private theorem strictAB3Cat : @Bicategory.Strict AB3Cat bicatAB3Cat := by
  let : Bicategory AB3Cat := bicatAB3Cat
  refine
    { id_comp := fun F => by rcases F with ⟨⟨_, _, _⟩, _⟩; rfl
      comp_id := fun F => by rcases F with ⟨⟨_, _, _⟩, _⟩; rfl
      assoc := fun F G H => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; rcases G with ⟨⟨_, _, _⟩, _⟩; rcases H with ⟨⟨_, _, _⟩, _⟩; rfl
      leftUnitor_eqToIso := fun F => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; exact Iso.ext (eqToHom_refl _ rfl).symm
      rightUnitor_eqToIso := fun F => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; exact Iso.ext (eqToHom_refl _ rfl).symm
      associator_eqToIso := fun F G H => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; rcases G with ⟨⟨_, _, _⟩, _⟩; rcases H with ⟨⟨_, _, _⟩, _⟩
        exact Iso.ext (eqToHom_refl _ rfl).symm }

private abbrev bicatAB4Cat : Bicategory.{0, 0} AB4Cat where
  Hom A B := AB3Functor A.toAB3 B.toAB3
  homCategory A B := ab3FunctorCat A.toAB3 B.toAB3
  id A := ab3FunctorId A.toAB3
  comp F G := ab3FunctorComp F G
  whiskerLeft F _ _ η := Functor.whiskerLeft F.functor η
  whiskerRight η H := Functor.whiskerRight η H.functor
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := NatTrans.ext (funext fun _ => rfl)
  whiskerLeft_comp _ _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)
  id_whiskerRight _ G := NatTrans.ext (funext fun X => G.functor.map_id _)
  comp_whiskerRight _ _ H := NatTrans.ext (funext fun X => H.functor.map_comp _ _)
  whisker_exchange θ η := NatTrans.ext (funext fun X => (η.naturality (θ.app X)).symm)
  id_whiskerLeft η := NatTrans.ext (funext fun X => by
    change η.app X = 𝟙 _ ≫ η.app X ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
  comp_whiskerLeft f g _ _ η := NatTrans.ext (funext fun X => by
    change η.app (g.functor.obj (f.functor.obj X)) =
      𝟙 _ ≫ η.app (g.functor.obj (f.functor.obj X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  whiskerRight_id η := NatTrans.ext (funext fun X => by
    change η.app X = 𝟙 _ ≫ η.app X ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
  whiskerRight_comp η g h := NatTrans.ext (funext fun X => by
    change h.functor.map (g.functor.map (η.app X)) =
      𝟙 _ ≫ h.functor.map (g.functor.map (η.app X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  whisker_assoc f _ _ η h := NatTrans.ext (funext fun X => by
    change h.functor.map (η.app (f.functor.obj X)) =
      𝟙 _ ≫ h.functor.map (η.app (f.functor.obj X)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  pentagon _ _ _ G := NatTrans.ext (funext fun _ => by
    change G.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp)
  triangle _ G := NatTrans.ext (funext fun _ => by
    change 𝟙 _ ≫ 𝟙 _ = G.functor.map (𝟙 _)
    simp)

private theorem strictAB4Cat : @Bicategory.Strict AB4Cat bicatAB4Cat := by
  let : Bicategory AB4Cat := bicatAB4Cat
  refine
    { id_comp := fun F => by rcases F with ⟨⟨_, _, _⟩, _⟩; rfl
      comp_id := fun F => by rcases F with ⟨⟨_, _, _⟩, _⟩; rfl
      assoc := fun F G H => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; rcases G with ⟨⟨_, _, _⟩, _⟩; rcases H with ⟨⟨_, _, _⟩, _⟩; rfl
      leftUnitor_eqToIso := fun F => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; exact Iso.ext (eqToHom_refl _ rfl).symm
      rightUnitor_eqToIso := fun F => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; exact Iso.ext (eqToHom_refl _ rfl).symm
      associator_eqToIso := fun F G H => by
        rcases F with ⟨⟨_, _, _⟩, _⟩; rcases G with ⟨⟨_, _, _⟩, _⟩; rcases H with ⟨⟨_, _, _⟩, _⟩
        exact Iso.ext (eqToHom_refl _ rfl).symm }

end Strict2Cats

section PsLimAbelian

variable {I : Type} [Category.{0} I] (D : AbelianDiagram I)

private theorem psLimHom_ext {X Y : PsLimObj D} {f g : PsLimHom X Y}
    (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f; cases g
  congr
  funext i
  exact h i

private abbrev psLimCat : Category.{0} (PsLimObj D) where
  Hom := PsLimHom
  id X :=
    { app := fun i => 𝟙 (X.obj i)
      comm := fun u => by simp }
  comp f g :=
    { app := fun i => f.app i ≫ g.app i
      comm := fun u => by
        rw [Functor.map_comp, Category.assoc, g.comm u, ← Category.assoc, f.comm u, Category.assoc] }
  id_comp f := psLimHom_ext D (fun i => Category.id_comp (f.app i))
  comp_id f := psLimHom_ext D (fun i => Category.comp_id (f.app i))
  assoc f g h := psLimHom_ext D (fun i => Category.assoc (f.app i) (g.app i) (h.app i))

private local instance instPsLimCat : Category.{0} (PsLimObj D) := psLimCat D

private local instance instMapPresFinLim {i j : I} (u : i ⟶ j) :
    PreservesFiniteLimits (D.map u).functor := (D.map u).presFinLim

private local instance instMapPresFinColim {i j : I} (u : i ⟶ j) :
    PreservesFiniteColimits (D.map u).functor := (D.map u).presFinColim

private local instance instMapAdditive {i j : I} (u : i ⟶ j) :
    (D.map u).functor.Additive :=
  Functor.additive_of_preserves_binary_products (D.map u).functor

private abbrev psLimHomAddCommGroup (X Y : PsLimObj D) : AddCommGroup (X ⟶ Y) where
  zero :=
    { app := fun _ => 0
      comm := fun u => by simp }
  add f g :=
    { app := fun i => f.app i + g.app i
      comm := fun u => by
        rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, f.comm u, g.comm u] }
  neg f :=
    { app := fun i => -f.app i
      comm := fun u => by
        rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, f.comm u] }
  sub f g :=
    { app := fun i => f.app i - g.app i
      comm := fun u => by
        rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, f.comm u, g.comm u] }
  nsmul n f :=
    { app := fun i => n • f.app i
      comm := fun u => by
        rw [Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, f.comm u] }
  zsmul z f :=
    { app := fun i => z • f.app i
      comm := fun u => by
        rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, f.comm u] }
  add_assoc f g h := psLimHom_ext D (fun i => add_assoc (f.app i) (g.app i) (h.app i))
  zero_add f := psLimHom_ext D (fun i => zero_add (f.app i))
  add_zero f := psLimHom_ext D (fun i => add_zero (f.app i))
  nsmul_zero f := psLimHom_ext D (fun i => zero_nsmul (f.app i))
  nsmul_succ n f := psLimHom_ext D (fun i => succ_nsmul (f.app i) n)
  zsmul_zero' f := psLimHom_ext D (fun i => zero_zsmul (f.app i))
  zsmul_succ' n f := psLimHom_ext D (fun i => by
    change (Int.ofNat n.succ) • f.app i = (Int.ofNat n) • f.app i + f.app i
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n f := psLimHom_ext D (fun i => by
    change (Int.negSucc n) • f.app i = -((Int.ofNat n.succ) • f.app i)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  sub_eq_add_neg f g := psLimHom_ext D (fun i => sub_eq_add_neg (f.app i) (g.app i))
  neg_add_cancel f := psLimHom_ext D (fun i => neg_add_cancel (f.app i))
  add_comm f g := psLimHom_ext D (fun i => add_comm (f.app i) (g.app i))

private local instance instPsLimPreadditive : Preadditive (PsLimObj D) where
  homGroup := psLimHomAddCommGroup D
  add_comp _ _ _ f g h := psLimHom_ext D (fun i => Preadditive.add_comp _ _ _ (f.app i) (g.app i) (h.app i))
  comp_add _ _ _ f g h := psLimHom_ext D (fun i => Preadditive.comp_add _ _ _ (f.app i) (g.app i) (h.app i))

private theorem eqToHom_natural_map {A B : AbelianCat} {F G : A.obj ⥤ B.obj} (h : F = G)
    {X Y : A.obj} (f : X ⟶ Y) :
    eqToHom (congrArg (fun K : A.obj ⥤ B.obj => K.obj X) h) ≫ G.map f =
      F.map f ≫ eqToHom (congrArg (fun K : A.obj ⥤ B.obj => K.obj Y) h) := by
  subst h; simp

private local instance instFinBiprod (A : AbelianCat) (n : ℕ) :
    HasBiproductsOfShape (Fin n) A.obj :=
  @HasFiniteBiproducts.out A.obj _ _ Abelian.hasFiniteBiproducts n

private noncomputable def psLimBiproductIso {n : ℕ} (F : Fin n → PsLimObj D) {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (⨁ fun k => (F k).obj i) ≅ ⨁ fun k => (F k).obj j :=
  Functor.mapBiproduct (D.map u).functor (fun k => (F k).obj i) ≪≫
    biproduct.mapIso (fun k => (F k).iso u)

private theorem psLimBiproductIso_π {n : ℕ} (F : Fin n → PsLimObj D) {i j : I} (u : i ⟶ j)
    (k : Fin n) :
    (psLimBiproductIso D F u).hom ≫ biproduct.π (fun m => (F m).obj j) k =
      (D.map u).functor.map (biproduct.π (fun m => (F m).obj i) k) ≫ ((F k).iso u).hom := by
  rw [psLimBiproductIso, Iso.trans_hom, Category.assoc, biproduct.mapIso_hom, biproduct.map_π,
    Functor.mapBiproduct_hom, ← Category.assoc]
  congr 1
  exact biproduct.lift_π _ k

private noncomputable def psLimBiproductObj {n : ℕ} (F : Fin n → PsLimObj D) : PsLimObj D where
  obj i := ⨁ fun k => (F k).obj i
  iso u := psLimBiproductIso D F u
  iso_id i := by
    apply biproduct.hom_ext
    intro k
    rw [psLimBiproductIso_π, (F k).iso_id i]
    have hnat := eqToHom_natural_map (D.map_id i) (biproduct.π (fun m => (F m).obj i) k)
    simpa using hnat.symm
  iso_comp u v := by
    apply biproduct.hom_ext
    intro k
    rw [psLimBiproductIso_π, (F k).iso_comp u v, Category.assoc, Category.assoc,
      psLimBiproductIso_π, ← Functor.map_comp_assoc, psLimBiproductIso_π, Functor.map_comp_assoc]
    have hnat := eqToHom_natural_map (D.map_comp u v) (biproduct.π (fun m => (F m).obj _) k)
    simp only [Functor.comp_map] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc]

private noncomputable def psLimBicone {n : ℕ} (F : Fin n → PsLimObj D) : Bicone F where
  pt := psLimBiproductObj D F
  π k :=
    { app := fun i => biproduct.π (fun m => (F m).obj i) k
      comm := fun u => (psLimBiproductIso_π D F u k).symm }
  ι k :=
    { app := fun i => biproduct.ι (fun m => (F m).obj i) k
      comm := fun u => by
        dsimp only [psLimBiproductObj]
        apply biproduct.hom_ext
        intro m
        rw [Category.assoc, psLimBiproductIso_π, ← Functor.map_comp_assoc, Category.assoc]
        by_cases hkm : k = m
        · subst hkm
          rw [biproduct.ι_π_self, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
        · rw [biproduct.ι_π_ne _ hkm, biproduct.ι_π_ne _ hkm,
            Functor.map_zero, zero_comp, comp_zero] }
  ι_π k m := psLimHom_ext D (fun i => by
    change biproduct.ι (fun r => (F r).obj i) k ≫ biproduct.π (fun r => (F r).obj i) m = _
    by_cases hkm : k = m
    · subst hkm; simp; rfl
    · simp [hkm]; rfl)

private noncomputable def psLimBiconeIsBilimit {n : ℕ} (F : Fin n → PsLimObj D) :
    (psLimBicone D F).IsBilimit where
  isLimit :=
    Fan.IsLimit.mk (psLimBicone D F).toCone
      (fun s =>
        { app := fun i => biproduct.lift (fun k => (s.proj k).app i)
          comm := fun {i j} u => by
            change (D.map u).functor.map (biproduct.lift (fun k => (s.proj k).app i)) ≫
                (psLimBiproductIso D F u).hom =
              (s.pt.iso u).hom ≫ biproduct.lift (fun k => (s.proj k).app j)
            apply biproduct.hom_ext
            intro k
            rw [Category.assoc, psLimBiproductIso_π, ← Functor.map_comp_assoc,
              biproduct.lift_π, Category.assoc, biproduct.lift_π, (s.proj k).comm u] })
      (fun s k => psLimHom_ext D (fun i => biproduct.lift_π _ k))
      (fun s m hm => psLimHom_ext D (fun i => by
        apply biproduct.hom_ext
        intro k
        rw [biproduct.lift_π]
        exact congrArg (fun t => t.app i) (hm k)))
  isColimit :=
    Cofan.IsColimit.mk (psLimBicone D F).toCocone
      (fun s =>
        { app := fun i => biproduct.desc (fun k => (s.inj k).app i)
          comm := fun {i j} u => by
            change (D.map u).functor.map (biproduct.desc (fun k => (s.inj k).app i)) ≫
                (s.pt.iso u).hom =
              (psLimBiproductIso D F u).hom ≫ biproduct.desc (fun k => (s.inj k).app j)
            rw [← Iso.inv_comp_eq]
            apply biproduct.hom_ext'
            intro k
            have hι : (D.map u).functor.map (biproduct.ι (fun r => (F r).obj _) k) ≫
                (psLimBiproductIso D F u).hom =
                ((F k).iso u).hom ≫ biproduct.ι (fun r => (F r).obj _) k :=
              ((psLimBicone D F).ι k).comm u
            have hι' : biproduct.ι (fun r => (F r).obj _) k ≫
                (psLimBiproductIso D F u).inv =
                ((F k).iso u).inv ≫ (D.map u).functor.map (biproduct.ι (fun r => (F r).obj _) k) := by
              rw [Iso.comp_inv_eq, Category.assoc, hι, Iso.inv_hom_id_assoc]
            have h1 : (D.map u).functor.map (biproduct.ι (fun r => (F r).obj _) k) ≫
                (D.map u).functor.map (biproduct.desc (fun r => (s.inj r).app _)) ≫ (s.pt.iso u).hom =
                (D.map u).functor.map (biproduct.ι (fun r => (F r).obj _) k) ≫
                (psLimBiproductIso D F u).hom ≫ biproduct.desc (fun r => (s.inj r).app _) := by
              rw [← Functor.map_comp_assoc, biproduct.ι_desc, (s.inj k).comm u,
                ← Category.assoc, hι, Category.assoc, biproduct.ι_desc]
            calc biproduct.ι (fun r => (F r).obj _) k ≫
                    (psLimBiproductIso D F u).inv ≫
                      (D.map u).functor.map (biproduct.desc (fun r => (s.inj r).app _)) ≫ (s.pt.iso u).hom
                = ((F k).iso u).inv ≫
                    (D.map u).functor.map (biproduct.ι (fun r => (F r).obj _) k) ≫
                      (D.map u).functor.map (biproduct.desc (fun r => (s.inj r).app _)) ≫ (s.pt.iso u).hom := by
                  rw [← Category.assoc, hι', Category.assoc]
              _ = ((F k).iso u).inv ≫
                    (D.map u).functor.map (biproduct.ι (fun r => (F r).obj _) k) ≫
                      (psLimBiproductIso D F u).hom ≫ biproduct.desc (fun r => (s.inj r).app _) := by
                  rw [h1]
              _ = biproduct.ι (fun r => (F r).obj _) k ≫ biproduct.desc (fun r => (s.inj r).app _) := by
                  rw [← Category.assoc ((D.map u).functor.map _), hι, Category.assoc,
                    Iso.inv_hom_id_assoc] })
      (fun s k => psLimHom_ext D (fun i => biproduct.ι_desc _ k))
      (fun s m hm => psLimHom_ext D (fun i => by
        apply biproduct.hom_ext'
        intro k
        rw [biproduct.ι_desc]
        exact congrArg (fun t => t.app i) (hm k)))

private local instance instPsLimHasFiniteBiproducts : HasFiniteBiproducts (PsLimObj D) where
  out _ := ⟨fun F => ⟨⟨⟨psLimBicone D F, psLimBiconeIsBilimit D F⟩⟩⟩⟩

private noncomputable def psLimKerIso {X Y : PsLimObj D} (f : X ⟶ Y) {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (kernel (f.app i)) ≅ kernel (f.app j) :=
  PreservesKernel.iso (D.map u).functor (f.app i) ≪≫
    kernel.mapIso ((D.map u).functor.map (f.app i)) (f.app j) (X.iso u) (Y.iso u) (f.comm u)

private theorem psLimKerIso_hom_ι {X Y : PsLimObj D} (f : X ⟶ Y) {i j : I} (u : i ⟶ j) :
    (psLimKerIso D f u).hom ≫ kernel.ι (f.app j) =
      (D.map u).functor.map (kernel.ι (f.app i)) ≫ (X.iso u).hom := by
  simp [psLimKerIso]

private noncomputable def psLimKerObj {X Y : PsLimObj D} (f : X ⟶ Y) : PsLimObj D where
  obj i := kernel (f.app i)
  iso u := psLimKerIso D f u
  iso_id i := by
    rw [← cancel_mono (kernel.ι (f.app i)), psLimKerIso_hom_ι, X.iso_id i]
    have hnat := eqToHom_natural_map (D.map_id i) (kernel.ι (f.app i))
    simpa using hnat.symm
  iso_comp u v := by
    rw [← cancel_mono (kernel.ι (f.app _)), psLimKerIso_hom_ι, X.iso_comp u v]
    have hnat := eqToHom_natural_map (D.map_comp u v) (kernel.ι (f.app _))
    simp only [Functor.comp_map] at hnat
    rw [Category.assoc, Category.assoc, psLimKerIso_hom_ι, ← Functor.map_comp_assoc,
      psLimKerIso_hom_ι, Functor.map_comp_assoc, ← Category.assoc, ← hnat, Category.assoc]

private noncomputable def psLimKerι {X Y : PsLimObj D} (f : X ⟶ Y) : psLimKerObj D f ⟶ X where
  app i := kernel.ι (f.app i)
  comm u := (psLimKerIso_hom_ι D f u).symm

private theorem psLimKerι_comp {X Y : PsLimObj D} (f : X ⟶ Y) :
    psLimKerι D f ≫ f = 0 :=
  psLimHom_ext D (fun i => kernel.condition (f.app i))

private noncomputable def psLimKerFork {X Y : PsLimObj D} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (psLimKerι D f) (psLimKerι_comp D f)

private noncomputable def psLimKerIsLimit {X Y : PsLimObj D} (f : X ⟶ Y) :
    IsLimit (psLimKerFork D f) :=
  KernelFork.IsLimit.ofι (psLimKerι D f) (psLimKerι_comp D f)
    (fun {W} g hg =>
      { app := fun i => kernel.lift (f.app i) (g.app i) (congrArg (fun t => t.app i) hg)
        comm := fun {i j} u => by
          dsimp only [psLimKerObj]
          apply (cancel_mono (kernel.ι (f.app j))).mp
          simp only [Category.assoc, kernel.lift_ι, psLimKerIso_hom_ι, ← Functor.map_comp_assoc,
            g.comm u] })
    (fun {W} g hg => psLimHom_ext D (fun i => kernel.lift_ι _ _ _))
    (fun {W} g hg m hm => psLimHom_ext D (fun i => by
      have h : m.app i ≫ kernel.ι (f.app i) =
          kernel.lift (f.app i) (g.app i) (congrArg (fun t => t.app i) hg) ≫
            kernel.ι (f.app i) := by
        rw [kernel.lift_ι]
        exact congrArg (fun t => t.app i) hm
      exact (cancel_mono (kernel.ι (f.app i))).mp h))

private local instance instPsLimHasKernels : HasKernels (PsLimObj D) :=
  ⟨fun f => ⟨⟨⟨psLimKerFork D f, psLimKerIsLimit D f⟩⟩⟩⟩

private noncomputable def psLimCokerIso {X Y : PsLimObj D} (f : X ⟶ Y) {i j : I} (u : i ⟶ j) :
    (D.map u).functor.obj (cokernel (f.app i)) ≅ cokernel (f.app j) :=
  PreservesCokernel.iso (D.map u).functor (f.app i) ≪≫
    cokernel.mapIso ((D.map u).functor.map (f.app i)) (f.app j) (X.iso u) (Y.iso u) (f.comm u)

private theorem psLimCokerIso_π_hom {X Y : PsLimObj D} (f : X ⟶ Y) {i j : I} (u : i ⟶ j) :
    (D.map u).functor.map (cokernel.π (f.app i)) ≫ (psLimCokerIso D f u).hom =
      (Y.iso u).hom ≫ cokernel.π (f.app j) := by
  simp [psLimCokerIso]

private noncomputable def psLimCokerObj {X Y : PsLimObj D} (f : X ⟶ Y) : PsLimObj D where
  obj i := cokernel (f.app i)
  iso u := psLimCokerIso D f u
  iso_id i := by
    rw [← cancel_epi ((D.map (𝟙 i)).functor.map (cokernel.π (f.app i))),
      psLimCokerIso_π_hom, Y.iso_id i]
    have hnat := eqToHom_natural_map (D.map_id i) (cokernel.π (f.app i))
    simpa using hnat
  iso_comp u v := by
    rw [← cancel_epi ((D.map (u ≫ v)).functor.map (cokernel.π (f.app _))),
      psLimCokerIso_π_hom, Y.iso_comp u v]
    have hnat := eqToHom_natural_map (D.map_comp u v) (cokernel.π (f.app _))
    simp only [Functor.comp_map] at hnat
    simp only [Category.assoc]
    rw [← psLimCokerIso_π_hom D f v, ← Functor.map_comp_assoc,
      ← psLimCokerIso_π_hom D f u, Functor.map_comp_assoc, ← Category.assoc, hnat, Category.assoc]

private noncomputable def psLimCokerπ {X Y : PsLimObj D} (f : X ⟶ Y) : Y ⟶ psLimCokerObj D f where
  app i := cokernel.π (f.app i)
  comm u := psLimCokerIso_π_hom D f u

private theorem psLimCokerπ_comp {X Y : PsLimObj D} (f : X ⟶ Y) :
    f ≫ psLimCokerπ D f = 0 :=
  psLimHom_ext D (fun i => cokernel.condition (f.app i))

private noncomputable def psLimCokerCofork {X Y : PsLimObj D} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (psLimCokerπ D f) (psLimCokerπ_comp D f)

private noncomputable def psLimCokerIsColimit {X Y : PsLimObj D} (f : X ⟶ Y) :
    IsColimit (psLimCokerCofork D f) :=
  CokernelCofork.IsColimit.ofπ (psLimCokerπ D f) (psLimCokerπ_comp D f)
    (fun {W} g hg =>
      { app := fun i => cokernel.desc (f.app i) (g.app i) (congrArg (fun t => t.app i) hg)
        comm := fun {i j} u => by
          dsimp only [psLimCokerObj]
          apply (cancel_epi ((D.map u).functor.map (cokernel.π (f.app i)))).mp
          rw [← Functor.map_comp_assoc, cokernel.π_desc, g.comm u,
            ← Category.assoc, psLimCokerIso_π_hom, Category.assoc, cokernel.π_desc] })
    (fun {W} g hg => psLimHom_ext D (fun i => cokernel.π_desc _ _ _))
    (fun {W} g hg m hm => psLimHom_ext D (fun i => by
      have h : cokernel.π (f.app i) ≫ m.app i =
          cokernel.π (f.app i) ≫
            cokernel.desc (f.app i) (g.app i) (congrArg (fun t => t.app i) hg) := by
        rw [cokernel.π_desc]
        exact congrArg (fun t => t.app i) hm
      exact (cancel_epi (cokernel.π (f.app i))).mp h))

private local instance instPsLimHasCokernels : HasCokernels (PsLimObj D) :=
  ⟨fun f => ⟨⟨⟨psLimCokerCofork D f, psLimCokerIsColimit D f⟩⟩⟩⟩

private theorem psLim_mono_app {X Y : PsLimObj D} (f : X ⟶ Y) [Mono f] (i : I) :
    Mono (f.app i) := by
  have hι : psLimKerι D f = 0 := by
    rw [← cancel_mono f, psLimKerι_comp, zero_comp]
  have hιi : kernel.ι (f.app i) = 0 := congrArg (fun t => t.app i) hι
  exact Preadditive.mono_of_kernel_zero hιi

private theorem psLim_epi_app {X Y : PsLimObj D} (f : X ⟶ Y) [Epi f] (i : I) :
    Epi (f.app i) := by
  have hπ : psLimCokerπ D f = 0 := by
    rw [← cancel_epi f, psLimCokerπ_comp, comp_zero]
  have hπi : cokernel.π (f.app i) = 0 := congrArg (fun t => t.app i) hπ
  exact Preadditive.epi_of_cokernel_zero hπi

private theorem psLimNormalMonoOfMono {X Y : PsLimObj D} (f : X ⟶ Y) [Mono f] :
    Nonempty (NormalMono f) := by
  have (i : I) : Mono (f.app i) := psLim_mono_app D f i
  let fork {W : PsLimObj D} (k : W ⟶ Y) (hk : k ≫ psLimCokerπ D f = 0) (i : I) :
      KernelFork (normalMonoOfMono (f.app i)).g :=
    KernelFork.ofι (k.app i) (by
      have hki : k.app i ≫ cokernel.π (f.app i) = 0 := congrArg (fun t => t.app i) hk
      let hdesc := cokernel.desc (f.app i) (normalMonoOfMono (f.app i)).g
        (normalMonoOfMono (f.app i)).w
      calc k.app i ≫ (normalMonoOfMono (f.app i)).g
          = k.app i ≫ cokernel.π (f.app i) ≫ hdesc := by rw [cokernel.π_desc]
        _ = (k.app i ≫ cokernel.π (f.app i)) ≫ hdesc := by rw [Category.assoc]
        _ = 0 := by rw [hki, zero_comp])
  have hfac {W : PsLimObj D} (k : W ⟶ Y) (hk : k ≫ psLimCokerπ D f = 0) (i : I) :
      (normalMonoOfMono (f.app i)).isLimit.lift (fork k hk i) ≫ f.app i = k.app i := by
    simpa [fork] using (normalMonoOfMono (f.app i)).isLimit.fac (fork k hk i) .zero
  refine ⟨{
    Z := psLimCokerObj D f
    g := psLimCokerπ D f
    w := psLimCokerπ_comp D f
    isLimit :=
      KernelFork.IsLimit.ofι f (psLimCokerπ_comp D f)
        (fun {W} k hk =>
          { app := fun i => (normalMonoOfMono (f.app i)).isLimit.lift (fork k hk i)
            comm := fun {i j} u => by
              rw [← cancel_mono (f.app j), Category.assoc, Category.assoc,
                hfac k hk j, ← f.comm u, ← Functor.map_comp_assoc, hfac k hk i, k.comm u] })
        (fun {W} k hk => psLimHom_ext D (fun i => hfac k hk i))
        (fun {W} k hk m hm => psLimHom_ext D (fun i => by
          rw [← cancel_mono (f.app i), hfac k hk i]
          exact congrArg (fun t => t.app i) hm)) }⟩

private theorem psLimNormalEpiOfEpi {X Y : PsLimObj D} (f : X ⟶ Y) [Epi f] :
    Nonempty (NormalEpi f) := by
  have (i : I) : Epi (f.app i) := psLim_epi_app D f i
  let cofork {Z : PsLimObj D} (k : X ⟶ Z) (hk : psLimKerι D f ≫ k = 0) (i : I) :
      CokernelCofork (normalEpiOfEpi (f.app i)).g :=
    CokernelCofork.ofπ (k.app i) (by
      have hki : kernel.ι (f.app i) ≫ k.app i = 0 := congrArg (fun t => t.app i) hk
      let hlift := kernel.lift (f.app i) (normalEpiOfEpi (f.app i)).g
        (normalEpiOfEpi (f.app i)).w
      calc (normalEpiOfEpi (f.app i)).g ≫ k.app i
          = (hlift ≫ kernel.ι (f.app i)) ≫ k.app i := by rw [kernel.lift_ι]
        _ = hlift ≫ kernel.ι (f.app i) ≫ k.app i := by rw [Category.assoc]
        _ = 0 := by rw [hki, comp_zero])
  have hfac {Z : PsLimObj D} (k : X ⟶ Z) (hk : psLimKerι D f ≫ k = 0) (i : I) :
      f.app i ≫ (normalEpiOfEpi (f.app i)).isColimit.desc (cofork k hk i) = k.app i := by
    simpa [cofork] using (normalEpiOfEpi (f.app i)).isColimit.fac (cofork k hk i) .one
  refine ⟨{
    W := psLimKerObj D f
    g := psLimKerι D f
    w := psLimKerι_comp D f
    isColimit :=
      CokernelCofork.IsColimit.ofπ f (psLimKerι_comp D f)
        (fun {Z} k hk =>
          { app := fun i => (normalEpiOfEpi (f.app i)).isColimit.desc (cofork k hk i)
            comm := fun {i j} u => by
              rw [← cancel_epi ((D.map u).functor.map (f.app i)), ← Functor.map_comp_assoc,
                hfac k hk i, k.comm u, ← Category.assoc, f.comm u, Category.assoc, hfac k hk j] })
        (fun {Z} k hk => psLimHom_ext D (fun i => hfac k hk i))
        (fun {Z} k hk m hm => psLimHom_ext D (fun i => by
          rw [← cancel_epi (f.app i), hfac k hk i]
          exact congrArg (fun t => t.app i) hm)) }⟩

private local instance instPsLimAbelian : Abelian (PsLimObj D) where
  normalMonoOfMono f _ := psLimNormalMonoOfMono D f
  normalEpiOfEpi f _ := psLimNormalEpiOfEpi D f

private theorem psLim_nonempty_abelian : Nonempty (Abelian (PsLimObj D)) :=
  ⟨instPsLimAbelian D⟩

private def psLimProj (i : I) : PsLimObj D ⥤ (D.obj i).obj where
  obj X := X.obj i
  map f := f.app i
  map_id _ := rfl
  map_comp _ _ := rfl

private local instance instPsLimProjAdditive (i : I) : (psLimProj D i).Additive where

private theorem psLimProj_presFinLim (i : I) : PreservesFiniteLimits (psLimProj D i) := by
  have : PreservesFiniteProducts (psLimProj D i) := inferInstance
  have : PreservesLimitsOfShape WalkingParallelPair (psLimProj D i) := by
    refine ⟨fun {K} => ?_⟩
    let f : K.obj .zero ⟶ K.obj .one := K.map .left
    let g : K.obj .zero ⟶ K.obj .one := K.map .right
    have hw : psLimKerι D (f - g) ≫ f = psLimKerι D (f - g) ≫ g :=
      sub_eq_zero.mp (by rw [← Preadditive.comp_sub]; exact psLimKerι_comp D (f - g))
    let c : Fork f g := Fork.ofι (psLimKerι D (f - g)) hw
    have hc : IsLimit c :=
      Fork.IsLimit.mk c
        (fun s => (psLimKerIsLimit D (f - g)).lift
          (KernelFork.ofι s.ι (by rw [Preadditive.comp_sub, sub_eq_zero]; exact s.condition)))
        (fun s => Fork.IsLimit.lift_ι _)
        (fun s m hm => (psLimKerIsLimit D (f - g)).uniq
          (KernelFork.ofι s.ι (by rw [Preadditive.comp_sub, sub_eq_zero]; exact s.condition)) m
          (fun j => by cases j with
            | zero => exact hm
            | one =>
              simp only [KernelFork.ofι, psLimKerFork, Fork.ofι_π_app, parallelPair_obj_one,
                Preadditive.comp_sub]
              change m ≫ psLimKerι D (f - g) = s.ι at hm
              rw [← Category.assoc, hm, ← Category.assoc, hm]))
    have hmc : IsLimit ((psLimProj D i).mapCone c) :=
      (isLimitMapConeForkEquiv (psLimProj D i) hw).symm
        (Fork.IsLimit.mk _
          (fun s => kernel.lift ((psLimProj D i).map f - (psLimProj D i).map g) s.ι
            (by rw [Preadditive.comp_sub, sub_eq_zero]; exact s.condition))
          (fun s => kernel.lift_ι _ _ _)
          (fun s m hm => by
            apply (cancel_mono (kernel.ι ((psLimProj D i).map f - (psLimProj D i).map g))).mp
            rw [kernel.lift_ι]
            exact hm))
    have : PreservesLimit (parallelPair f g) (psLimProj D i) :=
      preservesLimit_of_preserves_limit_cone hc hmc
    exact preservesLimit_of_iso_diagram (psLimProj D i) (diagramIsoParallelPair K).symm
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (psLimProj D i)

private theorem psLimProj_presFinColim (i : I) : PreservesFiniteColimits (psLimProj D i) := by
  have : PreservesFiniteCoproducts (psLimProj D i) := inferInstance
  have : PreservesColimitsOfShape WalkingParallelPair (psLimProj D i) := by
    refine ⟨fun {K} => ?_⟩
    let f : K.obj .zero ⟶ K.obj .one := K.map .left
    let g : K.obj .zero ⟶ K.obj .one := K.map .right
    have hw : f ≫ psLimCokerπ D (f - g) = g ≫ psLimCokerπ D (f - g) :=
      sub_eq_zero.mp (by rw [← Preadditive.sub_comp]; exact psLimCokerπ_comp D (f - g))
    let c : Cofork f g := Cofork.ofπ (psLimCokerπ D (f - g)) hw
    have hc : IsColimit c :=
      Cofork.IsColimit.mk c
        (fun s => (psLimCokerIsColimit D (f - g)).desc
          (CokernelCofork.ofπ s.π (by rw [Preadditive.sub_comp, sub_eq_zero]; exact s.condition)))
        (fun s => (psLimCokerIsColimit D (f - g)).fac _ .one)
        (fun s m hm => (psLimCokerIsColimit D (f - g)).uniq
          (CokernelCofork.ofπ s.π (by rw [Preadditive.sub_comp, sub_eq_zero]; exact s.condition)) m
          (fun j => by cases j with
            | zero =>
              simp only [CokernelCofork.ofπ, psLimCokerCofork, Cofork.ofπ_ι_app,
                parallelPair_obj_zero, Preadditive.sub_comp]
              change psLimCokerπ D (f - g) ≫ m = s.π at hm
              rw [Category.assoc, hm, Category.assoc, hm]
            | one => exact hm))
    have hmc : IsColimit ((psLimProj D i).mapCocone c) :=
      (isColimitMapCoconeCoforkEquiv (psLimProj D i) hw).symm
        (Cofork.IsColimit.mk _
          (fun s => cokernel.desc ((psLimProj D i).map f - (psLimProj D i).map g) s.π
            (by rw [Preadditive.sub_comp, sub_eq_zero]; exact s.condition))
          (fun s => cokernel.π_desc _ _ _)
          (fun s m hm => by
            apply (cancel_epi (cokernel.π ((psLimProj D i).map f - (psLimProj D i).map g))).mp
            rw [cokernel.π_desc]
            exact hm))
    have : PreservesColimit (parallelPair f g) (psLimProj D i) :=
      preservesColimit_of_preserves_colimit_cocone hc hmc
    exact preservesColimit_of_iso_diagram (psLimProj D i) (diagramIsoParallelPair K).symm
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts (psLimProj D i)

end PsLimAbelian

end Abelian2CatProof

theorem OMA.solution : type_of% @OMA.S_mo_417504.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨Abelian2CatProof.bicatAbelianCat, fun _ _ => rfl, Abelian2CatProof.strictAbelianCat⟩
  · exact ⟨Abelian2CatProof.bicatAB3Cat, fun _ _ => by rfl, Abelian2CatProof.strictAB3Cat⟩
  · exact ⟨Abelian2CatProof.bicatAB4Cat, fun _ _ => by rfl, Abelian2CatProof.strictAB4Cat⟩
  · intro I _ D
    exact ⟨Abelian2CatProof.psLimCat D, fun _ _ => rfl, Abelian2CatProof.psLim_nonempty_abelian D,
      fun i => ⟨Abelian2CatProof.psLimProj D i, fun _ => rfl,
        Abelian2CatProof.psLimProj_presFinLim D i,
        Abelian2CatProof.psLimProj_presFinColim D i⟩⟩
