import OMAStatements.S_mo_117075
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_117075

namespace IsomBundleProof

section SymmetryGroupoid

variable {X : Scheme.{0}} (E : X.Modules) {T : Scheme.{0}}

private noncomputable def pullbackProdIso (pair : T ⟶ X ⨯ X) (q : X ⨯ X ⟶ X) (x : T ⟶ X)
    (h : pair ≫ q = x) :
    (Scheme.Modules.pullback pair).obj ((Scheme.Modules.pullback q).obj E) ≅
      (Scheme.Modules.pullback x).obj E :=
  (Scheme.Modules.pullbackComp pair q).app E ≪≫ (Scheme.Modules.pullbackCongr h).app E

private noncomputable def isomFiberToIso {x₁ x₂ : T ⟶ X} (α : IsomFiber E x₁ x₂) :
    (Scheme.Modules.pullback x₁).obj E ≅ (Scheme.Modules.pullback x₂).obj E :=
  (pullbackProdIso E α.1.pair prod.fst x₁ α.2.1).symm ≪≫
    α.1.iso ≪≫
    pullbackProdIso E α.1.pair prod.snd x₂ α.2.2

private noncomputable def isoToIsomFiber {x₁ x₂ : T ⟶ X}
    (φ : (Scheme.Modules.pullback x₁).obj E ≅ (Scheme.Modules.pullback x₂).obj E) :
    IsomFiber E x₁ x₂ :=
  ⟨⟨prod.lift x₁ x₂,
    pullbackProdIso E (prod.lift x₁ x₂) prod.fst x₁ (prod.lift_fst x₁ x₂) ≪≫
      φ ≪≫
      (pullbackProdIso E (prod.lift x₁ x₂) prod.snd x₂ (prod.lift_snd x₁ x₂)).symm⟩,
   ⟨prod.lift_fst x₁ x₂, prod.lift_snd x₁ x₂⟩⟩

private noncomputable def isomFiberEquiv (x₁ x₂ : T ⟶ X) :
    IsomFiber E x₁ x₂ ≃
      ((Scheme.Modules.pullback x₁).obj E ≅ (Scheme.Modules.pullback x₂).obj E) where
  toFun := isomFiberToIso E
  invFun := isoToIsomFiber E
  left_inv α := by
    rcases α with ⟨⟨pair, iso⟩, h1, h2⟩
    have hp : pair = prod.lift x₁ x₂ :=
      prod.hom_ext (by rw [prod.lift_fst]; exact h1) (by rw [prod.lift_snd]; exact h2)
    apply Subtype.ext
    dsimp only [isoToIsomFiber, isomFiberToIso]
    subst hp
    congr 1
    let u₁ := pullbackProdIso E (prod.lift x₁ x₂) prod.fst x₁ (prod.lift_fst x₁ x₂)
    let u₂ := pullbackProdIso E (prod.lift x₁ x₂) prod.snd x₂ (prod.lift_snd x₁ x₂)
    change u₁ ≪≫ (u₁.symm ≪≫ iso ≪≫ u₂) ≪≫ u₂.symm = iso
    ext1
    change u₁.hom ≫ (u₁.inv ≫ iso.hom ≫ u₂.hom) ≫ u₂.inv = iso.hom
    simp [Category.assoc]
  right_inv φ := by
    dsimp only [isoToIsomFiber, isomFiberToIso]
    let u₁ := pullbackProdIso E (prod.lift x₁ x₂) prod.fst x₁ (prod.lift_fst x₁ x₂)
    let u₂ := pullbackProdIso E (prod.lift x₁ x₂) prod.snd x₂ (prod.lift_snd x₁ x₂)
    change u₁.symm ≪≫ (u₁ ≪≫ φ ≪≫ u₂.symm) ≪≫ u₂ = φ
    ext1
    change u₁.inv ≫ (u₁.hom ≫ φ.hom ≫ u₂.inv) ≫ u₂.hom = φ.hom
    simp [Category.assoc]

private noncomputable abbrev symGroupoid (T : Scheme.{0}) : Groupoid.{0} (T ⟶ X) where
  Hom x₁ x₂ := (Scheme.Modules.pullback x₁).obj E ≅ (Scheme.Modules.pullback x₂).obj E
  id _ := Iso.refl _
  comp φ ψ := φ ≪≫ ψ
  inv φ := φ.symm
  id_comp φ := Iso.refl_trans φ
  comp_id φ := Iso.trans_refl φ
  assoc φ ψ θ := Iso.trans_assoc φ ψ θ
  inv_comp φ := Iso.symm_self_id φ
  comp_inv φ := Iso.self_symm_id φ

private theorem part1 (X : Scheme.{0}) (E : X.Modules) :
    (∀ (T : Scheme.{0}),
      ∃ (G : Groupoid.{0} (T ⟶ X)),
        ∀ (x₁ x₂ : T ⟶ X),
          Nonempty ((@Quiver.Hom (T ⟶ X) G.toQuiver x₁ x₂) ≃ IsomFiber E x₁ x₂) ∧
          Nonempty ((@Quiver.Hom (T ⟶ X) G.toQuiver x₁ x₂) ≃
            ((Scheme.Modules.pullback x₁).obj E ≅ (Scheme.Modules.pullback x₂).obj E))) ∧
    (∀ (T : Scheme.{0}) (x : T ⟶ X),
      Nonempty (IsomFiber E x x ≃ Aut ((Scheme.Modules.pullback x).obj E))) :=
  ⟨fun T => ⟨symGroupoid E T, fun x₁ x₂ =>
      ⟨⟨(isomFiberEquiv E x₁ x₂).symm⟩, ⟨Equiv.refl _⟩⟩⟩,
   fun _ x => ⟨isomFiberEquiv E x x⟩⟩

end SymmetryGroupoid

section StrictnessOverTwoPoints

private theorem opensMapFinal {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final := by
  refine ⟨fun U => ?_⟩
  let topObj : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
    StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE le_top)
  have : Nonempty (StructuredArrow U (TopologicalSpace.Opens.map f.base)) := ⟨topObj⟩
  refine zigzag_isConnected (fun A B => ?_)
  have h1 : A ⟶ topObj := StructuredArrow.homMk (homOfLE le_top)
  have h2 : B ⟶ topObj := StructuredArrow.homMk (homOfLE le_top)
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Or.inl ⟨h1⟩))
    (Relation.ReflTransGen.single (Or.inr ⟨h2⟩))

private noncomputable def pullbackFreeIso {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (freeRank Y n) ≅ freeRank X n :=
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  letI : (TopologicalSpace.Opens.map f.base).Final := opensMapFinal f
  (SheafOfModules.freeFunctorCompPullbackIso f.toRingCatSheafHom).app (Fin n)

private theorem part2 (k : Type) [Field k] (n : ℕ) :
    let X : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of (k × k)))
    let T : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of k))
    ∃ (α : IsomPoint (freeRank X n) T), α.src ≠ α.tgt := by
  intro X T
  let r₁ : CommRingCat.of (k × k) ⟶ CommRingCat.of k := CommRingCat.ofHom (RingHom.fst k k)
  let r₂ : CommRingCat.of (k × k) ⟶ CommRingCat.of k := CommRingCat.ofHom (RingHom.snd k k)
  let x₁ : T ⟶ X := Scheme.Spec.map r₁.op
  let x₂ : T ⟶ X := Scheme.Spec.map r₂.op
  have hne : x₁ ≠ x₂ := by
    intro h
    have hrop : r₁.op = r₂.op := Scheme.Spec.map_injective h
    have hr : r₁ = r₂ := Quiver.Hom.op_inj hrop
    have h10 : r₁ (1, 0) = r₂ (1, 0) := congrArg (fun f => f (1, 0)) hr
    exact one_ne_zero h10
  let φ : (Scheme.Modules.pullback x₁).obj (freeRank X n) ≅
      (Scheme.Modules.pullback x₂).obj (freeRank X n) :=
    pullbackFreeIso x₁ n ≪≫ (pullbackFreeIso x₂ n).symm
  let α : IsomFiber (freeRank X n) x₁ x₂ := (isomFiberEquiv (freeRank X n) x₁ x₂).symm φ
  refine ⟨α.1, ?_⟩
  rw [α.2.1, α.2.2]
  exact hne

end StrictnessOverTwoPoints

section GLnEquiv

private noncomputable abbrev unitMod (T : Scheme.{0}) : T.Modules :=
  SheafOfModules.unit T.ringCatSheaf

private local instance instModulesFinBiproducts (T : Scheme.{0}) :
    HasFiniteBiproducts T.Modules :=
  Abelian.hasFiniteBiproducts

private local instance instModulesFinBiprod (T : Scheme.{0}) (n : ℕ) :
    HasBiproductsOfShape (Fin n) T.Modules :=
  @HasFiniteBiproducts.out T.Modules _ _ (instModulesFinBiproducts T) n

private def autIsoCongr {C : Type*} [Category C] {A B : C} (e : A ≅ B) : Aut A ≃* Aut B where
  toFun f := e.symm ≪≫ f ≪≫ e
  invFun g := e ≪≫ g ≪≫ e.symm
  left_inv f := by
    ext1
    change e.hom ≫ (e.inv ≫ f.hom ≫ e.hom) ≫ e.inv = f.hom
    simp [Category.assoc]
  right_inv g := by
    ext1
    change e.inv ≫ (e.hom ≫ g.hom ≫ e.inv) ≫ e.hom = g.hom
    simp [Category.assoc]
  map_mul' f g := by
    ext1
    change e.inv ≫ (g.hom ≫ f.hom) ≫ e.hom =
      (e.inv ≫ g.hom ≫ e.hom) ≫ (e.inv ≫ f.hom ≫ e.hom)
    simp [Category.assoc]

private noncomputable def unitMulBy (T : Scheme.{0}) (r : Γ(T, ⊤)) :
    End (unitMod T) where
  val :=
    { app := fun U =>
        ModuleCat.ofHom
          { toFun := fun (x : Γ(T, U.unop)) =>
              T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r * x
            map_add' := fun (x y : Γ(T, U.unop)) => mul_add _ x y
            map_smul' := fun (s x : Γ(T, U.unop)) => by
              change T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r * (s * x) =
                s * (T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r * x)
              ring }
      naturality := fun {U V} i => by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun (x : Γ(T, U.unop)) => ?_
        change T.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op r * T.presheaf.map i x =
          T.presheaf.map i (T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r * x)
        rw [map_mul, ← Functor.map_comp_apply]
        rfl }

private noncomputable def unitEvalOne (T : Scheme.{0}) (f : End (unitMod T)) : Γ(T, ⊤) :=
  (f.val.app (Opposite.op ⊤)).hom (1 : Γ(T, ⊤))

private theorem unit_app_eq_mul (T : Scheme.{0}) (f : End (unitMod T))
    (U : T.Opensᵒᵖ) (x : Γ(T, U.unop)) :
    (f.val.app U).hom x =
      T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op (unitEvalOne T f) * x := by
  have hnat :
      T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op ((f.val.app (Opposite.op ⊤)).hom (1 : Γ(T, ⊤))) =
        (f.val.app U).hom (T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op (1 : Γ(T, ⊤))) := by
    have := congrArg (fun g => g (1 : Γ(T, ⊤)))
      (f.val.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
    exact this.symm
  have h1 : (f.val.app U).hom (1 : Γ(T, U.unop)) =
      T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op (unitEvalOne T f) := by
    rw [unitEvalOne, hnat, map_one]
  have h0 : (f.val.app U).hom x = (f.val.app U).hom (x • (1 : Γ(T, U.unop))) := by
    rw [smul_eq_mul, mul_one]
  have hsmul := (f.val.app U).hom.map_smul x (1 : Γ(T, U.unop))
  let y : Γ(T, U.unop) := (f.val.app U).hom (1 : Γ(T, U.unop))
  have h1' : y = T.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op (unitEvalOne T f) := h1
  exact h0.trans (hsmul.trans (by
    change x * y = _
    rw [h1', mul_comm]))

private noncomputable def endUnitRingEquiv (T : Scheme.{0}) :
    End (unitMod T) ≃+* Γ(T, ⊤) where
  toFun := unitEvalOne T
  invFun := unitMulBy T
  left_inv f := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : Γ(T, U.unop)) => ?_
    exact (unit_app_eq_mul T f U x).symm
  right_inv r := by
    change T.presheaf.map (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op r * (1 : Γ(T, ⊤)) = r
    have htop : (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op = 𝟙 (Opposite.op (⊤ : T.Opens)) := rfl
    rw [htop, CategoryTheory.Functor.map_id]
    exact mul_one r
  map_mul' f g := by
    change (f.val.app (Opposite.op ⊤)).hom ((g.val.app (Opposite.op ⊤)).hom (1 : Γ(T, ⊤))) =
      unitEvalOne T f * unitEvalOne T g
    rw [unit_app_eq_mul T f (Opposite.op ⊤) ((g.val.app (Opposite.op ⊤)).hom (1 : Γ(T, ⊤)))]
    have htop : (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op = 𝟙 (Opposite.op (⊤ : T.Opens)) := rfl
    rw [htop, CategoryTheory.Functor.map_id]
    rfl
  map_add' _ _ := rfl

private noncomputable def freeBiprodIso (T : Scheme.{0}) (n : ℕ) :
    freeRank T n ≅ ⨁ fun (_ : Fin n) => unitMod T :=
  (biproduct.isoCoproduct (fun (_ : Fin n) => unitMod T)).symm

private noncomputable def endBiprodToMatrix (T : Scheme.{0}) (n : ℕ)
    (f : End (⨁ fun (_ : Fin n) => unitMod T)) :
    Matrix (Fin n) (Fin n) Γ(T, ⊤) :=
  fun i j =>
    endUnitRingEquiv T
      (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ f ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i)

private noncomputable def matrixToEndBiprod (T : Scheme.{0}) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) Γ(T, ⊤)) :
    End (⨁ fun (_ : Fin n) => unitMod T) :=
  biproduct.matrix fun j i => (endUnitRingEquiv T).symm (M i j)

private noncomputable def endBiprodRingEquiv (T : Scheme.{0}) (n : ℕ) :
    End (⨁ fun (_ : Fin n) => unitMod T) ≃+*
      Matrix (Fin n) (Fin n) Γ(T, ⊤) where
  toFun := endBiprodToMatrix T n
  invFun := matrixToEndBiprod T n
  left_inv f := by
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro i
    change biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫
      biproduct.matrix (fun j' i' =>
        (endUnitRingEquiv T).symm
          (endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j' ≫ f ≫
            biproduct.π (fun (_ : Fin n) => unitMod T) i'))) ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i =
      biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ f ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i
    rw [biproduct.matrix_π, biproduct.ι_desc, (endUnitRingEquiv T).symm_apply_apply]
  right_inv M := by
    ext i j
    change endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫
      biproduct.matrix (fun j' i' => (endUnitRingEquiv T).symm (M i' j')) ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i) = M i j
    rw [biproduct.matrix_π, biproduct.ι_desc, (endUnitRingEquiv T).apply_symm_apply]
  map_mul' f g := by
    ext i j
    change endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ (g ≫ f) ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i) =
      ∑ k : Fin n,
        endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) k ≫ f ≫
          biproduct.π (fun (_ : Fin n) => unitMod T) i) *
        endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫
          biproduct.π (fun (_ : Fin n) => unitMod T) k)
    have htot : (∑ k : Fin n, biproduct.π (fun (_ : Fin n) => unitMod T) k ≫
        biproduct.ι (fun (_ : Fin n) => unitMod T) k) = 𝟙 _ :=
      biproduct.total
    have hcomp : biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ (g ≫ f) ≫
          biproduct.π (fun (_ : Fin n) => unitMod T) i =
        ∑ k : Fin n,
          (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫
            biproduct.π (fun (_ : Fin n) => unitMod T) k) ≫
          (biproduct.ι (fun (_ : Fin n) => unitMod T) k ≫ f ≫
            biproduct.π (fun (_ : Fin n) => unitMod T) i) := by
      calc biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ (g ≫ f) ≫
              biproduct.π (fun (_ : Fin n) => unitMod T) i
          = biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫ 𝟙 _ ≫ f ≫
              biproduct.π (fun (_ : Fin n) => unitMod T) i := by simp [Category.assoc]
        _ = biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫
              (∑ k : Fin n, biproduct.π (fun (_ : Fin n) => unitMod T) k ≫
                biproduct.ι (fun (_ : Fin n) => unitMod T) k) ≫ f ≫
              biproduct.π (fun (_ : Fin n) => unitMod T) i := by rw [htot]
        _ = ∑ k : Fin n,
              (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫
                biproduct.π (fun (_ : Fin n) => unitMod T) k) ≫
              (biproduct.ι (fun (_ : Fin n) => unitMod T) k ≫ f ≫
                biproduct.π (fun (_ : Fin n) => unitMod T) i) := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [hcomp, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (endUnitRingEquiv T).map_mul
      (biproduct.ι (fun (_ : Fin n) => unitMod T) k ≫ f ≫ biproduct.π (fun (_ : Fin n) => unitMod T) i)
      (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫ biproduct.π (fun (_ : Fin n) => unitMod T) k)
  map_add' f g := by
    ext i j
    change endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ (f + g) ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i) =
      endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ f ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i) +
      endUnitRingEquiv T (biproduct.ι (fun (_ : Fin n) => unitMod T) j ≫ g ≫
        biproduct.π (fun (_ : Fin n) => unitMod T) i)
    rw [Preadditive.add_comp, Preadditive.comp_add, map_add]

private noncomputable def autFreeMulEquivGL (T : Scheme.{0}) (n : ℕ) :
    Aut (freeRank T n) ≃* Matrix.GeneralLinearGroup (Fin n) Γ(T, ⊤) :=
  (autIsoCongr (freeBiprodIso T n)).trans
    ((Aut.unitsEndEquivAut _).symm.trans
      (Units.mapEquiv (endBiprodRingEquiv T n).toMulEquiv))

private theorem part3 (X T : Scheme.{0}) (E : X.Modules) (n : ℕ) (x₁ x₂ : T ⟶ X)
    (h₁ : Nonempty ((Scheme.Modules.pullback x₁).obj E ≅ freeRank T n))
    (h₂ : Nonempty ((Scheme.Modules.pullback x₂).obj E ≅ freeRank T n)) :
    ∃ (act : Matrix.GeneralLinearGroup (Fin n) Γ(T, ⊤) → IsomFiber E x₁ x₂ → IsomFiber E x₁ x₂),
      (∀ α, act 1 α = α) ∧
      (∀ g h α, act (g * h) α = act g (act h α)) ∧
      (∀ α β, ∃! g, act g α = β) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  let ψ : IsomFiber E x₁ x₂ ≃ Matrix.GeneralLinearGroup (Fin n) Γ(T, ⊤) :=
    (isomFiberEquiv E x₁ x₂).trans
      { toFun := fun φ => autFreeMulEquivGL T n (e₁.symm ≪≫ φ ≪≫ e₂)
        invFun := fun g => e₁ ≪≫ (autFreeMulEquivGL T n).symm g ≪≫ e₂.symm
        left_inv := fun φ => by
          dsimp only
          have h1 : (autFreeMulEquivGL T n).symm (autFreeMulEquivGL T n (e₁.symm ≪≫ φ ≪≫ e₂)) =
              (e₁.symm ≪≫ φ ≪≫ e₂) := (autFreeMulEquivGL T n).symm_apply_apply _
          rw [h1]
          ext1
          change e₁.hom ≫ (e₁.inv ≫ φ.hom ≫ e₂.hom) ≫ e₂.inv = φ.hom
          simp [Category.assoc]
        right_inv := fun g => by
          dsimp only
          have h : e₁.symm ≪≫ (e₁ ≪≫ (autFreeMulEquivGL T n).symm g ≪≫ e₂.symm) ≪≫ e₂ =
              (autFreeMulEquivGL T n).symm g := by
            ext1
            change e₁.inv ≫ (e₁.hom ≫ ((autFreeMulEquivGL T n).symm g).hom ≫ e₂.inv) ≫ e₂.hom =
              ((autFreeMulEquivGL T n).symm g).hom
            simp [Category.assoc]
          rw [h]
          exact (autFreeMulEquivGL T n).apply_symm_apply g }
  refine ⟨fun g α => ψ.symm (g * ψ α), ?_, ?_, ?_⟩
  · intro α; simp
  · intro g h α; simp [mul_assoc]
  · intro α β
    refine ⟨ψ β * (ψ α)⁻¹, by simp, ?_⟩
    intro g hg
    have hg' : g * ψ α = ψ β := by
      have := congrArg ψ hg
      simpa using this
    exact eq_mul_inv_of_mul_eq hg'

private theorem part4 (k : Type) [Field k] (n : ℕ) :
    let X : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of k))
    Nonempty (Aut (freeRank X n) ≃* Matrix.GeneralLinearGroup (Fin n) k) ∧
    Nonempty (IsomFiber (freeRank X n) (𝟙 X) (𝟙 X) ≃ Matrix.GeneralLinearGroup (Fin n) k) := by
  intro X
  let rEquiv : Γ(X, ⊤) ≃+* k := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  let glEquiv : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) ≃* Matrix.GeneralLinearGroup (Fin n) k :=
    Units.mapEquiv rEquiv.mapMatrix.toMulEquiv
  let autEquiv : Aut (freeRank X n) ≃* Matrix.GeneralLinearGroup (Fin n) k :=
    (autFreeMulEquivGL X n).trans glEquiv
  let fibEquiv : IsomFiber (freeRank X n) (𝟙 X) (𝟙 X) ≃ Matrix.GeneralLinearGroup (Fin n) k :=
    ((isomFiberEquiv (freeRank X n) (𝟙 X) (𝟙 X)).trans
      (autIsoCongr ((Scheme.Modules.pullbackId X).app (freeRank X n))).toEquiv).trans
        autEquiv.toEquiv
  exact ⟨⟨autEquiv⟩, ⟨fibEquiv⟩⟩

end GLnEquiv

end IsomBundleProof

theorem OMA.solution : type_of% @OMA.S_mo_117075.main :=
  ⟨IsomBundleProof.part1, IsomBundleProof.part2, IsomBundleProof.part3, IsomBundleProof.part4⟩
