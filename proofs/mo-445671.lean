import OMAStatements.S_mo_445671

/-!
# Proof of `mo-445671`: The internalization hierarchy (`Cat(C)` and 2-completeness)

Complete first-principles proof of the 5-part main theorem of `OMAStatements.S_mo_445671`:
1. Conical 2-products in `Cat(C)` constructed levelwise via `Pi.obj` with full 2-universal
   property on internal functors and internal natural transformations.
2. Conical 2-equalizers in `Cat(C)` constructed levelwise via `equalizer` with full 2-universal
   property on internal functors and internal natural transformations.
3. Cotensors by the walking arrow `2` constructed as the internal arrow category `A^2`
   (`obj := A.mor`, `mor := pullback A.comp A.comp`) with full 2-universal property on internal
   functors and internal natural transformations.
4. Strict 2-functoriality of `Cat(-)` on any pullback-preserving functor `Φ : C ⥤ D` via
   `PreservesPullback.iso`.
5. Necessity: 2-products and 2-equalizers of discrete internal categories in `Cat(C)` recover
   products and equalizers in `C`.
-/

universe v u

namespace OMA.S_mo_445671

open CategoryTheory CategoryTheory.Limits

/-! ### Common extensionality helpers -/

private theorem internalFunctor_ext {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B : InternalCat C} {F G : InternalFunctor A B}
    (hobj : F.objMap = G.objMap) (hmor : F.morMap = G.morMap) : F = G := by
  cases F
  cases G
  cases hobj
  cases hmor
  rfl

private theorem internalNatTrans_ext {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B : InternalCat C} {F G : InternalFunctor A B} {α β : InternalNatTrans F G}
    (happ : α.app = β.app) : α = β := by
  cases α
  cases β
  cases happ
  rfl

/-! ### Part 1: Conical 2-products in `Cat(C)` -/

section Products

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : Type v} [HasLimitsOfShape (Discrete J) C]

private noncomputable def prodDom (A : J → InternalCat C) :
    (∏ᶜ fun j => (A j).mor) ⟶ (∏ᶜ fun j => (A j).obj) :=
  Pi.lift fun j => Pi.π (fun j => (A j).mor) j ≫ (A j).dom

private noncomputable def prodCod (A : J → InternalCat C) :
    (∏ᶜ fun j => (A j).mor) ⟶ (∏ᶜ fun j => (A j).obj) :=
  Pi.lift fun j => Pi.π (fun j => (A j).mor) j ≫ (A j).cod

private noncomputable def prodId (A : J → InternalCat C) :
    (∏ᶜ fun j => (A j).obj) ⟶ (∏ᶜ fun j => (A j).mor) :=
  Pi.lift fun j => Pi.π (fun j => (A j).obj) j ≫ (A j).id

private noncomputable def prodProjPb (A : J → InternalCat C) (j : J) :
    pullback (prodDom A) (prodCod A) ⟶ pullback (A j).dom (A j).cod :=
  pullback.map (prodDom A) (prodCod A) (A j).dom (A j).cod
    (Pi.π (fun i => (A i).mor) j) (Pi.π (fun i => (A i).mor) j) (Pi.π (fun i => (A i).obj) j)
    (Pi.lift_π _ j) (Pi.lift_π _ j)

private noncomputable def prodComp (A : J → InternalCat C) :
    pullback (prodDom A) (prodCod A) ⟶ (∏ᶜ fun j => (A j).mor) :=
  Pi.lift fun j => prodProjPb A j ≫ (A j).comp

private theorem prodDom_π (A : J → InternalCat C) (j : J) :
    prodDom A ≫ Pi.π (fun i => (A i).obj) j = Pi.π (fun i => (A i).mor) j ≫ (A j).dom :=
  Pi.lift_π _ j

private theorem prodCod_π (A : J → InternalCat C) (j : J) :
    prodCod A ≫ Pi.π (fun i => (A i).obj) j = Pi.π (fun i => (A i).mor) j ≫ (A j).cod :=
  Pi.lift_π _ j

private theorem prodId_π (A : J → InternalCat C) (j : J) :
    prodId A ≫ Pi.π (fun i => (A i).mor) j = Pi.π (fun i => (A i).obj) j ≫ (A j).id :=
  Pi.lift_π _ j

private theorem prodComp_π (A : J → InternalCat C) (j : J) :
    prodComp A ≫ Pi.π (fun i => (A i).mor) j = prodProjPb A j ≫ (A j).comp :=
  Pi.lift_π _ j

private noncomputable def prodInternalCat (A : J → InternalCat C) : InternalCat C where
  obj := ∏ᶜ fun j => (A j).obj
  mor := ∏ᶜ fun j => (A j).mor
  dom := prodDom A
  cod := prodCod A
  id := prodId A
  comp := prodComp A
  id_dom := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, prodDom, Pi.lift_π, ← Category.assoc, prodId, Pi.lift_π, Category.assoc,
      (A j).id_dom, Category.comp_id, Category.id_comp]
  id_cod := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, prodCod, Pi.lift_π, ← Category.assoc, prodId, Pi.lift_π, Category.assoc,
      (A j).id_cod, Category.comp_id, Category.id_comp]
  comp_dom := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, prodDom_π, ← Category.assoc, prodComp_π, Category.assoc,
      (A j).comp_dom, prodProjPb, pullback.lift_snd_assoc, Category.assoc, Category.assoc,
      prodDom_π]
  comp_cod := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, prodCod_π, ← Category.assoc, prodComp_π, Category.assoc,
      (A j).comp_cod, prodProjPb, pullback.lift_fst_assoc, Category.assoc, Category.assoc,
      prodCod_π]
  left_unit := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, prodComp, Pi.lift_π, Category.id_comp (f := Pi.π (fun i => (A i).mor) j)]
    have h :
        pullback.lift (prodCod A ≫ prodId A) (𝟙 (∏ᶜ fun i => (A i).mor))
            (by
              rw [Category.assoc]
              have hid : prodId A ≫ prodDom A = 𝟙 (∏ᶜ fun i => (A i).obj) := by
                apply Pi.hom_ext; intro i
                rw [Category.assoc, prodDom, Pi.lift_π, ← Category.assoc, prodId, Pi.lift_π,
                  Category.assoc, (A i).id_dom, Category.comp_id, Category.id_comp]
              rw [hid, Category.comp_id, Category.id_comp]) ≫ prodProjPb A j =
          Pi.π (fun i => (A i).mor) j ≫
            pullback.lift ((A j).cod ≫ (A j).id) (𝟙 (A j).mor)
              (by rw [Category.assoc, (A j).id_dom, Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, prodProjPb, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          prodId, Pi.lift_π, ← Category.assoc, prodCod, Pi.lift_π, Category.assoc,
          Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, prodProjPb, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.id_comp, Category.assoc, pullback.lift_snd, Category.comp_id]
    rw [← Category.assoc, h, Category.assoc, (A j).left_unit, Category.comp_id]
  right_unit := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, prodComp, Pi.lift_π, Category.id_comp (f := Pi.π (fun i => (A i).mor) j)]
    have h :
        pullback.lift (𝟙 (∏ᶜ fun i => (A i).mor)) (prodDom A ≫ prodId A)
            (by
              rw [Category.id_comp, Category.assoc]
              have hid : prodId A ≫ prodCod A = 𝟙 (∏ᶜ fun i => (A i).obj) := by
                apply Pi.hom_ext; intro i
                rw [Category.assoc, prodCod, Pi.lift_π, ← Category.assoc, prodId, Pi.lift_π,
                  Category.assoc, (A i).id_cod, Category.comp_id, Category.id_comp]
              rw [hid, Category.comp_id]) ≫ prodProjPb A j =
          Pi.π (fun i => (A i).mor) j ≫
            pullback.lift (𝟙 (A j).mor) ((A j).dom ≫ (A j).id)
              (by rw [Category.id_comp, Category.assoc, (A j).id_cod, Category.comp_id]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, prodProjPb, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp, Category.assoc, pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, prodProjPb, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
          prodId, Pi.lift_π, ← Category.assoc, prodDom, Pi.lift_π, Category.assoc,
          Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, h, Category.assoc, (A j).right_unit, Category.comp_id]
  assoc := by
    apply Pi.hom_ext
    intro j
    conv_lhs => rw [Category.assoc]; rhs; rw [prodComp_π]
    conv_rhs => rw [Category.assoc]; rhs; rw [prodComp_π]
    let q :
        pullback (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ⟶
          pullback (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod :=
      pullback.lift
        (pullback.fst (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫
          prodProjPb A j)
        (pullback.snd (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫
          Pi.π (fun i => (A i).mor) j)
        (by
          rw [Category.assoc, prodProjPb, pullback.lift_snd_assoc, Category.assoc]
          have hc := congrArg (· ≫ Pi.π (fun i => (A i).obj) j)
            (pullback.condition (f := pullback.snd (prodDom A) (prodCod A) ≫ prodDom A)
              (g := prodCod A))
          simpa [Category.assoc, prodDom, prodCod] using hc)
    have hL :
        pullback.lift
            (pullback.fst (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫
              prodComp A)
            (pullback.snd (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A))
            (by
              rw [Category.assoc]
              have hcd : prodComp A ≫ prodDom A =
                  pullback.snd (prodDom A) (prodCod A) ≫ prodDom A := by
                apply Pi.hom_ext; intro i
                rw [Category.assoc, prodDom_π, ← Category.assoc, prodComp_π,
                  Category.assoc, (A i).comp_dom, prodProjPb, pullback.lift_snd_assoc,
                  Category.assoc, Category.assoc, prodDom_π]
              rw [hcd]; exact pullback.condition) ≫ prodProjPb A j =
          q ≫ pullback.lift
            (pullback.fst (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod ≫ (A j).comp)
            (pullback.snd (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod)
            (by rw [Category.assoc, (A j).comp_dom]; exact pullback.condition) := by
      apply pullback.hom_ext
      · rw [Category.assoc, prodProjPb, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          prodComp, Pi.lift_π, Category.assoc, pullback.lift_fst, ← Category.assoc (f := q),
          pullback.lift_fst, Category.assoc]
      · rw [Category.assoc, prodProjPb, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hR :
        pullback.lift
            (pullback.fst (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫
              pullback.fst (prodDom A) (prodCod A))
            (pullback.lift
              (pullback.fst (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫
                pullback.snd (prodDom A) (prodCod A))
              (pullback.snd (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A))
              (by rw [Category.assoc]; exact pullback.condition) ≫ prodComp A)
            (by
              rw [Category.assoc, Category.assoc]
              have hcc : prodComp A ≫ prodCod A =
                  pullback.fst (prodDom A) (prodCod A) ≫ prodCod A := by
                apply Pi.hom_ext; intro i
                rw [Category.assoc, prodCod_π, ← Category.assoc, prodComp_π,
                  Category.assoc, (A i).comp_cod, prodProjPb, pullback.lift_fst_assoc,
                  Category.assoc, Category.assoc, prodCod_π]
              rw [hcc, pullback.lift_fst_assoc, Category.assoc]
              exact congrArg
                (pullback.fst (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫ ·)
                pullback.condition) ≫ prodProjPb A j =
          q ≫ pullback.lift
            (pullback.fst (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod ≫
              pullback.fst (A j).dom (A j).cod)
            (pullback.lift
              (pullback.fst (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod ≫
                pullback.snd (A j).dom (A j).cod)
              (pullback.snd (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod)
              (by rw [Category.assoc]; exact pullback.condition) ≫ (A j).comp)
            (by
              rw [Category.assoc, Category.assoc, (A j).comp_cod, pullback.lift_fst_assoc,
                Category.assoc]
              exact congrArg
                (pullback.fst (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod ≫ ·)
                pullback.condition) := by
      apply pullback.hom_ext
      · conv_lhs =>
          rw [Category.assoc, prodProjPb, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
        conv_rhs =>
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, prodProjPb, pullback.lift_fst]
        simp only [Category.assoc]
      · let innerL := pullback.lift
          (pullback.fst (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A) ≫
            pullback.snd (prodDom A) (prodCod A))
          (pullback.snd (pullback.snd (prodDom A) (prodCod A) ≫ prodDom A) (prodCod A))
          (by rw [Category.assoc]; exact pullback.condition)
        let innerR := pullback.lift
          (pullback.fst (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod ≫
            pullback.snd (A j).dom (A j).cod)
          (pullback.snd (pullback.snd (A j).dom (A j).cod ≫ (A j).dom) (A j).cod)
          (by rw [Category.assoc]; exact pullback.condition)
        have hinner : innerL ≫ prodProjPb A j = q ≫ innerR := by
          apply pullback.hom_ext
          · dsimp only [innerL, innerR]
            conv_lhs =>
              rw [Category.assoc, prodProjPb, pullback.lift_fst, ← Category.assoc,
                pullback.lift_fst]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
                Category.assoc, prodProjPb, pullback.lift_snd]
            simp only [Category.assoc]
          · dsimp only [innerL, innerR]
            conv_lhs =>
              rw [Category.assoc, prodProjPb, pullback.lift_snd, ← Category.assoc,
                pullback.lift_snd]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        conv_lhs =>
          rw [Category.assoc, prodProjPb, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc]
          rhs; rw [prodComp_π]
        conv_lhs => rw [← Category.assoc]
        conv_rhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
        exact congrArg (· ≫ (A j).comp) hinner
    conv_lhs => rw [← Category.assoc]
    conv_rhs => rw [← Category.assoc]
    exact (congrArg (· ≫ (A j).comp) hL).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) (A j).assoc).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (A j).comp) hR).symm)))

private noncomputable def prodProjFunctor (A : J → InternalCat C) (j : J) :
    InternalFunctor (prodInternalCat A) (A j) where
  objMap := Pi.π (fun i => (A i).obj) j
  morMap := Pi.π (fun i => (A i).mor) j
  map_dom := (prodDom_π A j).symm
  map_cod := (prodCod_π A j).symm
  map_id := prodId_π A j
  map_comp := (prodComp_π A j).symm

private theorem conical_2_products (A : J → InternalCat C) :
    ∃ (P : InternalCat C) (π : ∀ j : J, InternalFunctor P (A j)),
      ∀ X : InternalCat C,
        (∀ F : ∀ j : J, InternalFunctor X (A j),
          ∃! H : InternalFunctor X P, ∀ j : J, H.comp (π j) = F j) ∧
        (∀ (H₁ H₂ : InternalFunctor X P)
          (α : ∀ j : J, InternalNatTrans (H₁.comp (π j)) (H₂.comp (π j))),
          ∃! β : InternalNatTrans H₁ H₂, ∀ j : J, β.whiskerRight (π j) = α j) := by
  refine ⟨prodInternalCat A, prodProjFunctor A, fun X => ⟨?_, ?_⟩⟩
  · intro F
    let H : InternalFunctor X (prodInternalCat A) :=
      { objMap := Pi.lift fun j => (F j).objMap
        morMap := Pi.lift fun j => (F j).morMap
        map_dom := by
          dsimp [prodInternalCat]
          apply Pi.hom_ext; intro j
          rw [Category.assoc, prodDom, Pi.lift_π, ← Category.assoc, Pi.lift_π,
            (F j).map_dom, Category.assoc, Pi.lift_π]
        map_cod := by
          dsimp [prodInternalCat]
          apply Pi.hom_ext; intro j
          rw [Category.assoc, prodCod, Pi.lift_π, ← Category.assoc, Pi.lift_π,
            (F j).map_cod, Category.assoc, Pi.lift_π]
        map_id := by
          dsimp [prodInternalCat]
          apply Pi.hom_ext; intro j
          rw [Category.assoc, Pi.lift_π, (F j).map_id, Category.assoc, prodId,
            Pi.lift_π, ← Category.assoc, Pi.lift_π]
        map_comp := by
          apply Pi.hom_ext; intro j
          change (pullback.map X.dom X.cod (prodDom A) (prodCod A) (Pi.lift fun i => (F i).morMap)
              (Pi.lift fun i => (F i).morMap) (Pi.lift fun i => (F i).objMap) _ _ ≫ prodComp A) ≫
              Pi.π (fun i => (A i).mor) j =
            (X.comp ≫ Pi.lift fun i => (F i).morMap) ≫ Pi.π (fun i => (A i).mor) j
          rw [Category.assoc, prodComp_π, Category.assoc, Pi.lift_π, ← (F j).map_comp, ← Category.assoc]
          congr 1
          apply pullback.hom_ext
          · rw [Category.assoc, prodProjPb, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.assoc, Pi.lift_π, pullback.lift_fst]
          · rw [Category.assoc, prodProjPb, pullback.lift_snd, pullback.lift_snd_assoc,
              Category.assoc, Pi.lift_π, pullback.lift_snd] }
    refine ⟨H, fun j => internalFunctor_ext
      (by change (Pi.lift fun i => (F i).objMap) ≫ Pi.π (fun i => (A i).obj) j = _; exact Pi.lift_π _ j)
      (by change (Pi.lift fun i => (F i).morMap) ≫ Pi.π (fun i => (A i).mor) j = _; exact Pi.lift_π _ j), ?_⟩
    intro H' hH'
    apply internalFunctor_ext
    · apply Pi.hom_ext; intro j
      change H'.objMap ≫ Pi.π (fun i => (A i).obj) j = (Pi.lift fun i => (F i).objMap) ≫ Pi.π (fun i => (A i).obj) j
      rw [Pi.lift_π]
      exact congrArg InternalFunctor.objMap (hH' j)
    · apply Pi.hom_ext; intro j
      change H'.morMap ≫ Pi.π (fun i => (A i).mor) j = (Pi.lift fun i => (F i).morMap) ≫ Pi.π (fun i => (A i).mor) j
      rw [Pi.lift_π]
      exact congrArg InternalFunctor.morMap (hH' j)
  · intro H₁ H₂ α
    let β : InternalNatTrans H₁ H₂ :=
      { app := Pi.lift fun j => (α j).app
        app_dom := by
          apply Pi.hom_ext; intro j
          change ((Pi.lift fun i => (α i).app) ≫ prodDom A) ≫ Pi.π (fun i => (A i).obj) j =
            H₁.objMap ≫ Pi.π (fun i => (A i).obj) j
          rw [Category.assoc, prodDom, Pi.lift_π, ← Category.assoc, Pi.lift_π]
          exact (α j).app_dom
        app_cod := by
          apply Pi.hom_ext; intro j
          change ((Pi.lift fun i => (α i).app) ≫ prodCod A) ≫ Pi.π (fun i => (A i).obj) j =
            H₂.objMap ≫ Pi.π (fun i => (A i).obj) j
          rw [Category.assoc, prodCod, Pi.lift_π, ← Category.assoc, Pi.lift_π]
          exact (α j).app_cod
        naturality := by
          apply Pi.hom_ext; intro j
          dsimp only [prodInternalCat]
          rw [Category.assoc, prodComp_π, Category.assoc, prodComp_π]
          have hL :
              pullback.lift (X.cod ≫ Pi.lift fun i => (α i).app) H₁.morMap
                  (by
                    rw [Category.assoc]
                    have hd : (Pi.lift fun i => (α i).app) ≫ prodDom A = H₁.objMap := by
                      apply Pi.hom_ext; intro i
                      rw [Category.assoc, prodDom, Pi.lift_π, ← Category.assoc, Pi.lift_π]
                      exact (α i).app_dom
                    rw [hd]; exact H₁.map_cod.symm) ≫ prodProjPb A j =
                pullback.lift (X.cod ≫ (α j).app) (H₁.morMap ≫ Pi.π (fun i => (A i).mor) j)
                  (by rw [Category.assoc, (α j).app_dom]; exact (H₁.comp (prodProjFunctor A j)).map_cod.symm) := by
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ Pi.π (fun i => (A i).mor) j) (pullback.lift_fst _ _ _)).trans ?_
              rw [Category.assoc, Pi.lift_π, pullback.lift_fst]
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ Pi.π (fun i => (A i).mor) j) (pullback.lift_snd _ _ _)).trans ?_
              exact (pullback.lift_snd _ _ _).symm
          have hR :
              pullback.lift H₂.morMap (X.dom ≫ Pi.lift fun i => (α i).app)
                  (by
                    have hc : (Pi.lift fun i => (α i).app) ≫ prodCod A = H₂.objMap := by
                      apply Pi.hom_ext; intro i
                      rw [Category.assoc, prodCod, Pi.lift_π, ← Category.assoc, Pi.lift_π]
                      exact (α i).app_cod
                    rw [Category.assoc, hc]; exact H₂.map_dom) ≫ prodProjPb A j =
                pullback.lift (H₂.morMap ≫ Pi.π (fun i => (A i).mor) j) (X.dom ≫ (α j).app)
                  (by rw [Category.assoc, (α j).app_cod]; exact (H₂.comp (prodProjFunctor A j)).map_dom) := by
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ Pi.π (fun i => (A i).mor) j) (pullback.lift_fst _ _ _)).trans ?_
              exact (pullback.lift_fst _ _ _).symm
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ Pi.π (fun i => (A i).mor) j) (pullback.lift_snd _ _ _)).trans ?_
              rw [Category.assoc, Pi.lift_π, pullback.lift_snd]
          conv_lhs => rw [← Category.assoc]
          conv_rhs => rw [← Category.assoc]
          exact (congrArg (· ≫ (A j).comp) hL).trans
            ((α j).naturality.trans (congrArg (· ≫ (A j).comp) hR).symm) }
    refine ⟨β, fun j => internalNatTrans_ext
      (by change (Pi.lift fun i => (α i).app) ≫ Pi.π (fun i => (A i).mor) j = _; exact Pi.lift_π _ j), ?_⟩
    intro β' hβ'
    apply internalNatTrans_ext
    apply Pi.hom_ext; intro j
    change β'.app ≫ Pi.π (fun i => (A i).mor) j = (Pi.lift fun i => (α i).app) ≫ Pi.π (fun i => (A i).mor) j
    rw [Pi.lift_π]
    exact congrArg InternalNatTrans.app (hβ' j)

end Products

/-! ### Part 2: Conical 2-equalizers in `Cat(C)` -/

section Equalizers

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [HasEqualizers C]

private noncomputable def eqDom {A B : InternalCat C} (F G : InternalFunctor A B) :
    equalizer F.morMap G.morMap ⟶ equalizer F.objMap G.objMap :=
  equalizer.lift (equalizer.ι F.morMap G.morMap ≫ A.dom) (by
    rw [Category.assoc, ← F.map_dom, ← Category.assoc, equalizer.condition, Category.assoc,
      G.map_dom, Category.assoc])

private noncomputable def eqCod {A B : InternalCat C} (F G : InternalFunctor A B) :
    equalizer F.morMap G.morMap ⟶ equalizer F.objMap G.objMap :=
  equalizer.lift (equalizer.ι F.morMap G.morMap ≫ A.cod) (by
    rw [Category.assoc, ← F.map_cod, ← Category.assoc, equalizer.condition, Category.assoc,
      G.map_cod, Category.assoc])

private noncomputable def eqId {A B : InternalCat C} (F G : InternalFunctor A B) :
    equalizer F.objMap G.objMap ⟶ equalizer F.morMap G.morMap :=
  equalizer.lift (equalizer.ι F.objMap G.objMap ≫ A.id) (by
    rw [Category.assoc, F.map_id, ← Category.assoc, equalizer.condition, Category.assoc,
      ← G.map_id, Category.assoc])

private noncomputable def eqInclPb {A B : InternalCat C} (F G : InternalFunctor A B) :
    pullback (eqDom F G) (eqCod F G) ⟶ pullback A.dom A.cod :=
  pullback.map (eqDom F G) (eqCod F G) A.dom A.cod
    (equalizer.ι F.morMap G.morMap) (equalizer.ι F.morMap G.morMap)
    (equalizer.ι F.objMap G.objMap)
    (equalizer.lift_ι _ _) (equalizer.lift_ι _ _)

private noncomputable def eqComp {A B : InternalCat C} (F G : InternalFunctor A B) :
    pullback (eqDom F G) (eqCod F G) ⟶ equalizer F.morMap G.morMap :=
  equalizer.lift (eqInclPb F G ≫ A.comp) (by
    rw [Category.assoc, ← F.map_comp, Category.assoc, ← G.map_comp, ← Category.assoc,
      ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, eqInclPb, pullback.lift_fst_assoc, Category.assoc,
        equalizer.condition, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, eqInclPb, pullback.lift_snd_assoc, Category.assoc,
        equalizer.condition, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc])

private theorem eqDom_ι {A B : InternalCat C} (F G : InternalFunctor A B) :
    eqDom F G ≫ equalizer.ι F.objMap G.objMap = equalizer.ι F.morMap G.morMap ≫ A.dom :=
  equalizer.lift_ι _ _

private theorem eqCod_ι {A B : InternalCat C} (F G : InternalFunctor A B) :
    eqCod F G ≫ equalizer.ι F.objMap G.objMap = equalizer.ι F.morMap G.morMap ≫ A.cod :=
  equalizer.lift_ι _ _

private theorem eqComp_ι {A B : InternalCat C} (F G : InternalFunctor A B) :
    eqComp F G ≫ equalizer.ι F.morMap G.morMap = eqInclPb F G ≫ A.comp :=
  equalizer.lift_ι _ _

private theorem eqInclPb_fst {A B : InternalCat C} (F G : InternalFunctor A B) :
    eqInclPb F G ≫ pullback.fst A.dom A.cod =
      pullback.fst (eqDom F G) (eqCod F G) ≫ equalizer.ι F.morMap G.morMap :=
  pullback.lift_fst _ _ _

private theorem eqInclPb_snd {A B : InternalCat C} (F G : InternalFunctor A B) :
    eqInclPb F G ≫ pullback.snd A.dom A.cod =
      pullback.snd (eqDom F G) (eqCod F G) ≫ equalizer.ι F.morMap G.morMap :=
  pullback.lift_snd _ _ _

private noncomputable def eqInternalCat {A B : InternalCat C} (F G : InternalFunctor A B) :
    InternalCat C where
  obj := equalizer F.objMap G.objMap
  mor := equalizer F.morMap G.morMap
  dom := eqDom F G
  cod := eqCod F G
  id := eqId F G
  comp := eqComp F G
  id_dom := by
    apply equalizer.hom_ext
    rw [Category.assoc, eqDom, equalizer.lift_ι, ← Category.assoc, eqId, equalizer.lift_ι,
      Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]
  id_cod := by
    apply equalizer.hom_ext
    rw [Category.assoc, eqCod, equalizer.lift_ι, ← Category.assoc, eqId, equalizer.lift_ι,
      Category.assoc, A.id_cod, Category.comp_id, Category.id_comp]
  comp_dom := by
    apply equalizer.hom_ext
    rw [Category.assoc, eqDom_ι, ← Category.assoc, eqComp_ι, Category.assoc,
      A.comp_dom, eqInclPb, pullback.lift_snd_assoc, Category.assoc,
      Category.assoc, eqDom_ι]
  comp_cod := by
    apply equalizer.hom_ext
    rw [Category.assoc, eqCod_ι, ← Category.assoc, eqComp_ι, Category.assoc,
      A.comp_cod, eqInclPb, pullback.lift_fst_assoc, Category.assoc,
      Category.assoc, eqCod_ι]
  left_unit := by
    apply equalizer.hom_ext
    rw [Category.assoc, eqComp_ι,
      Category.id_comp (f := equalizer.ι F.morMap G.morMap)]
    have h :
        pullback.lift (eqCod F G ≫ eqId F G) (𝟙 (equalizer F.morMap G.morMap))
            (by
              rw [Category.assoc]
              have hid : eqId F G ≫ eqDom F G = 𝟙 (equalizer F.objMap G.objMap) := by
                apply equalizer.hom_ext
                rw [Category.assoc, eqDom, equalizer.lift_ι, ← Category.assoc, eqId,
                  equalizer.lift_ι, Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]
              rw [hid, Category.comp_id, Category.id_comp]) ≫ eqInclPb F G =
          equalizer.ι F.morMap G.morMap ≫
            pullback.lift (A.cod ≫ A.id) (𝟙 A.mor)
              (by rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, eqInclPb, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          eqId, equalizer.lift_ι, ← Category.assoc, eqCod, equalizer.lift_ι, Category.assoc,
          Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, eqInclPb, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp,
          Category.assoc, pullback.lift_snd, Category.comp_id]
    rw [← Category.assoc, h, Category.assoc, A.left_unit, Category.comp_id]
  right_unit := by
    apply equalizer.hom_ext
    rw [Category.assoc, eqComp_ι,
      Category.id_comp (f := equalizer.ι F.morMap G.morMap)]
    have h :
        pullback.lift (𝟙 (equalizer F.morMap G.morMap)) (eqDom F G ≫ eqId F G)
            (by
              rw [Category.id_comp, Category.assoc]
              have hid : eqId F G ≫ eqCod F G = 𝟙 (equalizer F.objMap G.objMap) := by
                apply equalizer.hom_ext
                rw [Category.assoc, eqCod, equalizer.lift_ι, ← Category.assoc, eqId,
                  equalizer.lift_ι, Category.assoc, A.id_cod, Category.comp_id, Category.id_comp]
              rw [hid, Category.comp_id]) ≫ eqInclPb F G =
          equalizer.ι F.morMap G.morMap ≫
            pullback.lift (𝟙 A.mor) (A.dom ≫ A.id)
              (by rw [Category.id_comp, Category.assoc, A.id_cod, Category.comp_id]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, eqInclPb, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp,
          Category.assoc, pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, eqInclPb, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
          eqId, equalizer.lift_ι, ← Category.assoc, eqDom, equalizer.lift_ι, Category.assoc,
          Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, h, Category.assoc, A.right_unit, Category.comp_id]
  assoc := by
    apply equalizer.hom_ext
    conv_lhs => rw [Category.assoc]; rhs; rw [eqComp_ι]
    conv_rhs => rw [Category.assoc]; rhs; rw [eqComp_ι]
    let q :
        pullback (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ⟶
          pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod :=
      pullback.lift
        (pullback.fst (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫
          eqInclPb F G)
        (pullback.snd (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫
          equalizer.ι F.morMap G.morMap)
        (by
          rw [Category.assoc, eqInclPb, pullback.lift_snd_assoc, Category.assoc]
          have hc := congrArg (· ≫ equalizer.ι F.objMap G.objMap)
            (pullback.condition (f := pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G)
              (g := eqCod F G))
          simpa [Category.assoc, eqDom, eqCod] using hc)
    have hL :
        pullback.lift
            (pullback.fst (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫
              eqComp F G)
            (pullback.snd (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G))
            (by
              rw [Category.assoc]
              have hcd : eqComp F G ≫ eqDom F G =
                  pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G := by
                apply equalizer.hom_ext
                rw [Category.assoc, eqDom_ι, ← Category.assoc, eqComp_ι,
                  Category.assoc, A.comp_dom, eqInclPb, pullback.lift_snd_assoc,
                  Category.assoc, Category.assoc, eqDom_ι]
              rw [hcd]; exact pullback.condition) ≫ eqInclPb F G =
          q ≫ pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ A.comp)
            (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
            (by rw [Category.assoc, A.comp_dom]; exact pullback.condition) := by
      apply pullback.hom_ext
      · conv_lhs =>
          rw [Category.assoc, eqInclPb_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
          rhs; rw [eqComp_ι]
        conv_rhs =>
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
      · conv_lhs =>
          rw [Category.assoc, eqInclPb_snd, ← Category.assoc, pullback.lift_snd]
        conv_rhs =>
          rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hR :
        pullback.lift
            (pullback.fst (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫
              pullback.fst (eqDom F G) (eqCod F G))
            (pullback.lift
              (pullback.fst (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫
                pullback.snd (eqDom F G) (eqCod F G))
              (pullback.snd (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G))
              (by rw [Category.assoc]; exact pullback.condition) ≫ eqComp F G)
            (by
              rw [Category.assoc, Category.assoc]
              have hcc : eqComp F G ≫ eqCod F G =
                  pullback.fst (eqDom F G) (eqCod F G) ≫ eqCod F G := by
                apply equalizer.hom_ext
                rw [Category.assoc, eqCod_ι, ← Category.assoc, eqComp_ι,
                  Category.assoc, A.comp_cod, eqInclPb, pullback.lift_fst_assoc,
                  Category.assoc, Category.assoc, eqCod_ι]
              rw [hcc, pullback.lift_fst_assoc, Category.assoc]
              exact congrArg
                (pullback.fst (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫ ·)
                pullback.condition) ≫ eqInclPb F G =
          q ≫ pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.fst A.dom A.cod)
            (pullback.lift
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
              (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
              (by rw [Category.assoc]; exact pullback.condition) ≫ A.comp)
            (by
              rw [Category.assoc, Category.assoc, A.comp_cod, pullback.lift_fst_assoc, Category.assoc]
              exact congrArg
                (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ ·)
                pullback.condition) := by
      apply pullback.hom_ext
      · conv_lhs =>
          rw [Category.assoc, eqInclPb_fst, ← Category.assoc, pullback.lift_fst]
        conv_rhs =>
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, eqInclPb_fst]
        simp only [Category.assoc]
      · let innerL := pullback.lift
          (pullback.fst (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G) ≫
            pullback.snd (eqDom F G) (eqCod F G))
          (pullback.snd (pullback.snd (eqDom F G) (eqCod F G) ≫ eqDom F G) (eqCod F G))
          (by rw [Category.assoc]; exact pullback.condition)
        let innerR := pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
          (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
          (by rw [Category.assoc]; exact pullback.condition)
        have hinner : innerL ≫ eqInclPb F G = q ≫ innerR := by
          apply pullback.hom_ext
          · dsimp only [innerL, innerR]
            conv_lhs =>
              rw [Category.assoc, eqInclPb_fst, ← Category.assoc, pullback.lift_fst]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
                Category.assoc, eqInclPb_snd]
            simp only [Category.assoc]
          · dsimp only [innerL, innerR]
            conv_lhs =>
              rw [Category.assoc, eqInclPb_snd, ← Category.assoc, pullback.lift_snd]
            conv_rhs =>
              rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        conv_lhs =>
          rw [Category.assoc, eqInclPb_snd, ← Category.assoc, pullback.lift_snd, Category.assoc]
          rhs; rw [eqComp_ι]
        conv_lhs => rw [← Category.assoc]
        conv_rhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
        exact congrArg (· ≫ A.comp) hinner
    conv_lhs => rw [← Category.assoc]
    conv_rhs => rw [← Category.assoc]
    exact (congrArg (· ≫ A.comp) hL).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) A.assoc).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.comp) hR).symm)))

private noncomputable def eqInclFunctor {A B : InternalCat C} (F G : InternalFunctor A B) :
    InternalFunctor (eqInternalCat F G) A where
  objMap := equalizer.ι F.objMap G.objMap
  morMap := equalizer.ι F.morMap G.morMap
  map_dom := (equalizer.lift_ι _ _).symm
  map_cod := (equalizer.lift_ι _ _).symm
  map_id := equalizer.lift_ι _ _
  map_comp := by
    dsimp [eqInternalCat, eqComp]
    exact (equalizer.lift_ι (eqInclPb F G ≫ A.comp) _).symm

private theorem conical_2_equalizers {A B : InternalCat C} (F G : InternalFunctor A B) :
    ∃ (E : InternalCat C) (ι : InternalFunctor E A),
      ι.comp F = ι.comp G ∧
      ∀ X : InternalCat C,
        (∀ K : InternalFunctor X A, K.comp F = K.comp G →
          ∃! H : InternalFunctor X E, H.comp ι = K) ∧
        (∀ (H₁ H₂ : InternalFunctor X E)
          (β : InternalNatTrans (H₁.comp ι) (H₂.comp ι)),
          β.app ≫ F.morMap = β.app ≫ G.morMap →
          ∃! α : InternalNatTrans H₁ H₂, α.whiskerRight ι = β) := by
  refine ⟨eqInternalCat F G, eqInclFunctor F G,
    internalFunctor_ext (equalizer.condition F.objMap G.objMap)
      (equalizer.condition F.morMap G.morMap),
    fun X => ⟨?_, ?_⟩⟩
  · intro K hK
    have hobj : K.objMap ≫ F.objMap = K.objMap ≫ G.objMap :=
      congrArg InternalFunctor.objMap hK
    have hmor : K.morMap ≫ F.morMap = K.morMap ≫ G.morMap :=
      congrArg InternalFunctor.morMap hK
    let H : InternalFunctor X (eqInternalCat F G) :=
      { objMap := equalizer.lift K.objMap hobj
        morMap := equalizer.lift K.morMap hmor
        map_dom := by
          dsimp [eqInternalCat]
          apply equalizer.hom_ext
          rw [Category.assoc, eqDom, equalizer.lift_ι, ← Category.assoc,
            equalizer.lift_ι, K.map_dom, Category.assoc, equalizer.lift_ι]
        map_cod := by
          dsimp [eqInternalCat]
          apply equalizer.hom_ext
          rw [Category.assoc, eqCod, equalizer.lift_ι, ← Category.assoc,
            equalizer.lift_ι, K.map_cod, Category.assoc, equalizer.lift_ι]
        map_id := by
          dsimp [eqInternalCat]
          apply equalizer.hom_ext
          rw [Category.assoc, equalizer.lift_ι, K.map_id, Category.assoc, eqId,
            equalizer.lift_ι, ← Category.assoc, equalizer.lift_ι]
        map_comp := by
          apply equalizer.hom_ext
          change (pullback.map X.dom X.cod (eqDom F G) (eqCod F G) (equalizer.lift K.morMap hmor)
              (equalizer.lift K.morMap hmor) (equalizer.lift K.objMap hobj) _ _ ≫ eqComp F G) ≫
              equalizer.ι F.morMap G.morMap =
            (X.comp ≫ equalizer.lift K.morMap hmor) ≫ equalizer.ι F.morMap G.morMap
          conv_lhs => rw [Category.assoc, eqComp_ι]
          conv_rhs => rw [Category.assoc, equalizer.lift_ι, ← K.map_comp]
          rw [← Category.assoc]
          congr 1
          apply pullback.hom_ext
          · rw [Category.assoc, eqInclPb, pullback.lift_fst, pullback.lift_fst_assoc,
              Category.assoc, equalizer.lift_ι, pullback.lift_fst]
          · rw [Category.assoc, eqInclPb, pullback.lift_snd, pullback.lift_snd_assoc,
              Category.assoc, equalizer.lift_ι, pullback.lift_snd] }
    refine ⟨H, internalFunctor_ext (equalizer.lift_ι K.objMap hobj)
      (equalizer.lift_ι K.morMap hmor), ?_⟩
    intro H' hH'
    apply internalFunctor_ext
    · apply equalizer.hom_ext
      rw [equalizer.lift_ι]
      exact congrArg InternalFunctor.objMap hH'
    · apply equalizer.hom_ext
      rw [equalizer.lift_ι]
      exact congrArg InternalFunctor.morMap hH'
  · intro H₁ H₂ β hβ
    let α : InternalNatTrans H₁ H₂ :=
      { app := equalizer.lift β.app hβ
        app_dom := by
          apply equalizer.hom_ext
          change (equalizer.lift β.app hβ ≫ eqDom F G) ≫ equalizer.ι F.objMap G.objMap =
            H₁.objMap ≫ equalizer.ι F.objMap G.objMap
          rw [Category.assoc, eqDom, equalizer.lift_ι, ← Category.assoc, equalizer.lift_ι]
          exact β.app_dom
        app_cod := by
          apply equalizer.hom_ext
          change (equalizer.lift β.app hβ ≫ eqCod F G) ≫ equalizer.ι F.objMap G.objMap =
            H₂.objMap ≫ equalizer.ι F.objMap G.objMap
          rw [Category.assoc, eqCod, equalizer.lift_ι, ← Category.assoc, equalizer.lift_ι]
          exact β.app_cod
        naturality := by
          apply equalizer.hom_ext
          dsimp only [eqInternalCat]
          conv_lhs => rw [Category.assoc]; rhs; rw [eqComp_ι]
          conv_rhs => rw [Category.assoc]; rhs; rw [eqComp_ι]
          have hL :
              pullback.lift (X.cod ≫ equalizer.lift β.app hβ) H₁.morMap
                  (by
                    rw [Category.assoc]
                    have hd : equalizer.lift β.app hβ ≫ eqDom F G = H₁.objMap := by
                      apply equalizer.hom_ext
                      rw [Category.assoc, eqDom, equalizer.lift_ι, ← Category.assoc,
                        equalizer.lift_ι]
                      exact β.app_dom
                    rw [hd]; exact H₁.map_cod.symm) ≫ eqInclPb F G =
                pullback.lift (X.cod ≫ β.app) (H₁.morMap ≫ equalizer.ι F.morMap G.morMap)
                  (by rw [Category.assoc, β.app_dom]; exact (H₁.comp (eqInclFunctor F G)).map_cod.symm) := by
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (eqInclPb_fst F G)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ equalizer.ι F.morMap G.morMap) (pullback.lift_fst _ _ _)).trans ?_
              rw [Category.assoc, equalizer.lift_ι, pullback.lift_fst]
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (eqInclPb_snd F G)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ equalizer.ι F.morMap G.morMap) (pullback.lift_snd _ _ _)).trans ?_
              exact (pullback.lift_snd _ _ _).symm
          have hR :
              pullback.lift H₂.morMap (X.dom ≫ equalizer.lift β.app hβ)
                  (by
                    have hc : equalizer.lift β.app hβ ≫ eqCod F G = H₂.objMap := by
                      apply equalizer.hom_ext
                      rw [Category.assoc, eqCod, equalizer.lift_ι, ← Category.assoc,
                        equalizer.lift_ι]
                      exact β.app_cod
                    rw [Category.assoc, hc]; exact H₂.map_dom) ≫ eqInclPb F G =
                pullback.lift (H₂.morMap ≫ equalizer.ι F.morMap G.morMap) (X.dom ≫ β.app)
                  (by rw [Category.assoc, β.app_cod]; exact (H₂.comp (eqInclFunctor F G)).map_dom) := by
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (eqInclPb_fst F G)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ equalizer.ι F.morMap G.morMap) (pullback.lift_fst _ _ _)).trans ?_
              exact (pullback.lift_fst _ _ _).symm
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (eqInclPb_snd F G)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ equalizer.ι F.morMap G.morMap) (pullback.lift_snd _ _ _)).trans ?_
              rw [Category.assoc, equalizer.lift_ι, pullback.lift_snd]
          conv_lhs => rw [← Category.assoc]
          conv_rhs => rw [← Category.assoc]
          exact (congrArg (· ≫ A.comp) hL).trans
            (β.naturality.trans (congrArg (· ≫ A.comp) hR).symm) }
    refine ⟨α, internalNatTrans_ext (equalizer.lift_ι β.app hβ), ?_⟩
    intro α' hα'
    apply internalNatTrans_ext
    apply equalizer.hom_ext
    rw [equalizer.lift_ι]
    exact congrArg InternalNatTrans.app hα'

end Equalizers

/-! ### Part 3: Cotensors by the walking arrow `2` in `Cat(C)` -/

section Cotensor

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

private noncomputable def sqCod (A : InternalCat C) : pullback A.comp A.comp ⟶ A.mor :=
  pullback.fst A.comp A.comp ≫ pullback.fst A.dom A.cod

private noncomputable def sqF (A : InternalCat C) : pullback A.comp A.comp ⟶ A.mor :=
  pullback.fst A.comp A.comp ≫ pullback.snd A.dom A.cod

private noncomputable def sqG (A : InternalCat C) : pullback A.comp A.comp ⟶ A.mor :=
  pullback.snd A.comp A.comp ≫ pullback.fst A.dom A.cod

private noncomputable def sqDom (A : InternalCat C) : pullback A.comp A.comp ⟶ A.mor :=
  pullback.snd A.comp A.comp ≫ pullback.snd A.dom A.cod

private theorem cotensorMor_hom_ext (A : InternalCat C) {W : C}
    {a b : W ⟶ pullback A.comp A.comp}
    (hcod : a ≫ sqCod A = b ≫ sqCod A)
    (hF : a ≫ sqF A = b ≫ sqF A)
    (hG : a ≫ sqG A = b ≫ sqG A)
    (hdom : a ≫ sqDom A = b ≫ sqDom A) : a = b := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa [sqCod, Category.assoc] using hcod
    · simpa [sqF, Category.assoc] using hF
  · apply pullback.hom_ext
    · simpa [sqG, Category.assoc] using hG
    · simpa [sqDom, Category.assoc] using hdom

private theorem sqF_dom_eq (A : InternalCat C) : sqF A ≫ A.dom = sqDom A ≫ A.dom := by
  have h1 : sqF A ≫ A.dom = pullback.fst A.comp A.comp ≫ A.comp ≫ A.dom := by
    rw [A.comp_dom, sqF, Category.assoc]
  have h2 : sqDom A ≫ A.dom = pullback.snd A.comp A.comp ≫ A.comp ≫ A.dom := by
    rw [A.comp_dom, sqDom, Category.assoc]
  rw [h1, h2, ← Category.assoc, pullback.condition, Category.assoc]

private theorem sqF_cod_eq (A : InternalCat C) : sqF A ≫ A.cod = sqCod A ≫ A.dom := by
  rw [sqF, sqCod, Category.assoc, Category.assoc]
  exact congrArg (pullback.fst A.comp A.comp ≫ ·) pullback.condition.symm

private theorem sqG_dom_eq (A : InternalCat C) : sqG A ≫ A.dom = sqDom A ≫ A.cod := by
  rw [sqG, sqDom, Category.assoc, Category.assoc]
  exact congrArg (pullback.snd A.comp A.comp ≫ ·) pullback.condition

private theorem sqG_cod_eq (A : InternalCat C) : sqG A ≫ A.cod = sqCod A ≫ A.cod := by
  have h1 : sqG A ≫ A.cod = pullback.snd A.comp A.comp ≫ A.comp ≫ A.cod := by
    rw [A.comp_cod, sqG, Category.assoc]
  have h2 : sqCod A ≫ A.cod = pullback.fst A.comp A.comp ≫ A.comp ≫ A.cod := by
    rw [A.comp_cod, sqCod, Category.assoc]
  rw [h1, h2, ← Category.assoc, ← pullback.condition, Category.assoc]

private noncomputable def cotensorId (A : InternalCat C) : A.mor ⟶ pullback A.comp A.comp :=
  pullback.lift
    (pullback.lift (𝟙 A.mor) (A.dom ≫ A.id)
      (by rw [Category.id_comp, Category.assoc, A.id_cod, Category.comp_id]))
    (pullback.lift (A.cod ≫ A.id) (𝟙 A.mor)
      (by rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]))
    (by rw [A.right_unit, A.left_unit])

private theorem cotensorId_sqCod (A : InternalCat C) : cotensorId A ≫ sqCod A = 𝟙 A.mor := by
  rw [cotensorId, sqCod, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]

private theorem cotensorId_sqDom (A : InternalCat C) : cotensorId A ≫ sqDom A = 𝟙 A.mor := by
  rw [cotensorId, sqDom, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]

private theorem cotensorId_sqF (A : InternalCat C) : cotensorId A ≫ sqF A = A.dom ≫ A.id := by
  rw [cotensorId, sqF, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]

private theorem cotensorId_sqG (A : InternalCat C) : cotensorId A ≫ sqG A = A.cod ≫ A.id := by
  rw [cotensorId, sqG, ← Category.assoc, pullback.lift_snd, pullback.lift_fst]

private noncomputable def cotensorPairF (A : InternalCat C) :
    pullback (sqDom A) (sqCod A) ⟶ pullback A.dom A.cod :=
  pullback.lift (pullback.fst (sqDom A) (sqCod A) ≫ sqF A)
    (pullback.snd (sqDom A) (sqCod A) ≫ sqF A)
    (by
      rw [Category.assoc, sqF_dom_eq, Category.assoc, sqF_cod_eq, ← Category.assoc,
        pullback.condition, Category.assoc])

private noncomputable def cotensorPairG (A : InternalCat C) :
    pullback (sqDom A) (sqCod A) ⟶ pullback A.dom A.cod :=
  pullback.lift (pullback.fst (sqDom A) (sqCod A) ≫ sqG A)
    (pullback.snd (sqDom A) (sqCod A) ≫ sqG A)
    (by
      rw [Category.assoc, sqG_dom_eq, Category.assoc, sqG_cod_eq, ← Category.assoc,
        pullback.condition, Category.assoc])

private noncomputable def cotensorCompL (A : InternalCat C) :
    pullback (sqDom A) (sqCod A) ⟶ pullback A.dom A.cod :=
  pullback.lift (pullback.fst (sqDom A) (sqCod A) ≫ sqCod A) (cotensorPairF A ≫ A.comp)
    (by
      rw [Category.assoc, ← sqF_cod_eq, Category.assoc, A.comp_cod, cotensorPairF,
        pullback.lift_fst_assoc, Category.assoc])

private noncomputable def cotensorCompR (A : InternalCat C) :
    pullback (sqDom A) (sqCod A) ⟶ pullback A.dom A.cod :=
  pullback.lift (cotensorPairG A ≫ A.comp) (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A)
    (by
      rw [Category.assoc, A.comp_dom, cotensorPairG, pullback.lift_snd_assoc, Category.assoc,
        sqG_dom_eq, Category.assoc])

private theorem cotensorComp_cond (A : InternalCat C) :
    cotensorCompL A ≫ A.comp = cotensorCompR A ≫ A.comp := by
  let s2 := pullback.fst (sqDom A) (sqCod A)
  let s1 := pullback.snd (sqDom A) (sqCod A)
  let p3 : pullback (sqDom A) (sqCod A) ⟶ pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod :=
    pullback.lift (s2 ≫ pullback.fst A.comp A.comp) (s1 ≫ sqF A)
      (by
        rw [Category.assoc, ← Category.assoc (f := pullback.fst A.comp A.comp)]
        change s2 ≫ sqF A ≫ A.dom = (s1 ≫ sqF A) ≫ A.cod
        rw [sqF_dom_eq, Category.assoc, sqF_cod_eq, ← Category.assoc, pullback.condition,
          Category.assoc])
  let q3 : pullback (sqDom A) (sqCod A) ⟶ pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod :=
    pullback.lift (s2 ≫ pullback.snd A.comp A.comp) (s1 ≫ sqF A)
      (by
        rw [Category.assoc, ← Category.assoc (f := pullback.snd A.comp A.comp)]
        change s2 ≫ sqDom A ≫ A.dom = (s1 ≫ sqF A) ≫ A.cod
        rw [Category.assoc, sqF_cod_eq, ← Category.assoc, pullback.condition, Category.assoc])
  let r3 : pullback (sqDom A) (sqCod A) ⟶ pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod :=
    pullback.lift (cotensorPairG A) (s1 ≫ sqDom A)
      (by
        rw [cotensorPairG, pullback.lift_snd_assoc, Category.assoc, sqG_dom_eq, Category.assoc])
  have h1 :
      cotensorCompL A =
        p3 ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.fst A.dom A.cod)
          (pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
            (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
            (by rw [Category.assoc]; exact pullback.condition) ≫ A.comp)
          (by
            rw [Category.assoc, Category.assoc, A.comp_cod, pullback.lift_fst_assoc, Category.assoc]
            exact congrArg
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ ·)
              pullback.condition) := by
    apply pullback.hom_ext
    · rw [cotensorCompL, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        ← Category.assoc (f := p3), pullback.lift_fst, Category.assoc]; rfl
    · rw [cotensorCompL, pullback.lift_snd, Category.assoc (f := p3), pullback.lift_snd,
        ← Category.assoc (f := p3)]
      congr 1
      apply pullback.hom_ext
      · rw [cotensorPairF, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc (f := p3), pullback.lift_fst, Category.assoc]; rfl
      · rw [cotensorPairF, pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have h2 :
      p3 ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ A.comp)
          (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
          (by rw [Category.assoc, A.comp_dom]; exact pullback.condition) =
        q3 ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ A.comp)
          (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
          (by rw [Category.assoc, A.comp_dom]; exact pullback.condition) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pullback.condition, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
  have h3 :
      q3 ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.fst A.dom A.cod)
          (pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
            (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
            (by rw [Category.assoc]; exact pullback.condition) ≫ A.comp)
          (by
            rw [Category.assoc, Category.assoc, A.comp_cod, pullback.lift_fst_assoc, Category.assoc]
            exact congrArg
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ ·)
              pullback.condition) =
        r3 ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.fst A.dom A.cod)
          (pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
            (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
            (by rw [Category.assoc]; exact pullback.condition) ≫ A.comp)
          (by
            rw [Category.assoc, Category.assoc, A.comp_cod, pullback.lift_fst_assoc, Category.assoc]
            exact congrArg
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ ·)
              pullback.condition) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (f := q3), pullback.lift_fst,
        Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc (f := r3),
        pullback.lift_fst, cotensorPairG, pullback.lift_fst]; rfl
    · rw [Category.assoc (f := q3), pullback.lift_snd, ← Category.assoc (f := q3),
        Category.assoc (f := r3), pullback.lift_snd, ← Category.assoc (f := r3)]
      have hq :
          q3 ≫ pullback.lift
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
              (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
              (by rw [Category.assoc]; exact pullback.condition) =
            s1 ≫ pullback.fst A.comp A.comp := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (f := q3), pullback.lift_fst,
            Category.assoc, Category.assoc]
          exact pullback.condition
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc]; rfl
      have hr :
          r3 ≫ pullback.lift
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
              (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
              (by rw [Category.assoc]; exact pullback.condition) =
            s1 ≫ pullback.snd A.comp A.comp := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (f := r3), pullback.lift_fst,
            cotensorPairG, pullback.lift_snd, Category.assoc]; rfl
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc]; rfl
      rw [hq, hr, Category.assoc, pullback.condition, Category.assoc]
  have h4 :
      r3 ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ A.comp)
          (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
          (by rw [Category.assoc, A.comp_dom]; exact pullback.condition) =
        cotensorCompR A := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (f := r3), pullback.lift_fst,
        cotensorCompR, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, cotensorCompR, pullback.lift_snd]
  rw [h1, Category.assoc, ← A.assoc, ← Category.assoc, h2, Category.assoc, A.assoc,
    ← Category.assoc, h3, Category.assoc, ← A.assoc, ← Category.assoc, h4]

private noncomputable def cotensorComp (A : InternalCat C) :
    pullback (sqDom A) (sqCod A) ⟶ pullback A.comp A.comp :=
  pullback.lift (cotensorCompL A) (cotensorCompR A) (cotensorComp_cond A)

private theorem cotensorComp_sqCod (A : InternalCat C) :
    cotensorComp A ≫ sqCod A = pullback.fst (sqDom A) (sqCod A) ≫ sqCod A := by
  change cotensorComp A ≫ (pullback.fst A.comp A.comp ≫ pullback.fst A.dom A.cod) = _
  rw [← Category.assoc, cotensorComp, pullback.lift_fst, cotensorCompL, pullback.lift_fst]

private theorem cotensorComp_sqDom (A : InternalCat C) :
    cotensorComp A ≫ sqDom A = pullback.snd (sqDom A) (sqCod A) ≫ sqDom A := by
  change cotensorComp A ≫ (pullback.snd A.comp A.comp ≫ pullback.snd A.dom A.cod) = _
  rw [← Category.assoc, cotensorComp, pullback.lift_snd, cotensorCompR, pullback.lift_snd]

private theorem cotensorComp_sqF (A : InternalCat C) :
    cotensorComp A ≫ sqF A = cotensorPairF A ≫ A.comp := by
  rw [cotensorComp, sqF, ← Category.assoc, pullback.lift_fst, cotensorCompL, pullback.lift_snd]

private theorem cotensorComp_sqG (A : InternalCat C) :
    cotensorComp A ≫ sqG A = cotensorPairG A ≫ A.comp := by
  rw [cotensorComp, sqG, ← Category.assoc, pullback.lift_snd, cotensorCompR, pullback.lift_fst]

private theorem cotensor_assoc_side (A : InternalCat C)
    (k : pullback A.comp A.comp ⟶ A.mor)
    (pair : pullback (sqDom A) (sqCod A) ⟶ pullback A.dom A.cod)
    (hpair_fst : pair ≫ pullback.fst A.dom A.cod = pullback.fst (sqDom A) (sqCod A) ≫ k)
    (hpair_snd : pair ≫ pullback.snd A.dom A.cod = pullback.snd (sqDom A) (sqCod A) ≫ k)
    (hcomp_k : cotensorComp A ≫ k = pair ≫ A.comp) :
    pullback.lift
        (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ cotensorComp A)
        (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A))
        (by rw [Category.assoc, cotensorComp_sqDom]; exact pullback.condition) ≫
      pair ≫ A.comp =
    pullback.lift
        (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
          pullback.fst (sqDom A) (sqCod A))
        (pullback.lift
          (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
            pullback.snd (sqDom A) (sqCod A))
          (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A))
          (by rw [Category.assoc]; exact pullback.condition) ≫ cotensorComp A)
        (by
          rw [Category.assoc, Category.assoc, cotensorComp_sqCod, pullback.lift_fst_assoc,
            Category.assoc]
          exact congrArg
            (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ ·)
            pullback.condition) ≫
      pair ≫ A.comp := by
  have hk_cond :
      (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ pair) ≫
          pullback.snd A.dom A.cod ≫ A.dom =
        (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ k) ≫ A.cod := by
    rw [Category.assoc, ← Category.assoc (f := pair), hpair_snd, Category.assoc]
    -- Directly via the pullback condition of pair applied to the composable pair
    let t := pullback.lift
      (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
        pullback.snd (sqDom A) (sqCod A))
      (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A))
      (by rw [Category.assoc]; exact pullback.condition)
    have hpc_fst : (t ≫ pair) ≫ pullback.fst A.dom A.cod ≫ A.dom =
        pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
          pullback.snd (sqDom A) (sqCod A) ≫ k ≫ A.dom := by
      rw [Category.assoc, ← Category.assoc (f := pair), hpair_fst, ← Category.assoc,
        pullback.lift_fst_assoc, Category.assoc, Category.assoc]
    have hpc_snd : (t ≫ pair) ≫ pullback.snd A.dom A.cod ≫ A.cod =
        pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ k ≫ A.cod := by
      rw [Category.assoc, ← Category.assoc (f := pair), hpair_snd, ← Category.assoc,
        pullback.lift_snd_assoc, Category.assoc]
    have hpc : (t ≫ pair) ≫ pullback.fst A.dom A.cod ≫ A.dom =
        (t ≫ pair) ≫ pullback.snd A.dom A.cod ≫ A.cod := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (t ≫ pair ≫ ·) pullback.condition
    rw [hpc_fst, hpc_snd] at hpc
    simpa [Category.assoc] using hpc
  let q :
      pullback (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ⟶
        pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod :=
    pullback.lift
      (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ pair)
      (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ k)
      hk_cond
  have hL :
      pullback.lift
          (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ cotensorComp A)
          (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A))
          (by rw [Category.assoc, cotensorComp_sqDom]; exact pullback.condition) ≫ pair =
        q ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ A.comp)
          (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
          (by rw [Category.assoc, A.comp_dom]; exact pullback.condition) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpair_fst, pullback.lift_fst_assoc, Category.assoc, hcomp_k,
        Category.assoc, pullback.lift_fst, ← Category.assoc (f := q), pullback.lift_fst,
        Category.assoc]
    · rw [Category.assoc, hpair_snd, pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd,
        pullback.lift_snd]
  have hR :
      pullback.lift
          (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
            pullback.fst (sqDom A) (sqCod A))
          (pullback.lift
            (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
              pullback.snd (sqDom A) (sqCod A))
            (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A))
            (by rw [Category.assoc]; exact pullback.condition) ≫ cotensorComp A)
          (by
            rw [Category.assoc, Category.assoc, cotensorComp_sqCod, pullback.lift_fst_assoc,
              Category.assoc]
            exact congrArg
              (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫ ·)
              pullback.condition) ≫ pair =
        q ≫ pullback.lift
          (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.fst A.dom A.cod)
          (pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
            (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
            (by rw [Category.assoc]; exact pullback.condition) ≫ A.comp)
          (by
            rw [Category.assoc, Category.assoc, A.comp_cod, pullback.lift_fst_assoc, Category.assoc]
            exact congrArg
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ ·)
              pullback.condition) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hpair_fst, pullback.lift_fst_assoc, Category.assoc (f := q),
        pullback.lift_fst, ← Category.assoc (f := q), pullback.lift_fst, Category.assoc,
        Category.assoc, hpair_fst]
    · let innerL := pullback.lift
        (pullback.fst (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A) ≫
          pullback.snd (sqDom A) (sqCod A))
        (pullback.snd (pullback.snd (sqDom A) (sqCod A) ≫ sqDom A) (sqCod A))
        (by rw [Category.assoc]; exact pullback.condition)
      let innerR := pullback.lift
        (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
        (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
        (by rw [Category.assoc]; exact pullback.condition)
      have hinner : innerL ≫ pair = q ≫ innerR := by
        apply pullback.hom_ext
        · dsimp only [innerL, innerR]
          conv_lhs => rw [Category.assoc, hpair_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
          conv_rhs => rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, hpair_snd]
        · dsimp only [innerL, innerR]
          conv_lhs => rw [Category.assoc, hpair_snd, ← Category.assoc, pullback.lift_snd]
          conv_rhs => rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      conv_lhs =>
        rw [Category.assoc, hpair_snd, ← Category.assoc, pullback.lift_snd, Category.assoc]
        rhs; rw [hcomp_k]
      conv_lhs => rw [← Category.assoc]
      conv_rhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ A.comp) hinner
  conv_lhs => rw [← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  exact (congrArg (· ≫ A.comp) hL).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (q ≫ ·) A.assoc).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.comp) hR).symm)))

private noncomputable def cotensorArrowCat (A : InternalCat C) : InternalCat C where
  obj := A.mor
  mor := pullback A.comp A.comp
  dom := sqDom A
  cod := sqCod A
  id := cotensorId A
  comp := cotensorComp A
  id_dom := cotensorId_sqDom A
  id_cod := cotensorId_sqCod A
  comp_dom := cotensorComp_sqDom A
  comp_cod := cotensorComp_sqCod A
  left_unit := by
    apply cotensorMor_hom_ext A
    · rw [Category.assoc, cotensorComp_sqCod, pullback.lift_fst_assoc, Category.assoc,
        cotensorId_sqCod, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, cotensorComp_sqF, Category.id_comp (f := sqF A)]
      have h :
          pullback.lift (sqCod A ≫ cotensorId A) (𝟙 (pullback A.comp A.comp))
              (by rw [Category.assoc, cotensorId_sqDom, Category.comp_id, Category.id_comp]) ≫
            cotensorPairF A =
          sqF A ≫ pullback.lift (A.cod ≫ A.id) (𝟙 A.mor)
            (by rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, cotensorPairF, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.assoc, cotensorId_sqF, ← Category.assoc, ← sqF_cod_eq, Category.assoc,
            Category.assoc, pullback.lift_fst]
        · rw [Category.assoc, cotensorPairF, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, h, Category.assoc, A.left_unit, Category.comp_id]
    · rw [Category.assoc, cotensorComp_sqG, Category.id_comp (f := sqG A)]
      have h :
          pullback.lift (sqCod A ≫ cotensorId A) (𝟙 (pullback A.comp A.comp))
              (by rw [Category.assoc, cotensorId_sqDom, Category.comp_id, Category.id_comp]) ≫
            cotensorPairG A =
          sqG A ≫ pullback.lift (A.cod ≫ A.id) (𝟙 A.mor)
            (by rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, cotensorPairG, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.assoc, cotensorId_sqG, ← Category.assoc, ← sqG_cod_eq, Category.assoc,
            Category.assoc, pullback.lift_fst]
        · rw [Category.assoc, cotensorPairG, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, h, Category.assoc, A.left_unit, Category.comp_id]
    · rw [Category.assoc, cotensorComp_sqDom, pullback.lift_snd_assoc]
  right_unit := by
    apply cotensorMor_hom_ext A
    · rw [Category.assoc, cotensorComp_sqCod, pullback.lift_fst_assoc]
    · rw [Category.assoc, cotensorComp_sqF, Category.id_comp (f := sqF A)]
      have h :
          pullback.lift (𝟙 (pullback A.comp A.comp)) (sqDom A ≫ cotensorId A)
              (by rw [Category.id_comp, Category.assoc, cotensorId_sqCod, Category.comp_id]) ≫
            cotensorPairF A =
          sqF A ≫ pullback.lift (𝟙 A.mor) (A.dom ≫ A.id)
            (by rw [Category.id_comp, Category.assoc, A.id_cod, Category.comp_id]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, cotensorPairF, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.id_comp, Category.assoc, pullback.lift_fst, Category.comp_id]
        · rw [Category.assoc, cotensorPairF, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.assoc, cotensorId_sqF, ← Category.assoc, ← sqF_dom_eq, Category.assoc,
            Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, h, Category.assoc, A.right_unit, Category.comp_id]
    · rw [Category.assoc, cotensorComp_sqG, Category.id_comp (f := sqG A)]
      have h :
          pullback.lift (𝟙 (pullback A.comp A.comp)) (sqDom A ≫ cotensorId A)
              (by rw [Category.id_comp, Category.assoc, cotensorId_sqCod, Category.comp_id]) ≫
            cotensorPairG A =
          sqG A ≫ pullback.lift (𝟙 A.mor) (A.dom ≫ A.id)
            (by rw [Category.id_comp, Category.assoc, A.id_cod, Category.comp_id]) := by
        apply pullback.hom_ext
        · rw [Category.assoc, cotensorPairG, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.id_comp, Category.assoc, pullback.lift_fst, Category.comp_id]
        · rw [Category.assoc, cotensorPairG, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.assoc, cotensorId_sqG, ← Category.assoc, ← sqG_dom_eq, Category.assoc,
            Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, h, Category.assoc, A.right_unit, Category.comp_id]
    · rw [Category.assoc, cotensorComp_sqDom, pullback.lift_snd_assoc, Category.assoc,
        cotensorId_sqDom, Category.comp_id, Category.id_comp]
  assoc := by
    apply cotensorMor_hom_ext A
    · conv_lhs =>
        rw [Category.assoc]; rhs; rw [cotensorComp_sqCod]
      conv_lhs =>
        rw [← Category.assoc, pullback.lift_fst, Category.assoc]; rhs; rw [cotensorComp_sqCod]
      conv_rhs =>
        rw [Category.assoc]; rhs; rw [cotensorComp_sqCod]
      conv_rhs =>
        rw [← Category.assoc, pullback.lift_fst, Category.assoc]
    · conv_lhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqF]
      conv_rhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqF]
      exact cotensor_assoc_side A (sqF A) (cotensorPairF A)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (cotensorComp_sqF A)
    · conv_lhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqG]
      conv_rhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqG]
      exact cotensor_assoc_side A (sqG A) (cotensorPairG A)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (cotensorComp_sqG A)
    · conv_lhs =>
        rw [Category.assoc]; rhs; rw [cotensorComp_sqDom]
      conv_lhs =>
        rw [← Category.assoc, pullback.lift_snd]
      conv_rhs =>
        rw [Category.assoc]; rhs; rw [cotensorComp_sqDom]
      conv_rhs =>
        rw [← Category.assoc, pullback.lift_snd, Category.assoc]; rhs; rw [cotensorComp_sqDom]
      conv_rhs =>
        rw [← Category.assoc, pullback.lift_snd]

private theorem sqCod_lift (A : InternalCat C) {W : C} {a b c d : W ⟶ A.mor}
    {h1 : a ≫ A.dom = b ≫ A.cod} {h2 : c ≫ A.dom = d ≫ A.cod}
    {h3 : pullback.lift a b h1 ≫ A.comp = pullback.lift c d h2 ≫ A.comp} :
    pullback.lift (pullback.lift a b h1) (pullback.lift c d h2) h3 ≫ sqCod A = a := by
  rw [sqCod, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]

private theorem sqF_lift (A : InternalCat C) {W : C} {a b c d : W ⟶ A.mor}
    {h1 : a ≫ A.dom = b ≫ A.cod} {h2 : c ≫ A.dom = d ≫ A.cod}
    {h3 : pullback.lift a b h1 ≫ A.comp = pullback.lift c d h2 ≫ A.comp} :
    pullback.lift (pullback.lift a b h1) (pullback.lift c d h2) h3 ≫ sqF A = b := by
  rw [sqF, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]

private theorem sqG_lift (A : InternalCat C) {W : C} {a b c d : W ⟶ A.mor}
    {h1 : a ≫ A.dom = b ≫ A.cod} {h2 : c ≫ A.dom = d ≫ A.cod}
    {h3 : pullback.lift a b h1 ≫ A.comp = pullback.lift c d h2 ≫ A.comp} :
    pullback.lift (pullback.lift a b h1) (pullback.lift c d h2) h3 ≫ sqG A = c := by
  rw [sqG, ← Category.assoc, pullback.lift_snd, pullback.lift_fst]

private theorem sqDom_lift (A : InternalCat C) {W : C} {a b c d : W ⟶ A.mor}
    {h1 : a ≫ A.dom = b ≫ A.cod} {h2 : c ≫ A.dom = d ≫ A.cod}
    {h3 : pullback.lift a b h1 ≫ A.comp = pullback.lift c d h2 ≫ A.comp} :
    pullback.lift (pullback.lift a b h1) (pullback.lift c d h2) h3 ≫ sqDom A = d := by
  rw [sqDom, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]

private noncomputable def cotensorD0 (A : InternalCat C) :
    InternalFunctor (cotensorArrowCat A) A where
  objMap := A.dom
  morMap := sqF A
  map_dom := sqF_dom_eq A
  map_cod := sqF_cod_eq A
  map_id := cotensorId_sqF A
  map_comp := by
    dsimp only [cotensorArrowCat]
    rw [cotensorComp_sqF]
    congr 1

private noncomputable def cotensorD1 (A : InternalCat C) :
    InternalFunctor (cotensorArrowCat A) A where
  objMap := A.cod
  morMap := sqG A
  map_dom := sqG_dom_eq A
  map_cod := sqG_cod_eq A
  map_id := cotensorId_sqG A
  map_comp := by
    dsimp only [cotensorArrowCat]
    rw [cotensorComp_sqG]
    congr 1

private noncomputable def cotensorEv (A : InternalCat C) :
    InternalNatTrans (cotensorD0 A) (cotensorD1 A) where
  app := 𝟙 A.mor
  app_dom := Category.id_comp _
  app_cod := Category.id_comp _
  naturality := by
    dsimp only [cotensorArrowCat, cotensorD0, cotensorD1]
    have hL :
        pullback.lift (sqCod A ≫ 𝟙 A.mor) (sqF A)
            (by rw [Category.comp_id]; exact (sqF_cod_eq A).symm) =
          pullback.fst A.comp A.comp := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.comp_id]; rfl
      · rw [pullback.lift_snd]; rfl
    have hR :
        pullback.lift (sqG A) (sqDom A ≫ 𝟙 A.mor)
            (by rw [Category.comp_id]; exact sqG_dom_eq A) =
          pullback.snd A.comp A.comp := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; rfl
      · rw [pullback.lift_snd, Category.comp_id]; rfl
    rw [hL, hR]
    exact pullback.condition

private theorem cotensor_walking_arrow (A : InternalCat C) :
    ∃ (P : InternalCat C) (d₀ d₁ : InternalFunctor P A) (ev : InternalNatTrans d₀ d₁),
      ∀ X : InternalCat C,
        (∀ (F G : InternalFunctor X A) (γ : InternalNatTrans F G),
          ∃! H : InternalFunctor X P,
            H.comp d₀ = F ∧ H.comp d₁ = G ∧ (ev.whiskerLeft H).app = γ.app) ∧
        (∀ (H₁ H₂ : InternalFunctor X P)
          (α₀ : InternalNatTrans (H₁.comp d₀) (H₂.comp d₀))
          (α₁ : InternalNatTrans (H₁.comp d₁) (H₂.comp d₁)),
          (ev.whiskerLeft H₁).vcomp α₁ = α₀.vcomp (ev.whiskerLeft H₂) →
          ∃! α : InternalNatTrans H₁ H₂,
            α.whiskerRight d₀ = α₀ ∧ α.whiskerRight d₁ = α₁) := by
  refine ⟨cotensorArrowCat A, cotensorD0 A, cotensorD1 A, cotensorEv A, fun X => ⟨?_, ?_⟩⟩
  · intro F G γ
    let H : InternalFunctor X (cotensorArrowCat A) :=
      { objMap := γ.app
        morMap :=
          pullback.lift
            (pullback.lift (X.cod ≫ γ.app) F.morMap
              (by rw [Category.assoc, γ.app_dom, F.map_cod]))
            (pullback.lift G.morMap (X.dom ≫ γ.app)
              (by rw [G.map_dom, Category.assoc, γ.app_cod]))
            γ.naturality
        map_dom := sqDom_lift A
        map_cod := sqCod_lift A
        map_id := by
          dsimp only [cotensorArrowCat]
          apply cotensorMor_hom_ext A
          · conv_lhs => rw [Category.assoc]; rhs; rw [sqCod_lift]
            rw [← Category.assoc, X.id_cod, Category.id_comp, Category.assoc, cotensorId_sqCod,
              Category.comp_id]
          · conv_lhs => rw [Category.assoc]; rhs; rw [sqF_lift]
            rw [F.map_id, Category.assoc, cotensorId_sqF, ← Category.assoc, γ.app_dom]
          · conv_lhs => rw [Category.assoc]; rhs; rw [sqG_lift]
            rw [G.map_id, Category.assoc, cotensorId_sqG, ← Category.assoc, γ.app_cod]
          · conv_lhs => rw [Category.assoc]; rhs; rw [sqDom_lift]
            rw [← Category.assoc, X.id_dom, Category.id_comp, Category.assoc, cotensorId_sqDom,
              Category.comp_id]
        map_comp := by
          dsimp only [cotensorArrowCat]
          apply cotensorMor_hom_ext A
          · refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) (cotensorComp_sqCod A)).trans ?_
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ sqCod A) (pullback.lift_fst _ _ _)).trans ?_
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) (sqCod_lift A)).trans ?_
            conv_rhs => rw [Category.assoc]; rhs; rw [sqCod_lift]
            rw [← Category.assoc, ← X.comp_cod, Category.assoc]
          · refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) (cotensorComp_sqF A)).trans ?_
            conv_rhs => rw [Category.assoc]; rhs; rw [sqF_lift]
            rw [← F.map_comp, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ sqF A) (pullback.lift_fst _ _ _)).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (sqF_lift A)).trans ?_
              exact (pullback.lift_fst _ _ _).symm
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ sqF A) (pullback.lift_snd _ _ _)).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (sqF_lift A)).trans ?_
              exact (pullback.lift_snd _ _ _).symm
          · refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) (cotensorComp_sqG A)).trans ?_
            conv_rhs => rw [Category.assoc]; rhs; rw [sqG_lift]
            rw [← G.map_comp, ← Category.assoc]
            congr 1
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ sqG A) (pullback.lift_fst _ _ _)).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (sqG_lift A)).trans ?_
              exact (pullback.lift_fst _ _ _).symm
            · refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ sqG A) (pullback.lift_snd _ _ _)).trans ?_
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (_ ≫ ·) (sqG_lift A)).trans ?_
              exact (pullback.lift_snd _ _ _).symm
          · refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) (cotensorComp_sqDom A)).trans ?_
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ sqDom A) (pullback.lift_snd _ _ _)).trans ?_
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (_ ≫ ·) (sqDom_lift A)).trans ?_
            conv_rhs => rw [Category.assoc]; rhs; rw [sqDom_lift]
            rw [← Category.assoc, ← X.comp_dom, Category.assoc] }
    refine ⟨H, ⟨?_, ?_, ?_⟩, ?_⟩
    · apply internalFunctor_ext
      · exact γ.app_dom
      · exact sqF_lift A
    · apply internalFunctor_ext
      · exact γ.app_cod
      · exact sqG_lift A
    · exact Category.comp_id _
    · intro H' ⟨h0, h1, hev⟩
      have hobj : H'.objMap = γ.app :=
        (Category.comp_id H'.objMap).symm.trans hev
      apply internalFunctor_ext hobj
      apply cotensorMor_hom_ext A
      · rw [sqCod_lift]
        exact H'.map_cod.trans (congrArg (X.cod ≫ ·) hobj)
      · rw [sqF_lift]
        exact congrArg InternalFunctor.morMap h0
      · rw [sqG_lift]
        exact congrArg InternalFunctor.morMap h1
      · rw [sqDom_lift]
        exact H'.map_dom.trans (congrArg (X.dom ≫ ·) hobj)
  · intro H₁ H₂ α₀ α₁ hcomm
    let h1obj : X.obj ⟶ A.mor := H₁.objMap
    let h2obj : X.obj ⟶ A.mor := H₂.objMap
    have hα0_cod : h2obj ≫ A.dom = α₀.app ≫ A.cod := α₀.app_cod.symm
    have hα1_dom : α₁.app ≫ A.dom = h1obj ≫ A.cod := α₁.app_dom
    have hcomm_app :
        pullback.lift h2obj α₀.app hα0_cod ≫ A.comp =
          pullback.lift α₁.app h1obj hα1_dom ≫ A.comp := by
      have hc := congrArg InternalNatTrans.app hcomm
      dsimp [InternalNatTrans.vcomp, InternalNatTrans.whiskerLeft, cotensorEv] at hc
      have hL :
          pullback.lift h2obj α₀.app hα0_cod =
            pullback.lift (h2obj ≫ 𝟙 A.mor) α₀.app
              (by rw [Category.comp_id]; exact hα0_cod) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, Category.comp_id]
        · rw [pullback.lift_snd, pullback.lift_snd]
      have hR :
          pullback.lift α₁.app h1obj hα1_dom =
            pullback.lift α₁.app (h1obj ≫ 𝟙 A.mor)
              (by rw [Category.comp_id]; exact hα1_dom) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
        · rw [pullback.lift_snd, pullback.lift_snd, Category.comp_id]
      exact (congrArg (· ≫ A.comp) hL).trans (hc.symm.trans (congrArg (· ≫ A.comp) hR).symm)
    let αapp : X.obj ⟶ pullback A.comp A.comp :=
      pullback.lift
        (pullback.lift h2obj α₀.app hα0_cod)
        (pullback.lift α₁.app h1obj hα1_dom)
        hcomm_app
    have hα_dom : αapp ≫ sqDom A = h1obj := sqDom_lift A
    have hα_cod : αapp ≫ sqCod A = h2obj := sqCod_lift A
    have hα_F : αapp ≫ sqF A = α₀.app := sqF_lift A
    have hα_G : αapp ≫ sqG A = α₁.app := sqG_lift A
    let α : InternalNatTrans H₁ H₂ :=
      { app := αapp
        app_dom := hα_dom
        app_cod := hα_cod
        naturality := by
          dsimp only [cotensorArrowCat]
          apply cotensorMor_hom_ext A
          · conv_lhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqCod]
            conv_lhs => rw [← Category.assoc]; lhs; exact pullback.lift_fst _ _ _
            conv_lhs => rw [Category.assoc]; rhs; rw [hα_cod]
            conv_rhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqCod]
            conv_rhs => rw [← Category.assoc]; lhs; exact pullback.lift_fst _ _ _
            exact H₂.map_cod.symm
          · conv_lhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqF]
            conv_rhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqF]
            have hL :
                pullback.lift (X.cod ≫ αapp) H₁.morMap
                    (by rw [Category.assoc, hα_dom]; exact H₁.map_cod.symm) ≫ cotensorPairF A =
                  pullback.lift (X.cod ≫ α₀.app) (H₁.morMap ≫ sqF A)
                    (by rw [Category.assoc, α₀.app_dom]; exact (H₁.comp (cotensorD0 A)).map_cod.symm) := by
              apply pullback.hom_ext
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqF A) (pullback.lift_fst _ _ _)).trans ?_
                rw [Category.assoc, hα_F, pullback.lift_fst]
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqF A) (pullback.lift_snd _ _ _)).trans ?_
                exact (pullback.lift_snd _ _ _).symm
            have hR :
                pullback.lift H₂.morMap (X.dom ≫ αapp)
                    (by rw [Category.assoc, hα_cod]; exact H₂.map_dom) ≫ cotensorPairF A =
                  pullback.lift (H₂.morMap ≫ sqF A) (X.dom ≫ α₀.app)
                    (by rw [Category.assoc, α₀.app_cod]; exact (H₂.comp (cotensorD0 A)).map_dom) := by
              apply pullback.hom_ext
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqF A) (pullback.lift_fst _ _ _)).trans ?_
                exact (pullback.lift_fst _ _ _).symm
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqF A) (pullback.lift_snd _ _ _)).trans ?_
                rw [Category.assoc, hα_F, pullback.lift_snd]
            conv_lhs => rw [← Category.assoc]
            conv_rhs => rw [← Category.assoc]
            exact (congrArg (· ≫ A.comp) hL).trans
              (α₀.naturality.trans (congrArg (· ≫ A.comp) hR).symm)
          · conv_lhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqG]
            conv_rhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqG]
            have hL :
                pullback.lift (X.cod ≫ αapp) H₁.morMap
                    (by rw [Category.assoc, hα_dom]; exact H₁.map_cod.symm) ≫ cotensorPairG A =
                  pullback.lift (X.cod ≫ α₁.app) (H₁.morMap ≫ sqG A)
                    (by rw [Category.assoc, α₁.app_dom]; exact (H₁.comp (cotensorD1 A)).map_cod.symm) := by
              apply pullback.hom_ext
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqG A) (pullback.lift_fst _ _ _)).trans ?_
                rw [Category.assoc, hα_G, pullback.lift_fst]
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqG A) (pullback.lift_snd _ _ _)).trans ?_
                exact (pullback.lift_snd _ _ _).symm
            have hR :
                pullback.lift H₂.morMap (X.dom ≫ αapp)
                    (by rw [Category.assoc, hα_cod]; exact H₂.map_dom) ≫ cotensorPairG A =
                  pullback.lift (H₂.morMap ≫ sqG A) (X.dom ≫ α₁.app)
                    (by rw [Category.assoc, α₁.app_cod]; exact (H₂.comp (cotensorD1 A)).map_dom) := by
              apply pullback.hom_ext
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqG A) (pullback.lift_fst _ _ _)).trans ?_
                exact (pullback.lift_fst _ _ _).symm
              · refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ sqG A) (pullback.lift_snd _ _ _)).trans ?_
                rw [Category.assoc, hα_G, pullback.lift_snd]
            conv_lhs => rw [← Category.assoc]
            conv_rhs => rw [← Category.assoc]
            exact (congrArg (· ≫ A.comp) hL).trans
              (α₁.naturality.trans (congrArg (· ≫ A.comp) hR).symm)
          · conv_lhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqDom]
            conv_lhs => rw [← Category.assoc]; lhs; exact pullback.lift_snd _ _ _
            conv_rhs => rw [Category.assoc]; rhs; rw [cotensorComp_sqDom]
            conv_rhs => rw [← Category.assoc]; lhs; exact pullback.lift_snd _ _ _
            conv_rhs => rw [Category.assoc]; rhs; rw [hα_dom]
            exact H₁.map_dom }
    refine ⟨α, ⟨?_, ?_⟩, ?_⟩
    · apply internalNatTrans_ext
      exact hα_F
    · apply internalNatTrans_ext
      exact hα_G
    · intro α' ⟨h0, h1⟩
      apply internalNatTrans_ext
      apply cotensorMor_hom_ext A
      · exact α'.app_cod.trans hα_cod.symm
      · exact (congrArg InternalNatTrans.app h0).trans hα_F.symm
      · exact (congrArg InternalNatTrans.app h1).trans hα_G.symm
      · exact α'.app_dom.trans hα_dom.symm

end Cotensor

/-! ### Part 4: Strict 2-functoriality of `Cat(-)` -/

section Functoriality

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {D : Type u} [Category.{v} D] [HasPullbacks D]

private theorem pbIso_lift_inv (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ]
    {X Y Z W : C} (f : X ⟶ Z) (g : Y ⟶ Z) (u : W ⟶ X) (v : W ⟶ Y) (w : u ≫ f = v ≫ g) :
    pullback.lift (Φ.map u) (Φ.map v)
        (by rw [← Φ.map_comp, ← Φ.map_comp, w]) ≫
        (PreservesPullback.iso Φ f g).inv =
      Φ.map (pullback.lift u v w) := by
  rw [Iso.comp_inv_eq]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, PreservesPullback.iso_hom_fst, ← Φ.map_comp,
      pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, PreservesPullback.iso_hom_snd, ← Φ.map_comp,
      pullback.lift_snd]

private noncomputable def mapInternalCat (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ]
    (A : InternalCat C) : InternalCat D where
  obj := Φ.obj A.obj
  mor := Φ.obj A.mor
  dom := Φ.map A.dom
  cod := Φ.map A.cod
  id := Φ.map A.id
  comp := (PreservesPullback.iso Φ A.dom A.cod).inv ≫ Φ.map A.comp
  id_dom := by rw [← Φ.map_comp, A.id_dom, Φ.map_id]
  id_cod := by rw [← Φ.map_comp, A.id_cod, Φ.map_id]
  comp_dom := by
    rw [Category.assoc, ← Φ.map_comp, A.comp_dom, Φ.map_comp, ← Category.assoc,
      PreservesPullback.iso_inv_snd]
  comp_cod := by
    rw [Category.assoc, ← Φ.map_comp, A.comp_cod, Φ.map_comp, ← Category.assoc,
      PreservesPullback.iso_inv_fst]
  left_unit := by
    have hw : (A.cod ≫ A.id) ≫ A.dom = 𝟙 A.mor ≫ A.cod := by
      rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]
    have h1 :
        pullback.lift (Φ.map A.cod ≫ Φ.map A.id) (𝟙 (Φ.obj A.mor))
            (by rw [Category.assoc, ← Φ.map_comp, A.id_dom, Φ.map_id, Category.comp_id,
              Category.id_comp]) =
          pullback.lift (Φ.map (A.cod ≫ A.id)) (Φ.map (𝟙 A.mor))
            (by rw [← Φ.map_comp, ← Φ.map_comp, hw]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, Φ.map_comp]
      · rw [pullback.lift_snd, pullback.lift_snd, Φ.map_id]
    rw [h1, ← Category.assoc, pbIso_lift_inv Φ A.dom A.cod (A.cod ≫ A.id) (𝟙 A.mor) hw,
      ← Φ.map_comp, A.left_unit, Φ.map_id]
  right_unit := by
    have hw : 𝟙 A.mor ≫ A.dom = (A.dom ≫ A.id) ≫ A.cod := by
      rw [Category.id_comp, Category.assoc, A.id_cod, Category.comp_id]
    have h1 :
        pullback.lift (𝟙 (Φ.obj A.mor)) (Φ.map A.dom ≫ Φ.map A.id)
            (by rw [Category.id_comp, Category.assoc, ← Φ.map_comp, A.id_cod, Φ.map_id,
              Category.comp_id]) =
          pullback.lift (Φ.map (𝟙 A.mor)) (Φ.map (A.dom ≫ A.id))
            (by rw [← Φ.map_comp, ← Φ.map_comp, hw]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, Φ.map_id]
      · rw [pullback.lift_snd, pullback.lift_snd, Φ.map_comp]
    rw [h1, ← Category.assoc, pbIso_lift_inv Φ A.dom A.cod (𝟙 A.mor) (A.dom ≫ A.id) hw,
      ← Φ.map_comp, A.right_unit, Φ.map_id]
  assoc := by
    let e := PreservesPullback.iso Φ A.dom A.cod
    let e0 := PreservesPullback.iso Φ (pullback.snd A.dom A.cod ≫ A.dom) A.cod
    let e3 :
        Φ.obj (pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod) ≅
          pullback (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod) :=
      { hom :=
          pullback.lift
            (Φ.map (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod) ≫ e.hom)
            (Φ.map (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod))
            (by
              rw [Category.assoc, ← Category.assoc (f := e.hom), PreservesPullback.iso_hom_snd,
                ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
              exact congrArg Φ.map pullback.condition)
        inv :=
          pullback.lift
            (pullback.fst (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod) ≫
              e.inv)
            (pullback.snd (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod))
            (by
              rw [Category.assoc, Φ.map_comp, ← Category.assoc (f := e.inv),
                PreservesPullback.iso_inv_snd]
              exact pullback.condition) ≫ e0.inv
        hom_inv_id := by
          rw [← Category.assoc, Iso.comp_inv_eq, Category.id_comp]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
              e.hom_inv_id, Category.comp_id, PreservesPullback.iso_hom_fst]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, PreservesPullback.iso_hom_snd]
        inv_hom_id := by
          apply pullback.hom_ext
          · conv_lhs =>
              rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc (f := e0.inv),
                PreservesPullback.iso_inv_fst, ← Category.assoc, pullback.lift_fst,
                Category.assoc, e.inv_hom_id, Category.comp_id]
            rw [Category.id_comp]
          · conv_lhs =>
              rw [Category.assoc, Category.assoc, pullback.lift_snd]
              rhs
              rw [PreservesPullback.iso_inv_snd]
            rw [pullback.lift_snd, Category.id_comp] }
    rw [← Iso.cancel_iso_hom_left e3]
    have he3_fst :
        e3.hom ≫ pullback.fst (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom)
            (Φ.map A.cod) =
          Φ.map (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod) ≫ e.hom :=
      pullback.lift_fst _ _ _
    have he3_snd :
        e3.hom ≫ pullback.snd (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom)
            (Φ.map A.cod) =
          Φ.map (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod) :=
      pullback.lift_snd _ _ _
    have hcomp_dom : (e.inv ≫ Φ.map A.comp) ≫ Φ.map A.dom =
        pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom := by
      rw [Category.assoc, ← Φ.map_comp, A.comp_dom, Φ.map_comp, ← Category.assoc,
        PreservesPullback.iso_inv_snd]
    have hcomp_cod : (e.inv ≫ Φ.map A.comp) ≫ Φ.map A.cod =
        pullback.fst (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.cod := by
      rw [Category.assoc, ← Φ.map_comp, A.comp_cod, Φ.map_comp, ← Category.assoc,
        PreservesPullback.iso_inv_fst]
    have hL :
        e3.hom ≫
            pullback.lift
              (pullback.fst (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod) ≫
                e.inv ≫ Φ.map A.comp)
              (pullback.snd (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod))
              (by rw [Category.assoc, hcomp_dom]; exact pullback.condition) ≫ e.inv =
          Φ.map (pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ A.comp)
            (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
            (by rw [Category.assoc, A.comp_dom]; exact pullback.condition)) := by
      rw [← Category.assoc, Iso.comp_inv_eq]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, he3_fst, Category.assoc,
          e.hom_inv_id_assoc, Category.assoc, PreservesPullback.iso_hom_fst,
          ← Φ.map_comp (f := pullback.lift _ _ _), pullback.lift_fst, Φ.map_comp]
      · rw [Category.assoc, pullback.lift_snd, he3_snd, Category.assoc,
          PreservesPullback.iso_hom_snd, ← Φ.map_comp, pullback.lift_snd]
    have hR :
        e3.hom ≫
            pullback.lift
              (pullback.fst (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod) ≫
                pullback.fst (Φ.map A.dom) (Φ.map A.cod))
              (pullback.lift
                (pullback.fst (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom)
                  (Φ.map A.cod) ≫ pullback.snd (Φ.map A.dom) (Φ.map A.cod))
                (pullback.snd (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom)
                  (Φ.map A.cod))
                (by rw [Category.assoc]; exact pullback.condition) ≫ e.inv ≫ Φ.map A.comp)
              (by
                rw [Category.assoc, Category.assoc, hcomp_cod, pullback.lift_fst_assoc,
                  Category.assoc]
                exact congrArg
                  (pullback.fst (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom)
                    (Φ.map A.cod) ≫ ·)
                  pullback.condition) ≫ e.inv =
          Φ.map (pullback.lift
            (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.fst A.dom A.cod)
            (pullback.lift
              (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ pullback.snd A.dom A.cod)
              (pullback.snd (pullback.snd A.dom A.cod ≫ A.dom) A.cod)
              (by rw [Category.assoc]; exact pullback.condition) ≫ A.comp)
            (by
              rw [Category.assoc, Category.assoc, A.comp_cod, pullback.lift_fst_assoc,
                Category.assoc]
              exact congrArg
                (pullback.fst (pullback.snd A.dom A.cod ≫ A.dom) A.cod ≫ ·)
                pullback.condition)) := by
      rw [← Category.assoc, Iso.comp_inv_eq]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, he3_fst, Category.assoc,
          PreservesPullback.iso_hom_fst, Category.assoc, PreservesPullback.iso_hom_fst,
          ← Φ.map_comp (f := pullback.lift _ _ _), pullback.lift_fst, Φ.map_comp]
      · rw [Category.assoc (f := e3.hom), pullback.lift_snd,
          Category.assoc (f := Φ.map (pullback.lift _ _ _)),
          PreservesPullback.iso_hom_snd, ← Φ.map_comp, pullback.lift_snd, Φ.map_comp,
          ← Category.assoc (f := e3.hom), ← Category.assoc (f := e3.hom ≫ _)]
        congr 1
        rw [Iso.comp_inv_eq]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, he3_fst, Category.assoc,
            PreservesPullback.iso_hom_snd, Category.assoc, PreservesPullback.iso_hom_fst,
            ← Φ.map_comp (f := pullback.lift _ _ _), pullback.lift_fst, Φ.map_comp]
        · rw [Category.assoc, pullback.lift_snd, he3_snd, Category.assoc,
            PreservesPullback.iso_hom_snd, ← Φ.map_comp, pullback.lift_snd]
    have step1 := congrArg (· ≫ Φ.map A.comp) hL
    have step2 := congrArg (· ≫ Φ.map A.comp) hR
    simp only [Category.assoc] at step1 step2
    rw [step1, step2, ← Φ.map_comp, ← Φ.map_comp, A.assoc]

private noncomputable def mapInternalFunctor (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ]
    {A B : InternalCat C} (F : InternalFunctor A B) :
    InternalFunctor (mapInternalCat Φ A) (mapInternalCat Φ B) where
  objMap := Φ.map F.objMap
  morMap := Φ.map F.morMap
  map_dom := by dsimp [mapInternalCat]; rw [← Φ.map_comp, F.map_dom, Φ.map_comp]
  map_cod := by dsimp [mapInternalCat]; rw [← Φ.map_comp, F.map_cod, Φ.map_comp]
  map_id := by dsimp [mapInternalCat]; rw [← Φ.map_comp, F.map_id, Φ.map_comp]
  map_comp := by
    dsimp [mapInternalCat]
    have hpb :
        pullback.map (Φ.map A.dom) (Φ.map A.cod) (Φ.map B.dom) (Φ.map B.cod)
            (Φ.map F.morMap) (Φ.map F.morMap) (Φ.map F.objMap)
            (by rw [← Φ.map_comp, ← F.map_dom, Φ.map_comp])
            (by rw [← Φ.map_comp, ← F.map_cod, Φ.map_comp]) ≫
          (PreservesPullback.iso Φ B.dom B.cod).inv =
        (PreservesPullback.iso Φ A.dom A.cod).inv ≫
          Φ.map (pullback.map A.dom A.cod B.dom B.cod F.morMap F.morMap F.objMap
            F.map_dom.symm F.map_cod.symm) := by
      rw [Iso.comp_inv_eq]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc, PreservesPullback.iso_hom_fst,
          ← Φ.map_comp, pullback.lift_fst, Φ.map_comp, ← Category.assoc,
          PreservesPullback.iso_inv_fst]
      · rw [pullback.lift_snd, Category.assoc, Category.assoc, PreservesPullback.iso_hom_snd,
          ← Φ.map_comp, pullback.lift_snd, Φ.map_comp, ← Category.assoc,
          PreservesPullback.iso_inv_snd]
    rw [← Category.assoc, hpb, Category.assoc, ← Φ.map_comp, F.map_comp, Φ.map_comp,
      ← Category.assoc]

private noncomputable def mapInternalNatTrans (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ]
    {A B : InternalCat C} {F G : InternalFunctor A B} (α : InternalNatTrans F G) :
    InternalNatTrans (mapInternalFunctor Φ F) (mapInternalFunctor Φ G) where
  app := Φ.map α.app
  app_dom := by dsimp [mapInternalCat, mapInternalFunctor]; rw [← Φ.map_comp, α.app_dom]
  app_cod := by dsimp [mapInternalCat, mapInternalFunctor]; rw [← Φ.map_comp, α.app_cod]
  naturality := by
    dsimp [mapInternalCat, mapInternalFunctor]
    have hwL : (A.cod ≫ α.app) ≫ B.dom = F.morMap ≫ B.cod := by
      rw [Category.assoc, α.app_dom, F.map_cod]
    have hwR : G.morMap ≫ B.dom = (A.dom ≫ α.app) ≫ B.cod := by
      rw [G.map_dom, Category.assoc, α.app_cod]
    have hL :
        pullback.lift (Φ.map A.cod ≫ Φ.map α.app) (Φ.map F.morMap)
            (by rw [Category.assoc, ← Φ.map_comp, α.app_dom, ← Φ.map_comp, ← F.map_cod,
              Φ.map_comp]) =
          pullback.lift (Φ.map (A.cod ≫ α.app)) (Φ.map F.morMap)
            (by rw [← Φ.map_comp, ← Φ.map_comp, hwL]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, Φ.map_comp]
      · rw [pullback.lift_snd, pullback.lift_snd]
    have hR :
        pullback.lift (Φ.map G.morMap) (Φ.map A.dom ≫ Φ.map α.app)
            (by rw [← Φ.map_comp, G.map_dom, Φ.map_comp, Category.assoc,
              ← Φ.map_comp (f := α.app), α.app_cod]) =
          pullback.lift (Φ.map G.morMap) (Φ.map (A.dom ≫ α.app))
            (by rw [← Φ.map_comp, ← Φ.map_comp, hwR]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, Φ.map_comp]
    rw [hL, hR, ← Category.assoc, pbIso_lift_inv Φ B.dom B.cod (A.cod ≫ α.app) F.morMap hwL,
      ← Category.assoc, pbIso_lift_inv Φ B.dom B.cod G.morMap (A.dom ≫ α.app) hwR,
      ← Φ.map_comp, ← Φ.map_comp, α.naturality]

private theorem strict_2_functoriality (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ] :
    ∃ (mapObj : InternalCat C → InternalCat D)
      (mapFun : ∀ {A B : InternalCat C},
        InternalFunctor A B → InternalFunctor (mapObj A) (mapObj B))
      (mapNat : ∀ {A B : InternalCat C} {F G : InternalFunctor A B},
        InternalNatTrans F G → InternalNatTrans (mapFun F) (mapFun G)),
      (∀ A, (mapObj A).obj = Φ.obj A.obj) ∧
      (∀ A, mapFun (InternalFunctor.id A) = InternalFunctor.id (mapObj A)) ∧
      (∀ {A B E : InternalCat C} (F : InternalFunctor A B) (G : InternalFunctor B E),
        mapFun (F.comp G) = (mapFun F).comp (mapFun G)) ∧
      (∀ {A B : InternalCat C} (F : InternalFunctor A B),
        mapNat (InternalNatTrans.id F) = InternalNatTrans.id (mapFun F)) ∧
      (∀ {A B : InternalCat C} {F G H : InternalFunctor A B}
        (α : InternalNatTrans F G) (β : InternalNatTrans G H),
        mapNat (α.vcomp β) = (mapNat α).vcomp (mapNat β)) := by
  refine ⟨mapInternalCat Φ, mapInternalFunctor Φ, mapInternalNatTrans Φ,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro A
    exact internalFunctor_ext (Φ.map_id A.obj) (Φ.map_id A.mor)
  · intro A B E F G
    exact internalFunctor_ext (Φ.map_comp F.objMap G.objMap) (Φ.map_comp F.morMap G.morMap)
  · intro A B F
    exact internalNatTrans_ext (Φ.map_comp F.objMap B.id)
  · intro A B F G H α β
    apply internalNatTrans_ext
    dsimp [mapInternalNatTrans, InternalNatTrans.vcomp, mapInternalCat]
    have hw : β.app ≫ B.dom = α.app ≫ B.cod := by rw [β.app_dom, α.app_cod]
    rw [← Category.assoc, pbIso_lift_inv Φ B.dom B.cod β.app α.app hw, ← Φ.map_comp]

end Functoriality

/-! ### Part 5: Necessity via discrete internal categories -/

section Necessity

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

private noncomputable def discreteToInternal (A : InternalCat C) {Z : C} (m : Z ⟶ A.obj) :
    InternalFunctor (discreteInternalCat Z) A where
  objMap := m
  morMap := m ≫ A.id
  map_dom := by dsimp [discreteInternalCat]; rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]
  map_cod := by dsimp [discreteInternalCat]; rw [Category.assoc, A.id_cod, Category.comp_id, Category.id_comp]
  map_id := Category.id_comp _
  map_comp := by
    have hpb :
        pullback.map (𝟙 Z) (𝟙 Z) A.dom A.cod (m ≫ A.id) (m ≫ A.id) m
            (by rw [Category.id_comp, Category.assoc, A.id_dom, Category.comp_id])
            (by rw [Category.id_comp, Category.assoc, A.id_cod, Category.comp_id]) =
          pullback.fst (𝟙 Z) (𝟙 Z) ≫ (m ≫ A.id) ≫
            pullback.lift (A.cod ≫ A.id) (𝟙 A.mor)
              (by rw [Category.assoc, A.id_dom, Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullback.lift_fst,
          Category.assoc, ← Category.assoc (f := A.id), A.id_cod, Category.id_comp]
      · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id]
        have hc : pullback.snd (𝟙 Z) (𝟙 Z) = pullback.fst (𝟙 Z) (𝟙 Z) := by
          simpa using (pullback.condition (f := 𝟙 Z) (g := 𝟙 Z)).symm
        rw [hc]
    change pullback.map (𝟙 Z) (𝟙 Z) A.dom A.cod (m ≫ A.id) (m ≫ A.id) m _ _ ≫ A.comp =
      pullback.fst (𝟙 Z) (𝟙 Z) ≫ m ≫ A.id
    rw [hpb, Category.assoc, Category.assoc, A.left_unit, Category.comp_id]

private theorem products_necessary (J : Type v) (X : J → C)
    (hP : ∃ (P : InternalCat C) (π : ∀ j : J, InternalFunctor P (discreteInternalCat (X j))),
      ∀ Y : InternalCat C, ∀ F : ∀ j : J, InternalFunctor Y (discreteInternalCat (X j)),
        ∃! H : InternalFunctor Y P, ∀ j : J, H.comp (π j) = F j) :
    Nonempty (LimitCone (Discrete.functor X)) := by
  rcases hP with ⟨P, π, hU⟩
  refine ⟨⟨Fan.mk P.obj (fun j => (π j).objMap), ?_⟩⟩
  refine Fan.IsLimit.mk (Fan.mk P.obj (fun j => (π j).objMap))
    (fun s => (hU (discreteInternalCat s.pt)
      (fun j => discreteInternalFunctor (s.π.app ⟨j⟩))).choose.objMap)
    (fun s j => by
      have hspec := (hU (discreteInternalCat s.pt)
        (fun j => discreteInternalFunctor (s.π.app ⟨j⟩))).choose_spec.1 j
      exact congrArg InternalFunctor.objMap hspec)
    (fun s m hm => by
      have hspec := (hU (discreteInternalCat s.pt)
        (fun j => discreteInternalFunctor (s.π.app ⟨j⟩))).choose_spec.2
        (discreteToInternal P m)
        (fun j => by
          apply internalFunctor_ext
          · exact hm j
          · change (m ≫ P.id) ≫ (π j).morMap = s.π.app ⟨j⟩
            rw [Category.assoc, (π j).map_id, ← Category.assoc]
            dsimp only [discreteInternalCat]
            rw [Category.comp_id]
            exact hm j)
      exact congrArg InternalFunctor.objMap hspec)

private theorem equalizers_necessary {X Y : C} (f g : X ⟶ Y)
    (hE : ∃ (E : InternalCat C) (ι : InternalFunctor E (discreteInternalCat X)),
      ι.comp (discreteInternalFunctor f) = ι.comp (discreteInternalFunctor g) ∧
      ∀ Z : InternalCat C, ∀ K : InternalFunctor Z (discreteInternalCat X),
        K.comp (discreteInternalFunctor f) = K.comp (discreteInternalFunctor g) →
        ∃! H : InternalFunctor Z E, H.comp ι = K) :
    HasEqualizer f g := by
  rcases hE with ⟨E, ι, hEq, hU⟩
  have hι : ι.objMap ≫ f = ι.objMap ≫ g := congrArg InternalFunctor.objMap hEq
  refine HasLimit.mk ⟨Fork.ofι ι.objMap hι, ?_⟩
  refine Fork.IsLimit.mk (Fork.ofι ι.objMap hι)
    (fun s => (hU (discreteInternalCat s.pt) (discreteInternalFunctor s.ι)
      (internalFunctor_ext s.condition s.condition)).choose.objMap)
    (fun s => by
      have hspec := (hU (discreteInternalCat s.pt) (discreteInternalFunctor s.ι)
        (internalFunctor_ext s.condition s.condition)).choose_spec.1
      exact congrArg InternalFunctor.objMap hspec)
    (fun s m hm => by
      have hspec := (hU (discreteInternalCat s.pt) (discreteInternalFunctor s.ι)
        (internalFunctor_ext s.condition s.condition)).choose_spec.2
        (discreteToInternal E m)
        (by
          apply internalFunctor_ext
          · change m ≫ ι.objMap = s.ι
            exact hm
          · change (m ≫ E.id) ≫ ι.morMap = s.ι
            rw [Category.assoc, ι.map_id, ← Category.assoc]
            dsimp only [discreteInternalCat]
            rw [Category.comp_id]
            exact hm)
      exact congrArg InternalFunctor.objMap hspec)

end Necessity

end OMA.S_mo_445671

open OMA.S_mo_445671 in
theorem OMA.solution : type_of% @OMA.S_mo_445671.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ _ J _ A
    exact conical_2_products A
  · intro C _ _ _ A B F G
    exact conical_2_equalizers F G
  · intro C _ _ A
    exact cotensor_walking_arrow A
  · intro C _ _ D _ _ Φ _
    exact strict_2_functoriality Φ
  · exact ⟨fun C _ _ J X hP => products_necessary J X hP,
      fun C _ _ X Y f g hE => equalizers_necessary f g hE⟩
