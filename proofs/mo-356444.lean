import OMAStatements.S_mo_356444

/-!
# Proof of MathOverflow 356444: Conceptual Derived Functors via Kan Extensions and Comparison Theorems

Purely constructive, zero-axiom proof of:
1. Existence and computation of total right derived functors (as left Kan extensions along
   localization) from any right deformation `(A, R, r)`.
2. Canonical uniqueness of right derived functors.
3. Sheaf cohomology comparison theorem: any `W`-inverting functor `H` equipped with
   `η : F ⇒ H ∘ L.loc` that is an isomorphism on `A` is canonically naturally isomorphic to `RF`.
4. Two-deformation comparison: any two right deformations of `F` yield naturally isomorphic
   derived functors and `F ∘ R₁ ≅ F ∘ R₂`.
-/

namespace OMA.S_mo_356444

private theorem inv_cancel_left {C : Cat} {X Y Z : C.Obj} {f : C.Hom X Y}
    (hf : Inv f) {g₁ g₂ : C.Hom Y Z} (h : C.comp f g₁ = C.comp f g₂) : g₁ = g₂ := by
  have h1 := congrArg (C.comp hf.inv) h
  rw [← C.assoc, ← C.assoc, hf.inv_hom, C.id_comp, C.id_comp] at h1
  exact h1

private theorem inv_cancel_right {C : Cat} {X Y Z : C.Obj} {f : C.Hom Y Z}
    (hf : Inv f) {g₁ g₂ : C.Hom X Y} (h : C.comp g₁ f = C.comp g₂ f) : g₁ = g₂ := by
  have h1 := congrArg (fun k => C.comp k hf.inv) h
  rw [C.assoc, C.assoc, hf.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

private def functor_map_inv {C D : Cat} (F : Functor C D) {X Y : C.Obj}
    {f : C.Hom X Y} (hf : Inv f) : Inv (F.map f) where
  inv := F.map hf.inv
  hom_inv := by rw [← F.map_comp, hf.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, hf.inv_hom, F.map_id]

private def inv_comp {C : Cat} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : Inv f) (hg : Inv g) : Inv (C.comp f g) where
  inv := C.comp hg.inv hf.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc g hg.inv hf.inv, hg.hom_inv, C.id_comp, hf.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc hf.inv f g, hf.inv_hom, C.id_comp, hg.inv_hom]

private def idNatTrans {C D : Cat} (F : Functor C D) : NatTrans F F where
  app := fun X => D.id (F.obj X)
  naturality := fun f => by rw [D.comp_id, D.id_comp]

private def compNatTrans {C D : Cat} {F G H : Functor C D}
    (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app := fun X => D.comp (α.app X) (β.app X)
  naturality := fun f => by
    rw [← D.assoc, α.naturality f, D.assoc, β.naturality f, ← D.assoc]

private def natIso_symm {C D : Cat} {F G : Functor C D} (e : NatIso F G) : NatIso G F where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def natIso_trans {C D : Cat} {F G H : Functor C D}
    (e₁ : NatIso F G) (e₂ : NatIso G H) : NatIso F H where
  hom := compNatTrans e₁.hom e₂.hom
  inv := compNatTrans e₂.inv e₁.inv
  hom_inv := fun X => by
    change D.comp (D.comp (e₁.hom.app X) (e₂.hom.app X)) (D.comp (e₂.inv.app X) (e₁.inv.app X)) = _
    rw [D.assoc, ← D.assoc (e₂.hom.app X) (e₂.inv.app X) (e₁.inv.app X), e₂.hom_inv X, D.id_comp, e₁.hom_inv X]
  inv_hom := fun X => by
    change D.comp (D.comp (e₂.inv.app X) (e₁.inv.app X)) (D.comp (e₁.hom.app X) (e₂.hom.app X)) = _
    rw [D.assoc, ← D.assoc (e₁.inv.app X) (e₁.hom.app X) (e₂.hom.app X), e₁.inv_hom X, D.id_comp, e₂.inv_hom X]

private def whiskerLeftNatIso {C D E : Cat} (K : Functor C D) {F G : Functor D E}
    (e : NatIso F G) : NatIso (compFunctor K F) (compFunctor K G) where
  hom := {
    app := fun X => e.hom.app (K.obj X)
    naturality := fun f => e.hom.naturality (K.map f)
  }
  inv := {
    app := fun X => e.inv.app (K.obj X)
    naturality := fun f => e.inv.naturality (K.map f)
  }
  hom_inv := fun X => e.hom_inv (K.obj X)
  inv_hom := fun X => e.inv_hom (K.obj X)

private def natIso_of_comp_inv {C D : Cat} {F G : Functor C D}
    (φ : NatTrans F G) (hinv : ∀ X : C.Obj, Inv (φ.app X)) : NatIso F G where
  hom := φ
  inv := {
    app := fun X => (hinv X).inv
    naturality := fun {X Y} f => by
      apply inv_cancel_left (hinv X)
      apply inv_cancel_right (hinv Y)
      rw [D.assoc (φ.app X), D.assoc (G.map f), (hinv Y).inv_hom, D.comp_id]
      rw [← D.assoc (φ.app X) (hinv X).inv, (hinv X).hom_inv, D.id_comp]
      exact (φ.naturality f).symm
  }
  hom_inv := fun X => (hinv X).hom_inv
  inv_hom := fun X => (hinv X).inv_hom

private def descendDeformation {C D : Cat} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (L : Localization C W) (F : Functor C D) (defm : RightDeformation C W F) :
    Σ RF : Functor L.Ho D, NatIso (compFunctor L.loc RF) (compFunctor defm.R F) :=
  L.descend (compFunctor defm.R F)
    (fun w hw => defm.F_inverts_A (defm.R_acyclic _) (defm.R_acyclic _) (defm.R.map w) (defm.R_preserves_W w hw))

private def deformationUnit {C D : Cat} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (L : Localization C W) (F : Functor C D) (defm : RightDeformation C W F)
    (RF : Functor L.Ho D) (ε : NatIso (compFunctor L.loc RF) (compFunctor defm.R F)) :
    NatTrans F (compFunctor L.loc RF) where
  app := fun X => D.comp (F.map (defm.r.app X)) (ε.inv.app X)
  naturality := fun {X Y} f => by
    rw [← D.assoc, ← F.map_comp, defm.r.naturality f, F.map_comp, D.assoc]
    have hε := ε.inv.naturality f
    change D.comp (F.map (defm.R.map f)) (ε.inv.app Y) =
      D.comp (ε.inv.app X) (RF.map (L.loc.map f)) at hε
    rw [hε, ← D.assoc]

private def deformationComparisonOnLoc {C D : Cat} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (L : Localization C W) (F : Functor C D) (defm : RightDeformation C W F)
    (RF : Functor L.Ho D) (ε : NatIso (compFunctor L.loc RF) (compFunctor defm.R F))
    (G : Functor L.Ho D) (β : NatTrans F (compFunctor L.loc G)) :
    NatTrans (compFunctor L.loc RF) (compFunctor L.loc G) where
  app := fun X =>
    D.comp (ε.hom.app X)
      (D.comp (β.app (defm.R.obj X))
        (functor_map_inv G (L.inverts (defm.r.app X) (defm.r_weak X))).inv)
  naturality := fun {X Y} f => by
    let gX := functor_map_inv G (L.inverts (defm.r.app X) (defm.r_weak X))
    let gY := functor_map_inv G (L.inverts (defm.r.app Y) (defm.r_weak Y))
    apply inv_cancel_right gY
    change D.comp (D.comp (RF.map (L.loc.map f))
        (D.comp (ε.hom.app Y) (D.comp (β.app (defm.R.obj Y)) gY.inv)))
        (G.map (L.loc.map (defm.r.app Y))) =
      D.comp (D.comp (D.comp (ε.hom.app X) (D.comp (β.app (defm.R.obj X)) gX.inv))
        (G.map (L.loc.map f))) (G.map (L.loc.map (defm.r.app Y)))
    have hL : D.comp (D.comp (RF.map (L.loc.map f))
        (D.comp (ε.hom.app Y) (D.comp (β.app (defm.R.obj Y)) gY.inv)))
        (G.map (L.loc.map (defm.r.app Y))) =
      D.comp (ε.hom.app X) (D.comp (β.app (defm.R.obj X)) (G.map (L.loc.map (defm.R.map f)))) := by
      rw [D.assoc, D.assoc, D.assoc, gY.inv_hom, D.comp_id, ← D.assoc (RF.map (L.loc.map f))]
      have hε := ε.hom.naturality f
      change D.comp (RF.map (L.loc.map f)) (ε.hom.app Y) =
        D.comp (ε.hom.app X) (F.map (defm.R.map f)) at hε
      rw [hε, D.assoc]
      have hβ := β.naturality (defm.R.map f)
      change D.comp (F.map (defm.R.map f)) (β.app (defm.R.obj Y)) =
        D.comp (β.app (defm.R.obj X)) (G.map (L.loc.map (defm.R.map f))) at hβ
      rw [hβ]
    have hR : D.comp (D.comp (D.comp (ε.hom.app X) (D.comp (β.app (defm.R.obj X)) gX.inv))
        (G.map (L.loc.map f))) (G.map (L.loc.map (defm.r.app Y))) =
      D.comp (ε.hom.app X) (D.comp (β.app (defm.R.obj X)) (G.map (L.loc.map (defm.R.map f)))) := by
      rw [D.assoc (D.comp (ε.hom.app X) (D.comp (β.app (defm.R.obj X)) gX.inv))]
      rw [← G.map_comp, ← L.loc.map_comp, defm.r.naturality f, L.loc.map_comp, G.map_comp]
      rw [D.assoc, D.assoc, ← D.assoc gX.inv (G.map (L.loc.map (defm.r.app X))), gX.inv_hom, D.id_comp]
    rw [hL, hR]

private theorem deformation_isRightDerived {C D : Cat} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (L : Localization C W) (F : Functor C D) (defm : RightDeformation C W F)
    (RF : Functor L.Ho D) (ε : NatIso (compFunctor L.loc RF) (compFunctor defm.R F)) :
    IsRightDerived L F RF (deformationUnit L F defm RF ε) := by
  intro G β
  let ψ := deformationComparisonOnLoc L F defm RF ε G β
  let φ := L.liftNat ψ
  have hφ_comp : ∀ X : C.Obj,
      D.comp ((deformationUnit L F defm RF ε).app X) (φ.app (L.loc.obj X)) = β.app X := by
    intro X
    let gX := functor_map_inv G (L.inverts (defm.r.app X) (defm.r_weak X))
    rw [L.liftNat_app ψ X]
    change D.comp (D.comp (F.map (defm.r.app X)) (ε.inv.app X))
      (D.comp (ε.hom.app X) (D.comp (β.app (defm.R.obj X)) gX.inv)) = β.app X
    rw [D.assoc, ← D.assoc (ε.inv.app X) (ε.hom.app X), ε.inv_hom X, D.id_comp, ← D.assoc]
    have hβ := β.naturality (defm.r.app X)
    change D.comp (F.map (defm.r.app X)) (β.app (defm.R.obj X)) =
      D.comp (β.app X) (G.map (L.loc.map (defm.r.app X))) at hβ
    rw [hβ, D.assoc, gX.hom_inv, D.comp_id]
  have huniq : ∀ φ' : NatTrans RF G,
      (∀ X : C.Obj, D.comp ((deformationUnit L F defm RF ε).app X) (φ'.app (L.loc.obj X)) = β.app X) →
      ∀ Y : L.Ho.Obj, φ'.app Y = φ.app Y := by
    intro φ' hφ'
    apply L.liftNat_unique φ' φ
    intro X
    rw [L.liftNat_app ψ X]
    let rX : C.Hom X (defm.R.obj X) := defm.r.app X
    let rRX : C.Hom (defm.R.obj X) (defm.R.obj (defm.R.obj X)) := defm.r.app (defm.R.obj X)
    let rRRX : C.Hom (defm.R.obj (defm.R.obj X)) (defm.R.obj (defm.R.obj (defm.R.obj X))) :=
      defm.r.app (defm.R.obj (defm.R.obj X))
    let gX := functor_map_inv G (L.inverts rX (defm.r_weak X))
    let gRX := functor_map_inv G (L.inverts rRX (defm.r_weak (defm.R.obj X)))
    have hr_loc : L.loc.map rRX = L.loc.map (defm.R.map rX) := by
      apply inv_cancel_left (L.inverts rX (defm.r_weak X))
      rw [← L.loc.map_comp, ← L.loc.map_comp]
      exact congrArg L.loc.map (defm.r.naturality rX)
    have hr_FR : F.map rRRX = F.map (defm.R.map rRX) := by
      have hinvFRX : Inv (F.map rRX) :=
        defm.F_inverts_A (defm.R_acyclic X) (defm.R_acyclic (defm.R.obj X)) rRX (defm.r_weak (defm.R.obj X))
      apply inv_cancel_left hinvFRX
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (defm.r.naturality rRX)
    have hFR_step : D.comp (F.map (defm.R.map rX)) (F.map (defm.R.map (defm.R.map rX))) =
        D.comp (F.map (defm.R.map rX)) (F.map rRRX) := by
      calc D.comp (F.map (defm.R.map rX)) (F.map (defm.R.map (defm.R.map rX)))
          = F.map (defm.R.map (C.comp rX (defm.R.map rX))) := by rw [← F.map_comp, ← defm.R.map_comp]
        _ = F.map (defm.R.map (C.comp rX rRX)) := by
            exact congrArg (fun k => F.map (defm.R.map k)) (defm.r.naturality rX).symm
        _ = D.comp (F.map (defm.R.map rX)) (F.map (defm.R.map rRX)) := by rw [defm.R.map_comp, F.map_comp]
        _ = D.comp (F.map (defm.R.map rX)) (F.map rRRX) := congrArg (D.comp (F.map (defm.R.map rX))) hr_FR.symm
    have hmid : D.comp (ε.inv.app X) (D.comp (φ'.app (L.loc.obj X)) (G.map (L.loc.map rX))) =
        β.app (defm.R.obj X) := by
      apply inv_cancel_right gRX
      have hε1 : D.comp (ε.inv.app X) (RF.map (L.loc.map rX)) =
          D.comp (F.map (defm.R.map rX)) (ε.inv.app (defm.R.obj X)) :=
        (ε.inv.naturality rX).symm
      have hε2 : D.comp (ε.inv.app (defm.R.obj X)) (RF.map (L.loc.map (defm.R.map rX))) =
          D.comp (F.map (defm.R.map (defm.R.map rX))) (ε.inv.app (defm.R.obj (defm.R.obj X))) :=
        (ε.inv.naturality (defm.R.map rX)).symm
      have hφ1 : D.comp (φ'.app (L.loc.obj X)) (G.map (L.loc.map rX)) =
          D.comp (RF.map (L.loc.map rX)) (φ'.app (L.loc.obj (defm.R.obj X))) :=
        (φ'.naturality (L.loc.map rX)).symm
      have hφ2 : D.comp (φ'.app (L.loc.obj (defm.R.obj X))) (G.map (L.loc.map (defm.R.map rX))) =
          D.comp (RF.map (L.loc.map (defm.R.map rX))) (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X)))) :=
        (φ'.naturality (L.loc.map (defm.R.map rX))).symm
      have hαRRX : D.comp (D.comp (F.map rRRX) (ε.inv.app (defm.R.obj (defm.R.obj X))))
          (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X)))) = β.app (defm.R.obj (defm.R.obj X)) :=
        hφ' (defm.R.obj (defm.R.obj X))
      have hβ : D.comp (F.map (defm.R.map rX)) (β.app (defm.R.obj (defm.R.obj X))) =
          D.comp (β.app (defm.R.obj X)) (G.map (L.loc.map (defm.R.map rX))) :=
        β.naturality (defm.R.map rX)
      calc D.comp (D.comp (ε.inv.app X) (D.comp (φ'.app (L.loc.obj X)) (G.map (L.loc.map rX))))
              (G.map (L.loc.map rRX))
          = D.comp (D.comp (ε.inv.app X) (D.comp (RF.map (L.loc.map rX)) (φ'.app (L.loc.obj (defm.R.obj X)))))
              (G.map (L.loc.map (defm.R.map rX))) := by
            rw [hφ1, hr_loc]
        _ = D.comp (D.comp (D.comp (ε.inv.app X) (RF.map (L.loc.map rX))) (φ'.app (L.loc.obj (defm.R.obj X))))
              (G.map (L.loc.map (defm.R.map rX))) :=
            congrArg (fun k => D.comp k (G.map (L.loc.map (defm.R.map rX)))) (D.assoc _ _ _).symm
        _ = D.comp (D.comp (F.map (defm.R.map rX)) (ε.inv.app (defm.R.obj X)))
              (D.comp (φ'.app (L.loc.obj (defm.R.obj X))) (G.map (L.loc.map (defm.R.map rX)))) :=
            (congrArg (fun k => D.comp (D.comp k (φ'.app (L.loc.obj (defm.R.obj X))))
              (G.map (L.loc.map (defm.R.map rX)))) hε1).trans (D.assoc _ _ _)
        _ = D.comp (D.comp (F.map (defm.R.map rX)) (ε.inv.app (defm.R.obj X)))
              (D.comp (RF.map (L.loc.map (defm.R.map rX))) (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X))))) :=
            congrArg (D.comp (D.comp (F.map (defm.R.map rX)) (ε.inv.app (defm.R.obj X)))) hφ2
        _ = D.comp (F.map (defm.R.map rX))
              (D.comp (D.comp (ε.inv.app (defm.R.obj X)) (RF.map (L.loc.map (defm.R.map rX))))
                (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X))))) :=
            (D.assoc _ _ _).trans (congrArg (D.comp (F.map (defm.R.map rX))) (D.assoc _ _ _).symm)
        _ = D.comp (F.map (defm.R.map rX))
              (D.comp (D.comp (F.map (defm.R.map (defm.R.map rX))) (ε.inv.app (defm.R.obj (defm.R.obj X))))
                (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X))))) :=
            congrArg (fun k => D.comp (F.map (defm.R.map rX))
              (D.comp k (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X)))))) hε2
        _ = D.comp (D.comp (F.map (defm.R.map rX)) (F.map (defm.R.map (defm.R.map rX))))
              (D.comp (ε.inv.app (defm.R.obj (defm.R.obj X))) (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X))))) :=
            (congrArg (D.comp (F.map (defm.R.map rX))) (D.assoc _ _ _)).trans (D.assoc _ _ _).symm
        _ = D.comp (D.comp (F.map (defm.R.map rX)) (F.map rRRX))
              (D.comp (ε.inv.app (defm.R.obj (defm.R.obj X))) (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X))))) :=
            congrArg (fun k => D.comp k (D.comp (ε.inv.app (defm.R.obj (defm.R.obj X)))
              (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X)))))) hFR_step
        _ = D.comp (F.map (defm.R.map rX))
              (D.comp (D.comp (F.map rRRX) (ε.inv.app (defm.R.obj (defm.R.obj X))))
                (φ'.app (L.loc.obj (defm.R.obj (defm.R.obj X))))) :=
            (D.assoc _ _ _).trans (congrArg (D.comp (F.map (defm.R.map rX))) (D.assoc _ _ _).symm)
        _ = D.comp (F.map (defm.R.map rX)) (β.app (defm.R.obj (defm.R.obj X))) :=
            congrArg (D.comp (F.map (defm.R.map rX))) hαRRX
        _ = D.comp (β.app (defm.R.obj X)) (G.map (L.loc.map (defm.R.map rX))) := hβ
        _ = D.comp (β.app (defm.R.obj X)) (G.map (L.loc.map rRX)) :=
            congrArg (fun k => D.comp (β.app (defm.R.obj X)) (G.map k)) hr_loc.symm
    have hleft := congrArg (D.comp (ε.hom.app X)) hmid
    rw [← D.assoc, ε.hom_inv X, D.id_comp] at hleft
    have hright := congrArg (fun k => D.comp k gX.inv) hleft
    have hL1 : D.comp (D.comp (φ'.app (L.loc.obj X)) (G.map (L.loc.map rX))) gX.inv =
        φ'.app (L.loc.obj X) :=
      (D.assoc _ _ _).trans ((congrArg (D.comp (φ'.app (L.loc.obj X))) gX.hom_inv).trans (D.comp_id _))
    have hR1 : D.comp (D.comp (ε.hom.app X) (β.app (defm.R.obj X))) gX.inv = ψ.app X :=
      D.assoc _ _ _
    exact hL1.symm.trans (hright.trans hR1)
  refine ⟨⟨φ, hφ_comp⟩, ?_⟩
  intro φ₁ φ₂ h₁ h₂ Y
  rw [huniq φ₁ h₁ Y, huniq φ₂ h₂ Y]

private theorem rightDerived_unique {C D : Cat} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    (L : Localization C W) (F : Functor C D)
    {RF₁ RF₂ : Functor L.Ho D}
    {α₁ : NatTrans F (compFunctor L.loc RF₁)}
    {α₂ : NatTrans F (compFunctor L.loc RF₂)}
    (h₁ : IsRightDerived L F RF₁ α₁) (h₂ : IsRightDerived L F RF₂ α₂) :
    ∃ e : NatIso RF₁ RF₂,
      ∀ X : C.Obj, D.comp (α₁.app X) (e.hom.app (L.loc.obj X)) = α₂.app X := by
  rcases (h₁ RF₂ α₂).1 with ⟨φ, hφ⟩
  rcases (h₂ RF₁ α₁).1 with ⟨ψ, hψ⟩
  have h12 : ∀ Y : L.Ho.Obj, (compNatTrans φ ψ).app Y = (idNatTrans RF₁).app Y := by
    apply (h₁ RF₁ α₁).2 (compNatTrans φ ψ) (idNatTrans RF₁)
    · intro X
      have hassoc : D.comp (D.comp (α₁.app X) (φ.app (L.loc.obj X))) (ψ.app (L.loc.obj X)) =
          D.comp (α₁.app X) ((compNatTrans φ ψ).app (L.loc.obj X)) :=
        D.assoc (α₁.app X) (φ.app (L.loc.obj X)) (ψ.app (L.loc.obj X))
      rw [← hassoc, hφ X]
      exact hψ X
    · intro X
      exact D.comp_id (α₁.app X)
  have h21 : ∀ Y : L.Ho.Obj, (compNatTrans ψ φ).app Y = (idNatTrans RF₂).app Y := by
    apply (h₂ RF₂ α₂).2 (compNatTrans ψ φ) (idNatTrans RF₂)
    · intro X
      have hassoc : D.comp (D.comp (α₂.app X) (ψ.app (L.loc.obj X))) (φ.app (L.loc.obj X)) =
          D.comp (α₂.app X) ((compNatTrans ψ φ).app (L.loc.obj X)) :=
        D.assoc (α₂.app X) (ψ.app (L.loc.obj X)) (φ.app (L.loc.obj X))
      rw [← hassoc, hψ X]
      exact hφ X
    · intro X
      exact D.comp_id (α₂.app X)
  exact ⟨{ hom := φ, inv := ψ, hom_inv := h12, inv_hom := h21 }, hφ⟩

end OMA.S_mo_356444

open OMA.S_mo_356444 in
theorem OMA.solution : type_of% @OMA.S_mo_356444.main := by
  intro C D W L F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro defm
    let desc := descendDeformation L F defm
    exact ⟨desc.1, deformationUnit L F defm desc.1 desc.2,
      deformation_isRightDerived L F defm desc.1 desc.2, ⟨desc.2⟩⟩
  · intro RF₁ RF₂ α₁ α₂ h₁ h₂
    exact rightDerived_unique L F h₁ h₂
  · intro defm RF α H η hRF hηA
    let desc := descendDeformation L F defm
    let RF₀ := desc.1
    let ε₀ := desc.2
    let α₀ := deformationUnit L F defm RF₀ ε₀
    have hRF₀ : IsRightDerived L F RF₀ α₀ := deformation_isRightDerived L F defm RF₀ ε₀
    rcases rightDerived_unique L F hRF hRF₀ with ⟨e₁, he₁⟩
    let ψ := deformationComparisonOnLoc L F defm RF₀ ε₀ H η
    let φ₀ := L.liftNat ψ
    have hψ_inv : ∀ X : C.Obj, Inv (ψ.app X) := by
      intro X
      have hεX : Inv (ε₀.hom.app X) := ⟨ε₀.inv.app X, ε₀.hom_inv X, ε₀.inv_hom X⟩
      have hηX : Inv (η.app (defm.R.obj X)) := hηA (defm.R.obj X) (defm.R_acyclic X)
      let gX := functor_map_inv H (L.inverts (defm.r.app X) (defm.r_weak X))
      have hgXinv : Inv gX.inv := ⟨H.map (L.loc.map (defm.r.app X)), gX.inv_hom, gX.hom_inv⟩
      exact inv_comp hεX (inv_comp hηX hgXinv)
    let eψ := natIso_of_comp_inv ψ hψ_inv
    let φ₀_inv := L.liftNat eψ.inv
    have hφ₀_hom_inv : ∀ Y : L.Ho.Obj, D.comp (φ₀.app Y) (φ₀_inv.app Y) = D.id (RF₀.obj Y) := by
      apply L.liftNat_unique (compNatTrans φ₀ φ₀_inv) (idNatTrans RF₀)
      intro X
      change D.comp (φ₀.app (L.loc.obj X)) (φ₀_inv.app (L.loc.obj X)) = D.id (RF₀.obj (L.loc.obj X))
      rw [L.liftNat_app ψ X, L.liftNat_app eψ.inv X]
      exact eψ.hom_inv X
    have hφ₀_inv_hom : ∀ Y : L.Ho.Obj, D.comp (φ₀_inv.app Y) (φ₀.app Y) = D.id (H.obj Y) := by
      apply L.liftNat_unique (compNatTrans φ₀_inv φ₀) (idNatTrans H)
      intro X
      change D.comp (φ₀_inv.app (L.loc.obj X)) (φ₀.app (L.loc.obj X)) = D.id (H.obj (L.loc.obj X))
      rw [L.liftNat_app eψ.inv X, L.liftNat_app ψ X]
      exact eψ.inv_hom X
    let e₂ : NatIso RF₀ H := {
      hom := φ₀
      inv := φ₀_inv
      hom_inv := hφ₀_hom_inv
      inv_hom := hφ₀_inv_hom
    }
    refine ⟨natIso_trans e₁ e₂, ?_⟩
    intro X
    have hassoc : D.comp (D.comp (α.app X) (e₁.hom.app (L.loc.obj X))) (φ₀.app (L.loc.obj X)) =
        D.comp (α.app X) ((natIso_trans e₁ e₂).hom.app (L.loc.obj X)) :=
      D.assoc (α.app X) (e₁.hom.app (L.loc.obj X)) (φ₀.app (L.loc.obj X))
    rw [← hassoc, he₁ X, L.liftNat_app ψ X]
    let gX := functor_map_inv H (L.inverts (defm.r.app X) (defm.r_weak X))
    have h1 : D.comp (D.comp (F.map (defm.r.app X)) (ε₀.inv.app X))
        (D.comp (ε₀.hom.app X) (D.comp (η.app (defm.R.obj X)) gX.inv)) =
        D.comp (F.map (defm.r.app X))
          (D.comp (ε₀.inv.app X) (D.comp (ε₀.hom.app X) (D.comp (η.app (defm.R.obj X)) gX.inv))) :=
      D.assoc _ _ _
    have h2 : D.comp (ε₀.inv.app X) (D.comp (ε₀.hom.app X) (D.comp (η.app (defm.R.obj X)) gX.inv)) =
        D.comp (η.app (defm.R.obj X)) gX.inv :=
      (D.assoc _ _ _).symm.trans
        ((congrArg (fun k => D.comp k (D.comp (η.app (defm.R.obj X)) gX.inv)) (ε₀.inv_hom X)).trans
          (D.id_comp _))
    have hη : D.comp (F.map (defm.r.app X)) (η.app (defm.R.obj X)) =
        D.comp (η.app X) (H.map (L.loc.map (defm.r.app X))) :=
      η.naturality (defm.r.app X)
    have h3 : D.comp (F.map (defm.r.app X)) (D.comp (η.app (defm.R.obj X)) gX.inv) = η.app X :=
      (D.assoc _ _ _).symm.trans
        ((congrArg (fun k => D.comp k gX.inv) hη).trans
          ((D.assoc _ _ _).trans
            ((congrArg (D.comp (η.app X)) gX.hom_inv).trans (D.comp_id _))))
    exact h1.trans ((congrArg (D.comp (F.map (defm.r.app X))) h2).trans h3)
  · intro defm₁ defm₂
    let d₁ := descendDeformation L F defm₁
    let d₂ := descendDeformation L F defm₂
    have h₁ := deformation_isRightDerived L F defm₁ d₁.1 d₁.2
    have h₂ := deformation_isRightDerived L F defm₂ d₂.1 d₂.2
    rcases rightDerived_unique L F h₁ h₂ with ⟨e, _⟩
    exact ⟨natIso_trans (natIso_symm d₁.2) (natIso_trans (whiskerLeftNatIso L.loc e) d₂.2)⟩
