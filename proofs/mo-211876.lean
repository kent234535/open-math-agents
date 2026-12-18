import OMAStatements.S_mo_211876

open OMA.S_mo_211876

/-!
# Proof of MathOverflow 211876: Bilax Functors and Gray's 2-Comma Construction

All helpers are `private` and constructively proved without `Classical.choice`.
-/

private lemma cast2_rfl {C : Strict2Cat} {A B : C.Obj} {f g : C.Hom1 A B}
    (α : C.Hom2 f g) : cast2 rfl rfl α = α := rfl

private lemma cast2_cast2 {C : Strict2Cat} {A B : C.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom1 A B}
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf₂ : f₂ = f₃) (hg₂ : g₂ = g₃)
    (α : C.Hom2 f₁ g₁) :
    cast2 hf₂ hg₂ (cast2 hf₁ hg₁ α) = cast2 (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  cases hf₁; cases hg₁; cases hf₂; cases hg₂; rfl

private lemma cast2_vcomp {C : Strict2Cat} {A B : C.Obj}
    {f₁ f₂ m₁ m₂ g₁ g₂ : C.Hom1 A B}
    (hf : f₁ = f₂) (hm : m₁ = m₂) (hg : g₁ = g₂)
    (β : C.Hom2 m₁ g₁) (α : C.Hom2 f₁ m₁) :
    cast2 hf hg (C.vcomp β α) = C.vcomp (cast2 hm hg β) (cast2 hf hm α) := by
  cases hf; cases hm; cases hg; rfl

private lemma map2_cast2_oplax {C A : Strict2Cat} (G : NormalOplaxFunctor C A)
    {X Y : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom1 X Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom2 f₁ g₁) :
    G.map2 (cast2 hf hg α) = cast2 (congrArg G.map1 hf) (congrArg G.map1 hg) (G.map2 α) := by
  cases hf; cases hg; rfl

private lemma cast2_id2_eq {C : Strict2Cat} {A B : C.Obj} {u v : C.Hom1 A B} (e : u = v) :
    cast2 rfl e (C.id2 u) = cast2 e.symm rfl (C.id2 v) := by
  cases e; rfl

private lemma cast2_triple_cancel {C : Strict2Cat} {A B : C.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom1 A B}
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂)
    (hf₂ : f₂ = f₃) (hg₂ : g₂ = g₃)
    (hf₃ : f₃ = f₁) (hg₃ : g₃ = g₁)
    (α : C.Hom2 f₁ g₁) :
    cast2 hf₃ hg₃ (cast2 hf₂ hg₂ (cast2 hf₁ hg₁ α)) = α := by
  cases hf₁; cases hg₁; cases hf₂; cases hg₂; rfl

private def compOplaxLax {A C : Strict2Cat}
    (G : NormalOplaxFunctor C A) (F : NormalLaxFunctor A C) :
    NormalBilaxFunctor A A (fun X => G.obj (F.obj X)) where
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  map1_id := fun X => by rw [F.map1_id, G.map1_id]
  bin := fun g f => G.map1 (C.comp1 (F.map1 g) (F.map1 f))
  tern := fun h g f => G.map1 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
  toOplax := fun g f => G.oplaxComp (F.map1 g) (F.map1 f)
  toLax := fun g f => G.map2 (F.laxComp g f)
  ternToLeftBin := fun h g f => G.map2 (C.hcomp (F.laxComp h g) (C.id2 (F.map1 f)))
  ternToRightBin := fun h g f =>
    cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm) rfl
      (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f)))
  ternToLeftComp := fun h g f => G.oplaxComp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)
  ternToRightComp := fun h g f =>
    cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm) rfl
      (G.oplaxComp (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))
  lax_square := fun h g f => by
    have hF := congrArg G.map2 (F.laxComp_assoc h g f)
    rw [map2_cast2_oplax, G.map2_vcomp, G.map2_vcomp] at hF
    have hL := congrArg
      (cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm) rfl) hF
    rw [cast2_cast2] at hL
    have hR := cast2_vcomp
      (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm)
      rfl rfl
      (G.map2 (F.laxComp h (A.comp1 g f)))
      (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f)))
    rw [hR, cast2_rfl] at hL
    exact hL
  oplax_square := fun h g f => by
    have hG := G.oplaxComp_assoc (F.map1 h) (F.map1 g) (F.map1 f)
    have hL := congrArg
      (cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm) rfl) hG
    rw [cast2_cast2] at hL
    have hR := cast2_vcomp
      (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm)
      rfl rfl
      (A.hcomp (A.id2 (G.map1 (F.map1 h))) (G.oplaxComp (F.map1 g) (F.map1 f)))
      (G.oplaxComp (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))
    rw [hR, cast2_rfl] at hL
    exact hL

private def laxToBilax {A C : Strict2Cat} (F : NormalLaxFunctor A C) :
    NormalBilaxFunctor A C F.obj where
  map1 := F.map1
  map2 := F.map2
  map2_id := F.map2_id
  map2_vcomp := F.map2_vcomp
  map1_id := F.map1_id
  bin := fun g f => C.comp1 (F.map1 g) (F.map1 f)
  tern := fun h g f => C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)
  toOplax := fun g f => C.id2 (C.comp1 (F.map1 g) (F.map1 f))
  toLax := fun g f => F.laxComp g f
  ternToLeftBin := fun h g f => C.hcomp (F.laxComp h g) (C.id2 (F.map1 f))
  ternToRightBin := fun h g f =>
    cast2 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm rfl
      (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f))
  ternToLeftComp := fun h g f => C.id2 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
  ternToRightComp := fun h g f =>
    cast2 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm rfl
      (C.id2 (C.comp1 (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f))))
  lax_square := fun h g f => by
    have hF := congrArg (cast2 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm rfl)
      (F.laxComp_assoc h g f)
    rw [cast2_cast2] at hF
    have hR := cast2_vcomp (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm rfl rfl
      (F.laxComp h (A.comp1 g f)) (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f))
    rw [hR, cast2_rfl] at hF
    exact hF
  oplax_square := fun h g f => by
    rw [C.hcomp_id2, C.hcomp_id2, C.vcomp_id2, C.id2_vcomp]
    exact cast2_id2_eq (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))

private def oplaxToBilax {A C : Strict2Cat} (G : NormalOplaxFunctor A C) :
    NormalBilaxFunctor A C G.obj where
  map1 := G.map1
  map2 := G.map2
  map2_id := G.map2_id
  map2_vcomp := G.map2_vcomp
  map1_id := G.map1_id
  bin := fun g f => G.map1 (A.comp1 g f)
  tern := fun h g f => G.map1 (A.comp1 (A.comp1 h g) f)
  toOplax := fun g f => G.oplaxComp g f
  toLax := fun g f => C.id2 (G.map1 (A.comp1 g f))
  ternToLeftBin := fun h g f => C.id2 (G.map1 (A.comp1 (A.comp1 h g) f))
  ternToRightBin := fun h g f =>
    cast2 (congrArg G.map1 (A.assoc1 h g f)).symm rfl (C.id2 (G.map1 (A.comp1 h (A.comp1 g f))))
  ternToLeftComp := fun h g f => G.oplaxComp (A.comp1 h g) f
  ternToRightComp := fun h g f =>
    cast2 (congrArg G.map1 (A.assoc1 h g f)).symm rfl (G.oplaxComp h (A.comp1 g f))
  lax_square := fun h g f => by
    rw [C.vcomp_id2, C.id2_vcomp]
    exact cast2_id2_eq (congrArg G.map1 (A.assoc1 h g f))
  oplax_square := fun h g f => by
    have hG := congrArg (cast2 (congrArg G.map1 (A.assoc1 h g f)).symm rfl)
      (G.oplaxComp_assoc h g f)
    rw [cast2_cast2] at hG
    have hR := cast2_vcomp (congrArg G.map1 (A.assoc1 h g f)).symm rfl rfl
      (C.hcomp (C.id2 (G.map1 h)) (G.oplaxComp g f)) (G.oplaxComp h (A.comp1 g f))
    rw [hR, cast2_rfl] at hG
    exact hG

private def opClivageToBilax {A C : Strict2Cat}
    (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A)
    (S : OpClivageAssignment F G) : BilaxUnitTrans F G where
  comp := fun X => S.onObj (C.id1 (F.obj X))
  cell := fun f => cast2 (S.pres_opclivage (F.map1 f)) rfl (S.onBase f)
  cell_id := fun X => by
    rw [cast2_cast2]
    exact S.onBase_id X
  cell_bilax := fun g f => S.onBase_comp g f

private lemma bilax_onObj_id_eq {A C : Strict2Cat}
    (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A)
    (η : BilaxUnitTrans F G) (X : A.Obj) :
    A.comp1 (G.map1 (C.id1 (F.obj X))) (η.comp X) = η.comp X :=
  (congrArg (fun k => A.comp1 k (η.comp X)) (G.map1_id (F.obj X))).trans
    (A.id1_comp1 (η.comp X))

private def bilaxToOpClivage {A C : Strict2Cat}
    (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A)
    (η : BilaxUnitTrans F G) : OpClivageAssignment F G where
  onObj := fun {X _} h => A.comp1 (G.map1 h) (η.comp X)
  pres_opclivage := fun {X _} h =>
    (congrArg (A.comp1 (G.map1 h)) (bilax_onObj_id_eq F G η X)).symm
  onBase := fun {_ Y} f =>
    cast2 rfl (congrArg (fun k => A.comp1 k f) (bilax_onObj_id_eq F G η Y).symm) (η.cell f)
  onBase_id := fun X => by
    have hGen : ∀ {u₁ u₂ : A.Hom1 X (G.obj (F.obj X))} (hu : u₁ = u₂)
        (α : A.Hom2 (A.comp1 (G.map1 (F.map1 (A.id1 X))) u₂) (A.comp1 u₂ (A.id1 X)))
        (h1 : A.comp1 (G.map1 (F.map1 (A.id1 X))) u₂ = u₂)
        (h2 : A.comp1 u₂ (A.id1 X) = u₂)
        (hα : cast2 h1 h2 α = A.id2 u₂)
        (hL : A.comp1 (G.map1 (F.map1 (A.id1 X))) u₂ = u₁)
        (hR : A.comp1 u₁ (A.id1 X) = u₁),
        cast2 hL hR (cast2 rfl (congrArg (fun k => A.comp1 k (A.id1 X)) hu.symm) α) = A.id2 u₁ := by
      intro u₁ u₂ hu α h1 h2 hα hL hR
      cases hu
      exact hα
    exact hGen (bilax_onObj_id_eq F G η X) (η.cell (A.id1 X)) _ _ (η.cell_id X) _ _
  onBase_comp := fun {X Y Z} g f => by
    have hGen :
        ∀ {uX uX' : A.Hom1 X (G.obj (F.obj X))} (hX : uX = uX')
          {uY uY' : A.Hom1 Y (G.obj (F.obj Y))} (hY : uY = uY')
          {uZ uZ' : A.Hom1 Z (G.obj (F.obj Z))} (hZ : uZ = uZ')
          (cg : A.Hom2 (A.comp1 (G.map1 (F.map1 g)) uY') (A.comp1 uZ' g))
          (cf : A.Hom2 (A.comp1 (G.map1 (F.map1 f)) uX') (A.comp1 uY' f))
          (cgf : A.Hom2 (A.comp1 (G.map1 (F.map1 (A.comp1 g f))) uX') (A.comp1 uZ' (A.comp1 g f)))
          (hEq : A.vcomp
            (cast2 (A.assoc1 (G.map1 (F.map1 g)) uY' f) (A.assoc1 uZ' g f)
              (A.hcomp cg (A.id2 f)))
            (A.vcomp
              (cast2 (A.assoc1 (G.map1 (F.map1 g)) (G.map1 (F.map1 f)) uX').symm rfl
                (A.hcomp (A.id2 (G.map1 (F.map1 g))) cf))
              (A.hcomp (G.oplaxComp (F.map1 g) (F.map1 f)) (A.id2 uX'))) =
            A.vcomp cgf (A.hcomp (G.map2 (F.laxComp g f)) (A.id2 uX'))),
          A.vcomp
            (cast2 (A.assoc1 (G.map1 (F.map1 g)) uY f) (A.assoc1 uZ g f)
              (A.hcomp (cast2 (congrArg (A.comp1 (G.map1 (F.map1 g))) hY).symm rfl
                (cast2 rfl (congrArg (fun k => A.comp1 k g) hZ.symm) cg)) (A.id2 f)))
            (A.vcomp
              (cast2 (A.assoc1 (G.map1 (F.map1 g)) (G.map1 (F.map1 f)) uX).symm rfl
                (A.hcomp (A.id2 (G.map1 (F.map1 g)))
                  (cast2 (congrArg (A.comp1 (G.map1 (F.map1 f))) hX).symm rfl
                    (cast2 rfl (congrArg (fun k => A.comp1 k f) hY.symm) cf))))
              (A.hcomp (G.oplaxComp (F.map1 g) (F.map1 f)) (A.id2 uX))) =
          A.vcomp
            (cast2 (congrArg (A.comp1 (G.map1 (F.map1 (A.comp1 g f)))) hX).symm rfl
              (cast2 rfl (congrArg (fun k => A.comp1 k (A.comp1 g f)) hZ.symm) cgf))
            (A.hcomp (G.map2 (F.laxComp g f)) (A.id2 uX)) := by
      intro uX uX' hX uY uY' hY uZ uZ' hZ cg cf cgf hEq
      cases hX; cases hY; cases hZ
      exact hEq
    exact hGen (bilax_onObj_id_eq F G η X) (bilax_onObj_id_eq F G η Y)
      (bilax_onObj_id_eq F G η Z) (η.cell g) (η.cell f) (η.cell (A.comp1 g f))
      (η.cell_bilax g f)

private lemma opClivage_ext {A C : Strict2Cat}
    {F : NormalLaxFunctor A C} {G : NormalOplaxFunctor C A}
    {S₁ S₂ : OpClivageAssignment F G}
    (hObj : ∀ {X : A.Obj} {W : C.Obj} (h : C.Hom1 (F.obj X) W), S₁.onObj h = S₂.onObj h)
    (hBase : ∀ {X Y : A.Obj} (f : A.Hom1 X Y),
      cast2 (hObj (F.map1 f)) (congrArg (fun k => A.comp1 k f) (hObj (C.id1 (F.obj Y))))
        (S₁.onBase f) = S₂.onBase f) :
    S₁ = S₂ := by
  cases S₁ with
  | mk o₁ p₁ b₁ bi₁ bc₁ =>
    cases S₂ with
    | mk o₂ p₂ b₂ bi₂ bc₂ =>
      have ho : @o₁ = @o₂ := by
        funext X W h
        exact hObj h
      subst ho
      have hb : @b₁ = @b₂ := by
        funext X Y f
        exact hBase f
      subst hb
      rfl

private lemma bilaxUnitTrans_ext {A C : Strict2Cat}
    {F : NormalLaxFunctor A C} {G : NormalOplaxFunctor C A}
    {η₁ η₂ : BilaxUnitTrans F G}
    (hComp : ∀ X : A.Obj, η₁.comp X = η₂.comp X)
    (hCell : ∀ {X Y : A.Obj} (f : A.Hom1 X Y),
      cast2 (congrArg (A.comp1 (G.map1 (F.map1 f))) (hComp X))
        (congrArg (fun k => A.comp1 k f) (hComp Y)) (η₁.cell f) = η₂.cell f) :
    η₁ = η₂ := by
  cases η₁ with
  | mk c₁ l₁ li₁ lb₁ =>
    cases η₂ with
    | mk c₂ l₂ li₂ lb₂ =>
      have hc : c₁ = c₂ := funext hComp
      subst hc
      have hl : @l₁ = @l₂ := by
        funext X Y f
        exact hCell f
      subst hl
      rfl

private lemma opClivageToBilax_bijective {A C : Strict2Cat}
    (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A) :
    IsBijective (opClivageToBilax F G) := by
  refine ⟨bilaxToOpClivage F G, fun S => ?_, fun η => ?_⟩
  · refine opClivage_ext (fun h => (S.pres_opclivage h).symm) (fun f => ?_)
    dsimp only [bilaxToOpClivage, opClivageToBilax]
    exact cast2_triple_cancel _ _ _ _ _ _ (S.onBase f)
  · refine bilaxUnitTrans_ext (fun X => bilax_onObj_id_eq F G η X) (fun f => ?_)
    dsimp only [opClivageToBilax, bilaxToOpClivage]
    exact cast2_triple_cancel _ _ _ _ _ _ (η.cell f)

theorem OMA.solution : type_of% @OMA.S_mo_211876.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A C F G
    exact ⟨compOplaxLax G F, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · intro A C F
    exact ⟨laxToBilax F, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro A C G
    exact ⟨oplaxToBilax G, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro A C F G
    exact ⟨opClivageToBilax F G, opClivageToBilax_bijective F G⟩
  · refine ⟨compOplaxLax benchOplax benchLax, fun _ => rfl, fun _ _ => rfl, ?_, ?_, rfl, rfl, rfl⟩
    · intro hLax
      rcases hLax (X := ()) (Y := ()) (Z := ()) (1 : Nat) (1 : Nat) with ⟨hEq, _⟩
      have h34 : (3 : Nat) = 4 := hEq
      omega
    · intro hOplax
      rcases hOplax (X := ()) (Y := ()) (Z := ()) (1 : Nat) (1 : Nat) with ⟨hEq, _⟩
      have h35 : (3 : Nat) = 5 := hEq
      omega
