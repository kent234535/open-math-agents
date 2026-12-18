import OMAStatements.S_mo_373097

/-!
# Proof of `mo-373097` (*Lax monoidal fibrant replacement for marked simplicial sets*)

All helper declarations are `private` and reachable from `OMA.solution`.
-/

namespace OMA.S_mo_373097

universe u

/-! ### Part 0: Extensionality and Cartesian product algebra in `MarkedSSet` -/

private lemma ssetHom_ext {X Y : SSet.{u}} {f g : SSetHom X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f with
  | mk af nf =>
    cases g with
    | mk ag ng =>
      have happ : af = ag := funext fun n => funext fun x => h n x
      cases happ
      rfl

private lemma markedHom_ext {X Y : MarkedSSet.{u}} {f g : MarkedHom X Y}
    (h : ∀ n x, f.hom.app n x = g.hom.app n x) : f = g := by
  cases f with
  | mk hf pf =>
    cases g with
    | mk hg pg =>
      have hhom : hf = hg := ssetHom_ext h
      cases hhom
      rfl

private lemma markedComp_assoc {W X Y Z : MarkedSSet.{u}}
    (h : MarkedHom Y Z) (g : MarkedHom X Y) (f : MarkedHom W X) :
    MarkedHom.comp (MarkedHom.comp h g) f = MarkedHom.comp h (MarkedHom.comp g f) :=
  rfl

private lemma markedId_comp {X Y : MarkedSSet.{u}} (f : MarkedHom X Y) :
    MarkedHom.comp (MarkedHom.id Y) f = f :=
  markedHom_ext fun _ _ => rfl

private lemma markedComp_id {X Y : MarkedSSet.{u}} (f : MarkedHom X Y) :
    MarkedHom.comp f (MarkedHom.id X) = f :=
  markedHom_ext fun _ _ => rfl

private lemma markedProd_ext {W X Y : MarkedSSet.{u}}
    {f g : MarkedHom W (markedProd X Y)}
    (h1 : MarkedHom.comp (markedFst X Y) f = MarkedHom.comp (markedFst X Y) g)
    (h2 : MarkedHom.comp (markedSnd X Y) f = MarkedHom.comp (markedSnd X Y) g) :
    f = g := by
  apply markedHom_ext
  intro n w
  have hf1 : (f.hom.app n w).1 = (g.hom.app n w).1 :=
    congrFun (congrArg (fun φ : MarkedHom W X => φ.hom.app n) h1) w
  have hf2 : (f.hom.app n w).2 = (g.hom.app n w).2 :=
    congrFun (congrArg (fun φ : MarkedHom W Y => φ.hom.app n) h2) w
  exact Prod.ext hf1 hf2

private lemma markedTerm_uniq {X : MarkedSSet.{u}}
    (f g : MarkedHom X markedUnit.{u}) : f = g :=
  markedHom_ext fun _ _ => rfl

private lemma terminal_obj_uniq {T : MarkedSSet.{u}}
    (hT : MarkedIso (markedTerm T)) {X : MarkedSSet.{u}} (f g : MarkedHom X T) : f = g := by
  obtain ⟨tInv, htl, _⟩ := hT
  have h1 : MarkedHom.comp (markedTerm T) f = MarkedHom.comp (markedTerm T) g :=
    markedTerm_uniq _ _
  have h2 := congrArg (MarkedHom.comp tInv) h1
  rw [← markedComp_assoc, ← markedComp_assoc, htl, markedId_comp, markedId_comp] at h2
  exact h2

private lemma markedProdMap_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : MarkedSSet.{u}}
    (f₂ : MarkedHom X₂ X₃) (f₁ : MarkedHom X₁ X₂)
    (g₂ : MarkedHom Y₂ Y₃) (g₁ : MarkedHom Y₁ Y₂) :
    MarkedHom.comp (markedProdMap f₂ g₂) (markedProdMap f₁ g₁) =
    markedProdMap (MarkedHom.comp f₂ f₁) (MarkedHom.comp g₂ g₁) :=
  markedHom_ext fun _ _ => rfl

private lemma prodComparison_fst (R : PointedEndofunctor.{u}) (X Y : MarkedSSet.{u}) :
    MarkedHom.comp (markedFst (R.obj X) (R.obj Y)) (prodComparison R X Y) =
    R.map (markedFst X Y) :=
  markedHom_ext fun _ _ => rfl

private lemma prodComparison_snd (R : PointedEndofunctor.{u}) (X Y : MarkedSSet.{u}) :
    MarkedHom.comp (markedSnd (R.obj X) (R.obj Y)) (prodComparison R X Y) =
    R.map (markedSnd X Y) :=
  markedHom_ext fun _ _ => rfl

private lemma iso_cancel_left {X Y Z : MarkedSSet.{u}} {k : MarkedHom Y Z}
    (hk : MarkedIso k) {a b : MarkedHom X Y}
    (h : MarkedHom.comp k a = MarkedHom.comp k b) : a = b := by
  obtain ⟨kInv, hkl, _⟩ := hk
  have h' := congrArg (MarkedHom.comp kInv) h
  rw [← markedComp_assoc, ← markedComp_assoc, hkl, markedId_comp, markedId_comp] at h'
  exact h'

/-! ### Part 1: Adjoint triple `flat ⊣ forgetMarked ⊣ sharp` and product preservation -/

private lemma flat_adj (X : SSet.{u}) (Y : MarkedSSet.{u}) :
    ∃ (toF : MarkedHom (flatObj X) Y → SSetHom X Y.base)
      (invF : SSetHom X Y.base → MarkedHom (flatObj X) Y),
      (∀ f, invF (toF f) = f) ∧ (∀ g, toF (invF g) = g) := by
  refine ⟨fun f => f.hom,
    fun g => ⟨g, fun _ ⟨x, hx⟩ => by
      rw [← hx, g.natural degen0 x]
      exact Y.degen_marked (g.app 0 x)⟩,
    fun f => markedHom_ext fun _ _ => rfl,
    fun g => ssetHom_ext fun _ _ => rfl⟩

private lemma sharp_adj (X : MarkedSSet.{u}) (Y : SSet.{u}) :
    ∃ (toF : MarkedHom X (sharpObj Y) → SSetHom X.base Y)
      (invF : SSetHom X.base Y → MarkedHom X (sharpObj Y)),
      (∀ f, invF (toF f) = f) ∧ (∀ g, toF (invF g) = g) :=
  ⟨fun f => f.hom,
   fun g => ⟨g, fun _ _ => trivial⟩,
   fun _ => markedHom_ext fun _ _ => rfl,
   fun _ => ssetHom_ext fun _ _ => rfl⟩

private lemma flat_pres_prod (X Y : SSet.{u}) :
    MarkedIso (markedPair (flatMap ⟨fun _ p => p.1, fun _ _ => rfl⟩)
      (flatMap ⟨fun _ p => p.2, fun _ _ => rfl⟩) :
        MarkedHom (flatObj (ssetProd X Y)) (markedProd (flatObj X) (flatObj Y))) := by
  let inv : MarkedHom (markedProd (flatObj X) (flatObj Y)) (flatObj (ssetProd X Y)) :=
    { hom := ⟨fun _ p => p, fun _ _ => rfl⟩
      pres_marked := fun p ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ =>
        ⟨(x, y), Prod.ext hx hy⟩ }
  exact ⟨inv, markedHom_ext fun _ _ => rfl, markedHom_ext fun _ _ => rfl⟩

private lemma sharp_pres_prod (X Y : SSet.{u}) :
    MarkedIso (markedPair (sharpMap ⟨fun _ p => p.1, fun _ _ => rfl⟩)
      (sharpMap ⟨fun _ p => p.2, fun _ _ => rfl⟩) :
        MarkedHom (sharpObj (ssetProd X Y)) (markedProd (sharpObj X) (sharpObj Y))) := by
  let inv : MarkedHom (markedProd (sharpObj X) (sharpObj Y)) (sharpObj (ssetProd X Y)) :=
    { hom := ⟨fun _ p => p, fun _ _ => rfl⟩
      pres_marked := fun _ _ => trivial }
  exact ⟨inv, markedHom_ext fun _ _ => rfl, markedHom_ext fun _ _ => rfl⟩

/-! ### Part 2: Rigidity, uniqueness, and composition of lax monoidal replacements -/

private lemma lax_section_of_terminal (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (hT : MarkedIso (markedTerm (R.obj markedUnit.{u}))) (X Y : MarkedSSet.{u}) :
    MarkedHom.comp (prodComparison R X Y) (L.mu X Y) =
    MarkedHom.id (markedProd (R.obj X) (R.obj Y)) := by
  apply markedProd_ext
  · rw [← markedComp_assoc, prodComparison_fst, markedComp_id]
    have hfst : markedFst X Y =
        MarkedHom.comp (markedRightUnitor X) (markedProdMap (MarkedHom.id X) (markedTerm Y)) :=
      markedHom_ext fun _ _ => rfl
    rw [hfst, R.map_comp, markedComp_assoc, L.mu_nat, R.map_id]
    have hterm : R.map (markedTerm Y) = MarkedHom.comp L.eps (markedTerm (R.obj Y)) :=
      terminal_obj_uniq hT _ _
    rw [hterm]
    have hsplit : markedProdMap (MarkedHom.id (R.obj X)) (MarkedHom.comp L.eps (markedTerm (R.obj Y))) =
        MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) L.eps)
          (markedProdMap (MarkedHom.id (R.obj X)) (markedTerm (R.obj Y))) := by
      rw [markedProdMap_comp, markedComp_id]
    rw [hsplit, ← markedComp_assoc, ← markedComp_assoc, markedComp_assoc (R.map (markedRightUnitor X)),
      L.right_unit X]
    exact markedHom_ext fun _ _ => rfl
  · rw [← markedComp_assoc, prodComparison_snd, markedComp_id]
    have hsnd : markedSnd X Y =
        MarkedHom.comp (markedLeftUnitor Y) (markedProdMap (markedTerm X) (MarkedHom.id Y)) :=
      markedHom_ext fun _ _ => rfl
    rw [hsnd, R.map_comp, markedComp_assoc, L.mu_nat, R.map_id]
    have hterm : R.map (markedTerm X) = MarkedHom.comp L.eps (markedTerm (R.obj X)) :=
      terminal_obj_uniq hT _ _
    rw [hterm]
    have hsplit : markedProdMap (MarkedHom.comp L.eps (markedTerm (R.obj X))) (MarkedHom.id (R.obj Y)) =
        MarkedHom.comp (markedProdMap L.eps (MarkedHom.id (R.obj Y)))
          (markedProdMap (markedTerm (R.obj X)) (MarkedHom.id (R.obj Y))) := by
      rw [markedProdMap_comp, markedComp_id]
    rw [hsplit, ← markedComp_assoc, ← markedComp_assoc, markedComp_assoc (R.map (markedLeftUnitor Y)),
      L.left_unit Y]
    exact markedHom_ext fun _ _ => rfl

private lemma lax_unique_of_prod_preserving (R : PointedEndofunctor.{u})
    (hT : MarkedIso (markedTerm (R.obj markedUnit.{u})))
    (hProd : ∀ X Y : MarkedSSet.{u}, MarkedIso (prodComparison R X Y)) :
    ∃ L : LaxMonoidalStruct R,
      ∀ L' : LaxMonoidalStruct R,
        L'.eps = L.eps ∧ ∀ X Y, L'.mu X Y = L.mu X Y := by
  let mu : ∀ X Y : MarkedSSet.{u},
      MarkedHom (markedProd (R.obj X) (R.obj Y)) (R.obj (markedProd X Y)) :=
    fun X Y => Classical.choose (hProd X Y)
  have hmu_l : ∀ X Y, MarkedHom.comp (mu X Y) (prodComparison R X Y) =
      MarkedHom.id (R.obj (markedProd X Y)) :=
    fun X Y => (Classical.choose_spec (hProd X Y)).1
  have hmu_r : ∀ X Y, MarkedHom.comp (prodComparison R X Y) (mu X Y) =
      MarkedHom.id (markedProd (R.obj X) (R.obj Y)) :=
    fun X Y => (Classical.choose_spec (hProd X Y)).2
  have hmu_fst : ∀ X Y, MarkedHom.comp (R.map (markedFst X Y)) (mu X Y) =
      markedFst (R.obj X) (R.obj Y) := by
    intro X Y
    rw [← prodComparison_fst, markedComp_assoc, hmu_r, markedComp_id]
  have hmu_snd : ∀ X Y, MarkedHom.comp (R.map (markedSnd X Y)) (mu X Y) =
      markedSnd (R.obj X) (R.obj Y) := by
    intro X Y
    rw [← prodComparison_snd, markedComp_assoc, hmu_r, markedComp_id]
  let L : LaxMonoidalStruct R :=
    { eps := R.eta markedUnit.{u}
      mu := mu
      mu_nat := fun {X X' Y Y'} f g => by
        apply iso_cancel_left (hProd X' Y')
        apply markedProd_ext
        · calc
            MarkedHom.comp (markedFst (R.obj X') (R.obj Y'))
                (MarkedHom.comp (prodComparison R X' Y')
                  (MarkedHom.comp (R.map (markedProdMap f g)) (mu X Y)))
              = MarkedHom.comp (R.map (MarkedHom.comp (markedFst X' Y') (markedProdMap f g))) (mu X Y) := by
                  rw [← markedComp_assoc, prodComparison_fst, ← markedComp_assoc, ← R.map_comp]
            _ = MarkedHom.comp (R.map f) (MarkedHom.comp (R.map (markedFst X Y)) (mu X Y)) := by
                  have h1 : MarkedHom.comp (markedFst X' Y') (markedProdMap f g) =
                      MarkedHom.comp f (markedFst X Y) := markedHom_ext fun _ _ => rfl
                  rw [h1, R.map_comp, markedComp_assoc]
            _ = MarkedHom.comp (R.map f) (markedFst (R.obj X) (R.obj Y)) := by rw [hmu_fst]
            _ = MarkedHom.comp (markedFst (R.obj X') (R.obj Y'))
                  (markedProdMap (R.map f) (R.map g)) := markedHom_ext fun _ _ => rfl
            _ = MarkedHom.comp (markedFst (R.obj X') (R.obj Y'))
                  (MarkedHom.comp (prodComparison R X' Y')
                    (MarkedHom.comp (mu X' Y') (markedProdMap (R.map f) (R.map g)))) := by
                  rw [← markedComp_assoc (prodComparison R _ _), hmu_r, markedId_comp]
        · calc
            MarkedHom.comp (markedSnd (R.obj X') (R.obj Y'))
                (MarkedHom.comp (prodComparison R X' Y')
                  (MarkedHom.comp (R.map (markedProdMap f g)) (mu X Y)))
              = MarkedHom.comp (R.map (MarkedHom.comp (markedSnd X' Y') (markedProdMap f g))) (mu X Y) := by
                  rw [← markedComp_assoc, prodComparison_snd, ← markedComp_assoc, ← R.map_comp]
            _ = MarkedHom.comp (R.map g) (MarkedHom.comp (R.map (markedSnd X Y)) (mu X Y)) := by
                  have h2 : MarkedHom.comp (markedSnd X' Y') (markedProdMap f g) =
                      MarkedHom.comp g (markedSnd X Y) := markedHom_ext fun _ _ => rfl
                  rw [h2, R.map_comp, markedComp_assoc]
            _ = MarkedHom.comp (R.map g) (markedSnd (R.obj X) (R.obj Y)) := by rw [hmu_snd]
            _ = MarkedHom.comp (markedSnd (R.obj X') (R.obj Y'))
                  (markedProdMap (R.map f) (R.map g)) := markedHom_ext fun _ _ => rfl
            _ = MarkedHom.comp (markedSnd (R.obj X') (R.obj Y'))
                  (MarkedHom.comp (prodComparison R X' Y')
                    (MarkedHom.comp (mu X' Y') (markedProdMap (R.map f) (R.map g)))) := by
                  rw [← markedComp_assoc, ← markedComp_assoc, prodComparison_snd, hmu_snd]
      eps_eta := rfl
      mu_eta := fun X Y => by
        apply iso_cancel_left (hProd X Y)
        apply markedProd_ext
        · calc
            MarkedHom.comp (markedFst (R.obj X) (R.obj Y))
                (MarkedHom.comp (prodComparison R X Y)
                  (MarkedHom.comp (mu X Y) (markedProdMap (R.eta X) (R.eta Y))))
              = MarkedHom.comp (markedFst (R.obj X) (R.obj Y))
                  (markedProdMap (R.eta X) (R.eta Y)) := by
                  rw [← markedComp_assoc (prodComparison R _ _), hmu_r, markedId_comp]
            _ = MarkedHom.comp (R.eta X) (markedFst X Y) := markedHom_ext fun _ _ => rfl
            _ = MarkedHom.comp (R.map (markedFst X Y)) (R.eta (markedProd X Y)) := (R.eta_nat _).symm
            _ = MarkedHom.comp (markedFst (R.obj X) (R.obj Y))
                  (MarkedHom.comp (prodComparison R X Y) (R.eta (markedProd X Y))) := by
                  rw [← markedComp_assoc, prodComparison_fst]
        · calc
            MarkedHom.comp (markedSnd (R.obj X) (R.obj Y))
                (MarkedHom.comp (prodComparison R X Y)
                  (MarkedHom.comp (mu X Y) (markedProdMap (R.eta X) (R.eta Y))))
              = MarkedHom.comp (markedSnd (R.obj X) (R.obj Y))
                  (markedProdMap (R.eta X) (R.eta Y)) := by
                  rw [← markedComp_assoc, ← markedComp_assoc, prodComparison_snd, hmu_snd]
            _ = MarkedHom.comp (R.eta Y) (markedSnd X Y) := markedHom_ext fun _ _ => rfl
            _ = MarkedHom.comp (R.map (markedSnd X Y)) (R.eta (markedProd X Y)) := (R.eta_nat _).symm
            _ = MarkedHom.comp (markedSnd (R.obj X) (R.obj Y))
                  (MarkedHom.comp (prodComparison R X Y) (R.eta (markedProd X Y))) := by
                  rw [← markedComp_assoc, prodComparison_snd]
      assoc := fun X Y Z => by
        apply iso_cancel_left (hProd X (markedProd Y Z))
        apply markedProd_ext
        · have h1 : MarkedHom.comp (markedFst X (markedProd Y Z)) (markedAssoc X Y Z) =
              MarkedHom.comp (markedFst X Y) (markedFst (markedProd X Y) Z) :=
            markedHom_ext fun _ _ => rfl
          have h2 : MarkedHom.comp (markedFst (R.obj (markedProd X Y)) (R.obj Z))
              (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))) =
              MarkedHom.comp (mu X Y) (markedFst (markedProd (R.obj X) (R.obj Y)) (R.obj Z)) :=
            markedHom_ext fun _ _ => rfl
          calc
            MarkedHom.comp (markedFst (R.obj X) (R.obj (markedProd Y Z)))
                (MarkedHom.comp (prodComparison R X (markedProd Y Z))
                  (MarkedHom.comp (R.map (markedAssoc X Y Z))
                    (MarkedHom.comp (mu (markedProd X Y) Z)
                      (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))))))
              = MarkedHom.comp (R.map (MarkedHom.comp (markedFst X (markedProd Y Z)) (markedAssoc X Y Z)))
                  (MarkedHom.comp (mu (markedProd X Y) Z)
                    (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z)))) := by
                  rw [← markedComp_assoc, prodComparison_fst, ← markedComp_assoc, ← R.map_comp]
            _ = MarkedHom.comp (R.map (markedFst X Y))
                  (MarkedHom.comp (MarkedHom.comp (R.map (markedFst (markedProd X Y) Z)) (mu (markedProd X Y) Z))
                    (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z)))) := by
                  rw [h1, R.map_comp, markedComp_assoc, markedComp_assoc]
            _ = MarkedHom.comp (MarkedHom.comp (R.map (markedFst X Y)) (mu X Y))
                  (markedFst (markedProd (R.obj X) (R.obj Y)) (R.obj Z)) := by
                  rw [hmu_fst, h2, ← markedComp_assoc]
            _ = MarkedHom.comp (markedFst (R.obj X) (R.obj Y))
                  (markedFst (markedProd (R.obj X) (R.obj Y)) (R.obj Z)) := by rw [hmu_fst]
            _ = MarkedHom.comp (markedFst (R.obj X) (R.obj (markedProd Y Z)))
                  (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                    (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) := markedHom_ext fun _ _ => rfl
            _ = MarkedHom.comp (markedFst (R.obj X) (R.obj (markedProd Y Z)))
                  (MarkedHom.comp (prodComparison R X (markedProd Y Z))
                    (MarkedHom.comp (mu X (markedProd Y Z))
                      (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                        (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))))) := by
                  rw [← markedComp_assoc (prodComparison R _ _), hmu_r, markedId_comp]
        · apply iso_cancel_left (hProd Y Z)
          apply markedProd_ext
          · have h1 : MarkedHom.comp (markedFst Y Z)
                (MarkedHom.comp (markedSnd X (markedProd Y Z)) (markedAssoc X Y Z)) =
                MarkedHom.comp (markedSnd X Y) (markedFst (markedProd X Y) Z) :=
              markedHom_ext fun _ _ => rfl
            have h2 : MarkedHom.comp (markedFst (R.obj (markedProd X Y)) (R.obj Z))
                (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))) =
                MarkedHom.comp (mu X Y) (markedFst (markedProd (R.obj X) (R.obj Y)) (R.obj Z)) :=
              markedHom_ext fun _ _ => rfl
            have h3 : MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                  (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) =
                MarkedHom.comp (mu Y Z)
                  (MarkedHom.comp (markedSnd (R.obj X) (markedProd (R.obj Y) (R.obj Z)))
                    (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) :=
              markedHom_ext fun _ _ => rfl
            calc
              MarkedHom.comp (markedFst (R.obj Y) (R.obj Z))
                  (MarkedHom.comp (prodComparison R Y Z)
                    (MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                      (MarkedHom.comp (prodComparison R X (markedProd Y Z))
                        (MarkedHom.comp (R.map (markedAssoc X Y Z))
                          (MarkedHom.comp (mu (markedProd X Y) Z)
                            (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))))))))
                = MarkedHom.comp (R.map (MarkedHom.comp (markedFst Y Z)
                      (MarkedHom.comp (markedSnd X (markedProd Y Z)) (markedAssoc X Y Z))))
                    (MarkedHom.comp (mu (markedProd X Y) Z)
                      (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z)))) := by
                    rw [← markedComp_assoc, prodComparison_fst, ← markedComp_assoc (markedSnd _ _),
                      prodComparison_snd, ← markedComp_assoc, ← markedComp_assoc, ← R.map_comp, ← R.map_comp]
                    rfl
              _ = MarkedHom.comp (R.map (markedSnd X Y))
                    (MarkedHom.comp (MarkedHom.comp (R.map (markedFst (markedProd X Y) Z)) (mu (markedProd X Y) Z))
                      (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z)))) := by
                    rw [h1, R.map_comp, markedComp_assoc, markedComp_assoc]
              _ = MarkedHom.comp (MarkedHom.comp (R.map (markedSnd X Y)) (mu X Y))
                    (markedFst (markedProd (R.obj X) (R.obj Y)) (R.obj Z)) := by
                    rw [hmu_fst, h2, ← markedComp_assoc]
              _ = MarkedHom.comp (markedSnd (R.obj X) (R.obj Y))
                    (markedFst (markedProd (R.obj X) (R.obj Y)) (R.obj Z)) := by rw [hmu_snd]
              _ = MarkedHom.comp (markedFst (R.obj Y) (R.obj Z))
                    (MarkedHom.comp (markedSnd (R.obj X) (markedProd (R.obj Y) (R.obj Z)))
                      (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) := markedHom_ext fun _ _ => rfl
              _ = MarkedHom.comp (MarkedHom.comp (R.map (markedFst Y Z)) (mu Y Z))
                    (MarkedHom.comp (markedSnd (R.obj X) (markedProd (R.obj Y) (R.obj Z)))
                      (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) := by rw [hmu_fst]
              _ = MarkedHom.comp (R.map (markedFst Y Z))
                    (MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                      (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                        (markedAssoc (R.obj X) (R.obj Y) (R.obj Z)))) := by rw [markedComp_assoc, ← h3]
              _ = MarkedHom.comp (markedFst (R.obj Y) (R.obj Z))
                    (MarkedHom.comp (prodComparison R Y Z)
                      (MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                        (MarkedHom.comp (prodComparison R X (markedProd Y Z))
                          (MarkedHom.comp (mu X (markedProd Y Z))
                            (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                              (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))))))) := by
                    rw [← markedComp_assoc (markedFst (R.obj Y) (R.obj Z)), prodComparison_fst,
                      ← markedComp_assoc (prodComparison R X (markedProd Y Z)), hmu_r, markedId_comp]
          · have h1 : MarkedHom.comp (MarkedHom.comp (markedSnd Y Z) (markedSnd X (markedProd Y Z)))
                (markedAssoc X Y Z) =
                markedSnd (markedProd X Y) Z :=
              markedHom_ext fun _ _ => rfl
            have h3 : MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                  (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) =
                MarkedHom.comp (mu Y Z)
                  (MarkedHom.comp (markedSnd (R.obj X) (markedProd (R.obj Y) (R.obj Z)))
                    (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) :=
              markedHom_ext fun _ _ => rfl
            calc
              MarkedHom.comp (markedSnd (R.obj Y) (R.obj Z))
                  (MarkedHom.comp (prodComparison R Y Z)
                    (MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                      (MarkedHom.comp (prodComparison R X (markedProd Y Z))
                        (MarkedHom.comp (R.map (markedAssoc X Y Z))
                          (MarkedHom.comp (mu (markedProd X Y) Z)
                            (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))))))))
                = MarkedHom.comp (MarkedHom.comp (R.map (markedSnd (markedProd X Y) Z)) (mu (markedProd X Y) Z))
                    (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))) := by
                    rw [← markedComp_assoc, prodComparison_snd, ← markedComp_assoc (markedSnd _ _),
                      prodComparison_snd, ← markedComp_assoc, ← markedComp_assoc, ← R.map_comp, ← R.map_comp,
                      h1, ← markedComp_assoc]
              _ = MarkedHom.comp (markedSnd (R.obj (markedProd X Y)) (R.obj Z))
                    (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z))) := by rw [hmu_snd]
              _ = MarkedHom.comp (markedSnd (R.obj Y) (R.obj Z))
                    (MarkedHom.comp (markedSnd (R.obj X) (markedProd (R.obj Y) (R.obj Z)))
                      (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) := markedHom_ext fun _ _ => rfl
              _ = MarkedHom.comp (MarkedHom.comp (R.map (markedSnd Y Z)) (mu Y Z))
                    (MarkedHom.comp (markedSnd (R.obj X) (markedProd (R.obj Y) (R.obj Z)))
                      (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) := by rw [hmu_snd]
              _ = MarkedHom.comp (R.map (markedSnd Y Z))
                    (MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                      (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                        (markedAssoc (R.obj X) (R.obj Y) (R.obj Z)))) := by rw [markedComp_assoc, ← h3]
              _ = MarkedHom.comp (markedSnd (R.obj Y) (R.obj Z))
                    (MarkedHom.comp (prodComparison R Y Z)
                      (MarkedHom.comp (markedSnd (R.obj X) (R.obj (markedProd Y Z)))
                        (MarkedHom.comp (prodComparison R X (markedProd Y Z))
                          (MarkedHom.comp (mu X (markedProd Y Z))
                            (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
                              (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))))))) := by
                    rw [← markedComp_assoc (markedSnd (R.obj Y) (R.obj Z)), prodComparison_snd,
                      ← markedComp_assoc (prodComparison R X (markedProd Y Z)), hmu_r, markedId_comp]
      left_unit := fun X => by
        rw [← markedComp_assoc]
        change MarkedHom.comp (MarkedHom.comp (R.map (markedSnd markedUnit.{u} X)) (mu markedUnit.{u} X)) _ = _
        rw [hmu_snd]
        exact markedHom_ext fun _ _ => rfl
      right_unit := fun X => by
        rw [← markedComp_assoc]
        change MarkedHom.comp (MarkedHom.comp (R.map (markedFst X markedUnit.{u})) (mu X markedUnit.{u})) _ = _
        rw [hmu_fst]
        exact markedHom_ext fun _ _ => rfl }
  refine ⟨L, fun L' => ⟨L'.eps_eta, fun X Y => ?_⟩⟩
  have hsec := lax_section_of_terminal R L' hT X Y
  have h1 := congrArg (MarkedHom.comp (mu X Y)) hsec
  rw [← markedComp_assoc, hmu_l, markedId_comp, markedComp_id] at h1
  exact h1

private def compLax {R₂ R₁ : PointedEndofunctor.{u}}
    (L₂ : LaxMonoidalStruct R₂) (L₁ : LaxMonoidalStruct R₁) :
    LaxMonoidalStruct (compPointed R₂ R₁) where
  eps := MarkedHom.comp (R₂.map L₁.eps) L₂.eps
  mu X Y := MarkedHom.comp (R₂.map (L₁.mu X Y)) (L₂.mu (R₁.obj X) (R₁.obj Y))
  mu_nat {X X' Y Y'} f g := by
    change MarkedHom.comp (R₂.map (R₁.map (markedProdMap f g)))
        (MarkedHom.comp (R₂.map (L₁.mu X Y)) (L₂.mu (R₁.obj X) (R₁.obj Y))) =
      MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu X' Y')) (L₂.mu (R₁.obj X') (R₁.obj Y')))
        (markedProdMap (R₂.map (R₁.map f)) (R₂.map (R₁.map g)))
    rw [← markedComp_assoc, ← R₂.map_comp, L₁.mu_nat, R₂.map_comp,
      markedComp_assoc, L₂.mu_nat, ← markedComp_assoc]
  eps_eta := by
    change MarkedHom.comp (R₂.map L₁.eps) L₂.eps =
      MarkedHom.comp (R₂.eta (R₁.obj markedUnit.{u})) (R₁.eta markedUnit.{u})
    rw [L₁.eps_eta, L₂.eps_eta, R₂.eta_nat]
  mu_eta X Y := by
    change MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu X Y)) (L₂.mu (R₁.obj X) (R₁.obj Y)))
        (markedProdMap (MarkedHom.comp (R₂.eta (R₁.obj X)) (R₁.eta X))
          (MarkedHom.comp (R₂.eta (R₁.obj Y)) (R₁.eta Y))) =
      MarkedHom.comp (R₂.eta (R₁.obj (markedProd X Y))) (R₁.eta (markedProd X Y))
    rw [← markedProdMap_comp, markedComp_assoc (R₂.map (L₁.mu X Y)),
      ← markedComp_assoc (L₂.mu (R₁.obj X) (R₁.obj Y)), L₂.mu_eta,
      ← markedComp_assoc, R₂.eta_nat, markedComp_assoc, L₁.mu_eta]
  assoc X Y Z := by
    change MarkedHom.comp (R₂.map (R₁.map (markedAssoc X Y Z)))
        (MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu (markedProd X Y) Z))
            (L₂.mu (R₁.obj (markedProd X Y)) (R₁.obj Z)))
          (markedProdMap (MarkedHom.comp (R₂.map (L₁.mu X Y)) (L₂.mu (R₁.obj X) (R₁.obj Y)))
            (MarkedHom.id (R₂.obj (R₁.obj Z))))) =
      MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu X (markedProd Y Z)))
          (L₂.mu (R₁.obj X) (R₁.obj (markedProd Y Z))))
        (MarkedHom.comp
          (markedProdMap (MarkedHom.id (R₂.obj (R₁.obj X)))
            (MarkedHom.comp (R₂.map (L₁.mu Y Z)) (L₂.mu (R₁.obj Y) (R₁.obj Z))))
          (markedAssoc (R₂.obj (R₁.obj X)) (R₂.obj (R₁.obj Y)) (R₂.obj (R₁.obj Z))))
    have hpmL : markedProdMap (MarkedHom.comp (R₂.map (L₁.mu X Y)) (L₂.mu (R₁.obj X) (R₁.obj Y)))
          (MarkedHom.id (R₂.obj (R₁.obj Z))) =
        MarkedHom.comp (markedProdMap (R₂.map (L₁.mu X Y)) (R₂.map (MarkedHom.id (R₁.obj Z))))
          (markedProdMap (L₂.mu (R₁.obj X) (R₁.obj Y)) (MarkedHom.id (R₂.obj (R₁.obj Z)))) := by
      rw [markedProdMap_comp, R₂.map_id, markedId_comp]
    have hpmR : markedProdMap (MarkedHom.id (R₂.obj (R₁.obj X)))
          (MarkedHom.comp (R₂.map (L₁.mu Y Z)) (L₂.mu (R₁.obj Y) (R₁.obj Z))) =
        MarkedHom.comp (markedProdMap (R₂.map (MarkedHom.id (R₁.obj X))) (R₂.map (L₁.mu Y Z)))
          (markedProdMap (MarkedHom.id (R₂.obj (R₁.obj X))) (L₂.mu (R₁.obj Y) (R₁.obj Z))) := by
      rw [markedProdMap_comp, R₂.map_id, markedId_comp]
    calc
      MarkedHom.comp (R₂.map (R₁.map (markedAssoc X Y Z)))
          (MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu (markedProd X Y) Z))
              (L₂.mu (R₁.obj (markedProd X Y)) (R₁.obj Z)))
            (markedProdMap (MarkedHom.comp (R₂.map (L₁.mu X Y)) (L₂.mu (R₁.obj X) (R₁.obj Y)))
              (MarkedHom.id (R₂.obj (R₁.obj Z)))))
        = MarkedHom.comp (R₂.map (MarkedHom.comp (R₁.map (markedAssoc X Y Z))
              (MarkedHom.comp (L₁.mu (markedProd X Y) Z)
                (markedProdMap (L₁.mu X Y) (MarkedHom.id (R₁.obj Z))))))
            (MarkedHom.comp (L₂.mu (markedProd (R₁.obj X) (R₁.obj Y)) (R₁.obj Z))
              (markedProdMap (L₂.mu (R₁.obj X) (R₁.obj Y)) (MarkedHom.id (R₂.obj (R₁.obj Z))))) := by
            rw [hpmL, markedComp_assoc (R₂.map (L₁.mu (markedProd X Y) Z)),
              ← markedComp_assoc (L₂.mu (R₁.obj (markedProd X Y)) (R₁.obj Z)),
              ← L₂.mu_nat, R₂.map_comp, R₂.map_comp]
            rfl
      _ = MarkedHom.comp (R₂.map (L₁.mu X (markedProd Y Z)))
            (MarkedHom.comp (R₂.map (markedProdMap (MarkedHom.id (R₁.obj X)) (L₁.mu Y Z)))
              (MarkedHom.comp (R₂.map (markedAssoc (R₁.obj X) (R₁.obj Y) (R₁.obj Z)))
                (MarkedHom.comp (L₂.mu (markedProd (R₁.obj X) (R₁.obj Y)) (R₁.obj Z))
                  (markedProdMap (L₂.mu (R₁.obj X) (R₁.obj Y)) (MarkedHom.id (R₂.obj (R₁.obj Z))))))) := by
            rw [L₁.assoc X Y Z, R₂.map_comp, R₂.map_comp]
            rfl
      _ = MarkedHom.comp (R₂.map (L₁.mu X (markedProd Y Z)))
            (MarkedHom.comp (MarkedHom.comp (R₂.map (markedProdMap (MarkedHom.id (R₁.obj X)) (L₁.mu Y Z)))
                (L₂.mu (R₁.obj X) (markedProd (R₁.obj Y) (R₁.obj Z))))
              (MarkedHom.comp (markedProdMap (MarkedHom.id (R₂.obj (R₁.obj X))) (L₂.mu (R₁.obj Y) (R₁.obj Z)))
                (markedAssoc (R₂.obj (R₁.obj X)) (R₂.obj (R₁.obj Y)) (R₂.obj (R₁.obj Z))))) := by
            rw [L₂.assoc (R₁.obj X) (R₁.obj Y) (R₁.obj Z)]
            rfl
      _ = MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu X (markedProd Y Z)))
              (L₂.mu (R₁.obj X) (R₁.obj (markedProd Y Z))))
            (MarkedHom.comp
              (markedProdMap (MarkedHom.id (R₂.obj (R₁.obj X)))
                (MarkedHom.comp (R₂.map (L₁.mu Y Z)) (L₂.mu (R₁.obj Y) (R₁.obj Z))))
              (markedAssoc (R₂.obj (R₁.obj X)) (R₂.obj (R₁.obj Y)) (R₂.obj (R₁.obj Z)))) := by
            rw [L₂.mu_nat, hpmR]
            rfl
  left_unit X := by
    change MarkedHom.comp (R₂.map (R₁.map (markedLeftUnitor X)))
        (MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu markedUnit.{u} X))
            (L₂.mu (R₁.obj markedUnit.{u}) (R₁.obj X)))
          (markedProdMap (MarkedHom.comp (R₂.map L₁.eps) L₂.eps)
            (MarkedHom.id (R₂.obj (R₁.obj X))))) =
      markedLeftUnitor (R₂.obj (R₁.obj X))
    have hidX : MarkedHom.id (R₂.obj (R₁.obj X)) =
        MarkedHom.comp (R₂.map (MarkedHom.id (R₁.obj X))) (MarkedHom.id (R₂.obj (R₁.obj X))) := by
      rw [R₂.map_id, markedId_comp]
    rw [hidX, ← markedProdMap_comp,
      markedComp_assoc (R₂.map (L₁.mu markedUnit.{u} X)),
      ← markedComp_assoc (L₂.mu (R₁.obj markedUnit.{u}) (R₁.obj X)),
      ← L₂.mu_nat,
      ← markedComp_assoc (R₂.map (L₁.mu markedUnit.{u} X)),
      ← markedComp_assoc (R₂.map (L₁.mu markedUnit.{u} X)),
      ← R₂.map_comp,
      ← markedComp_assoc (R₂.map (R₁.map (markedLeftUnitor X))),
      ← markedComp_assoc (R₂.map (R₁.map (markedLeftUnitor X))),
      ← R₂.map_comp,
      L₁.left_unit X,
      markedComp_assoc, L₂.left_unit (R₁.obj X)]
  right_unit X := by
    change MarkedHom.comp (R₂.map (R₁.map (markedRightUnitor X)))
        (MarkedHom.comp (MarkedHom.comp (R₂.map (L₁.mu X markedUnit.{u}))
            (L₂.mu (R₁.obj X) (R₁.obj markedUnit.{u})))
          (markedProdMap (MarkedHom.id (R₂.obj (R₁.obj X)))
            (MarkedHom.comp (R₂.map L₁.eps) L₂.eps))) =
      markedRightUnitor (R₂.obj (R₁.obj X))
    have hidX : MarkedHom.id (R₂.obj (R₁.obj X)) =
        MarkedHom.comp (R₂.map (MarkedHom.id (R₁.obj X))) (MarkedHom.id (R₂.obj (R₁.obj X))) := by
      rw [R₂.map_id, markedId_comp]
    rw [hidX, ← markedProdMap_comp,
      markedComp_assoc (R₂.map (L₁.mu X markedUnit.{u})),
      ← markedComp_assoc (L₂.mu (R₁.obj X) (R₁.obj markedUnit.{u})),
      ← L₂.mu_nat,
      ← markedComp_assoc (R₂.map (L₁.mu X markedUnit.{u})),
      ← markedComp_assoc (R₂.map (L₁.mu X markedUnit.{u})),
      ← R₂.map_comp,
      ← markedComp_assoc (R₂.map (R₁.map (markedRightUnitor X))),
      ← markedComp_assoc (R₂.map (R₁.map (markedRightUnitor X))),
      ← R₂.map_comp,
      L₁.right_unit X,
      markedComp_assoc, L₂.right_unit (R₁.obj X)]

/-! ### Part 3: Homotopical equivalence and monoid lifting -/

private lemma lax_mu_weak_equiv (H : HomotopicalData.{u}) (R : PointedEndofunctor.{u})
    (L : LaxMonoidalStruct R) (hF : IsFibrantReplacement H R) :
    (∀ X Y : MarkedSSet.{u}, H.W (L.mu X Y)) ∧
    (MarkedIso (markedTerm (R.obj markedUnit.{u})) →
      ∀ X Y : MarkedSSet.{u}, H.W (prodComparison R X Y)) := by
  have hmu : ∀ X Y : MarkedSSet.{u}, H.W (L.mu X Y) := fun X Y =>
    H.w_two_of_three_left (H.w_prod (hF.2 X) (hF.2 Y))
      (by rw [L.mu_eta X Y]; exact hF.2 (markedProd X Y))
  refine ⟨hmu, fun hT X Y => ?_⟩
  exact H.w_two_of_three_left (hmu X Y)
    (by rw [lax_section_of_terminal R L hT X Y]; exact H.w_id _)

private def liftMonoid (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (M : MarkedMonoid.{u}) : MarkedMonoid.{u} where
  carrier := R.obj M.carrier
  mul := MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier)
  one := MarkedHom.comp (R.map M.one) L.eps
  mul_assoc := by
    have hpmL : markedProdMap (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier))
          (MarkedHom.id (R.obj M.carrier)) =
        MarkedHom.comp (markedProdMap (R.map M.mul) (R.map (MarkedHom.id M.carrier)))
          (markedProdMap (L.mu M.carrier M.carrier) (MarkedHom.id (R.obj M.carrier))) := by
      rw [markedProdMap_comp, R.map_id, markedId_comp]
    have hpmR : markedProdMap (MarkedHom.id (R.obj M.carrier))
          (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier)) =
        MarkedHom.comp (markedProdMap (R.map (MarkedHom.id M.carrier)) (R.map M.mul))
          (markedProdMap (MarkedHom.id (R.obj M.carrier)) (L.mu M.carrier M.carrier)) := by
      rw [markedProdMap_comp, R.map_id, markedId_comp]
    calc
      MarkedHom.comp (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier))
          (markedProdMap (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier))
            (MarkedHom.id (R.obj M.carrier)))
        = MarkedHom.comp (R.map (MarkedHom.comp M.mul (markedProdMap M.mul (MarkedHom.id M.carrier))))
            (MarkedHom.comp (L.mu (markedProd M.carrier M.carrier) M.carrier)
              (markedProdMap (L.mu M.carrier M.carrier) (MarkedHom.id (R.obj M.carrier)))) := by
            rw [hpmL, markedComp_assoc (R.map M.mul),
              ← markedComp_assoc (L.mu M.carrier M.carrier), ← L.mu_nat, R.map_comp]
            rfl
      _ = MarkedHom.comp (R.map M.mul)
            (MarkedHom.comp (R.map (markedProdMap (MarkedHom.id M.carrier) M.mul))
              (MarkedHom.comp (R.map (markedAssoc M.carrier M.carrier M.carrier))
                (MarkedHom.comp (L.mu (markedProd M.carrier M.carrier) M.carrier)
                  (markedProdMap (L.mu M.carrier M.carrier) (MarkedHom.id (R.obj M.carrier)))))) := by
            rw [M.mul_assoc, R.map_comp, R.map_comp]
            rfl
      _ = MarkedHom.comp (R.map M.mul)
            (MarkedHom.comp (MarkedHom.comp (R.map (markedProdMap (MarkedHom.id M.carrier) M.mul))
                (L.mu M.carrier (markedProd M.carrier M.carrier)))
              (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj M.carrier)) (L.mu M.carrier M.carrier))
                (markedAssoc (R.obj M.carrier) (R.obj M.carrier) (R.obj M.carrier)))) := by
            rw [L.assoc M.carrier M.carrier M.carrier]
            rfl
      _ = MarkedHom.comp (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier))
            (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj M.carrier))
                (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier)))
              (markedAssoc (R.obj M.carrier) (R.obj M.carrier) (R.obj M.carrier))) := by
            rw [L.mu_nat, hpmR]
            rfl
  one_mul := by
    have hid : MarkedHom.id (R.obj M.carrier) =
        MarkedHom.comp (R.map (MarkedHom.id M.carrier)) (MarkedHom.id (R.obj M.carrier)) := by
      rw [R.map_id, markedId_comp]
    rw [hid, ← markedProdMap_comp,
      markedComp_assoc (R.map M.mul),
      ← markedComp_assoc (L.mu M.carrier M.carrier),
      ← L.mu_nat,
      ← markedComp_assoc (R.map M.mul),
      ← markedComp_assoc (R.map M.mul),
      ← R.map_comp,
      M.one_mul,
      markedComp_assoc, L.left_unit M.carrier]
  mul_one := by
    have hid : MarkedHom.id (R.obj M.carrier) =
        MarkedHom.comp (R.map (MarkedHom.id M.carrier)) (MarkedHom.id (R.obj M.carrier)) := by
      rw [R.map_id, markedId_comp]
    rw [hid, ← markedProdMap_comp,
      markedComp_assoc (R.map M.mul),
      ← markedComp_assoc (L.mu M.carrier M.carrier),
      ← L.mu_nat,
      ← markedComp_assoc (R.map M.mul),
      ← markedComp_assoc (R.map M.mul),
      ← R.map_comp,
      M.mul_one,
      markedComp_assoc, L.right_unit M.carrier]

private lemma eta_monoid_hom (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R)
    (M : MarkedMonoid.{u}) :
    IsMarkedMonoidHom (M := M) (N := liftMonoid R L M) (R.eta M.carrier) := by
  constructor
  · change MarkedHom.comp (R.eta M.carrier) M.mul =
      MarkedHom.comp (MarkedHom.comp (R.map M.mul) (L.mu M.carrier M.carrier))
        (markedProdMap (R.eta M.carrier) (R.eta M.carrier))
    rw [markedComp_assoc, L.mu_eta, R.eta_nat]
  · change MarkedHom.comp (R.eta M.carrier) M.one =
      MarkedHom.comp (R.map M.one) L.eps
    rw [L.eps_eta, R.eta_nat]

/-! ### Part 4: Concrete realization (`sharpReplacement`) and obstruction (`doublePointed`) -/

private def sharpLax : LaxMonoidalStruct sharpReplacement.{u} where
  eps := ⟨⟨fun _ u => u, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  mu _ _ := ⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  mu_nat _ _ := markedHom_ext fun _ _ => rfl
  eps_eta := markedHom_ext fun _ _ => rfl
  mu_eta _ _ := markedHom_ext fun _ _ => rfl
  assoc _ _ _ := markedHom_ext fun _ _ => rfl
  left_unit _ := markedHom_ext fun _ _ => rfl
  right_unit _ := markedHom_ext fun _ _ => rfl

private lemma doublePointed_not_prod_iso :
    ¬ MarkedIso (prodComparison doublePointed.{u} markedUnit.{u} markedUnit.{u}) := by
  rintro ⟨g, _, hgr⟩
  let q : (markedProd (doublePointed.{u}.obj markedUnit.{u})
      (doublePointed.{u}.obj markedUnit.{u})).base.obj 0 :=
    ((PUnit.unit, ULift.up false), (PUnit.unit, ULift.up true))
  have hq : (prodComparison doublePointed.{u} markedUnit.{u} markedUnit.{u}).hom.app 0
      (g.hom.app 0 q) = q :=
    congrFun (congrArg (fun φ => φ.hom.app 0) hgr) q
  have h1 : (g.hom.app 0 q).2 = ULift.up false := congrArg (fun p => p.1.2) hq
  have h2 : (g.hom.app 0 q).2 = ULift.up true := congrArg (fun p => p.2.2) hq
  have hft : false = true := congrArg ULift.down (h1.symm.trans h2)
  exact Bool.noConfusion hft

end OMA.S_mo_373097

open OMA.S_mo_373097 in
theorem OMA.solution : type_of% @OMA.S_mo_373097.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨flat_adj, sharp_adj, flat_pres_prod, sharp_pres_prod⟩
  · exact ⟨lax_section_of_terminal, lax_unique_of_prod_preserving,
      fun _ _ L₂ L₁ => ⟨compLax L₂ L₁⟩⟩
  · refine ⟨lax_mu_weak_equiv, fun R L M => ?_⟩
    exact ⟨liftMonoid R L M, rfl, rfl, eta_monoid_hom R L M⟩
  · refine ⟨⟨sharpLax, fun _ _ => ⟨⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => ⟨trivial, trivial⟩⟩,
        markedHom_ext fun _ _ => rfl, markedHom_ext fun _ _ => rfl⟩,
      fun _ _ => trivial,
      fun _ => ⟨⟨⟨fun _ x => x, fun _ _ => rfl⟩, fun _ _ => trivial⟩,
        markedHom_ext fun _ _ => rfl, markedHom_ext fun _ _ => rfl⟩⟩,
      doublePointed_not_prod_iso⟩
