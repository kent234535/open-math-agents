import OMAStatements.S_mo_302678

/-!
# Proof of mo-302678: Ambidextrous Yoneda structures, extensions along adjoints, and mates

All three parts are proved purely constructively (zero `Classical.choice`):
1. Given an adjunction `f ⊣ u` in `K`, the unit and counit yield explicit natural bijections
   exhibiting `u ; y` as the left extension of `y` along `f` and `f ; y'` as the right
   extension of `y'` along `u`.
2. By uniqueness of left and right extensions up to 2-isomorphism, `eL ≅ y_B ; P(f)` and
   `eR ≅ f ; y♯_B`. Applying `mate` and `mate_postcomp` + `mate_y` gives
   `mate eL ≅ mate (y_B ; P(f)) = f ; y♯_B ≅ eR`.
3. The strict 2-category of `Type 0` preorders with downset/upset presheaves `P`/`P♯` and
   the non-identity Galois connection `const false ⊣ const true` on `Bool` witnesses
   non-degeneracy.
-/

open OMA.S_mo_302678

universe u v w

private theorem eqToTwoCell_rfl (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    (f : K.Hom A B) : eqToTwoCell K (rfl : f = f) = K.id2 f := rfl

private theorem eqToTwoCell_trans (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {f g h : K.Hom A B} (p : f = g) (q : g = h) :
    K.vcomp (eqToTwoCell K p) (eqToTwoCell K q) = eqToTwoCell K (p.trans q) := by
  cases p
  cases q
  exact K.id2_vcomp (K.id2 f)

private theorem eqToTwoCell_symm_left (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {f g : K.Hom A B} (p : f = g) :
    K.vcomp (eqToTwoCell K p.symm) (eqToTwoCell K p) = K.id2 g := by
  cases p
  exact K.id2_vcomp (K.id2 f)

private theorem eqToTwoCell_symm_right (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {f g : K.Hom A B} (p : f = g) :
    K.vcomp (eqToTwoCell K p) (eqToTwoCell K p.symm) = K.id2 f := by
  cases p
  exact K.id2_vcomp (K.id2 f)

private theorem whiskerL_eqToTwoCell (K : Strict2Cat.{u, v, w}) {A B C : K.Obj}
    (f : K.Hom A B) {g₁ g₂ : K.Hom B C} (p : g₁ = g₂) :
    K.whiskerL f (eqToTwoCell K p) = eqToTwoCell K (congrArg (K.comp1 f) p) := by
  cases p
  exact K.whiskerL_id2 f g₁

private theorem whiskerR_eqToTwoCell (K : Strict2Cat.{u, v, w}) {A B C : K.Obj}
    {f₁ f₂ : K.Hom A B} (p : f₁ = f₂) (g : K.Hom B C) :
    K.whiskerR (eqToTwoCell K p) g = eqToTwoCell K (congrArg (fun t => K.comp1 t g) p) := by
  cases p
  exact K.whiskerR_id2 f₁ g

private theorem eqToTwoCell_eq_of_eq (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {f g : K.Hom A B} (p q : f = g) : eqToTwoCell K p = eqToTwoCell K q := rfl

private theorem whiskerL_id1_eq (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {g₁ g₂ : K.Hom A B} (α : K.TwoCell g₁ g₂) :
    K.vcomp (K.whiskerL (K.id1 A) α) (eqToTwoCell K (K.id1_comp1 g₂)) =
      K.vcomp (eqToTwoCell K (K.id1_comp1 g₁)) α :=
  K.whiskerL_id1 α

private theorem whiskerR_id1_eq (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {f₁ f₂ : K.Hom A B} (α : K.TwoCell f₁ f₂) :
    K.vcomp (K.whiskerR α (K.id1 B)) (eqToTwoCell K (K.comp1_id1 f₂)) =
      K.vcomp (eqToTwoCell K (K.comp1_id1 f₁)) α :=
  K.whiskerR_id1 α

private theorem whiskerL_comp1_eq (K : Strict2Cat.{u, v, w}) {A B C D : K.Obj}
    (f : K.Hom A B) (g : K.Hom B C) {h₁ h₂ : K.Hom C D} (α : K.TwoCell h₁ h₂) :
    K.vcomp (K.whiskerL (K.comp1 f g) α) (eqToTwoCell K (K.assoc1 f g h₂)) =
      K.vcomp (eqToTwoCell K (K.assoc1 f g h₁)) (K.whiskerL f (K.whiskerL g α)) :=
  K.whiskerL_comp1 f g α

private theorem whiskerR_comp1_eq (K : Strict2Cat.{u, v, w}) {A B C D : K.Obj}
    {f₁ f₂ : K.Hom A B} (α : K.TwoCell f₁ f₂) (g : K.Hom B C) (h : K.Hom C D) :
    K.vcomp (K.whiskerR α (K.comp1 g h)) (eqToTwoCell K (K.assoc1 f₂ g h).symm) =
      K.vcomp (eqToTwoCell K (K.assoc1 f₁ g h).symm) (K.whiskerR (K.whiskerR α g) h) :=
  K.whiskerR_comp1 α g h

private theorem whiskerL_whiskerR_eq (K : Strict2Cat.{u, v, w}) {A B C D : K.Obj}
    (f : K.Hom A B) {g₁ g₂ : K.Hom B C} (α : K.TwoCell g₁ g₂) (h : K.Hom C D) :
    K.vcomp (K.whiskerL f (K.whiskerR α h)) (eqToTwoCell K (K.assoc1 f g₂ h).symm) =
      K.vcomp (eqToTwoCell K (K.assoc1 f g₁ h).symm) (K.whiskerR (K.whiskerL f α) h) :=
  K.whiskerL_whiskerR f α h

private def adjLeftExt (K : Strict2Cat.{u, v, w}) {A B X : K.Obj}
    (adj : Adjunction K A B) (y : K.Hom A X) :
    IsLeftExt K y adj.f (K.comp1 adj.u y) where
  equiv := fun k =>
    { toFun := fun α =>
        K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
          (K.vcomp (K.whiskerR adj.unit y)
            (K.vcomp (eqToTwoCell K (K.assoc1 adj.f adj.u y)) (K.whiskerL adj.f α)))
      invFun := fun β =>
        K.vcomp (K.whiskerL adj.u β)
          (K.vcomp (eqToTwoCell K (K.assoc1 adj.u adj.f k).symm)
            (K.vcomp (K.whiskerR adj.counit k) (eqToTwoCell K (K.id1_comp1 k))))
      left_inv := fun α => by
        let f := adj.f
        let u := adj.u
        have hstep1 :
            K.whiskerL u
              (K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
                (K.vcomp (K.whiskerR adj.unit y)
                  (K.vcomp (eqToTwoCell K (K.assoc1 f u y)) (K.whiskerL f α)))) =
            K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.id1_comp1 y).symm))
              (K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                  (K.whiskerL u (K.whiskerL f α)))) := by
          rw [K.whiskerL_vcomp, K.whiskerL_vcomp, K.whiskerL_vcomp,
            whiskerL_eqToTwoCell, whiskerL_eqToTwoCell]
        have hstep2 :
            K.vcomp (K.whiskerL u (K.whiskerL f α)) (eqToTwoCell K (K.assoc1 u f k).symm) =
            K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
              (K.whiskerL (K.comp1 u f) α) := by
          have h := whiskerL_comp1_eq K u f α
          calc
            K.vcomp (K.whiskerL u (K.whiskerL f α)) (eqToTwoCell K (K.assoc1 u f k).symm)
                = K.vcomp (K.id2 _) (K.vcomp (K.whiskerL u (K.whiskerL f α))
                    (eqToTwoCell K (K.assoc1 u f k).symm)) := (K.id2_vcomp _).symm
            _ = K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                  (eqToTwoCell K (K.assoc1 u f (K.comp1 u y))))
                  (K.vcomp (K.whiskerL u (K.whiskerL f α))
                    (eqToTwoCell K (K.assoc1 u f k).symm)) := by
                  rw [eqToTwoCell_symm_left]
            _ = K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                  (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)))
                    (K.whiskerL u (K.whiskerL f α)))
                    (eqToTwoCell K (K.assoc1 u f k).symm)) := by
                  rw [K.vassoc, K.vassoc]
            _ = K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                  (K.vcomp (K.vcomp (K.whiskerL (K.comp1 u f) α)
                    (eqToTwoCell K (K.assoc1 u f k)))
                    (eqToTwoCell K (K.assoc1 u f k).symm)) := by
                  rw [← h]
            _ = K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                  (K.whiskerL (K.comp1 u f) α) := by
                  rw [K.vassoc, eqToTwoCell_symm_right, K.vcomp_id2]
        have hstep3 :
            K.vcomp (K.whiskerL (K.comp1 u f) α)
              (K.vcomp (K.whiskerR adj.counit k) (eqToTwoCell K (K.id1_comp1 k))) =
            K.vcomp (K.whiskerR adj.counit (K.comp1 u y))
              (K.vcomp (eqToTwoCell K (K.id1_comp1 (K.comp1 u y))) α) := by
          rw [← K.vassoc, ← K.interchange adj.counit α, K.vassoc, whiskerL_id1_eq K]
        have hstep4 :
            K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
              (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                (K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                  (K.whiskerR adj.counit (K.comp1 u y)))) =
            K.vcomp (eqToTwoCell K (K.assoc1 u (K.id1 A) y).symm)
              (K.vcomp (K.whiskerR (K.vcomp (K.whiskerL u adj.unit)
                (K.vcomp (eqToTwoCell K (K.assoc1 u f u).symm) (K.whiskerR adj.counit u))) y)
                (eqToTwoCell K (K.assoc1 (K.id1 B) u y))) := by
          have h1 := whiskerL_whiskerR_eq K u adj.unit y
          have h2 := whiskerR_comp1_eq K adj.counit u y
          have hmid :
              K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm) =
              K.vcomp (eqToTwoCell K (K.assoc1 u (K.comp1 f u) y).symm)
                (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 u f u).symm) y)
                  (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))) := by
            rw [whiskerR_eqToTwoCell, eqToTwoCell_trans, eqToTwoCell_trans, eqToTwoCell_trans]
          calc
            K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                  (K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                    (K.whiskerR adj.counit (K.comp1 u y))))
                = K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                    (K.vcomp (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                      (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm))
                      (K.whiskerR adj.counit (K.comp1 u y))) := by rw [K.vassoc]
            _ = K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                  (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 u (K.comp1 f u) y).symm)
                    (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 u f u).symm) y)
                      (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))))
                    (K.whiskerR adj.counit (K.comp1 u y))) := by rw [hmid]
            _ = K.vcomp (K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                  (eqToTwoCell K (K.assoc1 u (K.comp1 f u) y).symm))
                  (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 u f u).symm) y)
                    (K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))
                      (K.whiskerR adj.counit (K.comp1 u y)))) := by
                  simp only [K.vassoc]
            _ = K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 u (K.id1 A) y).symm)
                  (K.whiskerR (K.whiskerL u adj.unit) y))
                  (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 u f u).symm) y)
                    (K.vcomp (K.whiskerR (K.whiskerR adj.counit u) y)
                      (eqToTwoCell K (K.assoc1 (K.id1 B) u y)))) := by
                  rw [h1]
                  have h2' :
                      K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))
                        (K.whiskerR adj.counit (K.comp1 u y)) =
                      K.vcomp (K.whiskerR (K.whiskerR adj.counit u) y)
                        (eqToTwoCell K (K.assoc1 (K.id1 B) u y)) := by
                    calc
                      K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))
                          (K.whiskerR adj.counit (K.comp1 u y))
                          = K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))
                              (K.vcomp (K.whiskerR adj.counit (K.comp1 u y))
                                (K.vcomp (eqToTwoCell K (K.assoc1 (K.id1 B) u y).symm)
                                  (eqToTwoCell K (K.assoc1 (K.id1 B) u y)))) := by
                                rw [eqToTwoCell_symm_left, K.vcomp_id2]
                      _ = K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))
                            (K.vcomp (K.vcomp (K.whiskerR adj.counit (K.comp1 u y))
                              (eqToTwoCell K (K.assoc1 (K.id1 B) u y).symm))
                              (eqToTwoCell K (K.assoc1 (K.id1 B) u y))) := by
                            rw [K.vassoc]
                      _ = K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y))
                            (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 u f) u y).symm)
                              (K.whiskerR (K.whiskerR adj.counit u) y))
                              (eqToTwoCell K (K.assoc1 (K.id1 B) u y))) := by
                            rw [h2]
                      _ = K.vcomp (K.whiskerR (K.whiskerR adj.counit u) y)
                            (eqToTwoCell K (K.assoc1 (K.id1 B) u y)) := by
                            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_right, K.id2_vcomp]
                  rw [h2']
            _ = K.vcomp (eqToTwoCell K (K.assoc1 u (K.id1 A) y).symm)
                  (K.vcomp (K.whiskerR (K.vcomp (K.whiskerL u adj.unit)
                    (K.vcomp (eqToTwoCell K (K.assoc1 u f u).symm) (K.whiskerR adj.counit u))) y)
                    (eqToTwoCell K (K.assoc1 (K.id1 B) u y))) := by
                  rw [K.whiskerR_vcomp, K.whiskerR_vcomp]
                  simp only [K.vassoc]
        dsimp only
        rw [hstep1]
        calc
          K.vcomp
              (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.id1_comp1 y).symm))
                (K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                  (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                    (K.whiskerL u (K.whiskerL f α)))))
              (K.vcomp (eqToTwoCell K (K.assoc1 u f k).symm)
                (K.vcomp (K.whiskerR adj.counit k) (eqToTwoCell K (K.id1_comp1 k))))
              = K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.id1_comp1 y).symm))
                  (K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                    (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                      (K.vcomp (K.vcomp (K.whiskerL u (K.whiskerL f α))
                        (eqToTwoCell K (K.assoc1 u f k).symm))
                        (K.vcomp (K.whiskerR adj.counit k) (eqToTwoCell K (K.id1_comp1 k)))))) := by
                  simp only [K.vassoc]
          _ = K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.id1_comp1 y).symm))
                (K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                  (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                    (K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                      (K.vcomp (K.whiskerL (K.comp1 u f) α)
                        (K.vcomp (K.whiskerR adj.counit k) (eqToTwoCell K (K.id1_comp1 k))))))) := by
                  rw [hstep2]
                  simp only [K.vassoc]
          _ = K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.id1_comp1 y).symm))
                (K.vcomp (K.vcomp (K.whiskerL u (K.whiskerR adj.unit y))
                  (K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.assoc1 f u y)))
                    (K.vcomp (eqToTwoCell K (K.assoc1 u f (K.comp1 u y)).symm)
                      (K.whiskerR adj.counit (K.comp1 u y)))))
                  (K.vcomp (eqToTwoCell K (K.id1_comp1 (K.comp1 u y))) α)) := by
                  rw [hstep3]
                  simp only [K.vassoc]
          _ = K.vcomp (eqToTwoCell K (congrArg (K.comp1 u) (K.id1_comp1 y).symm))
                (K.vcomp (eqToTwoCell K (K.assoc1 u (K.id1 A) y).symm)
                  (K.vcomp (K.whiskerR (K.vcomp (eqToTwoCell K (K.comp1_id1 u))
                    (eqToTwoCell K (K.id1_comp1 u).symm)) y)
                    (K.vcomp (eqToTwoCell K (K.assoc1 (K.id1 B) u y))
                      (K.vcomp (eqToTwoCell K (K.id1_comp1 (K.comp1 u y))) α)))) := by
                  rw [hstep4, adj.triR]
                  simp only [K.vassoc]
          _ = α := by
                  rw [K.whiskerR_vcomp, whiskerR_eqToTwoCell, whiskerR_eqToTwoCell]
                  simp only [← K.vassoc, eqToTwoCell_trans]
                  exact K.id2_vcomp α
      right_inv := fun β => by
        let f := adj.f
        let u := adj.u
        have hstep1 :
            K.whiskerL f
              (K.vcomp (K.whiskerL u β)
                (K.vcomp (eqToTwoCell K (K.assoc1 u f k).symm)
                  (K.vcomp (K.whiskerR adj.counit k) (eqToTwoCell K (K.id1_comp1 k))))) =
            K.vcomp (K.whiskerL f (K.whiskerL u β))
              (K.vcomp (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm))
                (K.vcomp (K.whiskerL f (K.whiskerR adj.counit k))
                  (eqToTwoCell K (congrArg (K.comp1 f) (K.id1_comp1 k))))) := by
          rw [K.whiskerL_vcomp, K.whiskerL_vcomp, K.whiskerL_vcomp,
            whiskerL_eqToTwoCell, whiskerL_eqToTwoCell]
        have hstep2 :
            K.vcomp (eqToTwoCell K (K.assoc1 f u y)) (K.whiskerL f (K.whiskerL u β)) =
            K.vcomp (K.whiskerL (K.comp1 f u) β) (eqToTwoCell K (K.assoc1 f u (K.comp1 f k))) :=
          (whiskerL_comp1_eq K f u β).symm
        have hstep3 :
            K.vcomp (K.whiskerR adj.unit y) (K.whiskerL (K.comp1 f u) β) =
            K.vcomp (K.whiskerL (K.id1 A) β) (K.whiskerR adj.unit (K.comp1 f k)) :=
          K.interchange adj.unit β
        have hstep4 :
            K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm) (K.whiskerL (K.id1 A) β) =
            K.vcomp β (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)).symm) := by
          have h := whiskerL_id1_eq K β
          calc
            K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm) (K.whiskerL (K.id1 A) β)
                = K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
                    (K.vcomp (K.whiskerL (K.id1 A) β)
                      (K.vcomp (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)))
                        (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)).symm))) := by
                      rw [eqToTwoCell_symm_right, K.vcomp_id2]
            _ = K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
                  (K.vcomp (K.vcomp (K.whiskerL (K.id1 A) β)
                    (eqToTwoCell K (K.id1_comp1 (K.comp1 f k))))
                    (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)).symm)) := by rw [K.vassoc]
            _ = K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
                  (K.vcomp (K.vcomp (eqToTwoCell K (K.id1_comp1 y)) β)
                    (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)).symm)) := by rw [h]
            _ = K.vcomp β (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)).symm) := by
                  rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_left, K.id2_vcomp]
        have hstep5 :
            K.vcomp (K.whiskerR adj.unit (K.comp1 f k))
              (K.vcomp (eqToTwoCell K (K.assoc1 f u (K.comp1 f k)))
                (K.vcomp (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm))
                  (K.whiskerL f (K.whiskerR adj.counit k)))) =
            K.vcomp (eqToTwoCell K (K.assoc1 (K.id1 A) f k).symm)
              (K.vcomp (K.whiskerR (K.vcomp (K.whiskerR adj.unit f)
                (K.vcomp (eqToTwoCell K (K.assoc1 f u f)) (K.whiskerL f adj.counit))) k)
                (eqToTwoCell K (K.assoc1 f (K.id1 B) k))) := by
          have h1 := whiskerR_comp1_eq K adj.unit f k
          have h2 := whiskerL_whiskerR_eq K f adj.counit k
          have hmid :
              K.vcomp (eqToTwoCell K (K.assoc1 f u (K.comp1 f k)))
                (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm)) =
              K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 f u) f k).symm)
                (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 f u f)) k)
                  (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))) := by
            rw [whiskerR_eqToTwoCell, eqToTwoCell_trans, eqToTwoCell_trans, eqToTwoCell_trans]
          calc
            K.vcomp (K.whiskerR adj.unit (K.comp1 f k))
                (K.vcomp (eqToTwoCell K (K.assoc1 f u (K.comp1 f k)))
                  (K.vcomp (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm))
                    (K.whiskerL f (K.whiskerR adj.counit k))))
                = K.vcomp (K.whiskerR adj.unit (K.comp1 f k))
                    (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 f u (K.comp1 f k)))
                      (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm)))
                      (K.whiskerL f (K.whiskerR adj.counit k))) := by rw [K.vassoc]
            _ = K.vcomp (K.whiskerR adj.unit (K.comp1 f k))
                  (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 (K.comp1 f u) f k).symm)
                    (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 f u f)) k)
                      (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))))
                    (K.whiskerL f (K.whiskerR adj.counit k))) := by rw [hmid]
            _ = K.vcomp (K.vcomp (K.whiskerR adj.unit (K.comp1 f k))
                  (eqToTwoCell K (K.assoc1 (K.comp1 f u) f k).symm))
                  (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 f u f)) k)
                    (K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))
                      (K.whiskerL f (K.whiskerR adj.counit k)))) := by
                  simp only [K.vassoc]
            _ = K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 (K.id1 A) f k).symm)
                  (K.whiskerR (K.whiskerR adj.unit f) k))
                  (K.vcomp (K.whiskerR (eqToTwoCell K (K.assoc1 f u f)) k)
                    (K.vcomp (K.whiskerR (K.whiskerL f adj.counit) k)
                      (eqToTwoCell K (K.assoc1 f (K.id1 B) k)))) := by
                  rw [h1]
                  have h2' :
                      K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))
                        (K.whiskerL f (K.whiskerR adj.counit k)) =
                      K.vcomp (K.whiskerR (K.whiskerL f adj.counit) k)
                        (eqToTwoCell K (K.assoc1 f (K.id1 B) k)) := by
                    calc
                      K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))
                          (K.whiskerL f (K.whiskerR adj.counit k))
                          = K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))
                              (K.vcomp (K.whiskerL f (K.whiskerR adj.counit k))
                                (K.vcomp (eqToTwoCell K (K.assoc1 f (K.id1 B) k).symm)
                                  (eqToTwoCell K (K.assoc1 f (K.id1 B) k)))) := by
                                rw [eqToTwoCell_symm_left, K.vcomp_id2]
                      _ = K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))
                            (K.vcomp (K.vcomp (K.whiskerL f (K.whiskerR adj.counit k))
                              (eqToTwoCell K (K.assoc1 f (K.id1 B) k).symm))
                              (eqToTwoCell K (K.assoc1 f (K.id1 B) k))) := by rw [K.vassoc]
                      _ = K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k))
                            (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 f (K.comp1 u f) k).symm)
                              (K.whiskerR (K.whiskerL f adj.counit) k))
                              (eqToTwoCell K (K.assoc1 f (K.id1 B) k))) := by rw [h2]
                      _ = K.vcomp (K.whiskerR (K.whiskerL f adj.counit) k)
                            (eqToTwoCell K (K.assoc1 f (K.id1 B) k)) := by
                            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_right, K.id2_vcomp]
                  rw [h2']
            _ = K.vcomp (eqToTwoCell K (K.assoc1 (K.id1 A) f k).symm)
                  (K.vcomp (K.whiskerR (K.vcomp (K.whiskerR adj.unit f)
                    (K.vcomp (eqToTwoCell K (K.assoc1 f u f)) (K.whiskerL f adj.counit))) k)
                    (eqToTwoCell K (K.assoc1 f (K.id1 B) k))) := by
                  rw [K.whiskerR_vcomp, K.whiskerR_vcomp]
                  simp only [K.vassoc]
        dsimp only
        rw [hstep1]
        calc
          K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
              (K.vcomp (K.whiskerR adj.unit y)
                (K.vcomp (eqToTwoCell K (K.assoc1 f u y))
                  (K.vcomp (K.whiskerL f (K.whiskerL u β))
                    (K.vcomp (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm))
                      (K.vcomp (K.whiskerL f (K.whiskerR adj.counit k))
                        (eqToTwoCell K (congrArg (K.comp1 f) (K.id1_comp1 k))))))))
              = K.vcomp (K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
                  (K.whiskerL (K.id1 A) β))
                  (K.vcomp (K.vcomp (K.whiskerR adj.unit (K.comp1 f k))
                    (K.vcomp (eqToTwoCell K (K.assoc1 f u (K.comp1 f k)))
                      (K.vcomp (eqToTwoCell K (congrArg (K.comp1 f) (K.assoc1 u f k).symm))
                        (K.whiskerL f (K.whiskerR adj.counit k)))))
                    (eqToTwoCell K (congrArg (K.comp1 f) (K.id1_comp1 k)))) := by
                  rw [← K.vassoc (eqToTwoCell K (K.assoc1 f u y)), hstep2]
                  rw [← K.vassoc (K.whiskerR adj.unit y), ← K.vassoc (K.whiskerR adj.unit y), hstep3]
                  simp only [K.vassoc]
          _ = K.vcomp β
                (K.vcomp (eqToTwoCell K (K.id1_comp1 (K.comp1 f k)).symm)
                  (K.vcomp (eqToTwoCell K (K.assoc1 (K.id1 A) f k).symm)
                    (K.vcomp (K.whiskerR (K.vcomp (eqToTwoCell K (K.id1_comp1 f))
                      (eqToTwoCell K (K.comp1_id1 f).symm)) k)
                      (K.vcomp (eqToTwoCell K (K.assoc1 f (K.id1 B) k))
                        (eqToTwoCell K (congrArg (K.comp1 f) (K.id1_comp1 k))))))) := by
                  rw [hstep4, hstep5, adj.triL]
                  simp only [K.vassoc]
          _ = β := by
                  rw [K.whiskerR_vcomp, whiskerR_eqToTwoCell, whiskerR_eqToTwoCell]
                  simp only [eqToTwoCell_trans]
                  exact K.vcomp_id2 β }
  natural := fun α β => by
    change K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
        (K.vcomp (K.whiskerR adj.unit y)
          (K.vcomp (eqToTwoCell K (K.assoc1 adj.f adj.u y)) (K.whiskerL adj.f (K.vcomp α β)))) =
      K.vcomp
        (K.vcomp (eqToTwoCell K (K.id1_comp1 y).symm)
          (K.vcomp (K.whiskerR adj.unit y)
            (K.vcomp (eqToTwoCell K (K.assoc1 adj.f adj.u y)) (K.whiskerL adj.f α))))
        (K.whiskerL adj.f β)
    rw [K.whiskerL_vcomp]
    simp only [K.vassoc]

private def dual2Cat (K : Strict2Cat.{u, v, w}) : Strict2Cat.{u, v, w} where
  Obj := K.Obj
  Hom := K.Hom
  TwoCell := fun f g => K.TwoCell g f
  id1 := K.id1
  comp1 := K.comp1
  id1_comp1 := K.id1_comp1
  comp1_id1 := K.comp1_id1
  assoc1 := K.assoc1
  id2 := K.id2
  vcomp := fun α β => K.vcomp β α
  id2_vcomp := fun α => K.vcomp_id2 α
  vcomp_id2 := fun α => K.id2_vcomp α
  vassoc := fun α β γ => (K.vassoc γ β α).symm
  whiskerL := fun {_ _ _} f {_ _} α => K.whiskerL f α
  whiskerR := fun α g => K.whiskerR α g
  whiskerL_id2 := K.whiskerL_id2
  whiskerR_id2 := K.whiskerR_id2
  whiskerL_vcomp := fun {_ _ _} f {_ _ _} α β => K.whiskerL_vcomp f β α
  whiskerR_vcomp := fun α β g => K.whiskerR_vcomp β α g
  interchange := fun α β => (K.interchange α β).symm
  whiskerL_id1 := fun {A B g₁ g₂} α => by
    have h := whiskerL_id1_eq K α
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        Eq.rec (motive := fun x _ => K.TwoCell x a) (K.id2 a) p = eqToTwoCell K p.symm := by
      intro X Y a b p
      cases p
      rfl
    change K.vcomp
        (Eq.rec (motive := fun x _ => K.TwoCell x (K.comp1 (K.id1 A) g₂))
          (K.id2 (K.comp1 (K.id1 A) g₂)) (K.id1_comp1 g₂))
        (K.whiskerL (K.id1 A) α) =
      K.vcomp α
        (Eq.rec (motive := fun x _ => K.TwoCell x (K.comp1 (K.id1 A) g₁))
          (K.id2 (K.comp1 (K.id1 A) g₁)) (K.id1_comp1 g₁))
    rw [hsym (K.id1_comp1 g₂), hsym (K.id1_comp1 g₁)]
    calc
      K.vcomp (eqToTwoCell K (K.id1_comp1 g₂).symm) (K.whiskerL (K.id1 A) α)
          = K.vcomp (eqToTwoCell K (K.id1_comp1 g₂).symm)
              (K.vcomp (K.whiskerL (K.id1 A) α)
                (K.vcomp (eqToTwoCell K (K.id1_comp1 g₁))
                  (eqToTwoCell K (K.id1_comp1 g₁).symm))) := by
                rw [eqToTwoCell_symm_right, K.vcomp_id2]
      _ = K.vcomp (eqToTwoCell K (K.id1_comp1 g₂).symm)
            (K.vcomp (K.vcomp (K.whiskerL (K.id1 A) α) (eqToTwoCell K (K.id1_comp1 g₁)))
              (eqToTwoCell K (K.id1_comp1 g₁).symm)) := by rw [K.vassoc]
      _ = K.vcomp (eqToTwoCell K (K.id1_comp1 g₂).symm)
            (K.vcomp (K.vcomp (eqToTwoCell K (K.id1_comp1 g₂)) α)
              (eqToTwoCell K (K.id1_comp1 g₁).symm)) := by rw [h]
      _ = K.vcomp α (eqToTwoCell K (K.id1_comp1 g₁).symm) := by
            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_left, K.id2_vcomp]
  whiskerR_id1 := fun {A B f₁ f₂} α => by
    have h := whiskerR_id1_eq K α
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        Eq.rec (motive := fun x _ => K.TwoCell x a) (K.id2 a) p = eqToTwoCell K p.symm := by
      intro X Y a b p; cases p; rfl
    change K.vcomp
        (Eq.rec (motive := fun x _ => K.TwoCell x (K.comp1 f₂ (K.id1 B)))
          (K.id2 (K.comp1 f₂ (K.id1 B))) (K.comp1_id1 f₂))
        (K.whiskerR α (K.id1 B)) =
      K.vcomp α
        (Eq.rec (motive := fun x _ => K.TwoCell x (K.comp1 f₁ (K.id1 B)))
          (K.id2 (K.comp1 f₁ (K.id1 B))) (K.comp1_id1 f₁))
    rw [hsym (K.comp1_id1 f₂), hsym (K.comp1_id1 f₁)]
    calc
      K.vcomp (eqToTwoCell K (K.comp1_id1 f₂).symm) (K.whiskerR α (K.id1 B))
          = K.vcomp (eqToTwoCell K (K.comp1_id1 f₂).symm)
              (K.vcomp (K.vcomp (K.whiskerR α (K.id1 B)) (eqToTwoCell K (K.comp1_id1 f₁)))
                (eqToTwoCell K (K.comp1_id1 f₁).symm)) := by
                rw [K.vassoc, eqToTwoCell_symm_right, K.vcomp_id2]
      _ = K.vcomp (eqToTwoCell K (K.comp1_id1 f₂).symm)
            (K.vcomp (K.vcomp (eqToTwoCell K (K.comp1_id1 f₂)) α)
              (eqToTwoCell K (K.comp1_id1 f₁).symm)) := by rw [h]
      _ = K.vcomp α (eqToTwoCell K (K.comp1_id1 f₁).symm) := by
            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_left, K.id2_vcomp]
  whiskerL_comp1 := fun {A B C D} f g {h₁ h₂} α => by
    have h := whiskerL_comp1_eq K f g α
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        (p ▸ K.id2 a : K.TwoCell b a) = eqToTwoCell K p.symm := by
      intro X Y a b p; cases p; rfl
    change K.vcomp (K.assoc1 f g h₂ ▸ K.id2 _) (K.whiskerL (K.comp1 f g) α) =
      K.vcomp (K.whiskerL f (K.whiskerL g α)) (K.assoc1 f g h₁ ▸ K.id2 _)
    rw [hsym (K.assoc1 f g h₂), hsym (K.assoc1 f g h₁)]
    calc
      K.vcomp (eqToTwoCell K (K.assoc1 f g h₂).symm) (K.whiskerL (K.comp1 f g) α)
          = K.vcomp (eqToTwoCell K (K.assoc1 f g h₂).symm)
              (K.vcomp (K.vcomp (K.whiskerL (K.comp1 f g) α) (eqToTwoCell K (K.assoc1 f g h₁)))
                (eqToTwoCell K (K.assoc1 f g h₁).symm)) := by
                rw [K.vassoc, eqToTwoCell_symm_right, K.vcomp_id2]
      _ = K.vcomp (eqToTwoCell K (K.assoc1 f g h₂).symm)
            (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 f g h₂)) (K.whiskerL f (K.whiskerL g α)))
              (eqToTwoCell K (K.assoc1 f g h₁).symm)) := by rw [h]
      _ = K.vcomp (K.whiskerL f (K.whiskerL g α)) (eqToTwoCell K (K.assoc1 f g h₁).symm) := by
            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_left, K.id2_vcomp]
  whiskerR_comp1 := fun {A B C D} {f₁ f₂} α g h => by
    have hk := whiskerR_comp1_eq K α g h
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        (p ▸ K.id2 a : K.TwoCell b a) = eqToTwoCell K p.symm := by
      intro X Y a b p; cases p; rfl
    change K.vcomp ((K.assoc1 f₂ g h).symm ▸ K.id2 _) (K.whiskerR α (K.comp1 g h)) =
      K.vcomp (K.whiskerR (K.whiskerR α g) h) ((K.assoc1 f₁ g h).symm ▸ K.id2 _)
    rw [hsym (K.assoc1 f₂ g h).symm, hsym (K.assoc1 f₁ g h).symm]
    calc
      K.vcomp (eqToTwoCell K (K.assoc1 f₂ g h)) (K.whiskerR α (K.comp1 g h))
          = K.vcomp (eqToTwoCell K (K.assoc1 f₂ g h))
              (K.vcomp (K.vcomp (K.whiskerR α (K.comp1 g h)) (eqToTwoCell K (K.assoc1 f₁ g h).symm))
                (eqToTwoCell K (K.assoc1 f₁ g h))) := by
                rw [K.vassoc, eqToTwoCell_symm_left, K.vcomp_id2]
      _ = K.vcomp (eqToTwoCell K (K.assoc1 f₂ g h))
            (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 f₂ g h).symm) (K.whiskerR (K.whiskerR α g) h))
              (eqToTwoCell K (K.assoc1 f₁ g h))) := by rw [hk]
      _ = K.vcomp (K.whiskerR (K.whiskerR α g) h) (eqToTwoCell K (K.assoc1 f₁ g h)) := by
            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_right, K.id2_vcomp]
  whiskerL_whiskerR := fun {A B C D} f {g₁ g₂} α h => by
    have hk := whiskerL_whiskerR_eq K f α h
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        (p ▸ K.id2 a : K.TwoCell b a) = eqToTwoCell K p.symm := by
      intro X Y a b p; cases p; rfl
    change K.vcomp ((K.assoc1 f g₂ h).symm ▸ K.id2 _) (K.whiskerL f (K.whiskerR α h)) =
      K.vcomp (K.whiskerR (K.whiskerL f α) h) ((K.assoc1 f g₁ h).symm ▸ K.id2 _)
    rw [hsym (K.assoc1 f g₂ h).symm, hsym (K.assoc1 f g₁ h).symm]
    calc
      K.vcomp (eqToTwoCell K (K.assoc1 f g₂ h)) (K.whiskerL f (K.whiskerR α h))
          = K.vcomp (eqToTwoCell K (K.assoc1 f g₂ h))
              (K.vcomp (K.vcomp (K.whiskerL f (K.whiskerR α h)) (eqToTwoCell K (K.assoc1 f g₁ h).symm))
                (eqToTwoCell K (K.assoc1 f g₁ h))) := by
                rw [K.vassoc, eqToTwoCell_symm_left, K.vcomp_id2]
      _ = K.vcomp (eqToTwoCell K (K.assoc1 f g₂ h))
            (K.vcomp (K.vcomp (eqToTwoCell K (K.assoc1 f g₂ h).symm) (K.whiskerR (K.whiskerL f α) h))
              (eqToTwoCell K (K.assoc1 f g₁ h))) := by rw [hk]
      _ = K.vcomp (K.whiskerR (K.whiskerL f α) h) (eqToTwoCell K (K.assoc1 f g₁ h)) := by
            rw [← K.vassoc, ← K.vassoc, eqToTwoCell_symm_right, K.id2_vcomp]

private def dualAdj (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    (adj : Adjunction K A B) : Adjunction (dual2Cat K) B A where
  f := adj.u
  u := adj.f
  unit := adj.counit
  counit := adj.unit
  triL := by
    have h := adj.triR
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        eqToTwoCell (dual2Cat K) p = eqToTwoCell K p.symm := by
      intro X Y a b p; cases p; rfl
    change K.vcomp (K.vcomp (K.whiskerL adj.u adj.unit) (eqToTwoCell (dual2Cat K) (K.assoc1 adj.u adj.f adj.u)))
      (K.whiskerR adj.counit adj.u) =
      K.vcomp (eqToTwoCell (dual2Cat K) (K.comp1_id1 adj.u).symm) (eqToTwoCell (dual2Cat K) (K.id1_comp1 adj.u))
    rw [hsym, hsym, hsym, K.vassoc]
    exact h
  triR := by
    have h := adj.triL
    have hsym : ∀ {X Y : K.Obj} {a b : K.Hom X Y} (p : a = b),
        eqToTwoCell (dual2Cat K) p = eqToTwoCell K p.symm := by
      intro X Y a b p; cases p; rfl
    change K.vcomp (K.vcomp (K.whiskerR adj.unit adj.f) (eqToTwoCell (dual2Cat K) (K.assoc1 adj.f adj.u adj.f).symm))
      (K.whiskerL adj.f adj.counit) =
      K.vcomp (eqToTwoCell (dual2Cat K) (K.id1_comp1 adj.f).symm) (eqToTwoCell (dual2Cat K) (K.comp1_id1 adj.f))
    rw [hsym, hsym, hsym, K.vassoc]
    exact h

private def adjRightExt (K : Strict2Cat.{u, v, w}) {A B X : K.Obj}
    (adj : Adjunction K A B) (y' : K.Hom B X) :
    IsRightExt K y' adj.u (K.comp1 adj.f y') :=
  let h := adjLeftExt (dual2Cat K) (dualAdj K adj) y'
  { equiv := h.equiv
    natural := fun α β => h.natural α β }

private def leftExtIso (K : Strict2Cat.{u, v, w}) {A B X : K.Obj}
    {y : K.Hom A X} {f : K.Hom A B} {e₁ e₂ : K.Hom B X}
    (h₁ : IsLeftExt K y f e₁) (h₂ : IsLeftExt K y f e₂) : TwoIso K e₁ e₂ :=
  let hom := (h₁.equiv e₂).symm (h₂.equiv e₂ (K.id2 e₂))
  let inv := (h₂.equiv e₁).symm (h₁.equiv e₁ (K.id2 e₁))
  { hom := hom
    inv := inv
    hom_inv := by
      apply (h₁.equiv e₁).injective
      rw [h₁.natural hom inv, (h₁.equiv e₂).apply_symm_apply, ← h₂.natural (K.id2 e₂) inv,
        K.id2_vcomp, (h₂.equiv e₁).apply_symm_apply]
    inv_hom := by
      apply (h₂.equiv e₂).injective
      rw [h₂.natural inv hom, (h₂.equiv e₁).apply_symm_apply, ← h₁.natural (K.id2 e₁) hom,
        K.id2_vcomp, (h₁.equiv e₂).apply_symm_apply] }

private def rightExtIso (K : Strict2Cat.{u, v, w}) {A B X : K.Obj}
    {y : K.Hom B X} {u' : K.Hom B A} {e₁ e₂ : K.Hom A X}
    (h₁ : IsRightExt K y u' e₁) (h₂ : IsRightExt K y u' e₂) : TwoIso K e₁ e₂ :=
  let hom := (h₂.equiv e₁).symm (h₁.equiv e₁ (K.id2 e₁))
  let inv := (h₁.equiv e₂).symm (h₂.equiv e₂ (K.id2 e₂))
  { hom := hom
    inv := inv
    hom_inv := by
      apply (h₁.equiv e₁).injective
      rw [h₁.natural inv hom, (h₁.equiv e₂).apply_symm_apply, ← h₂.natural (K.id2 e₂) hom,
        K.vcomp_id2, (h₂.equiv e₁).apply_symm_apply]
    inv_hom := by
      apply (h₂.equiv e₂).injective
      rw [h₂.natural hom inv, (h₂.equiv e₁).apply_symm_apply, ← h₁.natural (K.id2 e₁) inv,
        K.vcomp_id2, (h₁.equiv e₂).apply_symm_apply] }

private def twoIsoTrans (K : Strict2Cat.{u, v, w}) {A B : K.Obj}
    {f g h : K.Hom A B} (i₁ : TwoIso K f g) (i₂ : TwoIso K g h) : TwoIso K f h where
  hom := K.vcomp i₁.hom i₂.hom
  inv := K.vcomp i₂.inv i₁.inv
  hom_inv := by
    rw [K.vassoc, ← K.vassoc i₂.hom, i₂.hom_inv, K.id2_vcomp, i₁.hom_inv]
  inv_hom := by
    rw [K.vassoc, ← K.vassoc i₁.inv, i₁.inv_hom, K.id2_vcomp, i₂.inv_hom]

private def mateTwoIso {K : Strict2Cat.{u, v, w}} (Y : AmbidextrousYoneda K)
    {A B : K.Obj} {g₁ g₂ : K.Hom A (Y.P B)} (i : TwoIso K g₁ g₂) :
    TwoIso K (Y.mate g₁) (Y.mate g₂) where
  hom := Y.mate2 i.inv
  inv := Y.mate2 i.hom
  hom_inv := by
    rw [← Y.mate2_vcomp, i.hom_inv, Y.mate2_id]
  inv_hom := by
    rw [← Y.mate2_vcomp, i.inv_hom, Y.mate2_id]

-- Part 3: Concrete non-degenerate model (the strict 2-category of Type 0 preorders)

private structure PreorderObj where
  carrier : Type
  le : carrier → carrier → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

private structure MonoMap (A B : PreorderObj) where
  toFun : A.carrier → B.carrier
  mono : ∀ {x y}, A.le x y → B.le (toFun x) (toFun y)

private theorem monoMap_ext {A B : PreorderObj} {f g : MonoMap A B}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def preorder2Cat : Strict2Cat.{1, 0, 0} where
  Obj := PreorderObj
  Hom := MonoMap
  TwoCell := fun {A B} f g => PLift (∀ x : A.carrier, B.le (f.toFun x) (g.toFun x))
  id1 := fun A => { toFun := fun x => x, mono := fun h => h }
  comp1 := fun f g => { toFun := fun x => g.toFun (f.toFun x), mono := fun h => g.mono (f.mono h) }
  id1_comp1 := fun f => monoMap_ext rfl
  comp1_id1 := fun f => monoMap_ext rfl
  assoc1 := fun _ _ _ => monoMap_ext rfl
  id2 := fun {A B} f => ⟨fun x => B.refl (f.toFun x)⟩
  vcomp := fun {A B} _ _ _ α β => ⟨fun x => B.trans (α.down x) (β.down x)⟩
  id2_vcomp := fun _ => rfl
  vcomp_id2 := fun _ => rfl
  vassoc := fun _ _ _ => rfl
  whiskerL := fun {_ _ _} f {_ _} α => ⟨fun x => α.down (f.toFun x)⟩
  whiskerR := fun α g => ⟨fun x => g.mono (α.down x)⟩
  whiskerL_id2 := fun _ _ => rfl
  whiskerR_id2 := fun _ _ => rfl
  whiskerL_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  whiskerR_vcomp := fun _ _ _ => rfl
  interchange := fun _ _ => rfl
  whiskerL_id1 := fun _ => rfl
  whiskerR_id1 := fun _ => rfl
  whiskerL_comp1 := fun {_ _ _ _} _ _ {_ _} _ => rfl
  whiskerR_comp1 := fun _ _ _ => rfl
  whiskerL_whiskerR := fun {_ _ _ _} _ {_ _} _ _ => rfl

private def downsetObj (A : PreorderObj) : PreorderObj where
  carrier := { s : A.carrier → Prop // ∀ {x y}, A.le x y → s y → s x }
  le := fun s₁ s₂ => ∀ a, s₁.1 a → s₂.1 a
  refl := fun _ _ h => h
  trans := fun h₁ h₂ a ha => h₂ a (h₁ a ha)

private def upsetOpObj (A : PreorderObj) : PreorderObj where
  carrier := { s : A.carrier → Prop // ∀ {x y}, A.le x y → s x → s y }
  le := fun s₁ s₂ => ∀ a, s₂.1 a → s₁.1 a
  refl := fun _ _ h => h
  trans := fun h₁ h₂ a ha => h₁ a (h₂ a ha)

private def preorderYoneda : AmbidextrousYoneda preorder2Cat where
  P := downsetObj
  Psharp := upsetOpObj
  Pmap := fun {A B} f =>
    { toFun := fun s => ⟨fun a => s.1 (f.toFun a), fun h hs => s.2 (f.mono h) hs⟩
      mono := fun h a ha => h (f.toFun a) ha }
  y := fun A =>
    { toFun := fun a => ⟨fun a' => A.le a' a, fun h₁ h₂ => A.trans h₁ h₂⟩
      mono := fun h a' ha' => A.trans ha' h }
  ySharp := fun A =>
    { toFun := fun a => ⟨fun a' => A.le a a', fun h₁ h₂ => A.trans h₂ h₁⟩
      mono := fun h a' ha' => A.trans h ha' }
  mate := fun {A B} =>
    { toFun := fun g =>
        { toFun := fun b => ⟨fun a => (g.toFun a).1 b, fun h ha => g.mono h b ha⟩
          mono := fun h a ha => (g.toFun a).2 h ha }
      invFun := fun k =>
        { toFun := fun a => ⟨fun b => (k.toFun b).1 a, fun h hb => k.mono h a hb⟩
          mono := fun h b hb => (k.toFun b).2 h hb }
      left_inv := fun _ => monoMap_ext rfl
      right_inv := fun _ => monoMap_ext rfl }
  mate2 := fun {A B g₁ g₂} =>
    { toFun := fun α => ⟨fun b a ha => α.down a b ha⟩
      invFun := fun β => ⟨fun a b hb => β.down b a hb⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  mate2_id := fun _ => rfl
  mate2_vcomp := fun _ _ => rfl
  mate_y := fun _ => monoMap_ext rfl
  mate_postcomp := fun _ _ => monoMap_ext rfl
  yoneda_leftExt := fun {A B} f =>
    { equiv := fun k =>
        { toFun := fun α =>
            ⟨fun a a' ha' => α.down (f.toFun a) a' (f.mono ha')⟩
          invFun := fun β =>
            ⟨fun b a hfa => k.mono hfa a (β.down a a (A.refl a))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      natural := fun _ _ => rfl }

private def boolPreorder : PreorderObj where
  carrier := Bool
  le := fun a b => a = false ∨ b = true
  refl := fun a => by cases a <;> simp
  trans := fun {a b c} h1 h2 => by
    cases a <;> cases b <;> cases c <;> simp_all

private def constFalse : MonoMap boolPreorder boolPreorder where
  toFun := fun _ => false
  mono := fun _ => Or.inl rfl

private def constTrue : MonoMap boolPreorder boolPreorder where
  toFun := fun _ => true
  mono := fun _ => Or.inr rfl

private def boolAdj : Adjunction preorder2Cat boolPreorder boolPreorder where
  f := constFalse
  u := constTrue
  unit := ⟨fun _ => Or.inr rfl⟩
  counit := ⟨fun _ => Or.inl rfl⟩
  triL := rfl
  triR := rfl

theorem OMA.solution : type_of% @OMA.S_mo_302678.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A B X adj y y'
    exact ⟨⟨adjLeftExt K adj y⟩, ⟨adjRightExt K adj y'⟩⟩
  · intro K Y A B adj eL eR hL hR
    have iso1 : TwoIso K eL (K.comp1 (Y.y B) (Y.Pmap adj.f)) :=
      leftExtIso K hL (Y.yoneda_leftExt adj.f)
    have iso2' : TwoIso K (Y.mate eL) (Y.mate (K.comp1 (Y.y B) (Y.Pmap adj.f))) :=
      mateTwoIso Y iso1
    have hmate : Y.mate (K.comp1 (Y.y B) (Y.Pmap adj.f)) = K.comp1 adj.f (Y.ySharp B) :=
      (Y.mate_postcomp (Y.y B) adj.f).trans (congrArg (K.comp1 adj.f) (Y.mate_y B))
    have iso2 : TwoIso K (Y.mate eL) (K.comp1 adj.f (Y.ySharp B)) := hmate ▸ iso2'
    have iso3 : TwoIso K (K.comp1 adj.f (Y.ySharp B)) eR :=
      rightExtIso K (adjRightExt K adj (Y.ySharp B)) hR
    exact ⟨twoIsoTrans K iso2 iso3⟩
  · refine ⟨preorder2Cat, preorderYoneda, boolPreorder, boolPreorder, boolAdj, fun h heq => ?_⟩
    have hft : false = true := congrFun (congrArg MonoMap.toFun heq) false
    exact Bool.noConfusion hft
