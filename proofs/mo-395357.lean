import OMAStatements.S_mo_395357

/-!
# Proof of MathOverflow 395357: Non-Enriched Bousfield Localizations

Constructive (zero `Classical.choice`) proof of all three parts of `OMA.S_mo_395357.main`.
Every auxiliary definition and lemma is marked `private` and reachable from the main theorem.
-/

namespace OMA.P_mo_395357

open OMA.S_mo_395357

/-! ## 1. Basic Isomorphism and Natural Transformation Utilities -/

private theorem natTrans_ext {C D : Cat} {F G : S_mo_395357.Functor C D}
    {α β : NatTrans F G} (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α with
  | mk app1 nat1 =>
    cases β with
    | mk app2 nat2 =>
      have happ : app1 = app2 := funext h
      subst happ
      rfl

private def natIsoOfEq {C D : Cat} {F G : S_mo_395357.Functor C D} (h : F = G) :
    (X : C.Obj) → Iso D (F.obj X) (G.obj X) := by
  subst h
  intro X
  exact ⟨D.id (F.obj X), D.id (F.obj X), D.id_comp _, D.id_comp _⟩

private theorem natIsoOfEq_natural {C D : Cat} {F G : S_mo_395357.Functor C D} (h : F = G)
    {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (F.map f) (natIsoOfEq h Y).hom = D.comp (natIsoOfEq h X).hom (G.map f) := by
  subst h
  change D.comp (F.map f) (D.id (F.obj Y)) = D.comp (D.id (F.obj X)) (F.map f)
  rw [D.comp_id, D.id_comp]

private theorem natIsoOfEq_inv_natural {C D : Cat} {F G : S_mo_395357.Functor C D} (h : F = G)
    {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (G.map f) (natIsoOfEq h Y).inv = D.comp (natIsoOfEq h X).inv (F.map f) := by
  subst h
  change D.comp (F.map f) (D.id (F.obj Y)) = D.comp (D.id (F.obj X)) (F.map f)
  rw [D.comp_id, D.id_comp]

private theorem isIso_comp {C : Cat} {X Y Z : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} (hf : IsIso C f) (hg : IsIso C g) :
    IsIso C (C.comp f g) := by
  rcases hf with ⟨fi, hfi1, hfi2⟩
  rcases hg with ⟨gi, hgi1, hgi2⟩
  refine ⟨C.comp gi fi, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g gi fi, hgi1, C.id_comp, hfi1]
  · rw [C.comp_assoc, ← C.comp_assoc fi f g, hfi2, C.id_comp, hgi2]

private theorem isIso_of_isoInv {C : Cat} {X Y : C.Obj} {f : C.Hom X Y}
    (h : IsoInv C f) : IsIso C f :=
  ⟨h.inv, h.hom_inv, h.inv_hom⟩

private theorem isIso_inv_of_isoInv {C : Cat} {X Y : C.Obj} {f : C.Hom X Y}
    (h : IsoInv C f) : IsIso C h.inv :=
  ⟨f, h.inv_hom, h.hom_inv⟩

private theorem isIso_of_iso {C : Cat} {X Y : C.Obj} (e : Iso C X Y) : IsIso C e.hom :=
  ⟨e.inv, e.hom_inv, e.inv_hom⟩

private theorem isIso_inv_of_iso {C : Cat} {X Y : C.Obj} (e : Iso C X Y) : IsIso C e.inv :=
  ⟨e.hom, e.inv_hom, e.hom_inv⟩

private theorem isoInv_cancel_left {C : Cat} {X Y Z : C.Obj} {f : C.Hom X Y}
    (hf : IsoInv C f) {g₁ g₂ : C.Hom Y Z} (h : C.comp f g₁ = C.comp f g₂) : g₁ = g₂ := by
  calc
    g₁ = C.comp (C.id Y) g₁ := (C.id_comp g₁).symm
    _ = C.comp (C.comp hf.inv f) g₁ := by rw [hf.inv_hom]
    _ = C.comp hf.inv (C.comp f g₁) := C.comp_assoc _ _ _
    _ = C.comp hf.inv (C.comp f g₂) := by rw [h]
    _ = C.comp (C.comp hf.inv f) g₂ := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id Y) g₂ := by rw [hf.inv_hom]
    _ = g₂ := C.id_comp g₂

private theorem isoInv_cancel_right {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z}
    (hg : IsoInv C g) {f₁ f₂ : C.Hom X Y} (h : C.comp f₁ g = C.comp f₂ g) : f₁ = f₂ := by
  calc
    f₁ = C.comp f₁ (C.id Y) := (C.comp_id f₁).symm
    _ = C.comp f₁ (C.comp g hg.inv) := by rw [hg.hom_inv]
    _ = C.comp (C.comp f₁ g) hg.inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp f₂ g) hg.inv := by rw [h]
    _ = C.comp f₂ (C.comp g hg.inv) := C.comp_assoc _ _ _
    _ = C.comp f₂ (C.id Y) := by rw [hg.hom_inv]
    _ = f₂ := C.comp_id f₂

private theorem isoInv_natural {C : Cat} {X₁ Y₁ X₂ Y₂ : C.Obj}
    {f : C.Hom X₁ Y₁} {g : C.Hom X₂ Y₂}
    (hf : IsoInv C f) (hg : IsoInv C g)
    {u : C.Hom X₁ X₂} {v : C.Hom Y₁ Y₂}
    (hcomm : C.comp f v = C.comp u g) :
    C.comp v hg.inv = C.comp hf.inv u := by
  apply isoInv_cancel_left hf
  rw [← C.comp_assoc, hcomm, C.comp_assoc, hg.hom_inv, C.comp_id,
    ← C.comp_assoc, hf.hom_inv, C.id_comp]

private theorem functor_map_isIso {C D : Cat} (F : S_mo_395357.Functor C D) {X Y : C.Obj}
    {f : C.Hom X Y} (hf : IsIso C f) : IsIso D (F.map f) := by
  rcases hf with ⟨g, hfg, hgf⟩
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, hfg, F.map_id]
  · rw [← F.map_comp, hgf, F.map_id]

private theorem natTrans_isIso_of_iso {C D : Cat} {F G : S_mo_395357.Functor C D}
    (α : NatTrans F G) {X Y : C.Obj} (e : Iso C X Y)
    (hX : IsIso D (α.app X)) : IsIso D (α.app Y) := by
  have h1 : α.app Y = D.comp (F.map e.inv) (D.comp (α.app X) (G.map e.hom)) := by
    rw [← α.natural e.hom, ← D.comp_assoc, ← F.map_comp, e.inv_hom, F.map_id, D.id_comp]
  rw [h1]
  exact isIso_comp (functor_map_isIso F (isIso_inv_of_iso e))
    (isIso_comp hX (functor_map_isIso G (isIso_of_iso e)))

/-! ## 2. Part 1: Adjunction–Reflection / Coreflection Equivalence -/

private theorem right_ff_iff_counit_iso {C D : Cat}
    {F : S_mo_395357.Functor C D} {G : S_mo_395357.Functor D C}
    (A : Adjunction F G) :
    IsFullyFaithful G ↔ ∀ Y : D.Obj, IsIso D (A.counit.app Y) := by
  constructor
  · intro hff Y
    rcases (hff Y (F.obj (G.obj Y))).2 (A.unit.app (G.obj Y)) with ⟨s, hs⟩
    refine ⟨s, ?_, ?_⟩
    · have hnat : D.comp (F.map (G.map s)) (A.counit.app (F.obj (G.obj Y))) =
          D.comp (A.counit.app Y) s := A.counit.natural s
      have htri : D.comp (F.map (A.unit.app (G.obj Y))) (A.counit.app (F.obj (G.obj Y))) =
          D.id (F.obj (G.obj Y)) := A.left_triangle (G.obj Y)
      rw [← hs] at htri
      exact hnat.symm.trans htri
    · have hG : G.map (D.comp s (A.counit.app Y)) = G.map (D.id Y) := by
        have h1 : G.map (D.comp s (A.counit.app Y)) = C.comp (G.map s) (G.map (A.counit.app Y)) :=
          G.map_comp s (A.counit.app Y)
        erw [h1, hs, A.right_triangle, G.map_id]
      exact (hff Y Y).1 _ _ hG
  · intro hiso X Y
    constructor
    · intro f g hfg
      rcases hiso X with ⟨sX, _, hX2⟩
      have hnatf : D.comp (F.map (G.map f)) (A.counit.app Y) = D.comp (A.counit.app X) f :=
        A.counit.natural f
      have hnatg : D.comp (F.map (G.map g)) (A.counit.app Y) = D.comp (A.counit.app X) g :=
        A.counit.natural g
      have hf : f = D.comp sX (D.comp (F.map (G.map f)) (A.counit.app Y)) := by
        erw [hnatf, ← D.comp_assoc, hX2, D.id_comp]
      have hg : g = D.comp sX (D.comp (F.map (G.map g)) (A.counit.app Y)) := by
        erw [hnatg, ← D.comp_assoc, hX2, D.id_comp]
      rw [hf, hg, hfg]
    · intro h
      rcases hiso X with ⟨sX, hX1, _⟩
      let f : D.Hom X Y := D.comp sX (D.comp (F.map h) (A.counit.app Y))
      refine ⟨f, ?_⟩
      have hGsX : G.map sX = A.unit.app (G.obj X) := by
        have h1 : G.map sX = C.comp (C.id (G.obj X)) (G.map sX) := (C.id_comp _).symm
        have h2 : C.comp (C.id (G.obj X)) (G.map sX) =
            C.comp (C.comp (A.unit.app (G.obj X)) (G.map (A.counit.app X))) (G.map sX) := by
          erw [A.right_triangle X]; rfl
        have h3 : C.comp (C.comp (A.unit.app (G.obj X)) (G.map (A.counit.app X))) (G.map sX) =
            C.comp (A.unit.app (G.obj X)) (C.comp (G.map (A.counit.app X)) (G.map sX)) :=
          C.comp_assoc _ _ _
        have h4 : C.comp (G.map (A.counit.app X)) (G.map sX) =
            G.map (D.comp (A.counit.app X) sX) := (G.map_comp _ _).symm
        erw [h1, h2, h3, h4, hX1, G.map_id, C.comp_id]
      have hGf : G.map f = C.comp (G.map sX) (C.comp (G.map (F.map h)) (G.map (A.counit.app Y))) := by
        have h1 : G.map f = C.comp (G.map sX) (G.map (D.comp (F.map h) (A.counit.app Y))) :=
          G.map_comp _ _
        have h2 : G.map (D.comp (F.map h) (A.counit.app Y)) =
            C.comp (G.map (F.map h)) (G.map (A.counit.app Y)) :=
          G.map_comp _ _
        erw [h1, h2]; rfl
      have hnat : C.comp h (A.unit.app (G.obj Y)) =
          C.comp (A.unit.app (G.obj X)) (G.map (F.map h)) := A.unit.natural h
      erw [hGf, hGsX, ← C.comp_assoc, ← hnat, C.comp_assoc, A.right_triangle Y, C.comp_id]

private theorem left_ff_iff_unit_iso {C D : Cat}
    {F : S_mo_395357.Functor C D} {G : S_mo_395357.Functor D C}
    (A : Adjunction F G) :
    IsFullyFaithful F ↔ ∀ X : C.Obj, IsIso C (A.unit.app X) := by
  constructor
  · intro hff X
    rcases (hff (G.obj (F.obj X)) X).2 (A.counit.app (F.obj X)) with ⟨r, hr⟩
    refine ⟨r, ?_, ?_⟩
    · have hF : F.map (C.comp (A.unit.app X) r) = F.map (C.id X) := by
        have h1 : F.map (C.comp (A.unit.app X) r) = D.comp (F.map (A.unit.app X)) (F.map r) :=
          F.map_comp (A.unit.app X) r
        erw [h1, hr, A.left_triangle, F.map_id]
      exact (hff X X).1 _ _ hF
    · have hnat : C.comp r (A.unit.app X) =
          C.comp (A.unit.app (G.obj (F.obj X))) (G.map (F.map r)) := A.unit.natural r
      have htri : C.comp (A.unit.app (G.obj (F.obj X))) (G.map (A.counit.app (F.obj X))) =
          C.id (G.obj (F.obj X)) := A.right_triangle (F.obj X)
      rw [← hr] at htri
      exact hnat.trans htri
  · intro hiso X Y
    constructor
    · intro f g hfg
      rcases hiso Y with ⟨rY, hY1, _⟩
      have hnatf : C.comp f (A.unit.app Y) = C.comp (A.unit.app X) (G.map (F.map f)) :=
        A.unit.natural f
      have hnatg : C.comp g (A.unit.app Y) = C.comp (A.unit.app X) (G.map (F.map g)) :=
        A.unit.natural g
      have hf : f = C.comp (A.unit.app X) (C.comp (G.map (F.map f)) rY) := by
        erw [← C.comp_assoc, ← hnatf, C.comp_assoc, hY1, C.comp_id]
      have hg : g = C.comp (A.unit.app X) (C.comp (G.map (F.map g)) rY) := by
        erw [← C.comp_assoc, ← hnatg, C.comp_assoc, hY1, C.comp_id]
      rw [hf, hg, hfg]
    · intro h
      rcases hiso Y with ⟨rY, _, hY2⟩
      let f : C.Hom X Y := C.comp (A.unit.app X) (C.comp (G.map h) rY)
      refine ⟨f, ?_⟩
      have hFrY : F.map rY = A.counit.app (F.obj Y) := by
        have h1 : F.map rY = D.comp (F.map rY) (D.id (F.obj Y)) := (D.comp_id _).symm
        have h2 : D.comp (F.map rY) (D.id (F.obj Y)) =
            D.comp (F.map rY) (D.comp (F.map (A.unit.app Y)) (A.counit.app (F.obj Y))) := by
          erw [A.left_triangle Y]; rfl
        have h3 : D.comp (F.map rY) (D.comp (F.map (A.unit.app Y)) (A.counit.app (F.obj Y))) =
            D.comp (D.comp (F.map rY) (F.map (A.unit.app Y))) (A.counit.app (F.obj Y)) :=
          (D.comp_assoc _ _ _).symm
        have h4 : D.comp (F.map rY) (F.map (A.unit.app Y)) =
            F.map (C.comp rY (A.unit.app Y)) := (F.map_comp _ _).symm
        erw [h1, h2, h3, h4, hY2, F.map_id, D.id_comp]
      have hFf : F.map f = D.comp (F.map (A.unit.app X)) (D.comp (F.map (G.map h)) (F.map rY)) := by
        have h1 : F.map f = D.comp (F.map (A.unit.app X)) (F.map (C.comp (G.map h) rY)) :=
          F.map_comp _ _
        have h2 : F.map (C.comp (G.map h) rY) = D.comp (F.map (G.map h)) (F.map rY) :=
          F.map_comp _ _
        erw [h1, h2]; rfl
      have hnat : D.comp (F.map (G.map h)) (A.counit.app (F.obj Y)) =
          D.comp (A.counit.app (F.obj X)) h := A.counit.natural h
      erw [hFf, hFrY, hnat, ← D.comp_assoc, A.left_triangle X, D.id_comp]

/-! ## 3. Part 2: Non-Enriched Quillen Adjunctions & Bousfield Localizations -/

private theorem q_preserves_weq (M : HomotopicalCat) {X Y : M.C.Obj}
    (f : M.C.Hom X Y) (hf : M.W f) : M.W (M.Q.map f) := by
  have hcomm : M.C.comp (M.Q.map f) (M.q.app Y) = M.C.comp (M.q.app X) f := M.q.natural f
  have hright : M.W (M.C.comp (M.q.app X) f) := M.w_comp (M.q_weq X) hf
  rw [← hcomm] at hright
  exact M.w_cancel_right (M.q_weq Y) hright

private theorem r_preserves_weq (N : HomotopicalCat) {X Y : N.C.Obj}
    (f : N.C.Hom X Y) (hf : N.W f) : N.W (N.R.map f) := by
  have hcomm : N.C.comp f (N.r.app Y) = N.C.comp (N.r.app X) (N.R.map f) := N.r.natural f
  have hleft : N.W (N.C.comp f (N.r.app Y)) := N.w_comp hf (N.r_weq Y)
  rw [hcomm] at hleft
  exact N.w_cancel_left (N.r_weq X) hleft

private theorem loc_F_Q_q_eq (M N : HomotopicalCat) (QA : QuillenAdj M N)
    (LM : Localization M) (LN : Localization N)
    (LF : S_mo_395357.Functor LM.Ho LN.Ho)
    (hLF : compFunctor LM.loc LF = compFunctor (compFunctor M.Q QA.F) LN.loc)
    (X : M.C.Obj) :
    LN.loc.map (QA.F.map (M.Q.map (M.q.app X))) =
    LN.loc.map (QA.F.map (M.q.app (M.Q.obj X))) := by
  have hqM : M.C.comp (M.Q.map (M.q.app X)) (M.q.app X) =
      M.C.comp (M.q.app (M.Q.obj X)) (M.q.app X) := M.q.natural (M.q.app X)
  have hlocM : LM.loc.map (M.Q.map (M.q.app X)) = LM.loc.map (M.q.app (M.Q.obj X)) := by
    apply isoInv_cancel_right (LM.inverts (M.q.app X) (M.q_weq X))
    have h1 : LM.Ho.comp (LM.loc.map (M.Q.map (M.q.app X))) (LM.loc.map (M.q.app X)) =
        LM.loc.map (M.C.comp (M.Q.map (M.q.app X)) (M.q.app X)) := (LM.loc.map_comp _ _).symm
    have h2 : LM.Ho.comp (LM.loc.map (M.q.app (M.Q.obj X))) (LM.loc.map (M.q.app X)) =
        LM.loc.map (M.C.comp (M.q.app (M.Q.obj X)) (M.q.app X)) := (LM.loc.map_comp _ _).symm
    erw [h1, h2, hqM]
  have hLF_eq : (compFunctor LM.loc LF).map (M.Q.map (M.q.app X)) =
      (compFunctor LM.loc LF).map (M.q.app (M.Q.obj X)) := by
    dsimp only [compFunctor]
    exact congrArg LF.map hlocM
  have hFQQ : LN.loc.map (QA.F.map (M.Q.map (M.Q.map (M.q.app X)))) =
      LN.loc.map (QA.F.map (M.Q.map (M.q.app (M.Q.obj X)))) := by
    have h1 := natIsoOfEq_natural hLF (M.Q.map (M.q.app X))
    have h2 := natIsoOfEq_natural hLF (M.q.app (M.Q.obj X))
    rw [hLF_eq] at h1
    have h3 : LN.Ho.comp (natIsoOfEq hLF (M.Q.obj (M.Q.obj X))).hom
        ((compFunctor (compFunctor M.Q QA.F) LN.loc).map (M.Q.map (M.q.app X))) =
      LN.Ho.comp (natIsoOfEq hLF (M.Q.obj (M.Q.obj X))).hom
        ((compFunctor (compFunctor M.Q QA.F) LN.loc).map (M.q.app (M.Q.obj X))) :=
      h1.symm.trans h2
    have hinv : IsoInv LN.Ho (natIsoOfEq hLF (M.Q.obj (M.Q.obj X))).hom :=
      ⟨(natIsoOfEq hLF _).inv, (natIsoOfEq hLF _).hom_inv, (natIsoOfEq hLF _).inv_hom⟩
    exact isoInv_cancel_left hinv h3
  have hnat1 : M.C.comp (M.Q.map (M.Q.map (M.q.app X))) (M.q.app (M.Q.obj X)) =
      M.C.comp (M.q.app (M.Q.obj (M.Q.obj X))) (M.Q.map (M.q.app X)) :=
    M.q.natural (M.Q.map (M.q.app X))
  have hnat2 : M.C.comp (M.Q.map (M.q.app (M.Q.obj X))) (M.q.app (M.Q.obj X)) =
      M.C.comp (M.q.app (M.Q.obj (M.Q.obj X))) (M.q.app (M.Q.obj X)) :=
    M.q.natural (M.q.app (M.Q.obj X))
  have hFqQQ_weq : N.W (QA.F.map (M.q.app (M.Q.obj (M.Q.obj X)))) :=
    QA.F_weq_cof (M.q_cof _) (M.q_cof _) _ (M.q_weq _)
  apply isoInv_cancel_left (LN.inverts _ hFqQQ_weq)
  have hL : LN.Ho.comp (LN.loc.map (QA.F.map (M.q.app (M.Q.obj (M.Q.obj X)))))
      (LN.loc.map (QA.F.map (M.Q.map (M.q.app X)))) =
      LN.loc.map (QA.F.map (M.C.comp (M.q.app (M.Q.obj (M.Q.obj X))) (M.Q.map (M.q.app X)))) := by
    erw [QA.F.map_comp, LN.loc.map_comp]
  have hR : LN.Ho.comp (LN.loc.map (QA.F.map (M.q.app (M.Q.obj (M.Q.obj X)))))
      (LN.loc.map (QA.F.map (M.q.app (M.Q.obj X)))) =
      LN.loc.map (QA.F.map (M.C.comp (M.q.app (M.Q.obj (M.Q.obj X))) (M.q.app (M.Q.obj X)))) := by
    erw [QA.F.map_comp, LN.loc.map_comp]
  erw [hL, hR, ← hnat1, ← hnat2, QA.F.map_comp, QA.F.map_comp, LN.loc.map_comp, LN.loc.map_comp, hFQQ]; rfl

private theorem loc_G_R_r_eq (M N : HomotopicalCat) (QA : QuillenAdj M N)
    (LM : Localization M) (LN : Localization N)
    (RG : S_mo_395357.Functor LN.Ho LM.Ho)
    (hRG : compFunctor LN.loc RG = compFunctor (compFunctor N.R QA.G) LM.loc)
    (Y : N.C.Obj) :
    LM.loc.map (QA.G.map (N.R.map (N.r.app Y))) =
    LM.loc.map (QA.G.map (N.r.app (N.R.obj Y))) := by
  have hrN : N.C.comp (N.r.app Y) (N.r.app (N.R.obj Y)) =
      N.C.comp (N.r.app Y) (N.R.map (N.r.app Y)) := N.r.natural (N.r.app Y)
  have hlocN : LN.loc.map (N.r.app (N.R.obj Y)) = LN.loc.map (N.R.map (N.r.app Y)) := by
    apply isoInv_cancel_left (LN.inverts (N.r.app Y) (N.r_weq Y))
    have h1 : LN.Ho.comp (LN.loc.map (N.r.app Y)) (LN.loc.map (N.r.app (N.R.obj Y))) =
        LN.loc.map (N.C.comp (N.r.app Y) (N.r.app (N.R.obj Y))) := (LN.loc.map_comp _ _).symm
    have h2 : LN.Ho.comp (LN.loc.map (N.r.app Y)) (LN.loc.map (N.R.map (N.r.app Y))) =
        LN.loc.map (N.C.comp (N.r.app Y) (N.R.map (N.r.app Y))) := (LN.loc.map_comp _ _).symm
    erw [h1, h2, hrN]
  have hRG_eq : (compFunctor LN.loc RG).map (N.r.app (N.R.obj Y)) =
      (compFunctor LN.loc RG).map (N.R.map (N.r.app Y)) := by
    dsimp only [compFunctor]
    exact congrArg RG.map hlocN
  have hGRR : LM.loc.map (QA.G.map (N.R.map (N.r.app (N.R.obj Y)))) =
      LM.loc.map (QA.G.map (N.R.map (N.R.map (N.r.app Y)))) := by
    have h1 := natIsoOfEq_natural hRG (N.r.app (N.R.obj Y))
    have h2 := natIsoOfEq_natural hRG (N.R.map (N.r.app Y))
    rw [hRG_eq] at h1
    have h3 : LM.Ho.comp (natIsoOfEq hRG (N.R.obj Y)).hom
        ((compFunctor (compFunctor N.R QA.G) LM.loc).map (N.r.app (N.R.obj Y))) =
      LM.Ho.comp (natIsoOfEq hRG (N.R.obj Y)).hom
        ((compFunctor (compFunctor N.R QA.G) LM.loc).map (N.R.map (N.r.app Y))) :=
      h1.symm.trans h2
    have hinv : IsoInv LM.Ho (natIsoOfEq hRG (N.R.obj Y)).hom :=
      ⟨(natIsoOfEq hRG _).inv, (natIsoOfEq hRG _).hom_inv, (natIsoOfEq hRG _).inv_hom⟩
    exact isoInv_cancel_left hinv h3
  have hnat1 : N.C.comp (N.r.app (N.R.obj Y)) (N.r.app (N.R.obj (N.R.obj Y))) =
      N.C.comp (N.r.app (N.R.obj Y)) (N.R.map (N.r.app (N.R.obj Y))) :=
    N.r.natural (N.r.app (N.R.obj Y))
  have hnat2 : N.C.comp (N.R.map (N.r.app Y)) (N.r.app (N.R.obj (N.R.obj Y))) =
      N.C.comp (N.r.app (N.R.obj Y)) (N.R.map (N.R.map (N.r.app Y))) :=
    N.r.natural (N.R.map (N.r.app Y))
  have hGrRR_weq : M.W (QA.G.map (N.r.app (N.R.obj (N.R.obj Y)))) :=
    QA.G_weq_fib (N.r_fib _) (N.r_fib _) _ (N.r_weq _)
  apply isoInv_cancel_right (LM.inverts _ hGrRR_weq)
  have hL : LM.Ho.comp (LM.loc.map (QA.G.map (N.R.map (N.r.app Y))))
      (LM.loc.map (QA.G.map (N.r.app (N.R.obj (N.R.obj Y))))) =
      LM.loc.map (QA.G.map (N.C.comp (N.R.map (N.r.app Y)) (N.r.app (N.R.obj (N.R.obj Y))))) := by
    erw [QA.G.map_comp, LM.loc.map_comp]
  have hR : LM.Ho.comp (LM.loc.map (QA.G.map (N.r.app (N.R.obj Y))))
      (LM.loc.map (QA.G.map (N.r.app (N.R.obj (N.R.obj Y))))) =
      LM.loc.map (QA.G.map (N.C.comp (N.r.app (N.R.obj Y)) (N.r.app (N.R.obj (N.R.obj Y))))) := by
    erw [QA.G.map_comp, LM.loc.map_comp]
  erw [hL, hR, hnat2, hnat1, QA.G.map_comp, QA.G.map_comp, LM.loc.map_comp, LM.loc.map_comp, hGRR]; rfl

private theorem derived_adjunction_and_bousfield
    (M N : HomotopicalCat) (QA : QuillenAdj M N)
    (LM : Localization M) (LN : Localization N) :
    ∃ (LF : S_mo_395357.Functor LM.Ho LN.Ho) (RG : S_mo_395357.Functor LN.Ho LM.Ho)
      (_ : Adjunction LF RG),
      (IsLeftBousfield QA → IsFullyFaithful RG) ∧
      (IsRightBousfield QA → IsFullyFaithful LF) := by
  let FQ_loc : S_mo_395357.Functor M.C LN.Ho := compFunctor (compFunctor M.Q QA.F) LN.loc
  let hFQ_weq : ∀ {X Y : M.C.Obj} (f : M.C.Hom X Y), M.W f → IsoInv LN.Ho (FQ_loc.map f) :=
    fun f hf => LN.inverts _ (QA.F_weq_cof (M.q_cof _) (M.q_cof _) _ (q_preserves_weq M f hf))
  let LF : S_mo_395357.Functor LM.Ho LN.Ho := LM.lift FQ_loc hFQ_weq
  have hLF : compFunctor LM.loc LF = FQ_loc := LM.lift_fac FQ_loc hFQ_weq
  let GR_loc : S_mo_395357.Functor N.C LM.Ho := compFunctor (compFunctor N.R QA.G) LM.loc
  let hGR_weq : ∀ {X Y : N.C.Obj} (f : N.C.Hom X Y), N.W f → IsoInv LM.Ho (GR_loc.map f) :=
    fun f hf => LM.inverts _ (QA.G_weq_fib (N.r_fib _) (N.r_fib _) _ (r_preserves_weq N f hf))
  let RG : S_mo_395357.Functor LN.Ho LM.Ho := LN.lift GR_loc hGR_weq
  have hRG : compFunctor LN.loc RG = GR_loc := LN.lift_fac GR_loc hGR_weq
  let eLF := natIsoOfEq hLF
  let eRG := natIsoOfEq hRG
  let η_pre : NatTrans (compFunctor LM.loc (idFunctor LM.Ho))
      (compFunctor LM.loc (compFunctor LF RG)) :=
    { app := fun X =>
        LM.Ho.comp (LM.inverts (M.q.app X) (M.q_weq X)).inv
          (LM.Ho.comp
            (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))))
            (LM.Ho.comp (eRG (QA.F.obj (M.Q.obj X))).inv (RG.map (eLF X).inv)))
      natural := by
        intro X Y f
        have hqinv :
            LM.Ho.comp (LM.loc.map f) (LM.inverts (M.q.app Y) (M.q_weq Y)).inv =
            LM.Ho.comp (LM.inverts (M.q.app X) (M.q_weq X)).inv (LM.loc.map (M.Q.map f)) := by
          apply isoInv_natural (LM.inverts _ (M.q_weq X)) (LM.inverts _ (M.q_weq Y))
          have h1 : LM.Ho.comp (LM.loc.map (M.q.app X)) (LM.loc.map f) =
              LM.loc.map (M.C.comp (M.q.app X) f) := (LM.loc.map_comp _ _).symm
          have h2 : LM.Ho.comp (LM.loc.map (M.Q.map f)) (LM.loc.map (M.q.app Y)) =
              LM.loc.map (M.C.comp (M.Q.map f) (M.q.app Y)) := (LM.loc.map_comp _ _).symm
          erw [h1, h2, M.q.natural f]; rfl
        have hmid :
            M.C.comp (M.Q.map f)
              (M.C.comp (QA.adj.unit.app (M.Q.obj Y)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj Y))))) =
            M.C.comp
              (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))
              (QA.G.map (N.R.map (QA.F.map (M.Q.map f)))) := by
          have h1 := QA.adj.unit.natural (M.Q.map f)
          have h2 := N.r.natural (QA.F.map (M.Q.map f))
          erw [← M.C.comp_assoc, h1, M.C.comp_assoc, M.C.comp_assoc,
            ← QA.G.map_comp, ← QA.G.map_comp, h2]; rfl
        have hRGnat := natIsoOfEq_inv_natural hRG (QA.F.map (M.Q.map f))
        have hLFnat := natIsoOfEq_inv_natural hLF f
        have hstep1 :
            LM.Ho.comp (LM.loc.map f)
              (LM.Ho.comp (LM.inverts (M.q.app Y) (M.q_weq Y)).inv
                (LM.Ho.comp (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj Y))
                  (QA.G.map (N.r.app (QA.F.obj (M.Q.obj Y))))))
                  (LM.Ho.comp (eRG (QA.F.obj (M.Q.obj Y))).inv (RG.map (eLF Y).inv)))) =
            LM.Ho.comp (LM.inverts (M.q.app X) (M.q_weq X)).inv
              (LM.Ho.comp (LM.Ho.comp (LM.loc.map (M.Q.map f))
                (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj Y))
                  (QA.G.map (N.r.app (QA.F.obj (M.Q.obj Y)))))))
                (LM.Ho.comp (eRG (QA.F.obj (M.Q.obj Y))).inv (RG.map (eLF Y).inv))) := by
          erw [← LM.Ho.comp_assoc, hqinv, LM.Ho.comp_assoc,
            ← LM.Ho.comp_assoc (LM.loc.map (M.Q.map f))]; rfl
        have hstep2 :
            LM.Ho.comp (LM.loc.map (M.Q.map f))
              (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj Y))
                (QA.G.map (N.r.app (QA.F.obj (M.Q.obj Y)))))) =
            LM.Ho.comp
              (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj X))
                (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))))
              (LM.loc.map (QA.G.map (N.R.map (QA.F.map (M.Q.map f))))) := by
          erw [← LM.loc.map_comp, hmid, LM.loc.map_comp]; rfl
        erw [hstep1, hstep2, LM.Ho.comp_assoc,
          ← LM.Ho.comp_assoc (LM.loc.map (QA.G.map (N.R.map (QA.F.map (M.Q.map f))))),
          hRGnat, LM.Ho.comp_assoc, ← RG.map_comp, hLFnat, RG.map_comp,
          LM.Ho.comp_assoc, LM.Ho.comp_assoc, LM.Ho.comp_assoc]; rfl }
  let η_bar : NatTrans (idFunctor LM.Ho) (compFunctor LF RG) := LM.liftNat η_pre
  let ε_pre : NatTrans (compFunctor LN.loc (compFunctor RG LF))
      (compFunctor LN.loc (idFunctor LN.Ho)) :=
    { app := fun Y =>
        LN.Ho.comp (LF.map (eRG Y).hom)
          (LN.Ho.comp (eLF (QA.G.obj (N.R.obj Y))).hom
            (LN.Ho.comp
              (LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
                (QA.adj.counit.app (N.R.obj Y))))
              (LN.inverts (N.r.app Y) (N.r_weq Y)).inv))
      natural := by
        intro X Y f
        have hRGnat := natIsoOfEq_natural hRG f
        have hLFnat := natIsoOfEq_natural hLF (QA.G.map (N.R.map f))
        have hmid :
            N.C.comp (QA.F.map (M.Q.map (QA.G.map (N.R.map f))))
              (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
                (QA.adj.counit.app (N.R.obj Y))) =
            N.C.comp
              (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj X))))
                (QA.adj.counit.app (N.R.obj X)))
              (N.R.map f) := by
          have h1 := M.q.natural (QA.G.map (N.R.map f))
          have h2 := QA.adj.counit.natural (N.R.map f)
          erw [← N.C.comp_assoc, ← QA.F.map_comp, h1, QA.F.map_comp, N.C.comp_assoc, h2,
            ← N.C.comp_assoc]; rfl
        have hrinv :
            LN.Ho.comp (LN.loc.map (N.R.map f)) (LN.inverts (N.r.app Y) (N.r_weq Y)).inv =
            LN.Ho.comp (LN.inverts (N.r.app X) (N.r_weq X)).inv (LN.loc.map f) := by
          apply isoInv_natural (LN.inverts _ (N.r_weq X)) (LN.inverts _ (N.r_weq Y))
          have h1 : LN.Ho.comp (LN.loc.map (N.r.app X)) (LN.loc.map (N.R.map f)) =
              LN.loc.map (N.C.comp (N.r.app X) (N.R.map f)) := (LN.loc.map_comp _ _).symm
          have h2 : LN.Ho.comp (LN.loc.map f) (LN.loc.map (N.r.app Y)) =
              LN.loc.map (N.C.comp f (N.r.app Y)) := (LN.loc.map_comp _ _).symm
          erw [h1, h2, ← N.r.natural f]; rfl
        have hstep1 :
            LN.Ho.comp (LF.map (RG.map (LN.loc.map f))) (LF.map (eRG Y).hom) =
            LN.Ho.comp (LF.map (eRG X).hom) (LF.map (LM.loc.map (QA.G.map (N.R.map f)))) := by
          erw [← LF.map_comp, hRGnat, LF.map_comp]; rfl
        have hstep2 :
            LN.Ho.comp (LN.loc.map (QA.F.map (M.Q.map (QA.G.map (N.R.map f)))))
              (LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
                (QA.adj.counit.app (N.R.obj Y)))) =
            LN.Ho.comp
              (LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj X))))
                (QA.adj.counit.app (N.R.obj X))))
              (LN.loc.map (N.R.map f)) := by
          erw [← LN.loc.map_comp, hmid, LN.loc.map_comp]; rfl
        erw [← LN.Ho.comp_assoc, hstep1, LN.Ho.comp_assoc,
          ← LN.Ho.comp_assoc (LF.map (LM.loc.map (QA.G.map (N.R.map f)))),
          hLFnat, LN.Ho.comp_assoc,
          ← LN.Ho.comp_assoc (LN.loc.map (QA.F.map (M.Q.map (QA.G.map (N.R.map f))))),
          hstep2, LN.Ho.comp_assoc, hrinv,
          LN.Ho.comp_assoc, LN.Ho.comp_assoc, LN.Ho.comp_assoc]; rfl }
  let ε_bar : NatTrans (compFunctor RG LF) (idFunctor LN.Ho) := LN.liftNat ε_pre
  have hleft_tri : ∀ Z : LM.Ho.Obj,
      LN.Ho.comp (LF.map (η_bar.app Z)) (ε_bar.app (LF.obj Z)) = LN.Ho.id (LF.obj Z) := by
    intro Z
    let lhsNat : NatTrans LF LF :=
      { app := fun U => LN.Ho.comp (LF.map (η_bar.app U)) (ε_bar.app (LF.obj U))
        natural := by
          intro Z₁ Z₂ g
          have h1 := η_bar.natural g
          have h2 := ε_bar.natural (LF.map g)
          erw [← LN.Ho.comp_assoc, ← LF.map_comp, h1, LF.map_comp, LN.Ho.comp_assoc, h2,
            ← LN.Ho.comp_assoc]; rfl }
    let rhsNat : NatTrans LF LF :=
      { app := fun U => LN.Ho.id (LF.obj U)
        natural := fun g => by rw [LN.Ho.comp_id, LN.Ho.id_comp] }
    have hnatEq : lhsNat = rhsNat := by
      apply LM.liftNat_uniq
      intro X
      change LN.Ho.comp (LF.map (η_bar.app (LM.loc.obj X))) (ε_bar.app (LF.obj (LM.loc.obj X))) =
        LN.Ho.id (LF.obj (LM.loc.obj X))
      rw [LM.liftNat_fac η_pre X]
      have hε_nat :
          LN.Ho.comp (LF.map (RG.map (eLF X).inv)) (ε_bar.app (LF.obj (LM.loc.obj X))) =
          LN.Ho.comp (ε_bar.app (LN.loc.obj (QA.F.obj (M.Q.obj X)))) (eLF X).inv :=
        ε_bar.natural (eLF X).inv
      have hqinvLF :
          LN.Ho.comp (LF.map (LM.inverts (M.q.app X) (M.q_weq X)).inv) (eLF (M.Q.obj X)).hom =
          LN.Ho.comp (eLF X).hom
            (LN.inverts (QA.F.map (M.Q.map (M.q.app X)))
              (QA.F_weq_cof (M.q_cof _) (M.q_cof _) _ (q_preserves_weq M _ (M.q_weq X)))).inv := by
        have h1 : LN.Ho.comp (LF.map (LM.loc.map (M.q.app X))) (eLF X).hom =
            LN.Ho.comp (eLF (M.Q.obj X)).hom (LN.loc.map (QA.F.map (M.Q.map (M.q.app X)))) :=
          natIsoOfEq_natural hLF (M.q.app X)
        let hinv1 : IsoInv LN.Ho (LF.map (LM.loc.map (M.q.app X))) :=
          ⟨LF.map (LM.inverts (M.q.app X) (M.q_weq X)).inv,
           by rw [← LF.map_comp, (LM.inverts _ _).hom_inv, LF.map_id],
           by rw [← LF.map_comp, (LM.inverts _ _).inv_hom, LF.map_id]⟩
        exact (isoInv_natural hinv1
          (LN.inverts _ (QA.F_weq_cof (M.q_cof _) (M.q_cof _) _ (q_preserves_weq M _ (M.q_weq X))))
          h1).symm
      have hmid_alg :
          N.C.comp (QA.F.map (M.Q.map (M.C.comp (QA.adj.unit.app (M.Q.obj X))
            (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))))
            (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj (QA.F.obj (M.Q.obj X))))))
              (QA.adj.counit.app (N.R.obj (QA.F.obj (M.Q.obj X))))) =
          N.C.comp (QA.F.map (M.q.app (M.Q.obj X))) (N.r.app (QA.F.obj (M.Q.obj X))) := by
        have h1 := M.q.natural (M.C.comp (QA.adj.unit.app (M.Q.obj X))
          (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))
        have h2 := QA.adj.counit.natural (N.r.app (QA.F.obj (M.Q.obj X)))
        have h3 := QA.adj.left_triangle (M.Q.obj X)
        erw [← N.C.comp_assoc, ← QA.F.map_comp, h1, QA.F.map_comp, N.C.comp_assoc,
          QA.F.map_comp, N.C.comp_assoc, h2,
          ← N.C.comp_assoc (QA.F.map (QA.adj.unit.app (M.Q.obj X))), h3, N.C.id_comp]; rfl
      have hmid_cancel :
          LN.Ho.comp
            (LN.inverts (QA.F.map (M.Q.map (M.q.app X)))
              (QA.F_weq_cof (M.q_cof _) (M.q_cof _) _ (q_preserves_weq M _ (M.q_weq X)))).inv
            (LN.Ho.comp
              (LN.loc.map (N.C.comp (QA.F.map (M.q.app (M.Q.obj X))) (N.r.app (QA.F.obj (M.Q.obj X)))))
              (LN.inverts (N.r.app (QA.F.obj (M.Q.obj X))) (N.r_weq _)).inv) =
          LN.Ho.id (LN.loc.obj (QA.F.obj (M.Q.obj X))) := by
        have hmc : LN.loc.map (N.C.comp (QA.F.map (M.q.app (M.Q.obj X))) (N.r.app (QA.F.obj (M.Q.obj X)))) =
            LN.Ho.comp (LN.loc.map (QA.F.map (M.q.app (M.Q.obj X))))
              (LN.loc.map (N.r.app (QA.F.obj (M.Q.obj X)))) := LN.loc.map_comp _ _
        erw [hmc, LN.Ho.comp_assoc, (LN.inverts (N.r.app _) _).hom_inv, LN.Ho.comp_id,
          ← loc_F_Q_q_eq M N QA LM LN LF hLF X, (LN.inverts (QA.F.map (M.Q.map (M.q.app X))) _).inv_hom]; rfl
      have hLF_mid := natIsoOfEq_natural hLF
        (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))
      have hstep1 :
          LN.Ho.comp (LF.map (η_pre.app X)) (ε_bar.app (LF.obj (LM.loc.obj X))) =
          LN.Ho.comp (LF.map (LM.inverts (M.q.app X) (M.q_weq X)).inv)
            (LN.Ho.comp (LF.map (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj X))
              (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))))
              (LN.Ho.comp (LF.map (eRG (QA.F.obj (M.Q.obj X))).inv)
                (LN.Ho.comp (LF.map (RG.map (eLF X).inv))
                  (ε_bar.app (LF.obj (LM.loc.obj X)))))) := by
        dsimp only [η_pre]
        erw [LF.map_comp, LF.map_comp, LF.map_comp, LN.Ho.comp_assoc, LN.Ho.comp_assoc,
          LN.Ho.comp_assoc]; rfl
      have hmid_loc :
          LN.Ho.comp (FQ_loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj X))
            (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))))
            (LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj (QA.F.obj (M.Q.obj X))))))
              (QA.adj.counit.app (N.R.obj (QA.F.obj (M.Q.obj X)))))) =
          LN.loc.map (N.C.comp (QA.F.map (M.q.app (M.Q.obj X))) (N.r.app (QA.F.obj (M.Q.obj X)))) := by
        dsimp only [FQ_loc, compFunctor]
        erw [← LN.loc.map_comp, hmid_alg]; rfl
      erw [hstep1, hε_nat, LN.liftNat_fac ε_pre (QA.F.obj (M.Q.obj X))]
      dsimp only [ε_pre]
      erw [← LN.Ho.comp_assoc (LF.map (eRG _).inv), ← LN.Ho.comp_assoc (LF.map (eRG _).inv),
        ← LF.map_comp, (eRG _).inv_hom, LF.map_id, LN.Ho.id_comp,
        ← LN.Ho.comp_assoc (LF.map (LM.loc.map _)),
        ← LN.Ho.comp_assoc (LF.map (LM.loc.map _)), hLF_mid,
        LN.Ho.comp_assoc (eLF (M.Q.obj X)).hom,
        ← LN.Ho.comp_assoc (LF.map (LM.inverts _ _).inv),
        ← LN.Ho.comp_assoc (LF.map (LM.inverts _ _).inv),
        hqinvLF, LN.Ho.comp_assoc (eLF X).hom, LN.Ho.comp_assoc (eLF X).hom,
        ← LN.Ho.comp_assoc (FQ_loc.map _), hmid_loc,
        hmid_cancel, LN.Ho.id_comp, (eLF X).hom_inv]; rfl
    exact congrFun (congrArg NatTrans.app hnatEq) Z
  have hright_tri : ∀ W : LN.Ho.Obj,
      LM.Ho.comp (η_bar.app (RG.obj W)) (RG.map (ε_bar.app W)) = LM.Ho.id (RG.obj W) := by
    intro W
    let lhsNat : NatTrans RG RG :=
      { app := fun U => LM.Ho.comp (η_bar.app (RG.obj U)) (RG.map (ε_bar.app U))
        natural := by
          intro W₁ W₂ g
          have h1 := η_bar.natural (RG.map g)
          have h2 := ε_bar.natural g
          erw [← LM.Ho.comp_assoc, h1, LM.Ho.comp_assoc, ← RG.map_comp, h2, RG.map_comp,
            ← LM.Ho.comp_assoc]; rfl }
    let rhsNat : NatTrans RG RG :=
      { app := fun U => LM.Ho.id (RG.obj U)
        natural := fun g => by rw [LM.Ho.comp_id, LM.Ho.id_comp] }
    have hnatEq : lhsNat = rhsNat := by
      apply LN.liftNat_uniq
      intro Y
      change LM.Ho.comp (η_bar.app (RG.obj (LN.loc.obj Y))) (RG.map (ε_bar.app (LN.loc.obj Y))) =
        LM.Ho.id (RG.obj (LN.loc.obj Y))
      rw [LN.liftNat_fac ε_pre Y]
      have hη_nat :
          LM.Ho.comp (η_bar.app (RG.obj (LN.loc.obj Y))) (RG.map (LF.map (eRG Y).hom)) =
          LM.Ho.comp (eRG Y).hom (η_bar.app (LM.loc.obj (QA.G.obj (N.R.obj Y)))) :=
        (η_bar.natural (eRG Y).hom).symm
      have hrinvRG :
          LM.Ho.comp (eRG (N.R.obj Y)).inv (RG.map (LN.inverts (N.r.app Y) (N.r_weq Y)).inv) =
          LM.Ho.comp
            (LM.inverts (QA.G.map (N.R.map (N.r.app Y)))
              (QA.G_weq_fib (N.r_fib _) (N.r_fib _) _ (r_preserves_weq N _ (N.r_weq Y)))).inv
            (eRG Y).inv := by
        have h1 : LM.Ho.comp (LM.loc.map (QA.G.map (N.R.map (N.r.app Y)))) (eRG (N.R.obj Y)).inv =
            LM.Ho.comp (eRG Y).inv (RG.map (LN.loc.map (N.r.app Y))) :=
          natIsoOfEq_inv_natural hRG (N.r.app Y)
        let hinv1 : IsoInv LM.Ho (RG.map (LN.loc.map (N.r.app Y))) :=
          ⟨RG.map (LN.inverts (N.r.app Y) (N.r_weq Y)).inv,
           by rw [← RG.map_comp, (LN.inverts _ _).hom_inv, RG.map_id],
           by rw [← RG.map_comp, (LN.inverts _ _).inv_hom, RG.map_id]⟩
        exact isoInv_natural
          (LM.inverts _ (QA.G_weq_fib (N.r_fib _) (N.r_fib _) _ (r_preserves_weq N _ (N.r_weq Y))))
          hinv1 h1
      have hmid_alg :
          M.C.comp
            (M.C.comp (QA.adj.unit.app (M.Q.obj (QA.G.obj (N.R.obj Y))))
              (QA.G.map (N.r.app (QA.F.obj (M.Q.obj (QA.G.obj (N.R.obj Y)))))))
            (QA.G.map (N.R.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
              (QA.adj.counit.app (N.R.obj Y))))) =
          M.C.comp (M.q.app (QA.G.obj (N.R.obj Y))) (QA.G.map (N.r.app (N.R.obj Y))) := by
        have h1 := N.r.natural (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
          (QA.adj.counit.app (N.R.obj Y)))
        have h2 := QA.adj.unit.natural (M.q.app (QA.G.obj (N.R.obj Y)))
        have h3 := QA.adj.right_triangle (N.R.obj Y)
        erw [M.C.comp_assoc, ← QA.G.map_comp, ← h1, QA.G.map_comp, ← M.C.comp_assoc,
          QA.G.map_comp, ← M.C.comp_assoc, ← h2, M.C.comp_assoc, M.C.comp_assoc,
          ← M.C.comp_assoc (QA.adj.unit.app (QA.G.obj (N.R.obj Y))), h3, M.C.id_comp]; rfl
      have hmid_cancel :
          LM.Ho.comp (LM.inverts (M.q.app (QA.G.obj (N.R.obj Y))) (M.q_weq _)).inv
            (LM.Ho.comp
              (LM.loc.map (M.C.comp (M.q.app (QA.G.obj (N.R.obj Y))) (QA.G.map (N.r.app (N.R.obj Y)))))
              (LM.inverts (QA.G.map (N.R.map (N.r.app Y)))
                (QA.G_weq_fib (N.r_fib _) (N.r_fib _) _ (r_preserves_weq N _ (N.r_weq Y)))).inv) =
          LM.Ho.id (LM.loc.obj (QA.G.obj (N.R.obj Y))) := by
        have hmc : LM.loc.map (M.C.comp (M.q.app (QA.G.obj (N.R.obj Y))) (QA.G.map (N.r.app (N.R.obj Y)))) =
            LM.Ho.comp (LM.loc.map (M.q.app (QA.G.obj (N.R.obj Y))))
              (LM.loc.map (QA.G.map (N.r.app (N.R.obj Y)))) := LM.loc.map_comp _ _
        erw [hmc, ← LM.Ho.comp_assoc, ← LM.Ho.comp_assoc,
          (LM.inverts (M.q.app _) _).inv_hom, LM.Ho.id_comp,
          ← loc_G_R_r_eq M N QA LM LN RG hRG Y, (LM.inverts (QA.G.map (N.R.map (N.r.app Y))) _).hom_inv]; rfl
      have hRG_mid := natIsoOfEq_inv_natural hRG
        (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y)))) (QA.adj.counit.app (N.R.obj Y)))
      have hstep1 :
          LM.Ho.comp (η_bar.app (RG.obj (LN.loc.obj Y))) (RG.map (ε_pre.app Y)) =
          LM.Ho.comp (LM.Ho.comp (η_bar.app (RG.obj (LN.loc.obj Y))) (RG.map (LF.map (eRG Y).hom)))
            (LM.Ho.comp (RG.map (eLF (QA.G.obj (N.R.obj Y))).hom)
              (LM.Ho.comp (RG.map (LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
                (QA.adj.counit.app (N.R.obj Y)))))
                (RG.map (LN.inverts (N.r.app Y) (N.r_weq Y)).inv))) := by
        dsimp only [ε_pre]
        erw [RG.map_comp, RG.map_comp, RG.map_comp, ← LM.Ho.comp_assoc]; rfl
      have hmid_loc :
          LM.Ho.comp
            (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj (QA.G.obj (N.R.obj Y))))
              (QA.G.map (N.r.app (QA.F.obj (M.Q.obj (QA.G.obj (N.R.obj Y))))))))
            (GR_loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
              (QA.adj.counit.app (N.R.obj Y)))) =
          LM.loc.map (M.C.comp (M.q.app (QA.G.obj (N.R.obj Y))) (QA.G.map (N.r.app (N.R.obj Y)))) := by
        dsimp only [GR_loc, compFunctor]
        erw [← LM.loc.map_comp, hmid_alg]; rfl
      erw [hstep1, hη_nat, LM.liftNat_fac η_pre (QA.G.obj (N.R.obj Y))]
      dsimp only [η_pre]
      erw [LM.Ho.comp_assoc (eRG Y).hom, LM.Ho.comp_assoc, LM.Ho.comp_assoc, LM.Ho.comp_assoc,
        ← LM.Ho.comp_assoc (RG.map (eLF _).inv), ← RG.map_comp, (eLF _).inv_hom,
        RG.map_id, LM.Ho.id_comp, ← LM.Ho.comp_assoc (eRG _).inv, ← hRG_mid,
        LM.Ho.comp_assoc (GR_loc.map _), hrinvRG,
        ← LM.Ho.comp_assoc (LM.loc.map _), hmid_loc,
        ← LM.Ho.comp_assoc (LM.loc.map _),
        ← LM.Ho.comp_assoc (LM.inverts (M.q.app _) _).inv,
        hmid_cancel, LM.Ho.id_comp, (eRG Y).hom_inv]; rfl
    exact congrFun (congrArg NatTrans.app hnatEq) W
  let dAdj : Adjunction LF RG :=
    { unit := η_bar
      counit := ε_bar
      left_triangle := hleft_tri
      right_triangle := hright_tri }
  refine ⟨LF, RG, dAdj, ?_, ?_⟩
  · intro hLB
    apply (right_ff_iff_counit_iso dAdj).mpr
    intro Z
    rcases LN.ess_surj Z with ⟨Y, ⟨eYZ⟩⟩
    apply natTrans_isIso_of_iso dAdj.counit eYZ
    change IsIso LN.Ho (ε_bar.app (LN.loc.obj Y))
    rw [LN.liftNat_fac ε_pre Y]
    have hweq : N.W (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
        (QA.adj.counit.app (N.R.obj Y))) := hLB (N.R.obj Y) (N.r_fib Y)
    exact isIso_comp (functor_map_isIso LF (isIso_of_iso (eRG Y)))
      (isIso_comp (isIso_of_iso (eLF (QA.G.obj (N.R.obj Y))))
        (isIso_comp (isIso_of_isoInv (LN.inverts _ hweq))
          (isIso_inv_of_isoInv (LN.inverts (N.r.app Y) (N.r_weq Y)))))
  · intro hRB
    apply (left_ff_iff_unit_iso dAdj).mpr
    intro Z
    rcases LM.ess_surj Z with ⟨X, ⟨eXZ⟩⟩
    apply natTrans_isIso_of_iso dAdj.unit eXZ
    change IsIso LM.Ho (η_bar.app (LM.loc.obj X))
    rw [LM.liftNat_fac η_pre X]
    have hweq : M.W (M.C.comp (QA.adj.unit.app (M.Q.obj X))
        (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))) := hRB (M.Q.obj X) (M.q_cof X)
    exact isIso_comp (isIso_inv_of_isoInv (LM.inverts (M.q.app X) (M.q_weq X)))
      (isIso_comp (isIso_of_isoInv (LM.inverts _ hweq))
        (isIso_comp (isIso_inv_of_iso (eRG (QA.F.obj (M.Q.obj X))))
          (functor_map_isIso RG (isIso_inv_of_iso (eLF X)))))

/-! ## 4. Part 3: Concrete Non-Simplicial Quillen Left Bousfield Localization -/

private def PairFinCat : Cat where
  Obj := Nat × Nat
  Hom X Y := (Fin X.1 → Fin Y.1) × (Fin X.2 → Fin Y.2)
  id _ := (fun i => i, fun j => j)
  comp f g := (fun i => g.1 (f.1 i), fun j => g.2 (f.2 j))
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def pairM : HomotopicalCat where
  C := PairFinCat
  W {X Y} _ := (X.1 = 0 ↔ Y.1 = 0) ∧ (X.2 = 0 ↔ Y.2 = 0)
  w_id _ := ⟨Iff.rfl, Iff.rfl⟩
  w_comp h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  w_cancel_left h1 h2 := ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  w_cancel_right h2 h12 := ⟨h12.1.trans h2.1.symm, h12.2.trans h2.2.symm⟩
  IsCof _ := True
  IsFib _ := True
  Q := idFunctor PairFinCat
  q := ⟨fun X => PairFinCat.id X, fun _ => rfl⟩
  q_cof _ := trivial
  q_weq _ := ⟨Iff.rfl, Iff.rfl⟩
  R := idFunctor PairFinCat
  r := ⟨fun X => PairFinCat.id X, fun _ => rfl⟩
  r_fib _ := trivial
  r_weq _ := ⟨Iff.rfl, Iff.rfl⟩

private def pairRN : S_mo_395357.Functor PairFinCat PairFinCat where
  obj X := (X.1, 1)
  map f := (f.1, fun j => j)
  map_id _ := rfl
  map_comp _ _ := rfl

private def pairN_toOne (X : PairFinCat.Obj) : PairFinCat.Hom X (X.1, 1) :=
  (fun i => i, fun _ => ⟨0, Nat.zero_lt_one⟩)

private def pairN : HomotopicalCat where
  C := PairFinCat
  W {X Y} _ := X.1 = 0 ↔ Y.1 = 0
  w_id _ := Iff.rfl
  w_comp h1 h2 := h1.trans h2
  w_cancel_left h1 h2 := h1.symm.trans h2
  w_cancel_right h2 h12 := h12.trans h2.symm
  IsCof _ := True
  IsFib X := X.2 = 1
  Q := idFunctor PairFinCat
  q := ⟨fun X => PairFinCat.id X, fun _ => rfl⟩
  q_cof _ := trivial
  q_weq _ := Iff.rfl
  R := pairRN
  r :=
    { app := pairN_toOne
      natural := by
        intro X Y f
        apply Prod.ext
        · rfl
        · funext _
          rfl }
  r_fib _ := rfl
  r_weq _ := Iff.rfl

private def canonFin (m₁ m₂ : Nat) (h : m₂ = 0 → m₁ = 0) : Fin m₁ → Fin m₂ :=
  match m₂ with
  | 0 => fun i => False.elim (Nat.not_lt_zero i.1 (h rfl ▸ i.2))
  | _ + 1 => fun _ => ⟨0, Nat.zero_lt_succ _⟩

private def collapseNat : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

private def collapseFin : (n : Nat) → Fin n → Fin (collapseNat n)
  | 0 => fun i => i
  | _ + 1 => fun _ => ⟨0, Nat.zero_lt_one⟩

private theorem collapseNat_eq_zero_iff (n : Nat) : n = 0 ↔ collapseNat n = 0 := by
  cases n <;> simp [collapseNat]

private theorem collapseFin_eq (n : Nat) (a b : Fin n) :
    collapseFin n a = collapseFin n b := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero a.1 a.2)
  | succ _ => rfl

private theorem fin_map_zero_imp {m₁ m₂ : Nat} (f : Fin m₁ → Fin m₂) (h0 : m₂ = 0) : m₁ = 0 := by
  cases m₁ with
  | zero => rfl
  | succ k => exact False.elim (Nat.not_lt_zero (f ⟨0, Nat.zero_lt_succ k⟩).1 (h0 ▸ (f ⟨0, Nat.zero_lt_succ k⟩).2))

private theorem pairM_hom_collapse {D : Cat} (H : S_mo_395357.Functor PairFinCat D)
    (hH : ∀ {X Y : PairFinCat.Obj} (f : PairFinCat.Hom X Y), pairM.W f → IsoInv D (H.map f))
    {X Y : PairFinCat.Obj} (f g : PairFinCat.Hom X Y) : H.map f = H.map g := by
  let Z : PairFinCat.Obj := (collapseNat Y.1, collapseNat Y.2)
  let u : PairFinCat.Hom Y Z := (collapseFin Y.1, collapseFin Y.2)
  have huW : pairM.W u := ⟨collapseNat_eq_zero_iff Y.1, collapseNat_eq_zero_iff Y.2⟩
  have huf : PairFinCat.comp f u = PairFinCat.comp g u := by
    apply Prod.ext
    · funext i; exact collapseFin_eq Y.1 (f.1 i) (g.1 i)
    · funext j; exact collapseFin_eq Y.2 (f.2 j) (g.2 j)
  let ui := (hH u huW).inv
  have hui1 := (hH u huW).hom_inv
  have hc1 : D.comp (H.map f) (H.map u) = H.map (PairFinCat.comp f u) := (H.map_comp f u).symm
  have hc2 : H.map (PairFinCat.comp g u) = D.comp (H.map g) (H.map u) := H.map_comp g u
  calc
    H.map f = D.comp (H.map f) (D.id (H.obj Y)) := (D.comp_id _).symm
    _ = D.comp (H.map f) (D.comp (H.map u) ui) := by rw [hui1]
    _ = D.comp (D.comp (H.map f) (H.map u)) ui := (D.comp_assoc _ _ _).symm
    _ = D.comp (H.map (PairFinCat.comp f u)) ui := by rw [hc1]
    _ = D.comp (H.map (PairFinCat.comp g u)) ui := by rw [huf]
    _ = D.comp (D.comp (H.map g) (H.map u)) ui := by rw [hc2]
    _ = D.comp (H.map g) (D.comp (H.map u) ui) := D.comp_assoc _ _ _
    _ = H.map g := by rw [hui1, D.comp_id]

private def pairHoM : Cat where
  Obj := Nat × Nat
  Hom X Y := PLift ((Y.1 = 0 → X.1 = 0) ∧ (Y.2 = 0 → X.2 = 0))
  id _ := ⟨⟨fun h => h, fun h => h⟩⟩
  comp f g := ⟨⟨fun h => f.down.1 (g.down.1 h), fun h => f.down.2 (g.down.2 h)⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def pairLocM : Localization pairM where
  Ho := pairHoM
  loc :=
    { obj := fun X => X
      map := fun f => ⟨⟨fin_map_zero_imp f.1, fin_map_zero_imp f.2⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  inverts _ hf := ⟨⟨⟨hf.1.mp, hf.2.mp⟩⟩, rfl, rfl⟩
  lift {D} H hH :=
    { obj := H.obj
      map := fun {X Y} f =>
        H.map ((canonFin X.1 Y.1 f.down.1, canonFin X.2 Y.2 f.down.2) : PairFinCat.Hom X Y)
      map_id := fun X => by
        have h1 := pairM_hom_collapse H hH
          ((canonFin X.1 X.1 (fun h => h), canonFin X.2 X.2 (fun h => h)) : PairFinCat.Hom X X)
          (PairFinCat.id X)
        exact h1.trans (H.map_id X)
      map_comp := fun {X Y Z} f g => by
        let f' : PairFinCat.Hom X Y := (canonFin X.1 Y.1 f.down.1, canonFin X.2 Y.2 f.down.2)
        let g' : PairFinCat.Hom Y Z := (canonFin Y.1 Z.1 g.down.1, canonFin Y.2 Z.2 g.down.2)
        let fg' : PairFinCat.Hom X Z :=
          (canonFin X.1 Z.1 (pairHoM.comp f g).down.1, canonFin X.2 Z.2 (pairHoM.comp f g).down.2)
        have h1 : H.map fg' = H.map (PairFinCat.comp f' g') := pairM_hom_collapse H hH fg' _
        exact h1.trans (H.map_comp f' g') }
  lift_fac {D} H hH := by
    cases H with
    | mk obj map map_id map_comp =>
      change S_mo_395357.Functor.mk obj
          (fun {X Y} f => map ((canonFin X.1 Y.1 (fin_map_zero_imp f.1),
            canonFin X.2 Y.2 (fin_map_zero_imp f.2)) : PairFinCat.Hom X Y)) _ _ =
        S_mo_395357.Functor.mk obj map map_id map_comp
      congr
      funext X Y f
      exact pairM_hom_collapse ⟨obj, map, map_id, map_comp⟩ hH _ f
  liftNat {D} {K L} α :=
    { app := α.app
      natural := fun {X Y} f =>
        α.natural ((canonFin X.1 Y.1 f.down.1, canonFin X.2 Y.2 f.down.2) : PairFinCat.Hom X Y) }
  liftNat_fac _ _ := rfl
  liftNat_uniq _ _ h := natTrans_ext h
  ess_surj Z := ⟨Z, ⟨⟨pairHoM.id Z, pairHoM.id Z, rfl, rfl⟩⟩⟩

private theorem pairN_hom_collapse {D : Cat} (H : S_mo_395357.Functor PairFinCat D)
    (hH : ∀ {X Y : PairFinCat.Obj} (f : PairFinCat.Hom X Y), pairN.W f → IsoInv D (H.map f))
    {X Y : PairFinCat.Obj} (f g : PairFinCat.Hom X Y) : H.map f = H.map g := by
  let Z : PairFinCat.Obj := (collapseNat Y.1, 1)
  let u : PairFinCat.Hom Y Z := (collapseFin Y.1, fun _ => ⟨0, Nat.zero_lt_one⟩)
  have huW : pairN.W u := collapseNat_eq_zero_iff Y.1
  have huf : PairFinCat.comp f u = PairFinCat.comp g u := by
    apply Prod.ext
    · funext i; exact collapseFin_eq Y.1 (f.1 i) (g.1 i)
    · funext _; rfl
  let ui := (hH u huW).inv
  have hui1 := (hH u huW).hom_inv
  have hc1 : D.comp (H.map f) (H.map u) = H.map (PairFinCat.comp f u) := (H.map_comp f u).symm
  have hc2 : H.map (PairFinCat.comp g u) = D.comp (H.map g) (H.map u) := H.map_comp g u
  calc
    H.map f = D.comp (H.map f) (D.id (H.obj Y)) := (D.comp_id _).symm
    _ = D.comp (H.map f) (D.comp (H.map u) ui) := by rw [hui1]
    _ = D.comp (D.comp (H.map f) (H.map u)) ui := (D.comp_assoc _ _ _).symm
    _ = D.comp (H.map (PairFinCat.comp f u)) ui := by rw [hc1]
    _ = D.comp (H.map (PairFinCat.comp g u)) ui := by rw [huf]
    _ = D.comp (D.comp (H.map g) (H.map u)) ui := by rw [hc2]
    _ = D.comp (H.map g) (D.comp (H.map u) ui) := D.comp_assoc _ _ _
    _ = H.map g := by rw [hui1, D.comp_id]

private def pairHoN : Cat where
  Obj := Nat × Nat
  Hom X Y := PLift (Y.1 = 0 → X.1 = 0)
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => f.down (g.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def pairLocN_loc : S_mo_395357.Functor PairFinCat pairHoN where
  obj X := X
  map f := ⟨fin_map_zero_imp f.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def pairLocN : Localization pairN where
  Ho := pairHoN
  loc := pairLocN_loc
  inverts _ hf := ⟨⟨hf.mp⟩, rfl, rfl⟩
  lift {D} H hH :=
    { obj := H.obj
      map := fun {X Y} f =>
        let m : PairFinCat.Hom X (Y.1, 1) :=
          (canonFin X.1 Y.1 f.down, fun _ => ⟨0, Nat.zero_lt_one⟩)
        D.comp (H.map m) (hH (pairN_toOne Y) Iff.rfl).inv
      map_id := fun X => by
        let m : PairFinCat.Hom X (X.1, 1) :=
          (canonFin X.1 X.1 (fun h => h), fun _ => ⟨0, Nat.zero_lt_one⟩)
        have h1 : H.map m = H.map (pairN_toOne X) := pairN_hom_collapse H hH m (pairN_toOne X)
        change D.comp (H.map m) (hH (pairN_toOne X) Iff.rfl).inv = D.id (H.obj X)
        rw [h1, (hH (pairN_toOne X) Iff.rfl).hom_inv]
      map_comp := fun {X Y Z} f g => by
        let mXY : PairFinCat.Hom X (Y.1, 1) :=
          (canonFin X.1 Y.1 f.down, fun _ => ⟨0, Nat.zero_lt_one⟩)
        let mYZ : PairFinCat.Hom Y (Z.1, 1) :=
          (canonFin Y.1 Z.1 g.down, fun _ => ⟨0, Nat.zero_lt_one⟩)
        let mXZ : PairFinCat.Hom X (Z.1, 1) :=
          (canonFin X.1 Z.1 (pairHoN.comp f g).down, fun _ => ⟨0, Nat.zero_lt_one⟩)
        let u : PairFinCat.Hom (Y.1, 1) (Z.1, 1) :=
          (canonFin Y.1 Z.1 g.down, fun _ => ⟨0, Nat.zero_lt_one⟩)
        have hcol1 : H.map mYZ = H.map (PairFinCat.comp (pairN_toOne Y) u) :=
          pairN_hom_collapse H hH mYZ _
        have hstep :
            D.comp (hH (pairN_toOne Y) Iff.rfl).inv (H.map mYZ) = H.map u := by
          erw [hcol1, H.map_comp, ← D.comp_assoc, (hH (pairN_toOne Y) Iff.rfl).inv_hom, D.id_comp]
        have hcol2 : H.map (PairFinCat.comp mXY u) = H.map mXZ :=
          pairN_hom_collapse H hH _ mXZ
        change D.comp (H.map mXZ) (hH (pairN_toOne Z) Iff.rfl).inv =
          D.comp (D.comp (H.map mXY) (hH (pairN_toOne Y) Iff.rfl).inv)
            (D.comp (H.map mYZ) (hH (pairN_toOne Z) Iff.rfl).inv)
        erw [D.comp_assoc, ← D.comp_assoc (hH (pairN_toOne Y) Iff.rfl).inv, hstep,
          ← D.comp_assoc, ← H.map_comp, hcol2] }
  lift_fac {D} H hH := by
    cases H with
    | mk obj map map_id map_comp =>
      change S_mo_395357.Functor.mk obj
          (fun {X Y} f =>
            D.comp (map ((canonFin X.1 Y.1 (fin_map_zero_imp f.1),
              fun _ => ⟨0, Nat.zero_lt_one⟩) : PairFinCat.Hom X (Y.1, 1)))
              (hH (pairN_toOne Y) Iff.rfl).inv) _ _ =
        S_mo_395357.Functor.mk obj map map_id map_comp
      congr
      funext X Y f
      let H' : S_mo_395357.Functor PairFinCat D := ⟨obj, map, map_id, map_comp⟩
      let m : PairFinCat.Hom X (Y.1, 1) :=
        (canonFin X.1 Y.1 (fin_map_zero_imp f.1), fun _ => ⟨0, Nat.zero_lt_one⟩)
      have h1 : map m = map (PairFinCat.comp f (pairN_toOne Y)) :=
        pairN_hom_collapse H' hH m _
      erw [h1, map_comp, D.comp_assoc, (hH (pairN_toOne Y) Iff.rfl).hom_inv, D.comp_id]
  liftNat {D} {K L} α :=
    { app := α.app
      natural := fun {X Y} f => by
        let Y1 : pairHoN.Obj := (Y.1, 1)
        let p : pairHoN.Hom Y Y1 := pairLocN_loc.map (pairN_toOne Y)
        let pinv : pairHoN.Hom Y1 Y := ⟨fun h => h⟩
        have hLp : IsoInv D (L.map p) :=
          ⟨L.map pinv,
           by
             have h1 : D.comp (L.map p) (L.map pinv) = L.map (pairHoN.comp p pinv) :=
               (L.map_comp p pinv).symm
             exact h1.trans (L.map_id Y),
           by
             have h2 : D.comp (L.map pinv) (L.map p) = L.map (pairHoN.comp pinv p) :=
               (L.map_comp pinv p).symm
             exact h2.trans (L.map_id Y1)⟩
        apply isoInv_cancel_right hLp
        let m : PairFinCat.Hom X Y1 :=
          (canonFin X.1 Y.1 f.down, fun _ => ⟨0, Nat.zero_lt_one⟩)
        have hnat1 : D.comp (K.map p) (α.app Y1) = D.comp (α.app Y) (L.map p) :=
          α.natural (pairN_toOne Y)
        have hnat2 : D.comp (K.map (pairHoN.comp f p)) (α.app Y1) =
            D.comp (α.app X) (L.map (pairHoN.comp f p)) :=
          α.natural m
        erw [D.comp_assoc, ← hnat1, ← D.comp_assoc, ← K.map_comp, hnat2, L.map_comp,
          ← D.comp_assoc]; rfl }
  liftNat_fac _ _ := rfl
  liftNat_uniq _ _ h := natTrans_ext h
  ess_surj Z := ⟨Z, ⟨⟨pairHoN.id Z, pairHoN.id Z, rfl, rfl⟩⟩⟩

private def i0Fin (n k : Nat) (hk : 0 < k) (i : Fin n) : Fin (n * k) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_right n hk)⟩

private def i1Fin (n k : Nat) (hk : 1 < k) (i : Fin n) : Fin (n * k) :=
  ⟨i.1 + n, by
    have h1 : i.1 + n < n + n := Nat.add_lt_add_right i.2 n
    have h2 : n + n = n * 2 := by
      rw [Nat.mul_succ, Nat.mul_one]
    have h3 : n * 2 ≤ n * k := Nat.mul_le_mul_left n hk
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

private def modFin (n k : Nat) (i : Fin (n * k)) : Fin n :=
  match n with
  | 0 => False.elim (Nat.not_lt_zero i.1 (by simpa using i.2))
  | m + 1 => ⟨i.1 % (m + 1), Nat.mod_lt i.1 (Nat.zero_lt_succ m)⟩

private theorem modFin_i0Fin (n k : Nat) (hk : 0 < k) (i : Fin n) :
    modFin n k (i0Fin n k hk i) = i := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero i.1 i.2)
  | succ m =>
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.2

private theorem modFin_i1Fin (n k : Nat) (hk : 1 < k) (i : Fin n) :
    modFin n k (i1Fin n k hk i) = i := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero i.1 i.2)
  | succ m =>
    apply Fin.ext
    change (i.1 + (m + 1)) % (m + 1) = i.1
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private theorem mul_pos_eq_zero_iff (n k : Nat) (hk : 0 < k) : n * k = 0 ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ m =>
      have hpos : 0 < (m + 1) * k := Nat.mul_pos (Nat.zero_lt_succ m) hk
      rw [h] at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
  · intro h
    rw [h]
    exact Nat.zero_mul k

private def cylM : HasCylTensor pairM where
  cyl X := (X.1 * 2, X.2 * 2)
  i0 X := (i0Fin X.1 2 (by decide), i0Fin X.2 2 (by decide))
  i1 X := (i1Fin X.1 2 (by decide), i1Fin X.2 2 (by decide))
  proj X := (modFin X.1 2, modFin X.2 2)
  proj_i0 X := by
    apply Prod.ext
    · funext i; exact modFin_i0Fin X.1 2 (by decide) i
    · funext j; exact modFin_i0Fin X.2 2 (by decide) j
  proj_i1 X := by
    apply Prod.ext
    · funext i; exact modFin_i1Fin X.1 2 (by decide) i
    · funext j; exact modFin_i1Fin X.2 2 (by decide) j
  proj_weq X := ⟨mul_pos_eq_zero_iff X.1 2 (by decide), mul_pos_eq_zero_iff X.2 2 (by decide)⟩

private def cylN : HasCylTensor pairN where
  cyl X := (X.1 * 2, X.2 * 3)
  i0 X := (i0Fin X.1 2 (by decide), i0Fin X.2 3 (by decide))
  i1 X := (i1Fin X.1 2 (by decide), i1Fin X.2 3 (by decide))
  proj X := (modFin X.1 2, modFin X.2 3)
  proj_i0 X := by
    apply Prod.ext
    · funext i; exact modFin_i0Fin X.1 2 (by decide) i
    · funext j; exact modFin_i0Fin X.2 3 (by decide) j
  proj_i1 X := by
    apply Prod.ext
    · funext i; exact modFin_i1Fin X.1 2 (by decide) i
    · funext j; exact modFin_i1Fin X.2 3 (by decide) j
  proj_weq X := mul_pos_eq_zero_iff X.1 2 (by decide)

private def pairBousfield : QuillenAdj pairM pairN where
  F := idFunctor PairFinCat
  G := idFunctor PairFinCat
  adj :=
    { unit := ⟨fun X => PairFinCat.id X, fun _ => rfl⟩
      counit := ⟨fun Y => PairFinCat.id Y, fun _ => rfl⟩
      left_triangle := fun _ => rfl
      right_triangle := fun _ => rfl }
  F_weq_cof _ _ _ hf := hf.1
  G_weq_fib {X Y} hX hY _ hf := by
    dsimp only [pairM, pairN, idFunctor] at hX hY hf ⊢
    exact ⟨hf, by rw [hX, hY]⟩

private theorem no_retract_fin3_fin2 (a : Fin 2 → Fin 3) (b : Fin 3 → Fin 2)
    (hba : ∀ j : Fin 3, a (b j) = j) : False := by
  have hinj : ∀ j₁ j₂ : Fin 3, b j₁ = b j₂ → j₁ = j₂ := by
    intro j₁ j₂ h
    have h1 := hba j₁
    have h2 := hba j₂
    rw [h] at h1
    exact h1.symm.trans h2
  let x0 : Fin 2 := b ⟨0, by decide⟩
  let x1 : Fin 2 := b ⟨1, by decide⟩
  let x2 : Fin 2 := b ⟨2, by decide⟩
  have h01 : x0 ≠ x1 := fun h => by
    have := congrArg Fin.val (hinj ⟨0, by decide⟩ ⟨1, by decide⟩ h)
    exact absurd this (by decide)
  have h02 : x0 ≠ x2 := fun h => by
    have := congrArg Fin.val (hinj ⟨0, by decide⟩ ⟨2, by decide⟩ h)
    exact absurd this (by decide)
  have h12 : x1 ≠ x2 := fun h => by
    have := congrArg Fin.val (hinj ⟨1, by decide⟩ ⟨2, by decide⟩ h)
    exact absurd this (by decide)
  rcases x0 with ⟨v0, hv0⟩
  rcases x1 with ⟨v1, hv1⟩
  rcases x2 with ⟨v2, hv2⟩
  match v0, v1, v2 with
  | 0, 0, _ => exact h01 rfl
  | 0, 1, 0 => exact h02 rfl
  | 0, 1, 1 => exact h12 rfl
  | 1, 0, 0 => exact h12 rfl
  | 1, 0, 1 => exact h02 rfl
  | 1, 1, _ => exact h01 rfl
  | _ + 2, _, _ => exact False.elim (Nat.not_le_of_gt hv0 (Nat.le_add_left 2 _))
  | _, _ + 2, _ => exact False.elim (Nat.not_le_of_gt hv1 (Nat.le_add_left 2 _))
  | _, _, _ + 2 => exact False.elim (Nat.not_le_of_gt hv2 (Nat.le_add_left 2 _))

private theorem pairBousfield_not_preserves_cyl :
    ¬ PreservesCylTensor cylM cylN pairBousfield.F := by
  intro hpres
  rcases hpres (1, 1) with ⟨e⟩
  have hba : ∀ j : Fin (1 * 3), e.hom.2 (e.inv.2 j) = j := fun j =>
    congrFun (congrArg Prod.snd e.inv_hom) j
  exact no_retract_fin3_fin2 e.hom.2 e.inv.2 hba

private theorem non_simplicial_bousfield_example :
    ∃ (M N : HomotopicalCat) (CM : HasCylTensor M) (CN : HasCylTensor N)
      (LM : Localization M) (LN : Localization N)
      (QA : QuillenAdj M N)
      (LF : S_mo_395357.Functor LM.Ho LN.Ho) (RG : S_mo_395357.Functor LN.Ho LM.Ho)
      (_ : Adjunction LF RG),
      IsLeftBousfield QA ∧
      (∃ (X Y : M.C.Obj) (f : M.C.Hom X Y),
        N.W (QA.F.map f) ∧ ¬ M.W f) ∧
      ¬ PreservesCylTensor CM CN QA.F ∧
      IsFullyFaithful RG := by
  rcases derived_adjunction_and_bousfield pairM pairN pairBousfield pairLocM pairLocN with
    ⟨LF, RG, dAdj, hLB_ff, _⟩
  have hLB : IsLeftBousfield pairBousfield := fun _ _ => Iff.rfl
  refine ⟨pairM, pairN, cylM, cylN, pairLocM, pairLocN, pairBousfield,
    LF, RG, dAdj, hLB, ?_, pairBousfield_not_preserves_cyl, hLB_ff hLB⟩
  refine ⟨(1, 0), (1, 1),
    (fun i => i, fun j => False.elim (Nat.not_lt_zero j.1 j.2)),
    Iff.rfl, ?_⟩
  intro hM
  have h10 : 1 = 0 := hM.2.mp rfl
  exact Nat.noConfusion h10

end OMA.P_mo_395357

theorem OMA.solution : type_of% @OMA.S_mo_395357.main :=
  ⟨fun A => ⟨OMA.P_mo_395357.right_ff_iff_counit_iso A,
             OMA.P_mo_395357.left_ff_iff_unit_iso A⟩,
   OMA.P_mo_395357.derived_adjunction_and_bousfield,
   OMA.P_mo_395357.non_simplicial_bousfield_example⟩
