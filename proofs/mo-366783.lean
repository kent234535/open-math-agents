import OMAStatements.S_mo_366783

/-!
# Proof of MathOverflow 366783: Coherence for Pseudomonads and Their Pseudoalgebras

We prove `OMA.S_mo_366783.main` from first principles with zero `Classical.choice`
(axioms `[propext, Quot.sound]` only):
1. Free resolution `F : (S A, μ_A) → P` for any pseudoalgebra `P`.
2. Strict transport of 2-monads, pseudoalgebras, and strict algebras along `StrictTwoIso`.
3. Cohomological obstruction on `GpdC2` with `C2GpdMonad`: a 2-cocycle pseudoalgebra on `1`
   is not equivalent in `PsAlg` to any strict algebra.
4. Ambient resolution in `CatTwoCat`: the 2-cocycle pseudoalgebra on `B(ℤ/2)` strictifies
   to an equivalent strict `C₂`-algebra on the 2-object `ℤ/4`-groupoid.
-/

namespace OMA.P_mo_366783

open OMA.S_mo_366783

universe u

-- ============================================================================
-- Section 1: General 2-Categorical Lemmas (Parts 1 & 2)
-- ============================================================================

private lemma eqToTwoCell_rfl (C : TwoCat.{u}) {a b : C.Obj} (f : C.Hom a b) :
    eqToTwoCell C (rfl : f = f) = C.id2 f := rfl

private lemma eqToTwoIso_hom (C : TwoCat.{u}) {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    (eqToTwoIso C h).hom = eqToTwoCell C h := by
  subst h; rfl

private lemma eqToTwoIso_inv (C : TwoCat.{u}) {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    (eqToTwoIso C h).inv = eqToTwoCell C h.symm := by
  subst h; rfl

private lemma eqToTwoCell_vcomp (C : TwoCat.{u}) {a b : C.Obj} {f g h : C.Hom a b}
    (e1 : f = g) (e2 : g = h) :
    C.vcomp (eqToTwoCell C e2) (eqToTwoCell C e1) = eqToTwoCell C (e1.trans e2) := by
  subst e1; subst e2; exact C.id2_vcomp _

private lemma hcomp_id2_eqToTwoCell (C : TwoCat.{u}) {a b c : C.Obj}
    (k : C.Hom b c) {f g : C.Hom a b} (e : f = g) :
    C.hcomp (C.id2 k) (eqToTwoCell C e) = eqToTwoCell C (congrArg (C.comp1 k) e) := by
  subst e; exact C.hcomp_id2 k f

private lemma heq_of_vcomp_eqToTwoCell (C : TwoCat.{u}) {a b : C.Obj}
    {f1 f2 g1 g2 : C.Hom a b} (hf : f1 = f2) (hg : g1 = g2)
    {x : C.TwoCell f1 g1} {y : C.TwoCell f2 g2}
    (h : C.vcomp (eqToTwoCell C hg) x = C.vcomp y (eqToTwoCell C hf)) :
    HEq x y := by
  subst hf; subst hg
  rw [eqToTwoCell_rfl, eqToTwoCell_rfl, C.id2_vcomp, C.vcomp_id2] at h
  exact heq_of_eq h

private lemma vcomp_eqToTwoCell_of_heq (C : TwoCat.{u}) {a b : C.Obj}
    {f1 f2 g1 g2 : C.Hom a b} (hf : f1 = f2) (hg : g1 = g2)
    {x : C.TwoCell f1 g1} {y : C.TwoCell f2 g2}
    (h : HEq x y) :
    C.vcomp (eqToTwoCell C hg) x = C.vcomp y (eqToTwoCell C hf) := by
  subst hf; subst hg
  rw [eqToTwoCell_rfl, eqToTwoCell_rfl, C.id2_vcomp, C.vcomp_id2]
  exact eq_of_heq h

private def castHom (C : TwoCat.{u}) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (f : C.Hom a b) : C.Hom a' b' := by
  subst ha; subst hb; exact f

private lemma castHom_heq (C : TwoCat.{u}) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (f : C.Hom a b) :
    HEq (castHom C ha hb f) f := by
  subst ha; subst hb; exact HEq.rfl

private def castTwoCell (C : TwoCat.{u}) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') {f g : C.Hom a b} {f' g' : C.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') (α : C.TwoCell f g) : C.TwoCell f' g' := by
  subst ha; subst hb
  cases eq_of_heq hf; cases eq_of_heq hg
  exact α

private lemma castTwoCell_heq (C : TwoCat.{u}) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') {f g : C.Hom a b} {f' g' : C.Hom a' b'}
    (hf : HEq f f') (hg : HEq g g') (α : C.TwoCell f g) :
    HEq (castTwoCell C ha hb hf hg α) α := by
  subst ha; subst hb
  cases eq_of_heq hf; cases eq_of_heq hg
  exact HEq.rfl

private lemma comp1_heq (C : TwoCat.{u}) {a1 a2 b1 b2 c1 c2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
    {g1 : C.Hom b1 c1} {g2 : C.Hom b2 c2} (hg : HEq g1 g2)
    {f1 : C.Hom a1 b1} {f2 : C.Hom a2 b2} (hf : HEq f1 f2) :
    HEq (C.comp1 g1 f1) (C.comp1 g2 f2) := by
  subst ha; subst hb; subst hc
  cases eq_of_heq hg; cases eq_of_heq hf
  exact HEq.rfl

private lemma map1_heq {C D : TwoCat.{u}} (F : TwoFunctor C D) {a1 a2 b1 b2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2)
    {f1 : C.Hom a1 b1} {f2 : C.Hom a2 b2} (hf : HEq f1 f2) :
    HEq (F.map1 f1) (F.map1 f2) := by
  subst ha; subst hb
  cases eq_of_heq hf
  exact HEq.rfl

private lemma eta_heq {C : TwoCat.{u}} (S : TwoMonad C) {a b : C.Obj} (h : a = b) :
    HEq (S.η a) (S.η b) := by
  subst h; exact HEq.rfl

private lemma mu_heq {C : TwoCat.{u}} (S : TwoMonad C) {a b : C.Obj} (h : a = b) :
    HEq (S.μ a) (S.μ b) := by
  subst h; exact HEq.rfl

private lemma vcomp_heq (C : TwoCat.{u}) {a1 a2 b1 b2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2)
    {f1 g1 h1 : C.Hom a1 b1} {f2 g2 h2 : C.Hom a2 b2}
    (hf : HEq f1 f2) (hg : HEq g1 g2) (hh : HEq h1 h2)
    {β1 : C.TwoCell g1 h1} {β2 : C.TwoCell g2 h2} (hβ : HEq β1 β2)
    {α1 : C.TwoCell f1 g1} {α2 : C.TwoCell f2 g2} (hα : HEq α1 α2) :
    HEq (C.vcomp β1 α1) (C.vcomp β2 α2) := by
  subst ha; subst hb
  cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hh
  cases eq_of_heq hβ; cases eq_of_heq hα
  exact HEq.rfl

private lemma hcomp_heq (C : TwoCat.{u}) {a1 a2 b1 b2 c1 c2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
    {g1 g1' : C.Hom b1 c1} {g2 g2' : C.Hom b2 c2}
    (hg : HEq g1 g2) (hg' : HEq g1' g2')
    {f1 f1' : C.Hom a1 b1} {f2 f2' : C.Hom a2 b2}
    (hf : HEq f1 f2) (hf' : HEq f1' f2')
    {β1 : C.TwoCell g1 g1'} {β2 : C.TwoCell g2 g2'} (hβ : HEq β1 β2)
    {α1 : C.TwoCell f1 f1'} {α2 : C.TwoCell f2 f2'} (hα : HEq α1 α2) :
    HEq (C.hcomp β1 α1) (C.hcomp β2 α2) := by
  subst ha; subst hb; subst hc
  cases eq_of_heq hg; cases eq_of_heq hg'
  cases eq_of_heq hf; cases eq_of_heq hf'
  cases eq_of_heq hβ; cases eq_of_heq hα
  exact HEq.rfl

private lemma id2_heq (C : TwoCat.{u}) {a1 a2 b1 b2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2)
    {f1 : C.Hom a1 b1} {f2 : C.Hom a2 b2} (hf : HEq f1 f2) :
    HEq (C.id2 f1) (C.id2 f2) := by
  subst ha; subst hb
  cases eq_of_heq hf
  exact HEq.rfl

private lemma eqToTwoCell_heq (C : TwoCat.{u}) {a1 a2 b1 b2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2)
    {f1 g1 : C.Hom a1 b1} {f2 g2 : C.Hom a2 b2}
    (hf : HEq f1 f2) (hg : HEq g1 g2) (h1 : f1 = g1) (h2 : f2 = g2) :
    HEq (eqToTwoCell C h1) (eqToTwoCell C h2) := by
  subst ha; subst hb
  cases eq_of_heq hf; cases eq_of_heq hg
  rfl

private lemma map2_heq {C D : TwoCat.{u}} (F : TwoFunctor C D) {a1 a2 b1 b2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2)
    {f1 g1 : C.Hom a1 b1} {f2 g2 : C.Hom a2 b2}
    (hf : HEq f1 f2) (hg : HEq g1 g2)
    {α1 : C.TwoCell f1 g1} {α2 : C.TwoCell f2 g2} (hα : HEq α1 α2) :
    HEq (F.map2 α1) (F.map2 α2) := by
  subst ha; subst hb
  cases eq_of_heq hf; cases eq_of_heq hg
  cases eq_of_heq hα
  exact HEq.rfl

private lemma map2_eqToTwoCell {C D : TwoCat.{u}} (F : TwoFunctor C D)
    {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    F.map2 (eqToTwoCell C h) = eqToTwoCell D (congrArg F.map1 h) := by
  subst h; exact F.map2_id f

private lemma map2_hcomp_heq {C D : TwoCat.{u}} (F : TwoFunctor C D)
    {a b c : C.Obj} {g1 g2 : C.Hom b c} {f1 f2 : C.Hom a b}
    (β : C.TwoCell g1 g2) (α : C.TwoCell f1 f2) :
    HEq (F.map2 (C.hcomp β α)) (D.hcomp (F.map2 β) (F.map2 α)) :=
  heq_of_vcomp_eqToTwoCell D (F.map1_comp g1 f1) (F.map1_comp g2 f2) (F.map2_hcomp β α)

private lemma vcomp_map2_heq {C D : TwoCat.{u}} (F : TwoFunctor C D)
    {a1 b1 : D.Obj} {a2 b2 : C.Obj}
    (ha : a1 = F.obj a2) (hb : b1 = F.obj b2)
    {f1 g1 h1 : D.Hom a1 b1} {f2 g2 h2 : C.Hom a2 b2}
    (hf : HEq f1 (F.map1 f2)) (hg : HEq g1 (F.map1 g2)) (hh : HEq h1 (F.map1 h2))
    {β1 : D.TwoCell g1 h1} {β2 : C.TwoCell g2 h2} (hβ : HEq β1 (F.map2 β2))
    {α1 : D.TwoCell f1 g1} {α2 : C.TwoCell f2 g2} (hα : HEq α1 (F.map2 α2)) :
    HEq (D.vcomp β1 α1) (F.map2 (C.vcomp β2 α2)) := by
  rw [F.map2_vcomp]
  exact vcomp_heq D ha hb hf hg hh hβ hα

private lemma eqToTwoCell_map2_heq {C D : TwoCat.{u}} (F : TwoFunctor C D)
    {a1 b1 : D.Obj} {a2 b2 : C.Obj}
    (ha : a1 = F.obj a2) (hb : b1 = F.obj b2)
    {f1 g1 : D.Hom a1 b1} {f2 g2 : C.Hom a2 b2}
    (hf : HEq f1 (F.map1 f2)) (hg : HEq g1 (F.map1 g2))
    (e1 : f1 = g1) (e2 : f2 = g2) :
    HEq (eqToTwoCell D e1) (F.map2 (eqToTwoCell C e2)) := by
  rw [map2_eqToTwoCell]
  exact eqToTwoCell_heq D ha hb hf hg e1 (congrArg F.map1 e2)

-- ============================================================================
-- Section 2: Part 1 — Free Resolution of Any Pseudoalgebra
-- ============================================================================

private theorem part1 (C : TwoCat.{u}) (S : TwoMonad C) (P : PseudoAlg S) :
    ∃ F : PseudoAlgMor (StrictAlg.toPseudoAlg (freeStrictAlg S P.carrier)) P,
      F.mor = P.act ∧
      Nonempty (TwoIso C (C.id1 P.carrier) (C.comp1 F.mor (S.η P.carrier))) := by
  refine ⟨{
    mor := P.act
    structIso := P.γ
    unit_coh := by
      dsimp only [StrictAlg.toPseudoAlg, freeStrictAlg]
      rw [eqToTwoIso_hom, hcomp_id2_eqToTwoCell]
      have hP := P.unit_coh
      dsimp only at hP
      have hL :
          C.vcomp (eqToTwoCell C (C.comp1_id1 P.act).symm)
            (C.vcomp (eqToTwoCell C (C.id1_comp1 P.act))
              (C.vcomp (C.hcomp P.ι.inv (C.id2 P.act))
                (C.vcomp (eqToTwoCell C (by rw [C.assoc1, S.η_nat1, ← C.assoc1]))
                  (C.vcomp (C.hcomp P.γ.inv (C.id2 (S.η (S.T.obj P.carrier))))
                    (C.vcomp (eqToTwoCell C (C.assoc1 P.act (S.μ P.carrier) (S.η (S.T.obj P.carrier))).symm)
                      (eqToTwoCell C (congrArg (C.comp1 P.act) (S.left_unit P.carrier).symm))))))) =
          C.vcomp (eqToTwoCell C (C.comp1_id1 P.act).symm)
            (C.vcomp
              (C.vcomp (eqToTwoCell C (C.id1_comp1 P.act))
                (C.vcomp (C.hcomp P.ι.inv (C.id2 P.act))
                  (C.vcomp (eqToTwoCell C (by rw [C.assoc1, S.η_nat1, ← C.assoc1]))
                    (C.vcomp (C.hcomp P.γ.inv (C.id2 (S.η (S.T.obj P.carrier))))
                      (C.vcomp (eqToTwoCell C (C.assoc1 P.act (S.μ P.carrier) (S.η (S.T.obj P.carrier))).symm)
                        (eqToTwoCell C (by rw [S.left_unit, C.comp1_id1] :
                          C.comp1 P.act (C.comp1 (S.μ P.carrier) (S.η (S.T.obj P.carrier))) = P.act).symm))))))
              (eqToTwoCell C (C.comp1_id1 P.act))) := by
        simp only [C.vassoc, eqToTwoCell_vcomp]
      rw [hL, hP, C.id2_vcomp, eqToTwoCell_vcomp]
      rfl
    mul_coh := by
      dsimp only [StrictAlg.toPseudoAlg, freeStrictAlg]
      rw [eqToTwoIso_hom, hcomp_id2_eqToTwoCell]
      exact P.assoc_coh.symm
  }, rfl, ⟨P.ι⟩⟩

-- ============================================================================
-- Section 3: Part 2 — Strict Transport Across Strict 2-Isomorphisms
-- ============================================================================

private def compTwoFunctor {C D E : TwoCat.{u}} (G : TwoFunctor D E) (F : TwoFunctor C D) :
    TwoFunctor C E where
  obj := fun a => G.obj (F.obj a)
  map1 := fun f => G.map1 (F.map1 f)
  map1_id := fun a => by rw [F.map1_id, G.map1_id]
  map1_comp := fun g f => by rw [F.map1_comp, G.map1_comp]
  map2 := fun α => G.map2 (F.map2 α)
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  map2_hcomp := fun β α => by
    apply vcomp_eqToTwoCell_of_heq
    exact (map2_heq G rfl rfl (heq_of_eq (F.map1_comp _ _)) (heq_of_eq (F.map1_comp _ _))
      (map2_hcomp_heq F β α)).trans (map2_hcomp_heq G (F.map2 β) (F.map2 α))

private def transportTwoMonad {C D : TwoCat.{u}} (e : StrictTwoIso C D) (S : TwoMonad C) :
    TwoMonad D where
  T := compTwoFunctor e.toFun (compTwoFunctor S.T e.invFun)
  η := fun d => castHom D (e.right_inv_obj d) rfl (e.toFun.map1 (S.η (e.invFun.obj d)))
  η_nat1 := fun {d1 d2} f => by
    apply eq_of_heq
    have h1 : HEq (D.comp1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))
          (castHom D (e.right_inv_obj d1) rfl (e.toFun.map1 (S.η (e.invFun.obj d1)))))
        (D.comp1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))
          (e.toFun.map1 (S.η (e.invFun.obj d1)))) :=
      comp1_heq D (e.right_inv_obj d1).symm rfl rfl HEq.rfl
        (castHom_heq D (e.right_inv_obj d1) rfl _)
    have h2 : D.comp1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))
          (e.toFun.map1 (S.η (e.invFun.obj d1))) =
        D.comp1 (e.toFun.map1 (S.η (e.invFun.obj d2)))
          (e.toFun.map1 (e.invFun.map1 f)) := by
      rw [← e.toFun.map1_comp, S.η_nat1, e.toFun.map1_comp]
    have h3 : HEq (D.comp1 (e.toFun.map1 (S.η (e.invFun.obj d2)))
          (e.toFun.map1 (e.invFun.map1 f)))
        (D.comp1 (castHom D (e.right_inv_obj d2) rfl (e.toFun.map1 (S.η (e.invFun.obj d2)))) f) :=
      comp1_heq D (e.right_inv_obj d1) (e.right_inv_obj d2) rfl
        (castHom_heq D (e.right_inv_obj d2) rfl _).symm
        (e.right_inv_map1 f)
    exact h1.trans ((heq_of_eq h2).trans h3)
  η_nat2 := fun {d1 d2} {f g} α => by
    apply vcomp_eqToTwoCell_of_heq
    have hη1 := castHom_heq D (e.right_inv_obj d1) rfl (e.toFun.map1 (S.η (e.invFun.obj d1)))
    have hη2 := castHom_heq D (e.right_inv_obj d2) rfl (e.toFun.map1 (S.η (e.invFun.obj d2)))
    have hL : HEq (D.hcomp (e.toFun.map2 (S.T.map2 (e.invFun.map2 α)))
          (D.id2 (castHom D (e.right_inv_obj d1) rfl (e.toFun.map1 (S.η (e.invFun.obj d1))))))
        (e.toFun.map2 (C.hcomp (S.T.map2 (e.invFun.map2 α)) (C.id2 (S.η (e.invFun.obj d1))))) := by
      refine (hcomp_heq D (e.right_inv_obj d1).symm rfl rfl HEq.rfl HEq.rfl hη1 hη1 HEq.rfl
        (id2_heq D (e.right_inv_obj d1).symm rfl hη1)).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun _ _).symm
    have hM : HEq (e.toFun.map2 (C.hcomp (S.T.map2 (e.invFun.map2 α)) (C.id2 (S.η (e.invFun.obj d1)))))
        (e.toFun.map2 (C.hcomp (C.id2 (S.η (e.invFun.obj d2))) (e.invFun.map2 α))) :=
      map2_heq e.toFun rfl rfl (heq_of_eq (S.η_nat1 _)) (heq_of_eq (S.η_nat1 _))
        (heq_of_vcomp_eqToTwoCell C (S.η_nat1 _) (S.η_nat1 _) (S.η_nat2 (e.invFun.map2 α)))
    have hR : HEq (e.toFun.map2 (C.hcomp (C.id2 (S.η (e.invFun.obj d2))) (e.invFun.map2 α)))
        (D.hcomp (D.id2 (castHom D (e.right_inv_obj d2) rfl (e.toFun.map1 (S.η (e.invFun.obj d2))))) α) := by
      refine (map2_hcomp_heq e.toFun _ _).trans ?_
      rw [e.toFun.map2_id]
      exact hcomp_heq D (e.right_inv_obj d1) (e.right_inv_obj d2) rfl
        hη2.symm hη2.symm (e.right_inv_map1 f) (e.right_inv_map1 g)
        (id2_heq D (e.right_inv_obj d2) rfl hη2.symm)
        (e.right_inv_map2 α)
    exact hL.trans (hM.trans hR)
  μ := fun d =>
    castHom D (congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm) rfl
      (e.toFun.map1 (S.μ (e.invFun.obj d)))
  μ_nat1 := fun {d1 d2} f => by
    apply eq_of_heq
    have hdom1 : e.toFun.obj (S.T.obj (S.T.obj (e.invFun.obj d1))) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj (e.invFun.obj d1))))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm
    have hdom2 : e.toFun.obj (S.T.obj (S.T.obj (e.invFun.obj d2))) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj (e.invFun.obj d2))))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm
    have h1 : HEq (D.comp1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))
          (castHom D hdom1 rfl (e.toFun.map1 (S.μ (e.invFun.obj d1)))))
        (D.comp1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))
          (e.toFun.map1 (S.μ (e.invFun.obj d1)))) :=
      comp1_heq D hdom1.symm rfl rfl HEq.rfl (castHom_heq D hdom1 rfl _)
    have h2 : D.comp1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))
          (e.toFun.map1 (S.μ (e.invFun.obj d1))) =
        D.comp1 (e.toFun.map1 (S.μ (e.invFun.obj d2)))
          (e.toFun.map1 (S.T.map1 (S.T.map1 (e.invFun.map1 f)))) := by
      rw [← e.toFun.map1_comp, S.μ_nat1, e.toFun.map1_comp]
    have hTTf : HEq (e.toFun.map1 (S.T.map1 (S.T.map1 (e.invFun.map1 f))))
        (e.toFun.map1 (S.T.map1 (e.invFun.map1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))))) :=
      map1_heq e.toFun (congrArg S.T.obj (e.left_inv_obj _).symm)
        (congrArg S.T.obj (e.left_inv_obj _).symm)
        (map1_heq S.T (e.left_inv_obj _).symm (e.left_inv_obj _).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 f))).symm)
    have h3 : HEq (D.comp1 (e.toFun.map1 (S.μ (e.invFun.obj d2)))
          (e.toFun.map1 (S.T.map1 (S.T.map1 (e.invFun.map1 f)))))
        (D.comp1 (castHom D hdom2 rfl (e.toFun.map1 (S.μ (e.invFun.obj d2))))
          (e.toFun.map1 (S.T.map1 (e.invFun.map1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f))))))) :=
      comp1_heq D hdom1 hdom2 rfl (castHom_heq D hdom2 rfl _).symm hTTf
    exact h1.trans ((heq_of_eq h2).trans h3)
  μ_nat2 := fun {d1 d2} {f g} α => by
    apply vcomp_eqToTwoCell_of_heq
    have hdom1 : e.toFun.obj (S.T.obj (S.T.obj (e.invFun.obj d1))) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj (e.invFun.obj d1))))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm
    have hdom2 : e.toFun.obj (S.T.obj (S.T.obj (e.invFun.obj d2))) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj (e.invFun.obj d2))))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm
    have hμ1 := castHom_heq D hdom1 rfl (e.toFun.map1 (S.μ (e.invFun.obj d1)))
    have hμ2 := castHom_heq D hdom2 rfl (e.toFun.map1 (S.μ (e.invFun.obj d2)))
    have hL : HEq (D.hcomp (e.toFun.map2 (S.T.map2 (e.invFun.map2 α)))
          (D.id2 (castHom D hdom1 rfl (e.toFun.map1 (S.μ (e.invFun.obj d1))))))
        (e.toFun.map2 (C.hcomp (S.T.map2 (e.invFun.map2 α)) (C.id2 (S.μ (e.invFun.obj d1))))) := by
      refine (hcomp_heq D hdom1.symm rfl rfl HEq.rfl HEq.rfl hμ1 hμ1 HEq.rfl
        (id2_heq D hdom1.symm rfl hμ1)).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun _ _).symm
    have hM : HEq (e.toFun.map2 (C.hcomp (S.T.map2 (e.invFun.map2 α)) (C.id2 (S.μ (e.invFun.obj d1)))))
        (e.toFun.map2 (C.hcomp (C.id2 (S.μ (e.invFun.obj d2))) (S.T.map2 (S.T.map2 (e.invFun.map2 α))))) :=
      map2_heq e.toFun rfl rfl (heq_of_eq (S.μ_nat1 _)) (heq_of_eq (S.μ_nat1 _))
        (heq_of_vcomp_eqToTwoCell C (S.μ_nat1 _) (S.μ_nat1 _) (S.μ_nat2 (e.invFun.map2 α)))
    have hTTf : HEq (e.toFun.map1 (S.T.map1 (S.T.map1 (e.invFun.map1 f))))
        (e.toFun.map1 (S.T.map1 (e.invFun.map1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 f)))))) :=
      map1_heq e.toFun (congrArg S.T.obj (e.left_inv_obj _).symm)
        (congrArg S.T.obj (e.left_inv_obj _).symm)
        (map1_heq S.T (e.left_inv_obj _).symm (e.left_inv_obj _).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 f))).symm)
    have hTTg : HEq (e.toFun.map1 (S.T.map1 (S.T.map1 (e.invFun.map1 g))))
        (e.toFun.map1 (S.T.map1 (e.invFun.map1 (e.toFun.map1 (S.T.map1 (e.invFun.map1 g)))))) :=
      map1_heq e.toFun (congrArg S.T.obj (e.left_inv_obj _).symm)
        (congrArg S.T.obj (e.left_inv_obj _).symm)
        (map1_heq S.T (e.left_inv_obj _).symm (e.left_inv_obj _).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 g))).symm)
    have hTTα : HEq (e.toFun.map2 (S.T.map2 (S.T.map2 (e.invFun.map2 α))))
        (e.toFun.map2 (S.T.map2 (e.invFun.map2 (e.toFun.map2 (S.T.map2 (e.invFun.map2 α)))))) :=
      map2_heq e.toFun (congrArg S.T.obj (e.left_inv_obj _).symm)
        (congrArg S.T.obj (e.left_inv_obj _).symm)
        (map1_heq S.T (e.left_inv_obj _).symm (e.left_inv_obj _).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 f))).symm)
        (map1_heq S.T (e.left_inv_obj _).symm (e.left_inv_obj _).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 g))).symm)
        (map2_heq S.T (e.left_inv_obj _).symm (e.left_inv_obj _).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 f))).symm
          (e.left_inv_map1 (S.T.map1 (e.invFun.map1 g))).symm
          (e.left_inv_map2 (S.T.map2 (e.invFun.map2 α))).symm)
    have hR : HEq (e.toFun.map2 (C.hcomp (C.id2 (S.μ (e.invFun.obj d2)))
          (S.T.map2 (S.T.map2 (e.invFun.map2 α)))))
        (D.hcomp (D.id2 (castHom D hdom2 rfl (e.toFun.map1 (S.μ (e.invFun.obj d2)))))
          (e.toFun.map2 (S.T.map2 (e.invFun.map2 (e.toFun.map2 (S.T.map2 (e.invFun.map2 α))))))) := by
      refine (map2_hcomp_heq e.toFun _ _).trans ?_
      rw [e.toFun.map2_id]
      exact hcomp_heq D hdom1 hdom2 rfl hμ2.symm hμ2.symm hTTf hTTg
        (id2_heq D hdom2 rfl hμ2.symm) hTTα
    exact hL.trans (hM.trans hR)
  assoc := fun d => by
    apply eq_of_heq
    let c := e.invFun.obj d
    have h1 : e.invFun.obj (e.toFun.obj (S.T.obj c)) = S.T.obj c := e.left_inv_obj _
    have h2 : e.toFun.obj (S.T.obj (S.T.obj c)) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj c)))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) h1.symm
    have h12 : e.invFun.obj (e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj c))))) =
        S.T.obj (S.T.obj c) := by
      rw [e.left_inv_obj, h1]
    have h3 : e.toFun.obj (S.T.obj (S.T.obj (S.T.obj c))) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj c))))))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) h12.symm
    have hTμ : HEq (e.toFun.map1 (S.T.map1 (e.invFun.map1
          (castHom D h2 rfl (e.toFun.map1 (S.μ c))))))
        (e.toFun.map1 (S.T.map1 (S.μ c))) :=
      map1_heq e.toFun (congrArg S.T.obj h12) (congrArg S.T.obj h1)
        (map1_heq S.T h12 h1
          ((map1_heq e.invFun h2.symm rfl (castHom_heq D h2 rfl _)).trans
            (e.left_inv_map1 (S.μ c))))
    have hμT : HEq (castHom D (congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm) rfl
          (e.toFun.map1 (S.μ (e.invFun.obj (e.toFun.obj (S.T.obj c))))))
        (e.toFun.map1 (S.μ (S.T.obj c))) :=
      (castHom_heq D _ rfl _).trans
        (map1_heq e.toFun (by rw [h1]) (by rw [h1]) (mu_heq S h1))
    have hL : HEq (D.comp1 (castHom D h2 rfl (e.toFun.map1 (S.μ c)))
          (e.toFun.map1 (S.T.map1 (e.invFun.map1 (castHom D h2 rfl (e.toFun.map1 (S.μ c)))))))
        (D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.T.map1 (S.μ c)))) :=
      comp1_heq D h3.symm h2.symm rfl (castHom_heq D h2 rfl _) hTμ
    have hM : D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.T.map1 (S.μ c))) =
        D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.μ (S.T.obj c))) := by
      rw [← e.toFun.map1_comp, S.assoc, e.toFun.map1_comp]
    have hR : HEq (D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.μ (S.T.obj c))))
        (D.comp1 (castHom D h2 rfl (e.toFun.map1 (S.μ c)))
          (castHom D (congrArg (fun x => e.toFun.obj (S.T.obj x)) (e.left_inv_obj _).symm) rfl
            (e.toFun.map1 (S.μ (e.invFun.obj (e.toFun.obj (S.T.obj c))))))) :=
      comp1_heq D h3 h2 rfl (castHom_heq D h2 rfl _).symm hμT.symm
    exact hL.trans ((heq_of_eq hM).trans hR)
  left_unit := fun d => by
    apply eq_of_heq
    let c := e.invFun.obj d
    have h1 : e.invFun.obj (e.toFun.obj (S.T.obj c)) = S.T.obj c := e.left_inv_obj _
    have h2 : e.toFun.obj (S.T.obj (S.T.obj c)) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj c)))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) h1.symm
    have hηT : HEq (castHom D (e.right_inv_obj (e.toFun.obj (S.T.obj c))) rfl
          (e.toFun.map1 (S.η (e.invFun.obj (e.toFun.obj (S.T.obj c))))))
        (e.toFun.map1 (S.η (S.T.obj c))) :=
      (castHom_heq D _ rfl _).trans (map1_heq e.toFun h1 (by rw [h1]) (eta_heq S h1))
    have hL : HEq (D.comp1 (castHom D h2 rfl (e.toFun.map1 (S.μ c)))
          (castHom D (e.right_inv_obj (e.toFun.obj (S.T.obj c))) rfl
            (e.toFun.map1 (S.η (e.invFun.obj (e.toFun.obj (S.T.obj c)))))))
        (D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.η (S.T.obj c)))) :=
      comp1_heq D rfl h2.symm rfl (castHom_heq D h2 rfl _) hηT
    have hM : D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.η (S.T.obj c))) =
        D.id1 (e.toFun.obj (S.T.obj c)) := by
      rw [← e.toFun.map1_comp, S.left_unit, e.toFun.map1_id]
    exact hL.trans (heq_of_eq hM)
  right_unit := fun d => by
    apply eq_of_heq
    let c := e.invFun.obj d
    have h1 : e.invFun.obj (e.toFun.obj (S.T.obj c)) = S.T.obj c := e.left_inv_obj _
    have h2 : e.toFun.obj (S.T.obj (S.T.obj c)) =
        e.toFun.obj (S.T.obj (e.invFun.obj (e.toFun.obj (S.T.obj c)))) :=
      congrArg (fun x => e.toFun.obj (S.T.obj x)) h1.symm
    have hTη : HEq (e.toFun.map1 (S.T.map1 (e.invFun.map1
          (castHom D (e.right_inv_obj d) rfl (e.toFun.map1 (S.η c))))))
        (e.toFun.map1 (S.T.map1 (S.η c))) :=
      map1_heq e.toFun rfl (congrArg S.T.obj h1)
        (map1_heq S.T rfl h1
          ((map1_heq e.invFun (e.right_inv_obj d).symm rfl (castHom_heq D _ rfl _)).trans
            (e.left_inv_map1 (S.η c))))
    have hL : HEq (D.comp1 (castHom D h2 rfl (e.toFun.map1 (S.μ c)))
          (e.toFun.map1 (S.T.map1 (e.invFun.map1
            (castHom D (e.right_inv_obj d) rfl (e.toFun.map1 (S.η c)))))))
        (D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.T.map1 (S.η c)))) :=
      comp1_heq D rfl h2.symm rfl (castHom_heq D h2 rfl _) hTη
    have hM : D.comp1 (e.toFun.map1 (S.μ c)) (e.toFun.map1 (S.T.map1 (S.η c))) =
        D.id1 (e.toFun.obj (S.T.obj c)) := by
      rw [← e.toFun.map1_comp, S.right_unit, e.toFun.map1_id]
    exact hL.trans (heq_of_eq hM)

private def transportStrictAlg {C D : TwoCat.{u}} (e : StrictTwoIso C D) {S : TwoMonad C}
    (A : StrictAlg S) : StrictAlg (transportTwoMonad e S) := by
  let S' := transportTwoMonad e S
  have hLobj : e.invFun.obj (e.toFun.obj A.carrier) = A.carrier := e.left_inv_obj A.carrier
  have hdom : e.toFun.obj (S.T.obj A.carrier) = S'.T.obj (e.toFun.obj A.carrier) :=
    congrArg (fun x => e.toFun.obj (S.T.obj x)) hLobj.symm
  let act' : D.Hom (S'.T.obj (e.toFun.obj A.carrier)) (e.toFun.obj A.carrier) :=
    castHom D hdom rfl (e.toFun.map1 A.act)
  refine ⟨e.toFun.obj A.carrier, act', ?_, ?_⟩
  · apply eq_of_heq
    have hη' : HEq (S'.η (e.toFun.obj A.carrier)) (e.toFun.map1 (S.η A.carrier)) :=
      (castHom_heq D _ rfl _).trans (map1_heq e.toFun hLobj (congrArg S.T.obj hLobj) (eta_heq S hLobj))
    have h1 : HEq (D.comp1 act' (S'.η (e.toFun.obj A.carrier)))
        (D.comp1 (e.toFun.map1 A.act) (e.toFun.map1 (S.η A.carrier))) :=
      comp1_heq D rfl hdom.symm rfl (castHom_heq D hdom rfl _) hη'
    have h2 : D.comp1 (e.toFun.map1 A.act) (e.toFun.map1 (S.η A.carrier)) =
        D.id1 (e.toFun.obj A.carrier) := by
      rw [← e.toFun.map1_comp, A.unit_eq, e.toFun.map1_id]
    exact h1.trans (heq_of_eq h2)
  · apply eq_of_heq
    have hdom2 : e.toFun.obj (S.T.obj (S.T.obj A.carrier)) =
        S'.T.obj (S'.T.obj (e.toFun.obj A.carrier)) := by
      dsimp only [S', transportTwoMonad, compTwoFunctor]
      rw [e.left_inv_obj, hLobj]
    have hTa : HEq (S'.T.map1 act') (e.toFun.map1 (S.T.map1 A.act)) := by
      refine map1_heq e.toFun (congrArg S.T.obj ?_) (congrArg S.T.obj hLobj) ?_
      · dsimp only [S', transportTwoMonad, compTwoFunctor]
        rw [e.left_inv_obj, hLobj]
      · refine map1_heq S.T ?_ hLobj ?_
        · dsimp only [S', transportTwoMonad, compTwoFunctor]
          rw [e.left_inv_obj, hLobj]
        · exact (map1_heq e.invFun hdom.symm rfl (castHom_heq D hdom rfl _)).trans
            (e.left_inv_map1 A.act)
    have hμ' : HEq (S'.μ (e.toFun.obj A.carrier)) (e.toFun.map1 (S.μ A.carrier)) :=
      (castHom_heq D _ rfl _).trans
        (map1_heq e.toFun (congrArg (fun x => S.T.obj (S.T.obj x)) hLobj)
          (congrArg S.T.obj hLobj) (mu_heq S hLobj))
    have h1 : HEq (D.comp1 act' (S'.T.map1 act'))
        (D.comp1 (e.toFun.map1 A.act) (e.toFun.map1 (S.T.map1 A.act))) :=
      comp1_heq D hdom2.symm hdom.symm rfl (castHom_heq D hdom rfl _) hTa
    have h2 : D.comp1 (e.toFun.map1 A.act) (e.toFun.map1 (S.T.map1 A.act)) =
        D.comp1 (e.toFun.map1 A.act) (e.toFun.map1 (S.μ A.carrier)) := by
      rw [← e.toFun.map1_comp, A.mul_eq, e.toFun.map1_comp]
    have h3 : HEq (D.comp1 (e.toFun.map1 A.act) (e.toFun.map1 (S.μ A.carrier)))
        (D.comp1 act' (S'.μ (e.toFun.obj A.carrier))) :=
      comp1_heq D hdom2 hdom rfl (castHom_heq D hdom rfl _).symm hμ'.symm
    exact h1.trans ((heq_of_eq h2).trans h3)

private def transportPseudoAlg {C D : TwoCat.{u}} (e : StrictTwoIso C D) {S : TwoMonad C}
    (P : PseudoAlg S) : PseudoAlg (transportTwoMonad e S) := by
  let S' := transportTwoMonad e S
  have hLobj : e.invFun.obj (e.toFun.obj P.carrier) = P.carrier := e.left_inv_obj P.carrier
  have hdom : e.toFun.obj (S.T.obj P.carrier) = S'.T.obj (e.toFun.obj P.carrier) :=
    congrArg (fun x => e.toFun.obj (S.T.obj x)) hLobj.symm
  have hdom2 : e.toFun.obj (S.T.obj (S.T.obj P.carrier)) =
      S'.T.obj (S'.T.obj (e.toFun.obj P.carrier)) := by
    dsimp only [S', transportTwoMonad, compTwoFunctor]
    rw [e.left_inv_obj, hLobj]
  have hdom3 : e.toFun.obj (S.T.obj (S.T.obj (S.T.obj P.carrier))) =
      S'.T.obj (S'.T.obj (S'.T.obj (e.toFun.obj P.carrier))) := by
    dsimp only [S', transportTwoMonad, compTwoFunctor]
    rw [e.left_inv_obj, e.left_inv_obj, hLobj]
  have hinvT : e.invFun.obj (S'.T.obj (e.toFun.obj P.carrier)) = S.T.obj P.carrier := by
    dsimp only [S', transportTwoMonad, compTwoFunctor]; rw [e.left_inv_obj, hLobj]
  have hinvTT : e.invFun.obj (S'.T.obj (S'.T.obj (e.toFun.obj P.carrier))) = S.T.obj (S.T.obj P.carrier) := by
    dsimp only [S', transportTwoMonad, compTwoFunctor]; rw [e.left_inv_obj, e.left_inv_obj, hLobj]
  let act' : D.Hom (S'.T.obj (e.toFun.obj P.carrier)) (e.toFun.obj P.carrier) :=
    castHom D hdom rfl (e.toFun.map1 P.act)
  have hact' : HEq act' (e.toFun.map1 P.act) := castHom_heq D hdom rfl _
  have hη' : HEq (S'.η (e.toFun.obj P.carrier)) (e.toFun.map1 (S.η P.carrier)) :=
    (castHom_heq D _ rfl _).trans (map1_heq e.toFun hLobj (congrArg S.T.obj hLobj) (eta_heq S hLobj))
  have hμ' : HEq (S'.μ (e.toFun.obj P.carrier)) (e.toFun.map1 (S.μ P.carrier)) :=
    (castHom_heq D _ rfl _).trans
      (map1_heq e.toFun (congrArg (fun x => S.T.obj (S.T.obj x)) hLobj)
        (congrArg S.T.obj hLobj) (mu_heq S hLobj))
  have hTa : HEq (S'.T.map1 act') (e.toFun.map1 (S.T.map1 P.act)) :=
    map1_heq e.toFun (congrArg S.T.obj hinvT) (congrArg S.T.obj hLobj)
      (map1_heq S.T hinvT hLobj
        ((map1_heq e.invFun hdom.symm rfl hact').trans (e.left_inv_map1 P.act)))
  have hι_src : HEq (e.toFun.map1 (C.id1 P.carrier)) (D.id1 (e.toFun.obj P.carrier)) :=
    heq_of_eq (e.toFun.map1_id P.carrier)
  have hι_tgt : HEq (e.toFun.map1 (C.comp1 P.act (S.η P.carrier)))
      (D.comp1 act' (S'.η (e.toFun.obj P.carrier))) :=
    (heq_of_eq (e.toFun.map1_comp P.act (S.η P.carrier))).trans
      (comp1_heq D rfl hdom rfl hact'.symm hη'.symm)
  let ι' : TwoIso D (D.id1 (e.toFun.obj P.carrier)) (D.comp1 act' (S'.η (e.toFun.obj P.carrier))) :=
    { hom := castTwoCell D rfl rfl hι_src hι_tgt (e.toFun.map2 P.ι.hom)
      inv := castTwoCell D rfl rfl hι_tgt hι_src (e.toFun.map2 P.ι.inv)
      hom_inv := by
        apply eq_of_heq
        have h1 := vcomp_heq D rfl rfl hι_tgt.symm hι_src.symm hι_tgt.symm
          (castTwoCell_heq D rfl rfl hι_src hι_tgt (e.toFun.map2 P.ι.hom))
          (castTwoCell_heq D rfl rfl hι_tgt hι_src (e.toFun.map2 P.ι.inv))
        have h2 : D.vcomp (e.toFun.map2 P.ι.hom) (e.toFun.map2 P.ι.inv) =
            D.id2 (e.toFun.map1 (C.comp1 P.act (S.η P.carrier))) := by
          rw [← e.toFun.map2_vcomp, P.ι.hom_inv, e.toFun.map2_id]
        exact h1.trans ((heq_of_eq h2).trans (id2_heq D rfl rfl hι_tgt))
      inv_hom := by
        apply eq_of_heq
        have h1 := vcomp_heq D rfl rfl hι_src.symm hι_tgt.symm hι_src.symm
          (castTwoCell_heq D rfl rfl hι_tgt hι_src (e.toFun.map2 P.ι.inv))
          (castTwoCell_heq D rfl rfl hι_src hι_tgt (e.toFun.map2 P.ι.hom))
        have h2 : D.vcomp (e.toFun.map2 P.ι.inv) (e.toFun.map2 P.ι.hom) =
            D.id2 (e.toFun.map1 (C.id1 P.carrier)) := by
          rw [← e.toFun.map2_vcomp, P.ι.inv_hom, e.toFun.map2_id]
        exact h1.trans ((heq_of_eq h2).trans (id2_heq D rfl rfl hι_src)) }
  have hγ_src : HEq (e.toFun.map1 (C.comp1 P.act (S.T.map1 P.act)))
      (D.comp1 act' (S'.T.map1 act')) :=
    (heq_of_eq (e.toFun.map1_comp P.act (S.T.map1 P.act))).trans
      (comp1_heq D hdom2 hdom rfl hact'.symm hTa.symm)
  have hγ_tgt : HEq (e.toFun.map1 (C.comp1 P.act (S.μ P.carrier)))
      (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))) :=
    (heq_of_eq (e.toFun.map1_comp P.act (S.μ P.carrier))).trans
      (comp1_heq D hdom2 hdom rfl hact'.symm hμ'.symm)
  let γ' : TwoIso D (D.comp1 act' (S'.T.map1 act'))
      (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))) :=
    { hom := castTwoCell D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom)
      inv := castTwoCell D hdom2 rfl hγ_tgt hγ_src (e.toFun.map2 P.γ.inv)
      hom_inv := by
        apply eq_of_heq
        have h1 := vcomp_heq D hdom2.symm rfl hγ_tgt.symm hγ_src.symm hγ_tgt.symm
          (castTwoCell_heq D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom))
          (castTwoCell_heq D hdom2 rfl hγ_tgt hγ_src (e.toFun.map2 P.γ.inv))
        have h2 : D.vcomp (e.toFun.map2 P.γ.hom) (e.toFun.map2 P.γ.inv) =
            D.id2 (e.toFun.map1 (C.comp1 P.act (S.μ P.carrier))) := by
          rw [← e.toFun.map2_vcomp, P.γ.hom_inv, e.toFun.map2_id]
        exact h1.trans ((heq_of_eq h2).trans (id2_heq D hdom2 rfl hγ_tgt))
      inv_hom := by
        apply eq_of_heq
        have h1 := vcomp_heq D hdom2.symm rfl hγ_src.symm hγ_tgt.symm hγ_src.symm
          (castTwoCell_heq D hdom2 rfl hγ_tgt hγ_src (e.toFun.map2 P.γ.inv))
          (castTwoCell_heq D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom))
        have h2 : D.vcomp (e.toFun.map2 P.γ.inv) (e.toFun.map2 P.γ.hom) =
            D.id2 (e.toFun.map1 (C.comp1 P.act (S.T.map1 P.act))) := by
          rw [← e.toFun.map2_vcomp, P.γ.inv_hom, e.toFun.map2_id]
        exact h1.trans ((heq_of_eq h2).trans (id2_heq D hdom2 rfl hγ_src)) }
  refine ⟨e.toFun.obj P.carrier, act', ι', γ', ?_, ?_⟩
  · -- unit_coh
    dsimp only
    apply eq_of_heq
    have hηT' : HEq (S'.η (S'.T.obj (e.toFun.obj P.carrier)))
        (e.toFun.map1 (S.η (S.T.obj P.carrier))) :=
      (castHom_heq D _ rfl _).trans
        (map1_heq e.toFun hinvT (congrArg S.T.obj hinvT) (eta_heq S hinvT))
    have hιinv : HEq (D.hcomp ι'.inv (D.id2 act'))
        (e.toFun.map2 (C.hcomp P.ι.inv (C.id2 P.act))) := by
      refine (hcomp_heq D hdom.symm rfl rfl hι_tgt.symm hι_src.symm hact' hact'
        (castTwoCell_heq D rfl rfl hι_tgt hι_src (e.toFun.map2 P.ι.inv))
        (id2_heq D hdom.symm rfl hact')).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun P.ι.inv (C.id2 P.act)).symm
    have hγinv : HEq (D.hcomp γ'.inv (D.id2 (S'.η (S'.T.obj (e.toFun.obj P.carrier)))))
        (e.toFun.map2 (C.hcomp P.γ.inv (C.id2 (S.η (S.T.obj P.carrier))))) := by
      refine (hcomp_heq D hdom.symm hdom2.symm rfl hγ_tgt.symm hγ_src.symm hηT' hηT'
        (castTwoCell_heq D hdom2 rfl hγ_tgt hγ_src (e.toFun.map2 P.γ.inv))
        (id2_heq D hdom.symm hdom2.symm hηT')).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun P.γ.inv (C.id2 (S.η (S.T.obj P.carrier)))).symm
    have h0 : HEq (D.comp1 act' (D.comp1 (S'.μ (e.toFun.obj P.carrier))
          (S'.η (S'.T.obj (e.toFun.obj P.carrier)))))
        (e.toFun.map1 (C.comp1 P.act (C.comp1 (S.μ P.carrier) (S.η (S.T.obj P.carrier))))) := by
      rw [e.toFun.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom.symm hdom.symm rfl hact'
        (comp1_heq D hdom.symm hdom2.symm hdom.symm hμ' hηT')
    have h1 : HEq (D.comp1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier)))
          (S'.η (S'.T.obj (e.toFun.obj P.carrier))))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.μ P.carrier)) (S.η (S.T.obj P.carrier)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom.symm hdom2.symm rfl hγ_tgt.symm hηT'
    have h2 : HEq (D.comp1 (D.comp1 act' (S'.T.map1 act'))
          (S'.η (S'.T.obj (e.toFun.obj P.carrier))))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.T.map1 P.act)) (S.η (S.T.obj P.carrier)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom.symm hdom2.symm rfl hγ_src.symm hηT'
    have h3 : HEq (D.comp1 (D.comp1 act' (S'.η (e.toFun.obj P.carrier))) act')
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.η P.carrier)) P.act)) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom.symm rfl rfl hι_tgt.symm hact'
    have h4 : HEq (D.comp1 (D.id1 (e.toFun.obj P.carrier)) act')
        (e.toFun.map1 (C.comp1 (C.id1 P.carrier) P.act)) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom.symm rfl rfl hι_src.symm hact'
    have hLHS :
        HEq (D.vcomp (eqToTwoCell D (D.id1_comp1 act'))
          (D.vcomp (D.hcomp ι'.inv (D.id2 act'))
            (D.vcomp (eqToTwoCell D (by rw [D.assoc1, S'.η_nat1, ← D.assoc1]))
              (D.vcomp (D.hcomp γ'.inv (D.id2 (S'.η (S'.T.obj (e.toFun.obj P.carrier)))))
                (D.vcomp (eqToTwoCell D (D.assoc1 act' (S'.μ (e.toFun.obj P.carrier))
                    (S'.η (S'.T.obj (e.toFun.obj P.carrier)))).symm)
                  (eqToTwoCell D (by rw [S'.left_unit, D.comp1_id1] :
                    D.comp1 act' (D.comp1 (S'.μ (e.toFun.obj P.carrier))
                      (S'.η (S'.T.obj (e.toFun.obj P.carrier)))) = act').symm))))))
        (e.toFun.map2
          (C.vcomp (eqToTwoCell C (C.id1_comp1 P.act))
            (C.vcomp (C.hcomp P.ι.inv (C.id2 P.act))
              (C.vcomp (eqToTwoCell C (by rw [C.assoc1, S.η_nat1, ← C.assoc1]))
                (C.vcomp (C.hcomp P.γ.inv (C.id2 (S.η (S.T.obj P.carrier))))
                  (C.vcomp (eqToTwoCell C (C.assoc1 P.act (S.μ P.carrier) (S.η (S.T.obj P.carrier))).symm)
                    (eqToTwoCell C (by rw [S.left_unit, C.comp1_id1] :
                      C.comp1 P.act (C.comp1 (S.μ P.carrier) (S.η (S.T.obj P.carrier))) = P.act).symm))))))) :=
      vcomp_map2_heq e.toFun hdom.symm rfl hact' h4 hact'
        (eqToTwoCell_map2_heq e.toFun hdom.symm rfl h4 hact' _ _)
        (vcomp_map2_heq e.toFun hdom.symm rfl hact' h3 h4 hιinv
          (vcomp_map2_heq e.toFun hdom.symm rfl hact' h2 h3
            (eqToTwoCell_map2_heq e.toFun hdom.symm rfl h2 h3 _ _)
            (vcomp_map2_heq e.toFun hdom.symm rfl hact' h1 h2 hγinv
              (vcomp_map2_heq e.toFun hdom.symm rfl hact' h0 h1
                (eqToTwoCell_map2_heq e.toFun hdom.symm rfl h0 h1 _ _)
                (eqToTwoCell_map2_heq e.toFun hdom.symm rfl hact' h0 _ _)))))
    refine hLHS.trans ?_
    have hP := P.unit_coh
    dsimp only at hP
    rw [hP, e.toFun.map2_id]
    exact id2_heq D hdom rfl hact'.symm
  · -- assoc_coh
    dsimp only
    apply eq_of_heq
    have hTTa : HEq (S'.T.map1 (S'.T.map1 act')) (e.toFun.map1 (S.T.map1 (S.T.map1 P.act))) :=
      map1_heq e.toFun (congrArg S.T.obj hinvTT) (congrArg S.T.obj hinvT)
        (map1_heq S.T hinvTT hinvT
          ((map1_heq e.invFun hdom2.symm hdom.symm hTa).trans (e.left_inv_map1 (S.T.map1 P.act))))
    have hTμ' : HEq (S'.T.map1 (S'.μ (e.toFun.obj P.carrier))) (e.toFun.map1 (S.T.map1 (S.μ P.carrier))) :=
      map1_heq e.toFun (congrArg S.T.obj hinvTT) (congrArg S.T.obj hinvT)
        (map1_heq S.T hinvTT hinvT
          ((map1_heq e.invFun hdom2.symm hdom.symm hμ').trans (e.left_inv_map1 (S.μ P.carrier))))
    have hμT' : HEq (S'.μ (S'.T.obj (e.toFun.obj P.carrier))) (e.toFun.map1 (S.μ (S.T.obj P.carrier))) :=
      (castHom_heq D _ rfl _).trans
        (map1_heq e.toFun (congrArg (fun x => S.T.obj (S.T.obj x)) hinvT)
          (congrArg S.T.obj hinvT) (mu_heq S hinvT))
    have hγsrc_inv : HEq (e.invFun.map1 (D.comp1 act' (S'.T.map1 act')))
        (C.comp1 P.act (S.T.map1 P.act)) :=
      (map1_heq e.invFun hdom2.symm rfl hγ_src.symm).trans (e.left_inv_map1 _)
    have hγtgt_inv : HEq (e.invFun.map1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))))
        (C.comp1 P.act (S.μ P.carrier)) :=
      (map1_heq e.invFun hdom2.symm rfl hγ_tgt.symm).trans (e.left_inv_map1 _)
    have hγinv : HEq (e.invFun.map2 γ'.hom) P.γ.hom :=
      (map2_heq e.invFun hdom2.symm rfl hγ_src.symm hγ_tgt.symm
        (castTwoCell_heq D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom))).trans
        (e.left_inv_map2 P.γ.hom)
    have hTγ : HEq (S'.T.map2 γ'.hom) (e.toFun.map2 (S.T.map2 P.γ.hom)) := by
      change HEq (e.toFun.map2 (S.T.map2 (e.invFun.map2 γ'.hom))) (e.toFun.map2 (S.T.map2 P.γ.hom))
      exact map2_heq e.toFun (congrArg S.T.obj hinvTT) (congrArg S.T.obj (e.left_inv_obj P.carrier))
        (map1_heq S.T hinvTT (e.left_inv_obj P.carrier) hγsrc_inv)
        (map1_heq S.T hinvTT (e.left_inv_obj P.carrier) hγtgt_inv)
        (map2_heq S.T hinvTT (e.left_inv_obj P.carrier) hγsrc_inv hγtgt_inv hγinv)
    have hγ_Tμ : HEq (D.hcomp γ'.hom (D.id2 (S'.T.map1 (S'.μ (e.toFun.obj P.carrier)))))
        (e.toFun.map2 (C.hcomp P.γ.hom (C.id2 (S.T.map1 (S.μ P.carrier))))) := by
      refine (hcomp_heq D hdom3.symm hdom2.symm rfl hγ_src.symm hγ_tgt.symm hTμ' hTμ'
        (castTwoCell_heq D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom))
        (id2_heq D hdom3.symm hdom2.symm hTμ')).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun P.γ.hom (C.id2 (S.T.map1 (S.μ P.carrier)))).symm
    have hT_comp1 : HEq (S'.T.map1 (D.comp1 act' (S'.T.map1 act')))
        (e.toFun.map1 (S.T.map1 (C.comp1 P.act (S.T.map1 P.act)))) := by
      rw [S'.T.map1_comp, S.T.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm hdom.symm hTa hTTa
    have hT_comp2 : HEq (S'.T.map1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))))
        (e.toFun.map1 (S.T.map1 (C.comp1 P.act (S.μ P.carrier)))) := by
      rw [S'.T.map1_comp, S.T.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm hdom.symm hTa hTμ'
    have ha_Tγ : HEq (D.hcomp (D.id2 act') (S'.T.map2 γ'.hom))
        (e.toFun.map2 (C.hcomp (C.id2 P.act) (S.T.map2 P.γ.hom))) := by
      refine (hcomp_heq D hdom3.symm hdom.symm rfl hact' hact' hT_comp1 hT_comp2
        (id2_heq D hdom.symm rfl hact') hTγ).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun (C.id2 P.act) (S.T.map2 P.γ.hom)).symm
    have hγ_μT : HEq (D.hcomp γ'.hom (D.id2 (S'.μ (S'.T.obj (e.toFun.obj P.carrier)))))
        (e.toFun.map2 (C.hcomp P.γ.hom (C.id2 (S.μ (S.T.obj P.carrier))))) := by
      refine (hcomp_heq D hdom3.symm hdom2.symm rfl hγ_src.symm hγ_tgt.symm hμT' hμT'
        (castTwoCell_heq D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom))
        (id2_heq D hdom3.symm hdom2.symm hμT')).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun P.γ.hom (C.id2 (S.μ (S.T.obj P.carrier)))).symm
    have hγ_TTa : HEq (D.hcomp γ'.hom (D.id2 (S'.T.map1 (S'.T.map1 act'))))
        (e.toFun.map2 (C.hcomp P.γ.hom (C.id2 (S.T.map1 (S.T.map1 P.act))))) := by
      refine (hcomp_heq D hdom3.symm hdom2.symm rfl hγ_src.symm hγ_tgt.symm hTTa hTTa
        (castTwoCell_heq D hdom2 rfl hγ_src hγ_tgt (e.toFun.map2 P.γ.hom))
        (id2_heq D hdom3.symm hdom2.symm hTTa)).trans ?_
      rw [← e.toFun.map2_id]
      exact (map2_hcomp_heq e.toFun P.γ.hom (C.id2 (S.T.map1 (S.T.map1 P.act)))).symm
    have hf0 : HEq (D.comp1 act' (D.comp1 (S'.T.map1 act') (S'.T.map1 (S'.T.map1 act'))))
        (e.toFun.map1 (C.comp1 P.act (C.comp1 (S.T.map1 P.act) (S.T.map1 (S.T.map1 P.act))))) := by
      rw [e.toFun.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom.symm rfl hact'
        (comp1_heq D hdom3.symm hdom2.symm hdom.symm hTa hTTa)
    have hf1 : HEq (D.comp1 act' (S'.T.map1 (D.comp1 act' (S'.T.map1 act'))))
        (e.toFun.map1 (C.comp1 P.act (S.T.map1 (C.comp1 P.act (S.T.map1 P.act))))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom.symm rfl hact' hT_comp1
    have hf2 : HEq (D.comp1 act' (S'.T.map1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier)))))
        (e.toFun.map1 (C.comp1 P.act (S.T.map1 (C.comp1 P.act (S.μ P.carrier))))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom.symm rfl hact' hT_comp2
    have hf3 : HEq (D.comp1 act' (D.comp1 (S'.T.map1 act') (S'.T.map1 (S'.μ (e.toFun.obj P.carrier)))))
        (e.toFun.map1 (C.comp1 P.act (C.comp1 (S.T.map1 P.act) (S.T.map1 (S.μ P.carrier))))) := by
      rw [e.toFun.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom.symm rfl hact'
        (comp1_heq D hdom3.symm hdom2.symm hdom.symm hTa hTμ')
    have hf4 : HEq (D.comp1 (D.comp1 act' (S'.T.map1 act')) (S'.T.map1 (S'.μ (e.toFun.obj P.carrier))))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.T.map1 P.act)) (S.T.map1 (S.μ P.carrier)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm rfl hγ_src.symm hTμ'
    have hf5 : HEq (D.comp1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))) (S'.T.map1 (S'.μ (e.toFun.obj P.carrier))))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.μ P.carrier)) (S.T.map1 (S.μ P.carrier)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm rfl hγ_tgt.symm hTμ'
    have hf6 : HEq (D.comp1 act' (D.comp1 (S'.μ (e.toFun.obj P.carrier)) (S'.T.map1 (S'.μ (e.toFun.obj P.carrier)))))
        (e.toFun.map1 (C.comp1 P.act (C.comp1 (S.μ P.carrier) (S.T.map1 (S.μ P.carrier))))) := by
      rw [e.toFun.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom.symm rfl hact'
        (comp1_heq D hdom3.symm hdom2.symm hdom.symm hμ' hTμ')
    have hf7 : HEq (D.comp1 act' (D.comp1 (S'.μ (e.toFun.obj P.carrier)) (S'.μ (S'.T.obj (e.toFun.obj P.carrier)))))
        (e.toFun.map1 (C.comp1 P.act (C.comp1 (S.μ P.carrier) (S.μ (S.T.obj P.carrier))))) := by
      rw [e.toFun.map1_comp, e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom.symm rfl hact'
        (comp1_heq D hdom3.symm hdom2.symm hdom.symm hμ' hμT')
    have hg1 : HEq (D.comp1 (D.comp1 act' (S'.T.map1 act')) (S'.T.map1 (S'.T.map1 act')))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.T.map1 P.act)) (S.T.map1 (S.T.map1 P.act)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm rfl hγ_src.symm hTTa
    have hg2 : HEq (D.comp1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))) (S'.T.map1 (S'.T.map1 act')))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.μ P.carrier)) (S.T.map1 (S.T.map1 P.act)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm rfl hγ_tgt.symm hTTa
    have hg3 : HEq (D.comp1 (D.comp1 act' (S'.T.map1 act')) (S'.μ (S'.T.obj (e.toFun.obj P.carrier))))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.T.map1 P.act)) (S.μ (S.T.obj P.carrier)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm rfl hγ_src.symm hμT'
    have hg4 : HEq (D.comp1 (D.comp1 act' (S'.μ (e.toFun.obj P.carrier))) (S'.μ (S'.T.obj (e.toFun.obj P.carrier))))
        (e.toFun.map1 (C.comp1 (C.comp1 P.act (S.μ P.carrier)) (S.μ (S.T.obj P.carrier)))) := by
      rw [e.toFun.map1_comp]
      exact comp1_heq D hdom3.symm hdom2.symm rfl hγ_tgt.symm hμT'
    have ha_eq1 : HEq (D.hcomp (D.id2 act') (eqToTwoCell D (S'.T.map1_comp act' (S'.T.map1 act')).symm))
        (e.toFun.map2 (C.hcomp (C.id2 P.act) (eqToTwoCell C (S.T.map1_comp P.act (S.T.map1 P.act)).symm))) := by
      rw [hcomp_id2_eqToTwoCell, hcomp_id2_eqToTwoCell]
      exact eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hf0 hf1 _ _
    have ha_eq2 : HEq (D.hcomp (D.id2 act') (eqToTwoCell D (S'.T.map1_comp act' (S'.μ (e.toFun.obj P.carrier)))))
        (e.toFun.map2 (C.hcomp (C.id2 P.act) (eqToTwoCell C (S.T.map1_comp P.act (S.μ P.carrier))))) := by
      rw [hcomp_id2_eqToTwoCell, hcomp_id2_eqToTwoCell]
      exact eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hf2 hf3 _ _
    have hpTop' :
        HEq (D.vcomp (eqToTwoCell D (by rw [S'.assoc]))
          (D.vcomp (eqToTwoCell D (D.assoc1 act' (S'.μ (e.toFun.obj P.carrier))
              (S'.T.map1 (S'.μ (e.toFun.obj P.carrier)))))
            (D.vcomp (D.hcomp γ'.hom (D.id2 (S'.T.map1 (S'.μ (e.toFun.obj P.carrier)))))
              (D.vcomp (eqToTwoCell D (D.assoc1 act' (S'.T.map1 act')
                  (S'.T.map1 (S'.μ (e.toFun.obj P.carrier)))).symm)
                (D.vcomp (D.hcomp (D.id2 act') (eqToTwoCell D (S'.T.map1_comp act' (S'.μ (e.toFun.obj P.carrier)))))
                  (D.vcomp (D.hcomp (D.id2 act') (S'.T.map2 γ'.hom))
                    (D.hcomp (D.id2 act') (eqToTwoCell D (S'.T.map1_comp act' (S'.T.map1 act')).symm))))))))
        (e.toFun.map2
          (C.vcomp (eqToTwoCell C (by rw [S.assoc]))
            (C.vcomp (eqToTwoCell C (C.assoc1 P.act (S.μ P.carrier) (S.T.map1 (S.μ P.carrier))))
              (C.vcomp (C.hcomp P.γ.hom (C.id2 (S.T.map1 (S.μ P.carrier))))
                (C.vcomp (eqToTwoCell C (C.assoc1 P.act (S.T.map1 P.act) (S.T.map1 (S.μ P.carrier))).symm)
                  (C.vcomp (C.hcomp (C.id2 P.act) (eqToTwoCell C (S.T.map1_comp P.act (S.μ P.carrier))))
                    (C.vcomp (C.hcomp (C.id2 P.act) (S.T.map2 P.γ.hom))
                      (C.hcomp (C.id2 P.act) (eqToTwoCell C (S.T.map1_comp P.act (S.T.map1 P.act)).symm))))))))) :=
      vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hf6 hf7
        (eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hf6 hf7 _ _)
        (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hf5 hf6
          (eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hf5 hf6 _ _)
          (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hf4 hf5 hγ_Tμ
            (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hf3 hf4
              (eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hf3 hf4 _ _)
              (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hf2 hf3 ha_eq2
                (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hf1 hf2 ha_Tγ ha_eq1)))))
    have hpBot' :
        HEq (D.vcomp (eqToTwoCell D (D.assoc1 act' (S'.μ (e.toFun.obj P.carrier))
            (S'.μ (S'.T.obj (e.toFun.obj P.carrier)))))
          (D.vcomp (D.hcomp γ'.hom (D.id2 (S'.μ (S'.T.obj (e.toFun.obj P.carrier)))))
            (D.vcomp (eqToTwoCell D (by rw [D.assoc1, ← S'.μ_nat1, ← D.assoc1]))
              (D.vcomp (D.hcomp γ'.hom (D.id2 (S'.T.map1 (S'.T.map1 act'))))
                (eqToTwoCell D (D.assoc1 act' (S'.T.map1 act') (S'.T.map1 (S'.T.map1 act'))).symm)))))
        (e.toFun.map2
          (C.vcomp (eqToTwoCell C (C.assoc1 P.act (S.μ P.carrier) (S.μ (S.T.obj P.carrier))))
            (C.vcomp (C.hcomp P.γ.hom (C.id2 (S.μ (S.T.obj P.carrier))))
              (C.vcomp (eqToTwoCell C (by rw [C.assoc1, ← S.μ_nat1, ← C.assoc1]))
                (C.vcomp (C.hcomp P.γ.hom (C.id2 (S.T.map1 (S.T.map1 P.act))))
                  (eqToTwoCell C (C.assoc1 P.act (S.T.map1 P.act) (S.T.map1 (S.T.map1 P.act))).symm)))))) :=
      vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hg4 hf7
        (eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hg4 hf7 _ _)
        (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hg3 hg4 hγ_μT
          (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hg2 hg3
            (eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hg2 hg3 _ _)
            (vcomp_map2_heq e.toFun hdom3.symm rfl hf0 hg1 hg2 hγ_TTa
              (eqToTwoCell_map2_heq e.toFun hdom3.symm rfl hf0 hg1 _ _))))
    exact hpTop'.trans ((heq_of_eq (congrArg e.toFun.map2 P.assoc_coh)).trans hpBot'.symm)

private theorem part2 (C D : TwoCat.{u}) (e : StrictTwoIso C D) (S : TwoMonad C) :
    ∃ S' : TwoMonad D,
      (∀ d : D.Obj, S'.T.obj d = e.toFun.obj (S.T.obj (e.invFun.obj d))) ∧
      (∀ P : PseudoAlg S, ∃ P' : PseudoAlg S', P'.carrier = e.toFun.obj P.carrier) ∧
      (∀ A : StrictAlg S, ∃ A' : StrictAlg S', A'.carrier = e.toFun.obj A.carrier) :=
  ⟨transportTwoMonad e S,
   fun _ => rfl,
   fun P => ⟨transportPseudoAlg e P, rfl⟩,
   fun A => ⟨transportStrictAlg e A, rfl⟩⟩

-- ============================================================================
-- Section 4: Part 3 — Cohomological Obstruction on `GpdC2`
-- ============================================================================

private def oneObj : GpdC2.Obj := (1 : Nat)

private lemma gpd_cell_ext {a b : GpdC2.Obj} {f g : GpdC2.Hom a b}
    {c1 c2 : GpdC2.TwoCell f g} (h : ∀ i, c1.val i = c2.val i) : c1 = c2 := by
  cases c1; cases c2; congr 1; funext i; exact h i

private lemma gpd_eqToTwoCell_eq {a b : GpdC2.Obj} {f g : GpdC2.Hom a b} (h : f = g) :
    eqToTwoCell GpdC2 h = ⟨h, fun _ => false⟩ := by
  subst h; rfl

private def GpdIdx (a : GpdC2.Obj) : Type := Fin a

private def gpdFn {a b : GpdC2.Obj} (f : GpdC2.Hom a b) (i : GpdIdx a) : GpdIdx b := f.fn i

private def gpdAct {a b : GpdC2.Obj} (f : GpdC2.Hom a b) (i : GpdIdx a) : Bool := f.act i

private def gpdToIdx {a : GpdC2.Obj} (k : GpdIdx (C2GpdMonad.T.obj a)) : GpdIdx a := finToIdx k

private def gpdVal {a b : GpdC2.Obj} {f g : GpdC2.Hom a b}
    (c : GpdC2.TwoCell f g) (i : GpdIdx a) : Bool := c.val i

private lemma gpdVal_vcomp {a b : GpdC2.Obj} {f g h : GpdC2.Hom a b}
    (β : GpdC2.TwoCell g h) (α : GpdC2.TwoCell f g) (i : GpdIdx a) :
    gpdVal (GpdC2.vcomp β α) i = xor (gpdVal β i) (gpdVal α i) := rfl

private lemma gpdVal_hcomp {a b c : GpdC2.Obj} {g1 g2 : GpdC2.Hom b c} {f1 f2 : GpdC2.Hom a b}
    (β : GpdC2.TwoCell g1 g2) (α : GpdC2.TwoCell f1 f2) (i : GpdIdx a) :
    gpdVal (GpdC2.hcomp β α) i =
      xor (gpdVal β (gpdFn f1 i)) (if gpdAct g1 (gpdFn f1 i) then gpdVal α i else false) := rfl

private lemma gpdVal_id2 {a b : GpdC2.Obj} (f : GpdC2.Hom a b) (i : GpdIdx a) :
    gpdVal (GpdC2.id2 f) i = false := rfl

private lemma gpdVal_Tmap2 {a b : GpdC2.Obj} {f g : GpdC2.Hom a b}
    (α : GpdC2.TwoCell f g) (k : GpdIdx (C2GpdMonad.T.obj a)) :
    gpdVal (C2GpdMonad.T.map2 α) k = gpdVal α (gpdToIdx k) := rfl

private lemma gpdVal_eqToTwoCell {a b : GpdC2.Obj} {f g : GpdC2.Hom a b}
    (h : f = g) (i : GpdIdx a) :
    gpdVal (eqToTwoCell GpdC2 h) i = false := by
  subst h; rfl

private lemma gpdVal_strict_iota_inv (A : StrictAlg C2GpdMonad)
    (i : GpdIdx (StrictAlg.toPseudoAlg A).carrier) :
    gpdVal (StrictAlg.toPseudoAlg A).ι.inv i = false := by
  dsimp only [StrictAlg.toPseudoAlg]
  rw [eqToTwoIso_inv]
  exact gpdVal_eqToTwoCell _ i

private lemma gpdVal_strict_gamma_hom (A : StrictAlg C2GpdMonad)
    (i : GpdIdx (C2GpdMonad.T.obj (C2GpdMonad.T.obj (StrictAlg.toPseudoAlg A).carrier))) :
    gpdVal (StrictAlg.toPseudoAlg A).γ.hom i = false := by
  dsimp only [StrictAlg.toPseudoAlg]
  rw [eqToTwoIso_hom]
  exact gpdVal_eqToTwoCell _ i

private def twistedGpdAct : GpdC2.Hom (C2GpdMonad.T.obj oneObj) oneObj :=
  ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => true⟩

private def twistedGpdCocycle (k : Fin (C2GpdMonad.T.obj (C2GpdMonad.T.obj oneObj))) : Bool :=
  (finToBool k) && (finToBool (finToIdx k))

private def twistedGpdPseudoAlg : PseudoAlg C2GpdMonad where
  carrier := oneObj
  act := twistedGpdAct
  ι :=
    { hom :=
        ⟨by
          change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
          congr 1
          funext i
          cases i with
          | mk v hv =>
            change v < 1 at hv
            cases v with
            | zero => rfl
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv)),
         fun _ => false⟩
      inv :=
        ⟨by
          change GpdC2Hom.mk _ _ = GpdC2Hom.mk _ _
          congr 1
          funext i
          cases i with
          | mk v hv =>
            change v < 1 at hv
            cases v with
            | zero => rfl
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv)),
         fun _ => false⟩
      hom_inv := gpd_cell_ext fun _ => rfl
      inv_hom := gpd_cell_ext fun _ => rfl }
  γ :=
    { hom := ⟨rfl, twistedGpdCocycle⟩
      inv := ⟨rfl, twistedGpdCocycle⟩
      hom_inv := gpd_cell_ext fun k => Bool.xor_self (twistedGpdCocycle k)
      inv_hom := gpd_cell_ext fun k => Bool.xor_self (twistedGpdCocycle k) }
  unit_coh := by
    apply gpd_cell_ext
    intro k
    cases k with
    | mk v hv =>
      change v < 2 at hv
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
  assoc_coh := by
    simp only [gpd_eqToTwoCell_eq]
    apply gpd_cell_ext
    intro k
    cases k with
    | mk v hv =>
      change v < 8 at hv
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl

private lemma gpd_no_strict_equiv (A : StrictAlg C2GpdMonad) :
    ¬ Nonempty (PseudoAlgEquiv twistedGpdPseudoAlg (StrictAlg.toPseudoAlg A)) := by
  rintro ⟨eqv⟩
  rcases A with ⟨m, actA, unitA, mulA⟩
  -- Step 1: Prove m = oneObj from unit and counit bijections on Fin
  have hunit_eq : GpdC2.id1 oneObj = GpdC2.comp1 eqv.invMor.mor eqv.toMor.mor := eqv.unit.hom.eq
  have hcounit_eq : GpdC2.comp1 eqv.toMor.mor eqv.invMor.mor = GpdC2.id1 m := eqv.counit.hom.eq
  have hm : m = oneObj := by
    have h0 : Fin m := eqv.toMor.mor.fn ⟨0, Nat.zero_lt_one⟩
    have hm_pos : Nat.lt 0 m := Nat.lt_of_le_of_lt (Nat.zero_le _) h0.isLt
    have hfg : ∀ i : Fin m, eqv.toMor.mor.fn (eqv.invMor.mor.fn i) = i := fun i =>
      congrFun (congrArg GpdC2Hom.fn hcounit_eq) i
    have hall : ∀ i : Fin m, i = eqv.toMor.mor.fn ⟨0, Nat.zero_lt_one⟩ := by
      intro i
      have hgi : eqv.invMor.mor.fn i = ⟨0, Nat.zero_lt_one⟩ := by
        cases h : eqv.invMor.mor.fn i with
        | mk v hv =>
          change v < 1 at hv
          cases v with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))
      rw [← hfg i, hgi]
    match Nat.decLt 1 m with
    | isTrue hgt =>
      have h0' := hall ⟨0, hm_pos⟩
      have h1' := hall ⟨1, hgt⟩
      have h01 : (⟨0, hm_pos⟩ : Fin m) = ⟨1, hgt⟩ := h0'.trans h1'.symm
      exact False.elim (Nat.zero_ne_one (congrArg Fin.val h01))
    | isFalse hgt =>
      have hle : Nat.le m 1 := Nat.le_of_not_lt hgt
      exact Nat.le_antisymm hle hm_pos
  subst hm
  -- Step 2: F.mor.act 0 = true, actA.act 0 = true, actA.act 1 = true
  let idx0 : Fin oneObj := ⟨0, Nat.zero_lt_one⟩
  let idx20 : Fin (C2GpdMonad.T.obj oneObj) := ⟨0, Nat.zero_lt_succ 1⟩
  let idx21 : Fin (C2GpdMonad.T.obj oneObj) := ⟨1, Nat.lt_succ_self 1⟩
  let idx43 : Fin (C2GpdMonad.T.obj (C2GpdMonad.T.obj oneObj)) := ⟨3, Nat.lt_succ_self 3⟩
  have hFact : eqv.toMor.mor.act idx0 = true := by
    have h := congrFun (congrArg GpdC2Hom.act hunit_eq) idx0
    change true = (eqv.invMor.mor.act (eqv.toMor.mor.fn idx0) && eqv.toMor.mor.act idx0) at h
    cases hf : eqv.toMor.mor.act idx0
    · rw [hf, Bool.and_false] at h; exact Bool.noConfusion h
    · rfl
  have hact0 : actA.act idx20 = true := by
    have h := congrFun (congrArg GpdC2Hom.act unitA) idx0
    change (actA.act idx20 && true) = true at h
    rw [Bool.and_true] at h
    exact h
  have hact1 : actA.act idx21 = true := by
    have h := congrFun (congrArg GpdC2Hom.act mulA) idx43
    have hfn : actA.fn idx21 = idx0 := by
      cases hh : actA.fn idx21 with
      | mk v hv =>
        change v < 1 at hv
        cases v with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))
    change (actA.act (pairToFin true (actA.fn idx21)) && actA.act idx21) =
      (actA.act idx20 && true) at h
    rw [hfn, hact0] at h
    change (actA.act idx21 && actA.act idx21) = true at h
    cases ha1 : actA.act idx21
    · rw [ha1] at h; exact Bool.noConfusion h
    · rfl
  -- Step 3: φ 0 = false from eqv.toMor.unit_coh
  have hφ_inv : ∀ k : Fin (C2GpdMonad.T.obj oneObj),
      eqv.toMor.structIso.inv.val k = eqv.toMor.structIso.hom.val k := by
    intro k
    have h := congrFun (congrArg GpdC2Cell.val eqv.toMor.structIso.hom_inv) k
    change xor (eqv.toMor.structIso.hom.val k) (eqv.toMor.structIso.inv.val k) = false at h
    cases ha : eqv.toMor.structIso.hom.val k <;> cases hb : eqv.toMor.structIso.inv.val k <;>
      simp_all
  have hFfn : eqv.toMor.mor.fn idx0 = idx0 := by
    cases hh : eqv.toMor.mor.fn idx0 with
    | mk v hv =>
      change v < 1 at hv
      cases v with
      | zero => rfl
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))
  have hact_fn : ∀ k : Fin (C2GpdMonad.T.obj oneObj), actA.fn k = idx0 := by
    intro k
    cases hh : actA.fn k with
    | mk v hv =>
      change v < 1 at hv
      cases v with
      | zero => rfl
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))
  let idx0P : GpdIdx twistedGpdPseudoAlg.carrier := idx0
  let idx43P : GpdIdx (C2GpdMonad.T.obj (C2GpdMonad.T.obj twistedGpdPseudoAlg.carrier)) := idx43
  have hφ0 : gpdVal eqv.toMor.structIso.hom idx20 = false := by
    have h := congrArg (fun c => gpdVal c idx0P) eqv.toMor.unit_coh
    simp only [gpdVal_vcomp, gpdVal_hcomp, gpdVal_id2, gpdVal_strict_iota_inv,
      gpdVal_eqToTwoCell, Bool.false_xor, Bool.xor_false, ite_self] at h
    change xor (eqv.toMor.structIso.inv.val idx20)
      (if eqv.toMor.mor.act idx0 = true then false else false) = false at h
    rw [hφ_inv] at h
    simp only [ite_self, Bool.xor_false] at h
    exact h
  -- Step 4: Contradiction from eqv.toMor.mul_coh at k = 3 = (true, true)
  have hmul := congrArg (fun c => gpdVal c idx43P) eqv.toMor.mul_coh
  simp only [gpdVal_vcomp, gpdVal_hcomp, gpdVal_id2, gpdVal_Tmap2, gpdVal_strict_gamma_hom,
    gpdVal_eqToTwoCell, Bool.false_xor, Bool.xor_false, ite_self] at hmul
  change gpdVal eqv.toMor.structIso.hom idx20 =
    xor (if eqv.toMor.mor.act idx0 = true then true else false)
      (xor (gpdVal eqv.toMor.structIso.hom idx21)
        (if actA.act (pairToFin true (actA.fn (pairToFin true (eqv.toMor.mor.fn idx0)))) = true
          then gpdVal eqv.toMor.structIso.hom idx21 else false)) at hmul
  have hact_val : actA.act (pairToFin true (actA.fn (pairToFin true (eqv.toMor.mor.fn idx0)))) = true :=
    (congrArg actA.act (congrArg (pairToFin true) (hact_fn _))).trans hact1
  let b : Bool := gpdVal eqv.toMor.structIso.hom idx21
  change gpdVal eqv.toMor.structIso.hom idx20 =
    xor (if eqv.toMor.mor.act idx0 = true then true else false)
      (xor b (if actA.act (pairToFin true (actA.fn (pairToFin true (eqv.toMor.mor.fn idx0)))) = true
        then b else false)) at hmul
  rw [hφ0, hFact, hact_val] at hmul
  simp only [ite_true, Bool.xor_self, Bool.xor_false] at hmul
  exact Bool.noConfusion hmul

private theorem part3 :
    ∃ P : PseudoAlg C2GpdMonad,
      P.carrier = (1 : Nat) ∧
      ∀ A : StrictAlg C2GpdMonad, ¬ Nonempty (PseudoAlgEquiv P (StrictAlg.toPseudoAlg A)) :=
  ⟨twistedGpdPseudoAlg, rfl, gpd_no_strict_equiv⟩

-- ============================================================================
-- Section 5: Part 4 — Ambient Resolution in `CatTwoCat`
-- ============================================================================

private def bz2Obj : CatTwoCat.Obj := BZ2Cat

private lemma eqToTwoCell_bz2 {X : CatTwoCat.Obj} {F G : CatTwoCat.Hom X bz2Obj} (h : F = G) :
    eqToTwoCell CatTwoCat h = ULift.up ⟨fun _ => false, fun {a b} f => by
      subst h; dsimp only [bz2Obj, BZ2Cat]; cases F.down.map f <;> rfl⟩ := by
  subst h; rfl

private lemma cat_cell_ext {X Y : CatTwoCat.Obj} {F G : CatTwoCat.Hom X Y}
    {α β : CatTwoCat.TwoCell F G} (h : ∀ x, α.down.app x = β.down.app x) : α = β := by
  rcases α with ⟨⟨a1, n1⟩⟩
  rcases β with ⟨⟨a2, n2⟩⟩
  congr 1; congr 1; funext x; exact h x

private lemma cat_fun_ext {X Y : CatTwoCat.Obj} {F G : CatTwoCat.Hom X Y}
    (ho : F.down.obj = G.down.obj)
    (hm : ∀ {a b : X.Obj} (f : X.Hom a b), HEq (F.down.map f) (G.down.map f)) : F = G := by
  rcases F with ⟨⟨o1, m1, i1, c1⟩⟩
  rcases G with ⟨⟨o2, m2, i2, c2⟩⟩
  simp only at ho; subst ho
  congr 1; congr 1; funext a b f; exact eq_of_heq (hm f)

private def bz2ActFun : CatTwoCat.Hom (C2CatMonad.T.obj bz2Obj) bz2Obj :=
  ULift.up
    { obj := fun _ => ()
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

private def bz2TwistedPseudoAlg : PseudoAlg C2CatMonad where
  carrier := bz2Obj
  act := bz2ActFun
  ι := eqToTwoIso CatTwoCat rfl
  γ :=
    { hom := ULift.up
        { app := fun p => p.1 && p.2.1
          nat := fun {p q} f => by
            rcases p with ⟨b1, b2, u1⟩
            rcases q with ⟨c1, c2, u2⟩
            rcases f with ⟨⟨e1⟩, ⟨e2⟩, m⟩
            dsimp only at e1 e2
            cases e1; cases e2
            dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor, C2ProdCat, bz2ActFun, bz2Obj, BZ2Cat]
            cases b1 <;> cases b2 <;> cases m <;> rfl }
      inv := ULift.up
        { app := fun p => p.1 && p.2.1
          nat := fun {p q} f => by
            rcases p with ⟨b1, b2, u1⟩
            rcases q with ⟨c1, c2, u2⟩
            rcases f with ⟨⟨e1⟩, ⟨e2⟩, m⟩
            dsimp only at e1 e2
            cases e1; cases e2
            dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor, C2ProdCat, bz2ActFun, bz2Obj, BZ2Cat]
            cases b1 <;> cases b2 <;> cases m <;> rfl }
      hom_inv := cat_cell_ext fun p => Bool.xor_self (p.1 && p.2.1)
      inv_hom := cat_cell_ext fun p => Bool.xor_self (p.1 && p.2.1) }
  unit_coh := by
    apply cat_cell_ext
    intro p
    rcases p with ⟨b, u⟩
    cases b <;> rfl
  assoc_coh := by
    apply cat_cell_ext
    intro p
    rcases p with ⟨b1, b2, b3, u⟩
    cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- The 2-object `ℤ/4`-groupoid with objects `Bool` and morphisms `Bool`:
`false` on `b → b` is `+1`, `true` on `b → b` is `-1`,
`false` on `b → !b` is `i`, `true` on `b → !b` is `-i`. -/
private def Z4Gpd : SmallCat where
  Obj := Bool
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun {b1 b2 b3} g f => xor g (xor f ((b1 != b2) && (b2 != b3)))
  id_comp := fun {b1 b2} f => by cases b1 <;> cases b2 <;> cases f <;> rfl
  comp_id := fun {b1 b2} f => by cases b1 <;> cases b2 <;> cases f <;> rfl
  assoc := fun {b1 b2 b3 b4} h g f => by
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      cases h <;> cases g <;> cases f <;> rfl

private def z4Obj : CatTwoCat.Obj := Z4Gpd

private lemma eqToTwoCell_z4 {X : CatTwoCat.Obj} {F G : CatTwoCat.Hom X z4Obj} (h : F = G) :
    eqToTwoCell CatTwoCat h = ULift.up ⟨fun _ => false, fun {a b} f => by
      subst h; dsimp only [z4Obj, Z4Gpd]
      cases F.down.obj a <;> cases F.down.obj b <;> cases F.down.map f <;> rfl⟩ := by
  subst h; rfl

private def z4StrictAlg : StrictAlg C2CatMonad where
  carrier := z4Obj
  act := ULift.up
    { obj := fun p => xor p.1 p.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun {p q r} g f => by
        rcases p with ⟨b1, x1⟩; rcases q with ⟨b2, x2⟩; rcases r with ⟨b3, x3⟩
        rcases f with ⟨⟨e1⟩, m1⟩; rcases g with ⟨⟨e2⟩, m2⟩
        dsimp only at e1 e2
        cases e1; cases e2
        dsimp only [C2ProdCat, z4Obj, Z4Gpd]
        cases b1 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases m1 <;> cases m2 <;> rfl }
  unit_eq := by
    apply cat_fun_ext
    · funext b; cases b <;> rfl
    · intro b1 b2 f
      cases b1 <;> cases b2 <;> cases f <;> exact HEq.rfl
  mul_eq := by
    apply cat_fun_ext
    · funext p; rcases p with ⟨b1, b2, x⟩
      dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor]
      cases b1 <;> cases b2 <;> cases x <;> rfl
    · intro p q f
      rcases p with ⟨b1, b2, x⟩; rcases q with ⟨c1, c2, y⟩
      rcases f with ⟨⟨e1⟩, ⟨e2⟩, m⟩
      dsimp only at e1 e2
      cases e1; cases e2
      cases b1 <;> cases b2 <;> cases x <;> cases y <;> cases m <;> exact HEq.rfl

private def bz2ToZ4Mor : PseudoAlgMor bz2TwistedPseudoAlg (StrictAlg.toPseudoAlg z4StrictAlg) where
  mor := ULift.up
    { obj := fun _ => false
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun g f => by cases g <;> cases f <;> rfl }
  structIso :=
    { hom := ULift.up
        { app := fun _ => false
          nat := fun {p q} f => by
            rcases p with ⟨b1, u1⟩; rcases q with ⟨b2, u2⟩
            rcases f with ⟨⟨e⟩, m⟩; dsimp only at e; cases e
            dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor, C2ProdCat, bz2TwistedPseudoAlg,
              bz2ActFun, z4StrictAlg, StrictAlg.toPseudoAlg, z4Obj, Z4Gpd]
            cases b1 <;> cases m <;> rfl }
      inv := ULift.up
        { app := fun p => p.1
          nat := fun {p q} f => by
            rcases p with ⟨b1, u1⟩; rcases q with ⟨b2, u2⟩
            rcases f with ⟨⟨e⟩, m⟩; dsimp only at e; cases e
            dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor, C2ProdCat, bz2TwistedPseudoAlg,
              bz2ActFun, z4StrictAlg, StrictAlg.toPseudoAlg, z4Obj, Z4Gpd]
            cases b1 <;> cases m <;> rfl }
      hom_inv := cat_cell_ext fun p => by
        rcases p with ⟨b, u⟩
        dsimp only [CatTwoCat, z4Obj, Z4Gpd]
        cases b <;> rfl
      inv_hom := cat_cell_ext fun p => by
        rcases p with ⟨b, u⟩
        dsimp only [CatTwoCat, z4Obj, Z4Gpd]
        cases b <;> rfl }
  unit_coh := by
    dsimp only [StrictAlg.toPseudoAlg, bz2TwistedPseudoAlg, z4StrictAlg]
    simp only [eqToTwoIso_inv, eqToTwoCell_z4]
    apply cat_cell_ext
    intro u
    rfl
  mul_coh := by
    dsimp only [StrictAlg.toPseudoAlg, bz2TwistedPseudoAlg, z4StrictAlg]
    simp only [eqToTwoIso_hom, eqToTwoCell_z4]
    apply cat_cell_ext
    intro p
    rcases p with ⟨b1, b2, u⟩
    cases b1 <;> cases b2 <;> rfl

private def z4ToBz2Mor : PseudoAlgMor (StrictAlg.toPseudoAlg z4StrictAlg) bz2TwistedPseudoAlg where
  mor := ULift.up
    { obj := fun _ => ()
      map := fun {b1 b2} f => xor f (b1 && !b2)
      map_id := fun b => by cases b <;> rfl
      map_comp := fun {b1 b2 b3} g f => by
        cases b1 <;> cases b2 <;> cases b3 <;> cases g <;> cases f <;> rfl }
  structIso :=
    { hom := ULift.up
        { app := fun p => p.1 && !p.2
          nat := fun {p q} f => by
            rcases p with ⟨b1, x1⟩; rcases q with ⟨b2, x2⟩
            rcases f with ⟨⟨e⟩, m⟩; dsimp only at e; cases e
            dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor, C2ProdCat, bz2TwistedPseudoAlg,
              bz2ActFun, z4StrictAlg, StrictAlg.toPseudoAlg, bz2Obj, BZ2Cat]
            cases b1 <;> cases x1 <;> cases x2 <;> cases m <;> rfl }
      inv := ULift.up
        { app := fun p => p.1 && !p.2
          nat := fun {p q} f => by
            rcases p with ⟨b1, x1⟩; rcases q with ⟨b2, x2⟩
            rcases f with ⟨⟨e⟩, m⟩; dsimp only at e; cases e
            dsimp only [CatTwoCat, C2CatMonad, C2CatFunctor, C2ProdCat, bz2TwistedPseudoAlg,
              bz2ActFun, z4StrictAlg, StrictAlg.toPseudoAlg, bz2Obj, BZ2Cat]
            cases b1 <;> cases x1 <;> cases x2 <;> cases m <;> rfl }
      hom_inv := cat_cell_ext fun p => Bool.xor_self (p.1 && !p.2)
      inv_hom := cat_cell_ext fun p => Bool.xor_self (p.1 && !p.2) }
  unit_coh := by
    dsimp only [StrictAlg.toPseudoAlg, bz2TwistedPseudoAlg, z4StrictAlg]
    simp only [eqToTwoIso_hom, eqToTwoCell_z4]
    apply cat_cell_ext
    intro b
    cases b <;> rfl
  mul_coh := by
    dsimp only [StrictAlg.toPseudoAlg, bz2TwistedPseudoAlg, z4StrictAlg]
    simp only [eqToTwoIso_hom, eqToTwoCell_z4]
    apply cat_cell_ext
    intro p
    rcases p with ⟨b1, b2, x⟩
    cases b1 <;> cases b2 <;> cases x <;> rfl

private def bz2Z4Equiv :
    PseudoAlgEquiv bz2TwistedPseudoAlg (StrictAlg.toPseudoAlg z4StrictAlg) where
  toMor := bz2ToZ4Mor
  invMor := z4ToBz2Mor
  unit :=
    { hom := ULift.up
        { app := fun _ => false
          nat := fun f => by cases f <;> rfl }
      inv := ULift.up
        { app := fun _ => false
          nat := fun f => by cases f <;> rfl }
      hom_inv := cat_cell_ext fun _ => rfl
      inv_hom := cat_cell_ext fun _ => rfl }
  counit :=
    { hom := ULift.up
        { app := fun _ => false
          nat := fun {b1 b2} f => by
            dsimp only [CatTwoCat, bz2ToZ4Mor, z4ToBz2Mor, z4Obj, Z4Gpd]
            cases b1 <;> cases b2 <;> cases f <;> rfl }
      inv := ULift.up
        { app := fun b => b
          nat := fun {b1 b2} f => by
            dsimp only [CatTwoCat, bz2ToZ4Mor, z4ToBz2Mor, z4Obj, Z4Gpd]
            cases b1 <;> cases b2 <;> cases f <;> rfl }
      hom_inv := cat_cell_ext fun b => by
        dsimp only [CatTwoCat, z4Obj, Z4Gpd]
        cases b <;> rfl
      inv_hom := cat_cell_ext fun b => by
        dsimp only [CatTwoCat, z4Obj, Z4Gpd]
        cases b <;> rfl }
  unit_coh := by
    apply cat_cell_ext
    intro p
    rcases p with ⟨b, u⟩
    cases b <;> rfl
  counit_coh := by
    apply cat_cell_ext
    intro p
    rcases p with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;> rfl

private theorem part4 :
    ∃ (P : PseudoAlg C2CatMonad) (A : StrictAlg C2CatMonad),
      P.carrier = BZ2Cat ∧
      (∀ h : CatTwoCat.comp1 P.act (C2CatMonad.T.map1 P.act) =
          CatTwoCat.comp1 P.act (C2CatMonad.μ P.carrier),
        P.γ.hom ≠ eqToTwoCell CatTwoCat h) ∧
      Nonempty (PseudoAlgEquiv P (StrictAlg.toPseudoAlg A)) := by
  refine ⟨bz2TwistedPseudoAlg, z4StrictAlg, rfl, ?_, ⟨bz2Z4Equiv⟩⟩
  intro h heq
  dsimp only [bz2TwistedPseudoAlg] at h heq
  rw [eqToTwoCell_bz2 h] at heq
  have hval := congrFun (congrArg (fun c => c.down.app) heq) (true, true, ())
  exact Bool.noConfusion hval

end OMA.P_mo_366783

theorem OMA.solution : type_of% @OMA.S_mo_366783.main :=
  ⟨OMA.P_mo_366783.part1,
   OMA.P_mo_366783.part2,
   OMA.P_mo_366783.part3,
   OMA.P_mo_366783.part4⟩
