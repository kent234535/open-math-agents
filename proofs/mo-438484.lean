import OMAStatements.S_mo_438484

/-!
# Proof of Rectification of Pseudofunctors and (∞,2)-Diagrams `C → sCat` (MathOverflow 438484)

Constructive (zero `Classical.choice`) 2-categorical strictification of any
pseudofunctor `F : C → sCat` on a small strict 2-category `C` into a strict
2-functor `strictifyPseudo F : Strict2FunctorSCat C`, equipped with an explicit
pseudonatural equivalence `strictifyEquiv F : PseudoNatEquiv (strictifyPseudo F).toPseudo F`.
-/

namespace OMA.S_mo_438484

/-! ## Section 1: Basic Simplicial and Transport Lemmas -/

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ i : Fin (m + 1), f.fn i = g.fn i) : f = g := by
  cases f with | mk ff fm =>
  cases g with | mk gf gm =>
  have hfn : ff = gf := funext h
  subst hfn
  rfl

private theorem simplexMap_constDeg_comp {m n : Nat} (θ : SimplexMap m n) :
    SimplexMap.comp (SimplexMap.constDeg n) θ = SimplexMap.constDeg m := by
  apply simplexMap_ext
  intro _
  rfl

private theorem deg0_sMap (S : SimpCat) {m n : Nat} {a b : S.Obj}
    (θ : SimplexMap m n) (t : S.Hom 0 a b) :
    S.sMap θ (S.deg0 n t) = S.deg0 m t := by
  unfold SimpCat.deg0
  rw [← S.sMap_comp, simplexMap_constDeg_comp]

private theorem deg0_id (S : SimpCat) (n : Nat) (a : S.Obj) :
    S.deg0 n (S.id 0 a) = S.id n a := by
  unfold SimpCat.deg0
  exact S.sMap_id_hom (SimplexMap.constDeg n) a

private theorem deg0_comp (S : SimpCat) (n : Nat) {a b c : S.Obj}
    (g : S.Hom 0 b c) (f : S.Hom 0 a b) :
    S.deg0 n (S.comp 0 g f) = S.comp n (S.deg0 n g) (S.deg0 n f) := by
  unfold SimpCat.deg0
  exact S.sMap_comp_hom (SimplexMap.constDeg n) g f

private theorem functor_deg0 {A B : SimpCat} (F : SimpFunctor A B) (n : Nat)
    {a b : A.Obj} (t : A.Hom 0 a b) :
    F.onHom n (A.deg0 n t) = B.deg0 n (F.onHom 0 t) := by
  unfold SimpCat.deg0
  exact F.map_sMap (SimplexMap.constDeg n) t

private def eqHomR {S : SimpCat} {n : Nat} {a b c : S.Obj}
    (h : b = c) (σ : S.Hom n a b) : S.Hom n a c :=
  h ▸ σ

private def eqHomL {S : SimpCat} {n : Nat} {a b c : S.Obj}
    (h : a = b) (σ : S.Hom n a c) : S.Hom n b c :=
  h ▸ σ

private theorem simpFunctor_ext {A B : SimpCat} {F G : SimpFunctor A B}
    (hObj : ∀ a, F.onObj a = G.onObj a)
    (hHom : ∀ (n : Nat) (a b : A.Obj) (σ : A.Hom n a b),
      eqHomL (hObj a) (eqHomR (hObj b) (F.onHom n σ)) = G.onHom n σ) :
    F = G := by
  cases F with | mk fObj fHom _ _ _ =>
  cases G with | mk gObj gHom _ _ _ =>
  have h1 : fObj = gObj := funext hObj
  subst h1
  have h2 : fHom = gHom := by
    funext n a b σ
    simpa [eqHomL, eqHomR] using hHom n a b σ
  subst h2
  rfl

private theorem eqHom0R_inv {S : SimpCat} {a b c : S.Obj}
    (h : b = c) (f : S.Hom 0 a b) (g : S.Hom 0 b a)
    (f' : S.Hom 0 a c) (g' : S.Hom 0 c a)
    (hgf : S.comp 0 g f = S.id 0 a)
    (hf'g' : S.comp 0 f' g' = S.id 0 c)
    (hf : eqHom0R h f = f') :
    eqHom0L h g = g' := by
  cases h
  simp only [eqHom0L, eqHom0R] at hf ⊢
  subst hf
  calc g = S.comp 0 g (S.id 0 b) := (S.comp_id 0 g).symm
    _ = S.comp 0 g (S.comp 0 f g') := by rw [hf'g']
    _ = S.comp 0 (S.comp 0 g f) g' := (S.comp_assoc 0 g f g').symm
    _ = S.comp 0 (S.id 0 a) g' := by rw [hgf]
    _ = g' := S.id_comp 0 g'

private theorem eqHom_conj {S : SimpCat} (n : Nat) {a a' b b' x y : S.Obj}
    (ha : a = a') (hb : b = b')
    (l : S.Hom 0 y b) (σ : S.Hom n x y) (r : S.Hom 0 a x) :
    eqHomL ha (eqHomR hb (S.comp n (S.deg0 n l) (S.comp n σ (S.deg0 n r)))) =
      S.comp n (S.deg0 n (eqHom0R hb l)) (S.comp n σ (S.deg0 n (eqHom0L ha r))) := by
  cases ha
  cases hb
  rfl

private theorem eqHom0R_comp {S : SimpCat} {a b c d : S.Obj}
    (h : c = d) (g : S.Hom 0 b c) (f : S.Hom 0 a b) :
    eqHom0R h (S.comp 0 g f) = S.comp 0 (eqHom0R h g) f := by
  cases h
  rfl

private theorem eqHom0R_id_comp {S : SimpCat} {a b c : S.Obj}
    (h : b = c) (f : S.Hom 0 a b) :
    S.comp 0 (eqHom0R h (S.id 0 b)) f = eqHom0R h f := by
  cases h
  exact S.id_comp 0 f

private theorem eqHom0R_symm_cancel {S : SimpCat} {a b c : S.Obj}
    (h : b = c) (f : S.Hom 0 a b) (g : S.Hom 0 a c)
    (heq : eqHom0R h f = g) :
    f = eqHom0R h.symm g := by
  cases h
  exact heq

private theorem eqHom0R_eq_id_of_eq {S : SimpCat} {a b : S.Obj}
    (h : a = b) (f : S.Hom 0 b a) (hf : eqHom0R h f = S.id 0 b) :
    f = eqHom0R h.symm (S.id 0 b) := by
  cases h
  exact hf

/-! ## Section 2: Strictification `strictifyPseudo F` -/

/-- Objects of `(strictifyPseudo F).obj x`: triples `(u, h : u → x, a ∈ F(u))`. -/
private structure StrictObj (C : Strict2Cat) (F : PseudoFunctorSCat C) (x : C.Obj) where
  u : C.Obj
  h : C.Hom1 u x
  a : (F.obj u).Obj

private abbrev evalObj {C : Strict2Cat} (F : PseudoFunctorSCat C) {x : C.Obj}
    (P : StrictObj C F x) : (F.obj x).Obj :=
  (F.on1 P.h).onObj P.a

private theorem strictObj_eq_of_h {C : Strict2Cat} {F : PseudoFunctorSCat C} {x : C.Obj}
    {u : C.Obj} {h1 h2 : C.Hom1 u x} {a : (F.obj u).Obj} (hh : h1 = h2) :
    StrictObj.mk u h1 a = StrictObj.mk u h2 a := by
  cases hh
  rfl

/-- Fiberwise simplicially enriched category `(strictifyPseudo F).obj x`. -/
private abbrev strictObjCat {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) : SimpCat where
  Obj := StrictObj C F x
  Hom := fun n P Q => (F.obj x).Hom n (evalObj F P) (evalObj F Q)
  sMap := fun {_ _ _ _} θ σ => (F.obj x).sMap θ σ
  sMap_id := fun {_ _ _} σ => (F.obj x).sMap_id σ
  sMap_comp := fun {_ _ _ _ _} g f σ => (F.obj x).sMap_comp g f σ
  id := fun n P => (F.obj x).id n (evalObj F P)
  comp := fun n {_ _ _} τ σ => (F.obj x).comp n τ σ
  sMap_id_hom := fun {_ _} θ P => (F.obj x).sMap_id_hom θ (evalObj F P)
  sMap_comp_hom := fun {_ _ _ _ _} θ τ σ => (F.obj x).sMap_comp_hom θ τ σ
  id_comp := fun n {_ _} σ => (F.obj x).id_comp n σ
  comp_id := fun n {_ _} σ => (F.obj x).comp_id n σ
  comp_assoc := fun n {_ _ _ _} υ τ σ => (F.obj x).comp_assoc n υ τ σ

/-- Strictified 1-morphism action `(strictifyPseudo F).on1 f`. -/
private abbrev strictOn1 {C : Strict2Cat} (F : PseudoFunctorSCat C) {x y : C.Obj}
    (f : C.Hom1 x y) : SimpFunctor (strictObjCat F x) (strictObjCat F y) where
  onObj := fun P => StrictObj.mk P.u (C.comp1 f P.h) P.a
  onHom := fun n {P Q} σ =>
    (F.obj y).comp n
      ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
      ((F.obj y).comp n ((F.on1 f).onHom n σ)
        ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a)))
  map_sMap := fun {m n P Q} θ σ => by
    change (F.obj y).comp m
        ((F.obj y).deg0 m ((F.compositor f Q.h).fwd.comp0 Q.a))
        ((F.obj y).comp m ((F.on1 f).onHom m ((F.obj x).sMap θ σ))
          ((F.obj y).deg0 m ((F.compositor f P.h).bwd.comp0 P.a))) =
      (F.obj y).sMap θ ((F.obj y).comp n
        ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
        ((F.obj y).comp n ((F.on1 f).onHom n σ)
          ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))))
    rw [(F.obj y).sMap_comp_hom, (F.obj y).sMap_comp_hom,
        deg0_sMap, deg0_sMap, (F.on1 f).map_sMap]
  map_id := fun n P => by
    change (F.obj y).comp n
        ((F.obj y).deg0 n ((F.compositor f P.h).fwd.comp0 P.a))
        ((F.obj y).comp n ((F.on1 f).onHom n ((F.obj x).id n (evalObj F P)))
          ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))) =
      (F.obj y).id n ((F.on1 (C.comp1 f P.h)).onObj P.a)
    rw [(F.on1 f).map_id, (F.obj y).id_comp, ← deg0_comp,
        (F.compositor f P.h).fwd_bwd P.a, deg0_id]
  map_comp := fun n {P Q R} τ σ => by
    change (F.obj y).comp n
        ((F.obj y).deg0 n ((F.compositor f R.h).fwd.comp0 R.a))
        ((F.obj y).comp n ((F.on1 f).onHom n ((F.obj x).comp n τ σ))
          ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))) =
      (F.obj y).comp n
        ((F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f R.h).fwd.comp0 R.a))
          ((F.obj y).comp n ((F.on1 f).onHom n τ)
            ((F.obj y).deg0 n ((F.compositor f Q.h).bwd.comp0 Q.a))))
        ((F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
          ((F.obj y).comp n ((F.on1 f).onHom n σ)
            ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))))
    rw [(F.on1 f).map_comp]
    simp only [(F.obj y).comp_assoc]
    have hmid :
        (F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f Q.h).bwd.comp0 Q.a))
          ((F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n ((F.on1 f).onHom n σ)
              ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a)))) =
        (F.obj y).comp n ((F.on1 f).onHom n σ)
          ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a)) := by
      rw [← (F.obj y).comp_assoc, ← deg0_comp, (F.compositor f Q.h).bwd_fwd Q.a,
          deg0_id, (F.obj y).id_comp]
    rw [hmid]

private theorem compositor_nat_id2 {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y z : C.Obj} {f f' : C.Hom1 y z} (α : C.Hom2 f f')
    (h : C.Hom1 x y) (a : (F.obj x).Obj) :
    (F.obj z).comp 0 ((F.on2 (C.hComp α (C.id2 h))).comp0 a) ((F.compositor f h).fwd.comp0 a) =
      (F.obj z).comp 0 ((F.compositor f' h).fwd.comp0 a) ((F.on2 α).comp0 ((F.on1 h).onObj a)) := by
  have hnat := F.compositor_nat α (C.id2 h) a
  have hhcomp : (SimpNatTrans.hComp (F.on2 α) (F.on2 (C.id2 h))).comp0 a =
      (F.on2 α).comp0 ((F.on1 h).onObj a) := by
    change (F.obj z).comp 0 ((F.on2 α).comp0 ((F.on1 h).onObj a))
        ((F.on1 f).onHom 0 ((F.on2 (C.id2 h)).comp0 a)) =
      (F.on2 α).comp0 ((F.on1 h).onObj a)
    rw [F.on2_id h a, (F.on1 f).map_id, (F.obj z).comp_id]
  rw [hhcomp] at hnat
  exact hnat

private theorem compositor_nat_id2_bwd {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y z : C.Obj} {f f' : C.Hom1 y z} (α : C.Hom2 f f')
    (h : C.Hom1 x y) (a : (F.obj x).Obj) :
    (F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a) ((F.on2 (C.hComp α (C.id2 h))).comp0 a) =
      (F.obj z).comp 0 ((F.on2 α).comp0 ((F.on1 h).onObj a)) ((F.compositor f h).bwd.comp0 a) := by
  have h1 := compositor_nat_id2 F α h a
  calc (F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a) ((F.on2 (C.hComp α (C.id2 h))).comp0 a)
      = (F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a)
          ((F.obj z).comp 0 ((F.on2 (C.hComp α (C.id2 h))).comp0 a)
            ((F.obj z).id 0 ((F.on1 (C.comp1 f h)).onObj a))) := by
          rw [(F.obj z).comp_id]
    _ = (F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a)
          ((F.obj z).comp 0 ((F.on2 (C.hComp α (C.id2 h))).comp0 a)
            ((F.obj z).comp 0 ((F.compositor f h).fwd.comp0 a)
              ((F.compositor f h).bwd.comp0 a))) := by
          rw [(F.compositor f h).fwd_bwd a]
    _ = (F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a)
          ((F.obj z).comp 0
            ((F.obj z).comp 0 ((F.on2 (C.hComp α (C.id2 h))).comp0 a)
              ((F.compositor f h).fwd.comp0 a))
            ((F.compositor f h).bwd.comp0 a)) := by
          rw [(F.obj z).comp_assoc]
    _ = (F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a)
          ((F.obj z).comp 0
            ((F.obj z).comp 0 ((F.compositor f' h).fwd.comp0 a)
              ((F.on2 α).comp0 ((F.on1 h).onObj a)))
            ((F.compositor f h).bwd.comp0 a)) := by
          rw [h1]
    _ = (F.obj z).comp 0
          ((F.obj z).comp 0 ((F.compositor f' h).bwd.comp0 a)
            ((F.compositor f' h).fwd.comp0 a))
          ((F.obj z).comp 0 ((F.on2 α).comp0 ((F.on1 h).onObj a))
            ((F.compositor f h).bwd.comp0 a)) := by
          simp only [(F.obj z).comp_assoc]
    _ = (F.obj z).comp 0 ((F.on2 α).comp0 ((F.on1 h).onObj a))
          ((F.compositor f h).bwd.comp0 a) := by
          rw [(F.compositor f' h).bwd_fwd a, (F.obj z).id_comp]

/-- Strictified 2-morphism action `(strictifyPseudo F).on2 α`. -/
private def strictOn2 {C : Strict2Cat} (F : PseudoFunctorSCat C) {x y : C.Obj}
    {f f' : C.Hom1 x y} (α : C.Hom2 f f') :
    SimpNatTrans (strictOn1 F f) (strictOn1 F f') where
  comp0 := fun P => (F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a
  naturality := fun n {P Q} σ => by
    change StrictObj C F x at P Q
    change (F.obj x).Hom n (evalObj F P) (evalObj F Q) at σ
    change (F.obj y).comp n
        ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 Q.h))).comp0 Q.a))
        ((F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
          ((F.obj y).comp n ((F.on1 f).onHom n σ)
            ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a)))) =
      (F.obj y).comp n
        ((F.obj y).comp n
          ((F.obj y).deg0 n ((F.compositor f' Q.h).fwd.comp0 Q.a))
          ((F.obj y).comp n ((F.on1 f').onHom n σ)
            ((F.obj y).deg0 n ((F.compositor f' P.h).bwd.comp0 P.a))))
        ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a))
    calc (F.obj y).comp n
          ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 Q.h))).comp0 Q.a))
          ((F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n ((F.on1 f).onHom n σ)
              ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))))
        = (F.obj y).comp n
            ((F.obj y).deg0 n ((F.obj y).comp 0
              ((F.on2 (C.hComp α (C.id2 Q.h))).comp0 Q.a)
              ((F.compositor f Q.h).fwd.comp0 Q.a)))
            ((F.obj y).comp n ((F.on1 f).onHom n σ)
              ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))) := by
            rw [← (F.obj y).comp_assoc, ← deg0_comp]
      _ = (F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f' Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n
              ((F.obj y).comp n ((F.obj y).deg0 n ((F.on2 α).comp0 (evalObj F Q)))
                ((F.on1 f).onHom n σ))
              ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))) := by
            rw [compositor_nat_id2 F α Q.h Q.a, deg0_comp]
            simp only [(F.obj y).comp_assoc]
      _ = (F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f' Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n
              ((F.obj y).comp n ((F.on1 f').onHom n σ)
                ((F.obj y).deg0 n ((F.on2 α).comp0 (evalObj F P))))
              ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))) := by
            rw [(F.on2 α).naturality n σ]
      _ = (F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f' Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n ((F.on1 f').onHom n σ)
              ((F.obj y).deg0 n ((F.obj y).comp 0
                ((F.on2 α).comp0 (evalObj F P))
                ((F.compositor f P.h).bwd.comp0 P.a)))) := by
            rw [deg0_comp]
            simp only [(F.obj y).comp_assoc]
      _ = (F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f' Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n ((F.on1 f').onHom n σ)
              ((F.obj y).deg0 n ((F.obj y).comp 0
                ((F.compositor f' P.h).bwd.comp0 P.a)
                ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a)))) := by
            rw [← compositor_nat_id2_bwd F α P.h P.a]
      _ = (F.obj y).comp n
            ((F.obj y).comp n
              ((F.obj y).deg0 n ((F.compositor f' Q.h).fwd.comp0 Q.a))
              ((F.obj y).comp n ((F.on1 f').onHom n σ)
                ((F.obj y).deg0 n ((F.compositor f' P.h).bwd.comp0 P.a))))
            ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a)) := by
            rw [deg0_comp]
            simp only [(F.obj y).comp_assoc]

/-- Transport of Hom-simplices in `strictObjCat` along `strictObj_eq_of_h` matches
    transport along `congrArg (fun k => (F.on1 k).onObj a) hh` in `F.obj x`. -/
private theorem strictCat_eqHom_of_h {C : Strict2Cat} (F : PseudoFunctorSCat C) {x : C.Obj}
    (n : Nat) {u v : C.Obj} {h1 h2 : C.Hom1 u x} {k1 k2 : C.Hom1 v x}
    {a : (F.obj u).Obj} {b : (F.obj v).Obj}
    (hh : h1 = h2) (hk : k1 = k2)
    (σ : (strictObjCat F x).Hom n (StrictObj.mk u h1 a) (StrictObj.mk v k1 b)) :
    eqHomL (S := strictObjCat F x) (strictObj_eq_of_h hh)
      (eqHomR (S := strictObjCat F x) (strictObj_eq_of_h hk) σ) =
    eqHomL (S := F.obj x) (congrArg (fun p => (F.on1 p).onObj a) hh)
      (eqHomR (S := F.obj x) (congrArg (fun q => (F.on1 q).onObj b) hk) σ) := by
  cases hh
  cases hk
  rfl

private theorem strictOn1_id {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) :
    strictOn1 F (C.id1 x) = SimpFunctor.id (strictObjCat F x) := by
  refine simpFunctor_ext (fun P => strictObj_eq_of_h (C.id1_comp1 P.h)) ?_
  intro n P Q σ
  change StrictObj C F x at P Q
  change (F.obj x).Hom n (evalObj F P) (evalObj F Q) at σ
  have htr := strictCat_eqHom_of_h F n (C.id1_comp1 P.h) (C.id1_comp1 Q.h)
    ((strictOn1 F (C.id1 x)).onHom n σ)
  rw [htr]
  change eqHomL (S := F.obj x) (congrArg (fun p => (F.on1 p).onObj P.a) (C.id1_comp1 P.h))
    (eqHomR (S := F.obj x) (congrArg (fun q => (F.on1 q).onObj Q.a) (C.id1_comp1 Q.h))
      ((F.obj x).comp n
        ((F.obj x).deg0 n ((F.compositor (C.id1 x) Q.h).fwd.comp0 Q.a))
        ((F.obj x).comp n ((F.on1 (C.id1 x)).onHom n σ)
          ((F.obj x).deg0 n ((F.compositor (C.id1 x) P.h).bwd.comp0 P.a))))) = σ
  rw [eqHom_conj]
  have hQ : eqHom0R (congrArg (fun q => (F.on1 q).onObj Q.a) (C.id1_comp1 Q.h))
      ((F.compositor (C.id1 x) Q.h).fwd.comp0 Q.a) =
      (F.unitor x).bwd.comp0 (evalObj F Q) :=
    F.left_unit Q.h Q.a
  have hP : eqHom0L (congrArg (fun p => (F.on1 p).onObj P.a) (C.id1_comp1 P.h))
      ((F.compositor (C.id1 x) P.h).bwd.comp0 P.a) =
      (F.unitor x).fwd.comp0 (evalObj F P) :=
    eqHom0R_inv
      (congrArg (fun p => (F.on1 p).onObj P.a) (C.id1_comp1 P.h))
      ((F.compositor (C.id1 x) P.h).fwd.comp0 P.a)
      ((F.compositor (C.id1 x) P.h).bwd.comp0 P.a)
      ((F.unitor x).bwd.comp0 (evalObj F P))
      ((F.unitor x).fwd.comp0 (evalObj F P))
      ((F.compositor (C.id1 x) P.h).bwd_fwd P.a)
      ((F.unitor x).bwd_fwd (evalObj F P))
      (F.left_unit P.h P.a)
  rw [hQ, hP, ← (F.unitor x).fwd.naturality n σ,
      ← (F.obj x).comp_assoc, ← deg0_comp,
      (F.unitor x).bwd_fwd (evalObj F Q), deg0_id, (F.obj x).id_comp]

private theorem pentagon_fwd_factor {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {w x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) (k : C.Hom1 w x)
    (b : (F.obj w).Obj) :
    eqHom0R (congrArg (fun q => (F.on1 q).onObj b) (C.comp1_assoc g f k))
      ((F.compositor (C.comp1 g f) k).fwd.comp0 b) =
    (F.obj z).comp 0
      ((F.obj z).comp 0 ((F.compositor g (C.comp1 f k)).fwd.comp0 b)
        ((F.on1 g).onHom 0 ((F.compositor f k).fwd.comp0 b)))
      ((F.compositor g f).bwd.comp0 ((F.on1 k).onObj b)) := by
  have hp := F.pentagon g f k b
  rw [eqHom0R_comp] at hp
  calc eqHom0R (congrArg (fun q => (F.on1 q).onObj b) (C.comp1_assoc g f k))
        ((F.compositor (C.comp1 g f) k).fwd.comp0 b)
      = (F.obj z).comp 0
          (eqHom0R (congrArg (fun q => (F.on1 q).onObj b) (C.comp1_assoc g f k))
            ((F.compositor (C.comp1 g f) k).fwd.comp0 b))
          ((F.obj z).id 0 ((F.on1 (C.comp1 g f)).onObj ((F.on1 k).onObj b))) :=
          ((F.obj z).comp_id 0 _).symm
    _ = (F.obj z).comp 0
          (eqHom0R (congrArg (fun q => (F.on1 q).onObj b) (C.comp1_assoc g f k))
            ((F.compositor (C.comp1 g f) k).fwd.comp0 b))
          ((F.obj z).comp 0 ((F.compositor g f).fwd.comp0 ((F.on1 k).onObj b))
            ((F.compositor g f).bwd.comp0 ((F.on1 k).onObj b))) := by
          rw [(F.compositor g f).fwd_bwd ((F.on1 k).onObj b)]
    _ = (F.obj z).comp 0
          ((F.obj z).comp 0
            (eqHom0R (congrArg (fun q => (F.on1 q).onObj b) (C.comp1_assoc g f k))
              ((F.compositor (C.comp1 g f) k).fwd.comp0 b))
            ((F.compositor g f).fwd.comp0 ((F.on1 k).onObj b)))
          ((F.compositor g f).bwd.comp0 ((F.on1 k).onObj b)) := by
          rw [(F.obj z).comp_assoc]
    _ = (F.obj z).comp 0
          ((F.obj z).comp 0 ((F.compositor g (C.comp1 f k)).fwd.comp0 b)
            ((F.on1 g).onHom 0 ((F.compositor f k).fwd.comp0 b)))
          ((F.compositor g f).bwd.comp0 ((F.on1 k).onObj b)) := by
          rw [hp]

private theorem pentagon_bwd_factor {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {w x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) (h : C.Hom1 w x)
    (a : (F.obj w).Obj) :
    eqHom0L (congrArg (fun p => (F.on1 p).onObj a) (C.comp1_assoc g f h))
      ((F.compositor (C.comp1 g f) h).bwd.comp0 a) =
    (F.obj z).comp 0
      ((F.compositor g f).fwd.comp0 ((F.on1 h).onObj a))
      ((F.obj z).comp 0
        ((F.on1 g).onHom 0 ((F.compositor f h).bwd.comp0 a))
        ((F.compositor g (C.comp1 f h)).bwd.comp0 a)) := by
  have hfwd := pentagon_fwd_factor F g f h a
  refine eqHom0R_inv (congrArg (fun p => (F.on1 p).onObj a) (C.comp1_assoc g f h))
    ((F.compositor (C.comp1 g f) h).fwd.comp0 a)
    ((F.compositor (C.comp1 g f) h).bwd.comp0 a)
    _ _ ((F.compositor (C.comp1 g f) h).bwd_fwd a) ?_ hfwd
  simp only [(F.obj z).comp_assoc]
  rw [← (F.obj z).comp_assoc 0 ((F.compositor g f).bwd.comp0 _),
      (F.compositor g f).bwd_fwd ((F.on1 h).onObj a), (F.obj z).id_comp,
      ← (F.obj z).comp_assoc 0 ((F.on1 g).onHom 0 _),
      ← (F.on1 g).map_comp, (F.compositor f h).fwd_bwd a,
      (F.on1 g).map_id, (F.obj z).id_comp,
      (F.compositor g (C.comp1 f h)).fwd_bwd a]

private theorem strictOn1_comp {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) :
    strictOn1 F (C.comp1 g f) = SimpFunctor.comp (strictOn1 F g) (strictOn1 F f) := by
  refine simpFunctor_ext (fun P => strictObj_eq_of_h (C.comp1_assoc g f P.h)) ?_
  intro n P Q σ
  change StrictObj C F x at P Q
  change (F.obj x).Hom n (evalObj F P) (evalObj F Q) at σ
  have htr := strictCat_eqHom_of_h F n (C.comp1_assoc g f P.h) (C.comp1_assoc g f Q.h)
    ((strictOn1 F (C.comp1 g f)).onHom n σ)
  rw [htr]
  change eqHomL (S := F.obj z) (congrArg (fun p => (F.on1 p).onObj P.a) (C.comp1_assoc g f P.h))
    (eqHomR (S := F.obj z) (congrArg (fun q => (F.on1 q).onObj Q.a) (C.comp1_assoc g f Q.h))
      ((F.obj z).comp n
        ((F.obj z).deg0 n ((F.compositor (C.comp1 g f) Q.h).fwd.comp0 Q.a))
        ((F.obj z).comp n ((F.on1 (C.comp1 g f)).onHom n σ)
          ((F.obj z).deg0 n ((F.compositor (C.comp1 g f) P.h).bwd.comp0 P.a))))) =
    (F.obj z).comp n
      ((F.obj z).deg0 n ((F.compositor g (C.comp1 f Q.h)).fwd.comp0 Q.a))
      ((F.obj z).comp n
        ((F.on1 g).onHom n
          ((F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
            ((F.obj y).comp n ((F.on1 f).onHom n σ)
              ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a)))))
        ((F.obj z).deg0 n ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a)))
  rw [eqHom_conj, pentagon_fwd_factor F g f Q.h Q.a, pentagon_bwd_factor F g f P.h P.a]
  rw [deg0_comp, deg0_comp, deg0_comp, deg0_comp]
  rw [(F.on1 g).map_comp, (F.on1 g).map_comp, functor_deg0, functor_deg0]
  simp only [(F.obj z).comp_assoc]
  have hmid :
      (F.obj z).comp n
        ((F.obj z).deg0 n ((F.compositor g f).bwd.comp0 (evalObj F Q)))
        ((F.obj z).comp n
          ((F.on1 (C.comp1 g f)).onHom n σ)
          ((F.obj z).comp n
            ((F.obj z).deg0 n ((F.compositor g f).fwd.comp0 (evalObj F P)))
            ((F.obj z).comp n
              ((F.obj z).deg0 n ((F.on1 g).onHom 0 ((F.compositor f P.h).bwd.comp0 P.a)))
              ((F.obj z).deg0 n ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a))))) =
      (F.obj z).comp n
        ((F.on1 g).onHom n ((F.on1 f).onHom n σ))
        ((F.obj z).comp n
          ((F.obj z).deg0 n ((F.on1 g).onHom 0 ((F.compositor f P.h).bwd.comp0 P.a)))
          ((F.obj z).deg0 n ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a))) := by
    rw [← (F.obj z).comp_assoc n ((F.on1 (C.comp1 g f)).onHom n σ),
        ← (F.compositor g f).fwd.naturality n σ,
        ← (F.obj z).comp_assoc n ((F.obj z).deg0 n ((F.compositor g f).bwd.comp0 (evalObj F Q))),
        ← (F.obj z).comp_assoc n ((F.obj z).deg0 n ((F.compositor g f).bwd.comp0 (evalObj F Q))),
        ← deg0_comp, (F.compositor g f).bwd_fwd (evalObj F Q),
        deg0_id, (F.obj z).id_comp]
  rw [hmid]

private theorem on2_eqHom2 {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y : C.Obj} {f f' g g' : C.Hom1 x y} (hf : f = f') (hg : g = g')
    (α : C.Hom2 f g) (a : (F.obj x).Obj) :
    eqHom0L (congrArg (fun k => (F.on1 k).onObj a) hf)
      (eqHom0R (congrArg (fun k => (F.on1 k).onObj a) hg) ((F.on2 α).comp0 a)) =
      (F.on2 (eqHom2 hf hg α)).comp0 a := by
  cases hf
  cases hg
  rfl

private theorem strictOn2_hComp {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y z : C.Obj} {f f' : C.Hom1 x y} {g g' : C.Hom1 y z}
    (β : C.Hom2 g g') (α : C.Hom2 f f') (P : StrictObj C F x) :
    eqHom0L (S := strictObjCat F z)
      (congrArg (fun K => K.onObj P) (strictOn1_comp F g f))
      (eqHom0R (S := strictObjCat F z)
        (congrArg (fun K => K.onObj P) (strictOn1_comp F g' f'))
        ((strictOn2 F (C.hComp β α)).comp0 P)) =
      (SimpNatTrans.hComp (strictOn2 F β) (strictOn2 F α)).comp0 P := by
  have hL : eqHom0L (S := strictObjCat F z)
        (congrArg (fun K => K.onObj P) (strictOn1_comp F g f))
        (eqHom0R (S := strictObjCat F z)
          (congrArg (fun K => K.onObj P) (strictOn1_comp F g' f'))
          ((strictOn2 F (C.hComp β α)).comp0 P)) =
      (F.on2 (C.hComp β (C.hComp α (C.id2 P.h)))).comp0 P.a := by
    have htr : eqHom0L (S := strictObjCat F z)
        (congrArg (fun K => K.onObj P) (strictOn1_comp F g f))
        (eqHom0R (S := strictObjCat F z)
          (congrArg (fun K => K.onObj P) (strictOn1_comp F g' f'))
          ((strictOn2 F (C.hComp β α)).comp0 P)) =
      eqHom0L (S := F.obj z)
        (congrArg (fun p => (F.on1 p).onObj P.a) (C.comp1_assoc g f P.h))
        (eqHom0R (S := F.obj z)
          (congrArg (fun q => (F.on1 q).onObj P.a) (C.comp1_assoc g' f' P.h))
          ((F.on2 (C.hComp (C.hComp β α) (C.id2 P.h))).comp0 P.a)) :=
      strictCat_eqHom_of_h F 0 (C.comp1_assoc g f P.h) (C.comp1_assoc g' f' P.h)
        ((strictOn2 F (C.hComp β α)).comp0 P)
    rw [htr, on2_eqHom2 F (C.comp1_assoc g f P.h) (C.comp1_assoc g' f' P.h),
        C.hComp_assoc β α (C.id2 P.h)]
  rw [hL]
  change (F.on2 (C.hComp β (C.hComp α (C.id2 P.h)))).comp0 P.a =
    (F.obj z).comp 0
      ((F.on2 (C.hComp β (C.id2 (C.comp1 f' P.h)))).comp0 P.a)
      ((F.obj z).comp 0
        ((F.obj z).deg0 0 ((F.compositor g (C.comp1 f' P.h)).fwd.comp0 P.a))
        ((F.obj z).comp 0
          ((F.on1 g).onHom 0 ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a))
          ((F.obj z).deg0 0 ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a))))
  have hdeg0 : ∀ {a b : (F.obj z).Obj} (t : (F.obj z).Hom 0 a b),
      (F.obj z).deg0 0 t = t := by
    intro a b t
    unfold SimpCat.deg0
    have hid : SimplexMap.constDeg 0 = SimplexMap.id 0 := by
      apply simplexMap_ext
      intro i
      cases i with | mk v hv =>
      have hv0 : v = 0 := Nat.lt_one_iff.mp hv
      subst hv0
      rfl
    rw [hid, (F.obj z).sMap_id]
  rw [hdeg0, hdeg0]
  have h1 := compositor_nat_id2 F β (C.comp1 f' P.h) P.a
  have h2 := F.compositor_nat β (C.hComp α (C.id2 P.h)) P.a
  symm
  calc (F.obj z).comp 0
        ((F.on2 (C.hComp β (C.id2 (C.comp1 f' P.h)))).comp0 P.a)
        ((F.obj z).comp 0
          ((F.compositor g (C.comp1 f' P.h)).fwd.comp0 P.a)
          ((F.obj z).comp 0
            ((F.on1 g).onHom 0 ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a))
            ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a)))
      = (F.obj z).comp 0
          ((F.obj z).comp 0
            ((F.on2 (C.hComp β (C.id2 (C.comp1 f' P.h)))).comp0 P.a)
            ((F.compositor g (C.comp1 f' P.h)).fwd.comp0 P.a))
          ((F.obj z).comp 0
            ((F.on1 g).onHom 0 ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a))
            ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a)) := by
          rw [(F.obj z).comp_assoc]
    _ = (F.obj z).comp 0
          ((F.obj z).comp 0
            ((F.compositor g' (C.comp1 f' P.h)).fwd.comp0 P.a)
            ((F.on2 β).comp0 ((F.on1 (C.comp1 f' P.h)).onObj P.a)))
          ((F.obj z).comp 0
            ((F.on1 g).onHom 0 ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a))
            ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a)) := by
          rw [h1]
    _ = (F.obj z).comp 0
          ((F.obj z).comp 0
            ((F.compositor g' (C.comp1 f' P.h)).fwd.comp0 P.a)
            ((SimpNatTrans.hComp (F.on2 β) (F.on2 (C.hComp α (C.id2 P.h)))).comp0 P.a))
          ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a) := by
          simp only [SimpNatTrans.hComp, (F.obj z).comp_assoc]
    _ = (F.obj z).comp 0
          ((F.obj z).comp 0
            ((F.on2 (C.hComp β (C.hComp α (C.id2 P.h)))).comp0 P.a)
            ((F.compositor g (C.comp1 f P.h)).fwd.comp0 P.a))
          ((F.compositor g (C.comp1 f P.h)).bwd.comp0 P.a) := by
          rw [← h2]
    _ = (F.on2 (C.hComp β (C.hComp α (C.id2 P.h)))).comp0 P.a := by
          rw [(F.obj z).comp_assoc, (F.compositor g (C.comp1 f P.h)).fwd_bwd P.a,
              (F.obj z).comp_id]

/-- Explicit 2-categorical strictification `strictifyPseudo F : Strict2FunctorSCat C`. -/
private abbrev strictifyPseudo {C : Strict2Cat} (F : PseudoFunctorSCat C) :
    Strict2FunctorSCat C where
  obj := strictObjCat F
  on1 := strictOn1 F
  on2 := strictOn2 F
  strict_id := strictOn1_id F
  strict_comp := strictOn1_comp F
  strict_vId := fun f P => by
    change (F.on2 (C.hComp (C.id2 f) (C.id2 P.h))).comp0 P.a =
      (F.obj _).id 0 ((F.on1 (C.comp1 f P.h)).onObj P.a)
    rw [C.hComp_id2 f P.h, F.on2_id (C.comp1 f P.h) P.a]
  strict_vComp := fun β α P => by
    change (F.on2 (C.hComp (C.vComp β α) (C.id2 P.h))).comp0 P.a =
      (F.obj _).comp 0 ((F.on2 (C.hComp β (C.id2 P.h))).comp0 P.a)
        ((F.on2 (C.hComp α (C.id2 P.h))).comp0 P.a)
    rw [← F.on2_vComp, C.interchange, C.id2_vComp (C.id2 P.h)]
  strict_hComp := strictOn2_hComp F

/-! ## Section 3: Pointwise Simplicial Equivalence and Pseudonatural Equivalence -/

private def evalFunc {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) :
    SimpFunctor (strictObjCat F x) (F.obj x) where
  onObj := evalObj F
  onHom := fun _ {_ _} σ => σ
  map_sMap := fun {_ _ _ _} _ _ => rfl
  map_id := fun _ _ => rfl
  map_comp := fun _ {_ _ _} _ _ => rfl

private def secFunc {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) :
    SimpFunctor (F.obj x) (strictObjCat F x) where
  onObj := fun a => StrictObj.mk x (C.id1 x) a
  onHom := fun n {_ _} σ => (F.on1 (C.id1 x)).onHom n σ
  map_sMap := fun {_ _ _ _} θ σ => (F.on1 (C.id1 x)).map_sMap θ σ
  map_id := fun n a => (F.on1 (C.id1 x)).map_id n a
  map_comp := fun n {_ _ _} τ σ => (F.on1 (C.id1 x)).map_comp n τ σ

private def strictifyCompEquiv {C : Strict2Cat} (F : PseudoFunctorSCat C) (x : C.Obj) :
    SimpEquiv (strictObjCat F x) (F.obj x) where
  toFun := evalFunc F x
  invFun := secFunc F x
  rightIso :=
    { fwd := (F.unitor x).bwd
      bwd := (F.unitor x).fwd
      bwd_fwd := (F.unitor x).fwd_bwd
      fwd_bwd := (F.unitor x).bwd_fwd }
  leftIso :=
    { fwd :=
        { comp0 := fun P => (F.unitor x).bwd.comp0 (evalObj F P)
          naturality := fun n {_ _} σ => (F.unitor x).bwd.naturality n σ }
      bwd :=
        { comp0 := fun P => (F.unitor x).fwd.comp0 (evalObj F P)
          naturality := fun n {_ _} σ => (F.unitor x).fwd.naturality n σ }
      bwd_fwd := fun P => (F.unitor x).fwd_bwd (evalObj F P)
      fwd_bwd := fun P => (F.unitor x).bwd_fwd (evalObj F P) }
  fullyFaithful := fun _ _ _ => ⟨fun _ _ h => h, fun τ => ⟨τ, rfl⟩⟩

private def strictifyNatIso {C : Strict2Cat} (F : PseudoFunctorSCat C)
    {x y : C.Obj} (f : C.Hom1 x y) :
    SimpNatIso (SimpFunctor.comp (F.on1 f) (evalFunc F x))
               (SimpFunctor.comp (evalFunc F y) (strictOn1 F f)) where
  fwd :=
    { comp0 := fun P => (F.compositor f P.h).fwd.comp0 P.a
      naturality := fun n {P Q} σ => by
        change StrictObj C F x at P Q
        change (F.obj x).Hom n (evalObj F P) (evalObj F Q) at σ
        change (F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
            ((F.on1 f).onHom n σ) =
          (F.obj y).comp n
            ((F.obj y).comp n
              ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
              ((F.obj y).comp n ((F.on1 f).onHom n σ)
                ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))))
            ((F.obj y).deg0 n ((F.compositor f P.h).fwd.comp0 P.a))
        simp only [(F.obj y).comp_assoc]
        rw [← deg0_comp, (F.compositor f P.h).bwd_fwd P.a, deg0_id, (F.obj y).comp_id] }
  bwd :=
    { comp0 := fun P => (F.compositor f P.h).bwd.comp0 P.a
      naturality := fun n {P Q} σ => by
        change (F.obj y).comp n
            ((F.obj y).deg0 n ((F.compositor f Q.h).bwd.comp0 Q.a))
            ((F.obj y).comp n
              ((F.obj y).deg0 n ((F.compositor f Q.h).fwd.comp0 Q.a))
              ((F.obj y).comp n ((F.on1 f).onHom n σ)
                ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a)))) =
          (F.obj y).comp n ((F.on1 f).onHom n σ)
            ((F.obj y).deg0 n ((F.compositor f P.h).bwd.comp0 P.a))
        rw [← (F.obj y).comp_assoc, ← deg0_comp, (F.compositor f Q.h).bwd_fwd Q.a,
            deg0_id, (F.obj y).id_comp] }
  bwd_fwd := fun P => (F.compositor f P.h).bwd_fwd P.a
  fwd_bwd := fun P => (F.compositor f P.h).fwd_bwd P.a

private theorem strictCat_eqHom0R_of_h {C : Strict2Cat} (F : PseudoFunctorSCat C) {x : C.Obj}
    {P : StrictObj C F x} {u : C.Obj} {h1 h2 : C.Hom1 u x} {a : (F.obj u).Obj}
    (hh : h1 = h2) (t : (strictObjCat F x).Hom 0 P (StrictObj.mk u h1 a)) :
    eqHom0R (S := strictObjCat F x) (strictObj_eq_of_h hh) t =
      eqHom0R (S := F.obj x) (congrArg (fun q => (F.on1 q).onObj a) hh) t := by
  cases hh
  rfl

/-- Main explicit pseudonatural equivalence `strictifyPseudo F ≃ F`. -/
private def strictifyEquiv {C : Strict2Cat} (F : PseudoFunctorSCat C) :
    PseudoNatEquiv (strictifyPseudo F).toPseudo F where
  comp := strictifyCompEquiv F
  natIso := strictifyNatIso F
  nat_unit := fun x P => by
    change StrictObj C F x at P
    have htr : eqHom0R (S := strictObjCat F x)
        (congrArg (fun K => K.onObj P) (strictOn1_id F x).symm)
        ((strictObjCat F x).id 0 P) =
      eqHom0R (S := F.obj x)
        (congrArg (fun q => (F.on1 q).onObj P.a) (C.id1_comp1 P.h).symm)
        ((F.obj x).id 0 (evalObj F P)) :=
      strictCat_eqHom0R_of_h F (C.id1_comp1 P.h).symm ((strictObjCat F x).id 0 P)
    change (F.obj x).comp 0 ((F.compositor (C.id1 x) P.h).fwd.comp0 P.a)
        ((F.unitor x).fwd.comp0 (evalObj F P)) =
      eqHom0R (S := strictObjCat F x)
        (congrArg (fun K => K.onObj P) (strictOn1_id F x).symm)
        ((strictObjCat F x).id 0 P)
    rw [htr]
    refine eqHom0R_eq_id_of_eq (congrArg (fun q => (F.on1 q).onObj P.a) (C.id1_comp1 P.h)) _ ?_
    rw [eqHom0R_comp, F.left_unit P.h P.a, (F.unitor x).bwd_fwd (evalObj F P)]
  nat_comp := fun {x _ z} g f P => by
    change StrictObj C F x at P
    have htr : eqHom0R (S := strictObjCat F z)
        (congrArg (fun K => K.onObj P) (strictOn1_comp F g f).symm)
        ((strictObjCat F z).id 0 ((SimpFunctor.comp (strictOn1 F g) (strictOn1 F f)).onObj P)) =
      eqHom0R (S := F.obj z)
        (congrArg (fun q => (F.on1 q).onObj P.a) (C.comp1_assoc g f P.h).symm)
        ((F.obj z).id 0 ((F.on1 (C.comp1 g (C.comp1 f P.h))).onObj P.a)) :=
      strictCat_eqHom0R_of_h F (C.comp1_assoc g f P.h).symm
        ((strictObjCat F z).id 0 ((SimpFunctor.comp (strictOn1 F g) (strictOn1 F f)).onObj P))
    change (F.obj z).comp 0 ((F.compositor (C.comp1 g f) P.h).fwd.comp0 P.a)
        ((F.compositor g f).fwd.comp0 (evalObj F P)) =
      (F.obj z).comp 0
        (eqHom0R (S := strictObjCat F z)
          (congrArg (fun K => K.onObj P) (strictOn1_comp F g f).symm)
          ((strictObjCat F z).id 0 ((SimpFunctor.comp (strictOn1 F g) (strictOn1 F f)).onObj P)))
        ((F.obj z).comp 0 ((F.compositor g (C.comp1 f P.h)).fwd.comp0 P.a)
          ((F.on1 g).onHom 0 ((F.compositor f P.h).fwd.comp0 P.a)))
    rw [htr, eqHom0R_id_comp]
    exact eqHom0R_symm_cancel (congrArg (fun q => (F.on1 q).onObj P.a) (C.comp1_assoc g f P.h))
      _ _ (F.pentagon g f P.h P.a)
  nat_hom2 := fun α P => compositor_nat_id2 F α P.h P.a

end OMA.S_mo_438484

theorem OMA.solution : type_of% @OMA.S_mo_438484.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F
    exact ⟨OMA.S_mo_438484.strictifyPseudo F, ⟨OMA.S_mo_438484.strictifyEquiv F⟩⟩
  · intro C P Φ
    exact ⟨OMA.S_mo_438484.strictifyPseudo (P.toPseudo Φ),
      P.represents_of_equiv (OMA.S_mo_438484.strictifyPseudo (P.toPseudo Φ)) Φ
        ⟨OMA.S_mo_438484.strictifyEquiv (P.toPseudo Φ)⟩⟩
  · intro h
    cases h
  · exact ⟨OMA.S_mo_438484.strictifyPseudo OMA.S_mo_438484.nonStrictZ2Pseudo,
      ⟨OMA.S_mo_438484.strictifyEquiv OMA.S_mo_438484.nonStrictZ2Pseudo⟩⟩
