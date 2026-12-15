import OMAStatements.S_mo_180746

/-!
# Proof of `OMA.S_mo_180746.main`

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of the
characterization of stability for $(1,1)$- and $(2,1)$-categories:
1. Collapse of literal stability in pointed $(1,1)$-categories.
2. Collapse of literal stability in pointed $(2,1)$-categories.
3. Self-enrichment, 2-biproducts, strict 2-kernels, and strict 2-cokernels in $\mathbf{Pic}$.
4. Truncated stability ($\Omega$, $\Omega^2 \simeq 0$, $\Sigma^2 \simeq 0$, $\Sigma \dashv \Omega$,
   Postnikov fiber-cofiber sequence) in $\mathbf{Pic}$.
5. Dupont–Vitale 6-term $\pi_1/\pi_0$ exact sequences, 2-abelian ker/coker laws, non-triviality,
   and separation from 1-abelian categories.
-/

namespace OMA.P_mo_180746

open OMA.S_mo_180746

universe u v

/-! ### Section 0: Constructive Abelian Group & Quotient Exactness Helpers -/

private theorem ab_add_zero (G : AbGroup.{u}) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGroup.{u}) (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_neg_zero (G : AbGroup.{u}) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (G : AbGroup.{u}) (x : G.Carrier) : G.neg (G.neg x) = x := by
  have h := congrArg (fun t => G.add t x) (G.add_left_neg (G.neg x))
  rw [G.zero_add, G.add_assoc, G.add_left_neg, ab_add_zero] at h
  exact h

private theorem ab_neg_add (G : AbGroup.{u}) (x y : G.Carrier) :
    G.add (G.neg x) (G.neg y) = G.neg (G.add x y) := by
  have h1 : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg y), G.add_comm (G.neg y) x,
        G.add_assoc x, G.add_left_neg, ab_add_zero, G.add_left_neg]
  have h2 := congrArg (fun t => G.add t (G.neg (G.add x y))) h1
  rw [G.zero_add, G.add_assoc, ab_add_right_neg, ab_add_zero] at h2
  exact h2

private theorem ab_hom_zero {G : AbGroup.{u}} {H : AbGroup.{v}} (f : AbHom G H) :
    f.toFun G.zero = H.zero := by
  have h := f.map_add G.zero G.zero
  rw [G.zero_add] at h
  have h2 := congrArg (H.add (H.neg (f.toFun G.zero))) h
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h2
  exact h2.symm

private theorem ab_hom_neg {G : AbGroup.{u}} {H : AbGroup.{v}} (f : AbHom G H) (x : G.Carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  have h1 : H.add (f.toFun (G.neg x)) (f.toFun x) = H.zero := by
    rw [← f.map_add, G.add_left_neg, ab_hom_zero]
  have h2 := congrArg (fun t => H.add t (H.neg (f.toFun x))) h1
  rw [H.zero_add, H.add_assoc, ab_add_right_neg, ab_add_zero] at h2
  exact h2

private theorem isExactAt_of_iff {A : AbGroup.{u}} {B : AbGroup.{v}} {C : AbGroup.{u}}
    {f : AbHom A B} {g : AbHom B C}
    (h : ∀ b, g.toFun b = C.zero ↔ ∃ a, f.toFun a = b) : IsExactAt f g :=
  ⟨fun a => (h (f.toFun a)).mpr ⟨a, rfl⟩, fun b hb => (h b).mp hb⟩

private theorem ab_eq_of_add_neg_zero (G : AbGroup.{u}) {x y : G.Carrier}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  have h2 := congrArg (fun t => G.add t y) h
  rw [G.zero_add, G.add_assoc, G.add_left_neg, ab_add_zero] at h2
  exact h2

private theorem pi0Rel_refl (P : PicObj.{u}) (x : P.obj0.Carrier) : Pi0Rel P x x :=
  ⟨P.obj1.zero, by rw [ab_hom_zero, ab_add_zero]⟩

private theorem pi0Rel_symm (P : PicObj.{u}) {x y : P.obj0.Carrier} (h : Pi0Rel P x y) :
    Pi0Rel P y x := by
  rcases h with ⟨a, ha⟩
  refine ⟨P.obj1.neg a, ?_⟩
  rw [← ha, ab_hom_neg, P.obj0.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem pi0Rel_trans (P : PicObj.{u}) {x y z : P.obj0.Carrier}
    (h1 : Pi0Rel P x y) (h2 : Pi0Rel P y z) : Pi0Rel P x z := by
  rcases h1 with ⟨a1, ha1⟩
  rcases h2 with ⟨a2, ha2⟩
  refine ⟨P.obj1.add a1 a2, ?_⟩
  rw [P.d.map_add, ← P.obj0.add_assoc, ha1, ha2]

private theorem pi0Rel_exact (P : PicObj.{u}) {x y : P.obj0.Carrier}
    (h : Quot.mk (Pi0Rel P) x = Quot.mk (Pi0Rel P) y) : Pi0Rel P x y := by
  let pred : Quot (Pi0Rel P) → Prop :=
    Quot.lift (r := Pi0Rel P) (fun z => Pi0Rel P x z)
      (fun _ _ hrel => propext ⟨fun h1 => pi0Rel_trans P h1 hrel,
                                fun h2 => pi0Rel_trans P h2 (pi0Rel_symm P hrel)⟩)
  have hp : pred (Quot.mk (Pi0Rel P) x) = pred (Quot.mk (Pi0Rel P) y) := congrArg pred h
  exact hp.mp (pi0Rel_refl P x)

private theorem cokerRel_refl {P Q : PicObj.{u}} (f : PicHom P Q)
    (z : P.obj0.Carrier × Q.obj1.Carrier) : CokerRel f z z :=
  ⟨P.obj1.zero,
   by rw [ab_hom_zero, ab_add_zero],
   by rw [ab_hom_zero, ab_neg_zero, ab_add_zero]⟩

private theorem cokerRel_symm {P Q : PicObj.{u}} (f : PicHom P Q)
    {z1 z2 : P.obj0.Carrier × Q.obj1.Carrier} (h : CokerRel f z1 z2) : CokerRel f z2 z1 := by
  rcases h with ⟨a, h1, h2⟩
  refine ⟨P.obj1.neg a, ?_, ?_⟩
  · rw [← h1, ab_hom_neg, P.obj0.add_assoc, ab_add_right_neg, ab_add_zero]
  · rw [← h2, ab_hom_neg, ab_neg_neg, Q.obj1.add_assoc, Q.obj1.add_left_neg, ab_add_zero]

private theorem cokerRel_trans {P Q : PicObj.{u}} (f : PicHom P Q)
    {z1 z2 z3 : P.obj0.Carrier × Q.obj1.Carrier}
    (h1 : CokerRel f z1 z2) (h2 : CokerRel f z2 z3) : CokerRel f z1 z3 := by
  rcases h1 with ⟨a1, h11, h12⟩
  rcases h2 with ⟨a2, h21, h22⟩
  refine ⟨P.obj1.add a1 a2, ?_, ?_⟩
  · rw [P.d.map_add, ← P.obj0.add_assoc, h11, h21]
  · rw [f.f1.map_add, ← ab_neg_add, ← Q.obj1.add_assoc, h12, h22]

private theorem cokerRel_exact {P Q : PicObj.{u}} (f : PicHom P Q)
    {z1 z2 : P.obj0.Carrier × Q.obj1.Carrier}
    (h : Quot.mk (CokerRel f) z1 = Quot.mk (CokerRel f) z2) : CokerRel f z1 z2 := by
  let pred : Quot (CokerRel f) → Prop :=
    Quot.lift (r := CokerRel f) (fun z => CokerRel f z1 z)
      (fun _ _ hrel => propext ⟨fun h1 => cokerRel_trans f h1 hrel,
                                fun h2 => cokerRel_trans f h2 (cokerRel_symm f hrel)⟩)
  have hp : pred (Quot.mk (CokerRel f) z1) = pred (Quot.mk (CokerRel f) z2) := congrArg pred h
  exact hp.mp (cokerRel_refl f z1)

private theorem abHom_ext {G : AbGroup.{u}} {H : AbGroup.{v}} {f g : AbHom G H}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private theorem picHom_ext {P Q : PicObj.{u}} {f g : PicHom P Q}
    (h1 : ∀ a, f.f1.toFun a = g.f1.toFun a) (h0 : ∀ x, f.f0.toFun x = g.f0.toFun x) : f = g := by
  cases f; cases g; congr 1
  · exact abHom_ext h1
  · exact abHom_ext h0

private theorem pic2Cell_ext {P Q : PicObj.{u}} {f g : PicHom P Q} {α β : Pic2Cell f g}
    (h : ∀ x, α.h.toFun x = β.h.toFun x) : α = β := by
  cases α; cases β; congr 1; exact abHom_ext h

/-! ### Section 1: Literal Stability Collapse for $(1,1)$-Categories -/

private theorem part1_proof (C : PointedCat1.{u}) (Ω : C.Obj → C.Obj)
    (hΩ : ∀ X, IsLoopObj1 C X (Ω X)) :
    (∀ X, Nonempty (Iso1 C.toCat1 (Ω X) C.zero)) ∧
    (IsEssSurj1 C.toCat1 Ω → ∀ X, Nonempty (Iso1 C.toCat1 X C.zero)) := by
  have hloop : ∀ X, Nonempty (Iso1 C.toCat1 (Ω X) C.zero) := by
    intro X
    have hpb := hΩ X
    rcases hpb.universal (C.id C.zero) (C.id C.zero) rfl with ⟨u, _, _⟩
    refine ⟨{
      hom := C.toZero (Ω X)
      inv := u
      hom_inv := by
        have h1 := C.toZero_uniq (C.comp (C.toZero (Ω X)) u)
        have h2 := C.toZero_uniq (C.id C.zero)
        exact h1.trans h2.symm
      inv_hom := by
        rcases hpb.universal (C.toZero (Ω X)) (C.toZero (Ω X)) rfl with ⟨w, _, huniq⟩
        have h1 := huniq (C.comp u (C.toZero (Ω X))) (C.toZero_uniq _) (C.toZero_uniq _)
        have h2 := huniq (C.id (Ω X)) (C.toZero_uniq _) (C.toZero_uniq _)
        exact h1.trans h2.symm
    }⟩
  refine ⟨hloop, ?_⟩
  intro hess Y
  rcases hess Y with ⟨X, ⟨e1⟩⟩
  rcases hloop X with ⟨e2⟩
  refine ⟨{
    hom := C.comp e2.hom e1.inv
    inv := C.comp e1.hom e2.inv
    hom_inv := by
      rw [C.comp_assoc, ← C.comp_assoc e1.inv e1.hom e2.inv, e1.inv_hom, C.id_comp, e2.hom_inv]
    inv_hom := by
      rw [C.comp_assoc, ← C.comp_assoc e2.inv e2.hom e1.inv, e2.inv_hom, C.id_comp, e1.hom_inv]
  }⟩

/-! ### Section 2: Literal Stability Collapse for $(2,1)$-Categories -/

private theorem discrete_of_equiv {G : Groupoid.{u}} {H : Groupoid.{v}}
    (F : GpdFunctor G H) (hF : IsGpdEquiv F) (hH : IsDiscreteGpd H) : IsDiscreteGpd G := by
  intro x y α β
  rcases hF.full_faithful (F.map α) with ⟨α0, _, huniq⟩
  have h1 : α = α0 := huniq α rfl
  have h2 : β = α0 := huniq β (hH (F.map β) (F.map α))
  exact h1.trans h2.symm

private theorem contr_of_equiv {G : Groupoid.{u}} {H : Groupoid.{v}}
    (F : GpdFunctor G H) (hF : IsGpdEquiv F) (hH : IsContractibleGpd H) : IsContractibleGpd G := by
  rcases hH with ⟨⟨y0⟩, hHom⟩
  rcases hF.ess_surj y0 with ⟨x0, _⟩
  refine ⟨⟨x0⟩, ?_⟩
  intro x1 x2
  rcases hHom (F.obj x1) (F.obj x2) with ⟨β, hβ⟩
  rcases hF.full_faithful β with ⟨α, _, huniq⟩
  refine ⟨α, ?_⟩
  intro α'
  exact huniq α' (hβ (F.map α'))

private theorem loopGpd_discrete (G : Groupoid.{u}) (x0 : G.Obj) :
    IsDiscreteGpd (loopGpd G x0) := by
  intro _ _ α β
  cases α with
  | up a =>
    cases β with
    | up b =>
      cases a; cases b; rfl

private theorem loopGpd_contr_of_discrete (G : Groupoid.{u}) (x0 : G.Obj)
    (hG : IsDiscreteGpd G) : IsContractibleGpd (loopGpd G x0) := by
  refine ⟨⟨G.id x0⟩, ?_⟩
  intro α β
  refine ⟨⟨⟨hG α β⟩⟩, ?_⟩
  intro γ
  cases γ with
  | up g => cases g; rfl

private theorem equiv_zero_of_contr_hom (C : PointedCat21.{u}) (Y : C.Obj)
    (hcontr : IsContractibleGpd (C.Hom Y Y)) : Nonempty (Equiv21 C.toCat21 Y C.zero) := by
  rcases hcontr.2 (C.comp1 (C.fromZero Y) (C.toZero Y)) (C.id1 Y) with ⟨lInv, _⟩
  rcases (C.homToZero_contr C.zero).2 (C.comp1 (C.toZero Y) (C.fromZero Y)) (C.id1 C.zero) with ⟨rInv, _⟩
  exact ⟨{ toFun := C.toZero Y, invFun := C.fromZero Y, leftInv := lInv, rightInv := rInv }⟩

private def equiv21_trans {C : Cat21.{u}} {X Y Z : C.Obj}
    (e1 : Equiv21 C X Y) (e2 : Equiv21 C Y Z) : Equiv21 C X Z where
  toFun := C.comp1 e2.toFun e1.toFun
  invFun := C.comp1 e1.invFun e2.invFun
  leftInv := by
    have h1 : (C.Hom X X).Hom
        (C.comp1 (C.comp1 e1.invFun e2.invFun) (C.comp1 e2.toFun e1.toFun))
        (C.comp1 e1.invFun (C.comp1 (C.comp1 e2.invFun e2.toFun) e1.toFun)) := by
      rw [C.comp1_assoc, ← C.comp1_assoc e2.invFun e2.toFun e1.toFun]
      exact (C.Hom X X).id _
    have h2 : (C.Hom X X).Hom
        (C.comp1 e1.invFun (C.comp1 (C.comp1 e2.invFun e2.toFun) e1.toFun))
        (C.comp1 e1.invFun (C.comp1 (C.id1 Y) e1.toFun)) :=
      C.comp2 ((C.Hom Y X).id e1.invFun) (C.comp2 e2.leftInv ((C.Hom X Y).id e1.toFun))
    have h3 : (C.Hom X X).Hom
        (C.comp1 e1.invFun (C.comp1 (C.id1 Y) e1.toFun))
        (C.id1 X) := by
      rw [C.id1_comp1]
      exact e1.leftInv
    exact (C.Hom X X).comp h3 ((C.Hom X X).comp h2 h1)
  rightInv := by
    have h1 : (C.Hom Z Z).Hom
        (C.comp1 (C.comp1 e2.toFun e1.toFun) (C.comp1 e1.invFun e2.invFun))
        (C.comp1 e2.toFun (C.comp1 (C.comp1 e1.toFun e1.invFun) e2.invFun)) := by
      rw [C.comp1_assoc, ← C.comp1_assoc e1.toFun e1.invFun e2.invFun]
      exact (C.Hom Z Z).id _
    have h2 : (C.Hom Z Z).Hom
        (C.comp1 e2.toFun (C.comp1 (C.comp1 e1.toFun e1.invFun) e2.invFun))
        (C.comp1 e2.toFun (C.comp1 (C.id1 Y) e2.invFun)) :=
      C.comp2 ((C.Hom Y Z).id e2.toFun) (C.comp2 e1.rightInv ((C.Hom Z Y).id e2.invFun))
    have h3 : (C.Hom Z Z).Hom
        (C.comp1 e2.toFun (C.comp1 (C.id1 Y) e2.invFun))
        (C.id1 Z) := by
      rw [C.id1_comp1]
      exact e2.rightInv
    exact (C.Hom Z Z).comp h3 ((C.Hom Z Z).comp h2 h1)

private def equiv21_symm {C : Cat21.{u}} {X Y : C.Obj} (e : Equiv21 C X Y) :
    Equiv21 C Y X where
  toFun := e.invFun
  invFun := e.toFun
  leftInv := e.rightInv
  rightInv := e.leftInv

private theorem discrete_hom_of_equiv21 {C : Cat21.{u}} {X Y : C.Obj}
    (e : Equiv21 C X Y) (A : C.Obj) (hX : IsDiscreteGpd (C.Hom A X)) :
    IsDiscreteGpd (C.Hom A Y) := by
  intro g1 g2 α β
  have heq : C.comp2 ((C.Hom Y X).id e.invFun) α = C.comp2 ((C.Hom Y X).id e.invFun) β :=
    hX _ _
  have hpost :
      C.comp2 ((C.Hom X Y).id e.toFun) (C.comp2 ((C.Hom Y X).id e.invFun) α) =
      C.comp2 ((C.Hom X Y).id e.toFun) (C.comp2 ((C.Hom Y X).id e.invFun) β) :=
    congrArg (fun γ => C.comp2 ((C.Hom X Y).id e.toFun) γ) heq
  have ha_assoc : HEq
      (C.comp2 (C.comp2 ((C.Hom X Y).id e.toFun) ((C.Hom Y X).id e.invFun)) α)
      (C.comp2 ((C.Hom X Y).id e.toFun) (C.comp2 ((C.Hom Y X).id e.invFun) α)) :=
    C.comp2_assoc ((C.Hom X Y).id e.toFun) ((C.Hom Y X).id e.invFun) α
  have hb_assoc : HEq
      (C.comp2 (C.comp2 ((C.Hom X Y).id e.toFun) ((C.Hom Y X).id e.invFun)) β)
      (C.comp2 ((C.Hom X Y).id e.toFun) (C.comp2 ((C.Hom Y X).id e.invFun) β)) :=
    C.comp2_assoc ((C.Hom X Y).id e.toFun) ((C.Hom Y X).id e.invFun) β
  have hcomp :
      C.comp2 (C.comp2 ((C.Hom X Y).id e.toFun) ((C.Hom Y X).id e.invFun)) α =
      C.comp2 (C.comp2 ((C.Hom X Y).id e.toFun) ((C.Hom Y X).id e.invFun)) β :=
    eq_of_heq (ha_assoc.trans ((heq_of_eq hpost).trans hb_assoc.symm))
  rw [C.comp2_id e.toFun e.invFun] at hcomp
  have hnat : ∀ (γ : (C.Hom A Y).Hom g1 g2),
      (C.Hom A Y).comp
        (C.comp2 e.rightInv ((C.Hom A Y).id g2))
        (C.comp2 ((C.Hom Y Y).id (C.comp1 e.toFun e.invFun)) γ) =
      (C.Hom A Y).comp
        (C.comp2 ((C.Hom Y Y).id (C.id1 Y)) γ)
        (C.comp2 e.rightInv ((C.Hom A Y).id g1)) := by
    intro γ
    rw [← C.comp2_interchange, ← C.comp2_interchange,
        (C.Hom Y Y).comp_id, (C.Hom Y Y).id_comp,
        (C.Hom A Y).id_comp, (C.Hom A Y).comp_id]
  have h1 :
      (C.Hom A Y).comp
        (C.comp2 ((C.Hom Y Y).id (C.id1 Y)) α)
        (C.comp2 e.rightInv ((C.Hom A Y).id g1)) =
      (C.Hom A Y).comp
        (C.comp2 ((C.Hom Y Y).id (C.id1 Y)) β)
        (C.comp2 e.rightInv ((C.Hom A Y).id g1)) := by
    rw [← hnat α, ← hnat β, hcomp]
  have h2 := congrArg
    (fun t => (C.Hom A Y).comp t ((C.Hom A Y).inv (C.comp2 e.rightInv ((C.Hom A Y).id g1)))) h1
  rw [(C.Hom A Y).comp_assoc, (C.Hom A Y).comp_assoc,
      (C.Hom A Y).comp_inv, (C.Hom A Y).comp_id, (C.Hom A Y).comp_id] at h2
  exact eq_of_heq ((C.id1_comp2 α).symm.trans ((heq_of_eq h2).trans (C.id1_comp2 β)))

private theorem part2_proof (C : PointedCat21.{u}) (Ω : C.Obj → C.Obj)
    (hΩ : ∀ X, IsHomotopyLoop21 C X (Ω X)) :
    (∀ A X, IsDiscreteGpd (C.Hom A (Ω X))) ∧
    (∀ X, Nonempty (Equiv21 C.toCat21 (Ω (Ω X)) C.zero)) ∧
    (IsEssSurj21 C.toCat21 Ω → ∀ X, Nonempty (Equiv21 C.toCat21 X C.zero)) := by
  have hdisc : ∀ A X, IsDiscreteGpd (C.Hom A (Ω X)) := by
    intro A X
    rcases hΩ X A with ⟨F, hF⟩
    exact discrete_of_equiv F hF (loopGpd_discrete (C.Hom A X) (zeroMor21 C A X))
  have hΩ2 : ∀ X, Nonempty (Equiv21 C.toCat21 (Ω (Ω X)) C.zero) := by
    intro X
    rcases hΩ (Ω X) (Ω (Ω X)) with ⟨F, hF⟩
    have hcontr : IsContractibleGpd (C.Hom (Ω (Ω X)) (Ω (Ω X))) :=
      contr_of_equiv F hF (loopGpd_contr_of_discrete (C.Hom (Ω (Ω X)) (Ω X))
        (zeroMor21 C (Ω (Ω X)) (Ω X)) (hdisc (Ω (Ω X)) X))
    exact equiv_zero_of_contr_hom C (Ω (Ω X)) hcontr
  refine ⟨hdisc, hΩ2, ?_⟩
  intro hess Y
  rcases hess Y with ⟨X1, ⟨e1⟩⟩
  rcases hess X1 with ⟨X2, ⟨e2⟩⟩
  have hdiscX1 : IsDiscreteGpd (C.Hom (Ω X1) X1) :=
    discrete_hom_of_equiv21 e2 (Ω X1) (hdisc (Ω X1) X2)
  rcases hΩ X1 (Ω X1) with ⟨F, hF⟩
  have hcontr : IsContractibleGpd (C.Hom (Ω X1) (Ω X1)) :=
    contr_of_equiv F hF (loopGpd_contr_of_discrete (C.Hom (Ω X1) X1)
      (zeroMor21 C (Ω X1) X1) hdiscX1)
  rcases equiv_zero_of_contr_hom C (Ω X1) hcontr with ⟨e0⟩
  exact ⟨equiv21_trans (equiv21_symm e1) e0⟩

/-! ### Section 3: Self-Enrichment, 2-Biproducts, 2-Kernels, and 2-Cokernels in $\mathbf{Pic}$ -/

private theorem pic_self_enriched (P Q : PicObj.{u}) :
    ∃ F : GpdFunctor (PicCat21.Hom P Q) (picToGpd (picInternalHom P Q)), IsGpdEquiv F := by
  let F : GpdFunctor (PicCat21.Hom P Q) (picToGpd (picInternalHom P Q)) :=
    { obj := fun f => f
      map := fun {f g} α =>
        ⟨α.h, picHom_ext (fun a => α.cond1 a) (fun x => α.cond0 x)⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨F, ?_, ?_⟩
  · intro f g β
    let α : Pic2Cell f g :=
      { h := β.1
        cond0 := fun x => congrArg (fun m => m.f0.toFun x) β.2
        cond1 := fun a => congrArg (fun m => m.f1.toFun a) β.2 }
    refine ⟨α, Subtype.ext rfl, ?_⟩
    intro α' hα'
    exact pic2Cell_ext (fun x => congrArg (fun m => m.1.toFun x) hα')
  · intro g
    exact ⟨g, ⟨(picToGpd (picInternalHom P Q)).id g⟩⟩

private theorem pic_isBiproduct (P Q : PicObj.{u}) :
    IsBiproduct21 PicCat21 P Q (picBiprod P Q)
      (picBiprodP1 P Q) (picBiprodP2 P Q) (picBiprodI1 P Q) (picBiprodI2 P Q) where
  p1_i1 := ⟨(PicCat21.Hom P P).id (PicCat21.id1 P)⟩
  p2_i2 := ⟨(PicCat21.Hom Q Q).id (PicCat21.id1 Q)⟩
  p1_i2 := ⟨(PicCat21.Hom Q P).id (zeroMor21 PicCat21 Q P)⟩
  p2_i1 := ⟨(PicCat21.Hom P Q).id (zeroMor21 PicCat21 P Q)⟩
  isProd := fun A => by
    constructor
    · intro f g β
      let α : Pic2Cell f g :=
        { h :=
            { toFun := fun x => (β.1.h.toFun x, β.2.h.toFun x)
              map_add := fun x y => Prod.ext (β.1.h.map_add x y) (β.2.h.map_add x y) }
          cond0 := fun x => Prod.ext (β.1.cond0 x) (β.2.cond0 x)
          cond1 := fun a => Prod.ext (β.1.cond1 a) (β.2.cond1 a) }
      refine ⟨α, ?_, ?_⟩
      · apply Prod.ext
        · exact pic2Cell_ext (fun x => by dsimp only [PicCat21, picHomGpd, homAb]; exact ab_add_zero P.obj1 _)
        · exact pic2Cell_ext (fun x => by dsimp only [PicCat21, picHomGpd, homAb]; exact ab_add_zero Q.obj1 _)
      · intro α' hα'
        apply pic2Cell_ext; intro x
        have h1 := congrArg (fun p => p.1.h.toFun x) hα'
        have h2 := congrArg (fun p => p.2.h.toFun x) hα'
        dsimp only [PicCat21, picHomGpd, homAb] at h1 h2
        rw [ab_add_zero P.obj1] at h1
        rw [ab_add_zero Q.obj1] at h2
        exact Prod.ext h1 h2
    · intro fg
      let u : PicHom A (picBiprod P Q) :=
        { f1 := ⟨fun a => (fg.1.f1.toFun a, fg.2.f1.toFun a),
                 fun a b => Prod.ext (fg.1.f1.map_add a b) (fg.2.f1.map_add a b)⟩
          f0 := ⟨fun x => (fg.1.f0.toFun x, fg.2.f0.toFun x),
                 fun x y => Prod.ext (fg.1.f0.map_add x y) (fg.2.f0.map_add x y)⟩
          comm := fun a => Prod.ext (fg.1.comm a) (fg.2.comm a) }
      refine ⟨u, ⟨((PicCat21.Hom A P).id fg.1, (PicCat21.Hom A Q).id fg.2)⟩⟩
  isCoprod := fun A => by
    constructor
    · intro g1 g2 β
      let g1' : PicHom (picBiprod P Q) A := g1
      let g2' : PicHom (picBiprod P Q) A := g2
      let α : Pic2Cell g1' g2' :=
        { h :=
            { toFun := fun xy => A.obj1.add (β.1.h.toFun xy.1) (β.2.h.toFun xy.2)
              map_add := fun xy1 xy2 => by
                dsimp only [picBiprod, prodAb]
                rw [β.1.h.map_add, β.2.h.map_add, A.obj1.add_assoc, A.obj1.add_assoc]
                apply congrArg (A.obj1.add (β.1.h.toFun xy1.1))
                rw [← A.obj1.add_assoc, A.obj1.add_comm (β.1.h.toFun xy2.1), A.obj1.add_assoc] }
          cond0 := fun xy => by
            let p1 : (picBiprod P Q).obj0.Carrier := (xy.1, Q.obj0.zero)
            let p2 : (picBiprod P Q).obj0.Carrier := (P.obj0.zero, xy.2)
            have hsplit : xy = (picBiprod P Q).obj0.add p1 p2 :=
              Prod.ext (ab_add_zero P.obj0 xy.1).symm (Q.obj0.zero_add xy.2).symm
            have hg1 : g1'.f0.toFun xy = A.obj0.add (g1'.f0.toFun p1) (g1'.f0.toFun p2) := by
              rw [← g1'.f0.map_add p1 p2, ← hsplit]
            have hg2 : g2'.f0.toFun xy = A.obj0.add (g2'.f0.toFun p1) (g2'.f0.toFun p2) := by
              rw [← g2'.f0.map_add p1 p2, ← hsplit]
            have hb1 : A.obj0.add (g1'.f0.toFun p1) (A.d.toFun (β.1.h.toFun xy.1)) = g2'.f0.toFun p1 :=
              β.1.cond0 xy.1
            have hb2 : A.obj0.add (g1'.f0.toFun p2) (A.d.toFun (β.2.h.toFun xy.2)) = g2'.f0.toFun p2 :=
              β.2.cond0 xy.2
            change A.obj0.add (g1'.f0.toFun xy)
                (A.d.toFun (A.obj1.add (β.1.h.toFun xy.1) (β.2.h.toFun xy.2))) = g2'.f0.toFun xy
            rw [hg1, hg2, A.d.map_add, ← hb1, ← hb2, A.obj0.add_assoc, A.obj0.add_assoc]
            apply congrArg (A.obj0.add (g1'.f0.toFun p1))
            rw [← A.obj0.add_assoc, A.obj0.add_comm (g1'.f0.toFun p2), A.obj0.add_assoc]
          cond1 := fun ab => by
            let p1 : (picBiprod P Q).obj1.Carrier := (ab.1, Q.obj1.zero)
            let p2 : (picBiprod P Q).obj1.Carrier := (P.obj1.zero, ab.2)
            have hsplit : ab = (picBiprod P Q).obj1.add p1 p2 :=
              Prod.ext (ab_add_zero P.obj1 ab.1).symm (Q.obj1.zero_add ab.2).symm
            have hg1 : g1'.f1.toFun ab = A.obj1.add (g1'.f1.toFun p1) (g1'.f1.toFun p2) := by
              rw [← g1'.f1.map_add p1 p2, ← hsplit]
            have hg2 : g2'.f1.toFun ab = A.obj1.add (g2'.f1.toFun p1) (g2'.f1.toFun p2) := by
              rw [← g2'.f1.map_add p1 p2, ← hsplit]
            have hb1 : A.obj1.add (g1'.f1.toFun p1) (β.1.h.toFun (P.d.toFun ab.1)) = g2'.f1.toFun p1 :=
              β.1.cond1 ab.1
            have hb2 : A.obj1.add (g1'.f1.toFun p2) (β.2.h.toFun (Q.d.toFun ab.2)) = g2'.f1.toFun p2 :=
              β.2.cond1 ab.2
            change A.obj1.add (g1'.f1.toFun ab)
                (A.obj1.add (β.1.h.toFun (P.d.toFun ab.1)) (β.2.h.toFun (Q.d.toFun ab.2))) = g2'.f1.toFun ab
            rw [hg1, hg2, ← hb1, ← hb2, A.obj1.add_assoc, A.obj1.add_assoc]
            apply congrArg (A.obj1.add (g1'.f1.toFun p1))
            rw [← A.obj1.add_assoc, A.obj1.add_comm (g1'.f1.toFun p2), A.obj1.add_assoc] }
      refine ⟨α, ?_, ?_⟩
      · apply Prod.ext
        · exact pic2Cell_ext (fun x => by
            change A.obj1.add (g2'.f1.toFun (picBiprod P Q).obj1.zero)
              (A.obj1.add (β.1.h.toFun x) (β.2.h.toFun Q.obj0.zero)) = β.1.h.toFun x
            rw [ab_hom_zero g2'.f1, A.obj1.zero_add, ab_hom_zero β.2.h, ab_add_zero])
        · exact pic2Cell_ext (fun y => by
            change A.obj1.add (g2'.f1.toFun (picBiprod P Q).obj1.zero)
              (A.obj1.add (β.1.h.toFun P.obj0.zero) (β.2.h.toFun y)) = β.2.h.toFun y
            rw [ab_hom_zero g2'.f1, A.obj1.zero_add, ab_hom_zero β.1.h, A.obj1.zero_add])
      · intro α' hα'
        let α'' : Pic2Cell g1' g2' := α'
        apply pic2Cell_ext; intro xy
        let p1 : (picBiprod P Q).obj0.Carrier := (xy.1, Q.obj0.zero)
        let p2 : (picBiprod P Q).obj0.Carrier := (P.obj0.zero, xy.2)
        have h1 : A.obj1.add (g2'.f1.toFun (picBiprod P Q).obj1.zero) (α''.h.toFun p1) = β.1.h.toFun xy.1 :=
          congrArg (fun p => p.1.h.toFun xy.1) hα'
        have h2 : A.obj1.add (g2'.f1.toFun (picBiprod P Q).obj1.zero) (α''.h.toFun p2) = β.2.h.toFun xy.2 :=
          congrArg (fun p => p.2.h.toFun xy.2) hα'
        rw [ab_hom_zero g2'.f1, A.obj1.zero_add] at h1 h2
        have hsplit : xy = (picBiprod P Q).obj0.add p1 p2 :=
          Prod.ext (ab_add_zero P.obj0 xy.1).symm (Q.obj0.zero_add xy.2).symm
        change α''.h.toFun xy = A.obj1.add (β.1.h.toFun xy.1) (β.2.h.toFun xy.2)
        rw [← h1, ← h2, ← α''.h.map_add p1 p2, ← hsplit]
    · intro gh
      let u : PicHom (picBiprod P Q) A :=
        { f1 :=
            { toFun := fun ab => A.obj1.add (gh.1.f1.toFun ab.1) (gh.2.f1.toFun ab.2)
              map_add := fun ab1 ab2 => by
                dsimp only [picBiprod, prodAb]
                rw [gh.1.f1.map_add, gh.2.f1.map_add, A.obj1.add_assoc, A.obj1.add_assoc]
                apply congrArg (A.obj1.add (gh.1.f1.toFun ab1.1))
                rw [← A.obj1.add_assoc, A.obj1.add_comm (gh.1.f1.toFun ab2.1), A.obj1.add_assoc] }
          f0 :=
            { toFun := fun xy => A.obj0.add (gh.1.f0.toFun xy.1) (gh.2.f0.toFun xy.2)
              map_add := fun xy1 xy2 => by
                dsimp only [picBiprod, prodAb]
                rw [gh.1.f0.map_add, gh.2.f0.map_add, A.obj0.add_assoc, A.obj0.add_assoc]
                apply congrArg (A.obj0.add (gh.1.f0.toFun xy1.1))
                rw [← A.obj0.add_assoc, A.obj0.add_comm (gh.1.f0.toFun xy2.1), A.obj0.add_assoc] }
          comm := fun ab => by
            dsimp only [picBiprod]
            rw [A.d.map_add, gh.1.comm, gh.2.comm] }
      have hu1 : PicCat21.comp1 u (picBiprodI1 P Q) = gh.1 :=
        picHom_ext
          (fun a => by dsimp only [PicCat21, picBiprodI1, u]; rw [ab_hom_zero gh.2.f1, ab_add_zero])
          (fun x => by dsimp only [PicCat21, picBiprodI1, u]; rw [ab_hom_zero gh.2.f0, ab_add_zero])
      have hu2 : PicCat21.comp1 u (picBiprodI2 P Q) = gh.2 :=
        picHom_ext
          (fun b => by dsimp only [PicCat21, picBiprodI2, u]; rw [ab_hom_zero gh.1.f1, A.obj1.zero_add])
          (fun y => by dsimp only [PicCat21, picBiprodI2, u]; rw [ab_hom_zero gh.1.f0, A.obj0.zero_add])
      refine ⟨u, ?_⟩
      dsimp only [prodGpd]
      rw [hu1, hu2]
      exact ⟨((PicCat21.Hom P A).id gh.1, (PicCat21.Hom Q A).id gh.2)⟩

private theorem pic_isKernel {P Q : PicObj.{u}} (f : PicHom P Q) :
    IsKernel21 f (picKer f) (picKerMap f) (picKerCell f) := by
  intro A
  constructor
  · intro u1 u2 m
    let θ : Pic2Cell u1 u2 :=
      { h := m.θ.h
        cond0 := fun x => by
          apply Subtype.ext
          apply Prod.ext
          · exact m.θ.cond0 x
          · have hc : Q.obj1.add (Q.obj1.add (f.f1.toFun P.obj1.zero) (u1.f0.toFun x).1.2)
                (Q.obj1.add (f.f1.toFun (m.θ.h.toFun x)) Q.obj1.zero) =
                Q.obj1.add (f.f1.toFun P.obj1.zero) (u2.f0.toFun x).1.2 :=
              congrArg (fun α => α.h.toFun x) m.compat
            rw [ab_hom_zero f.f1, Q.obj1.zero_add, Q.obj1.zero_add, ab_add_zero Q.obj1] at hc
            exact hc
        cond1 := fun a => m.θ.cond1 a }
    refine ⟨θ, ?_, ?_⟩
    · dsimp only [kerConeGpd]
      congr 1
      exact pic2Cell_ext (fun x => by
        dsimp only [PicCat21, picHomGpd, homAb, picKerMap]
        exact ab_add_zero P.obj1 _)
    · intro θ' hθ'
      apply pic2Cell_ext; intro x
      have h1 : P.obj1.add (θ'.h.toFun x) P.obj1.zero = m.θ.h.toFun x :=
        congrArg (fun n => n.θ.h.toFun x) hθ'
      exact (ab_add_zero P.obj1 _).symm.trans h1
  · intro c
    let u : PicHom A (picKer f) :=
      { f1 := c.g.f1
        f0 :=
          { toFun := fun x =>
              ⟨(c.g.f0.toFun x, c.α.h.toFun x), by
                have hc := c.α.cond0 x
                change Q.obj0.add Q.obj0.zero (Q.d.toFun (c.α.h.toFun x)) = f.f0.toFun (c.g.f0.toFun x) at hc
                rw [Q.obj0.zero_add] at hc
                exact hc.symm⟩
            map_add := fun x y => Subtype.ext (Prod.ext (c.g.f0.map_add x y) (c.α.h.map_add x y)) }
        comm := fun a => by
          apply Subtype.ext
          apply Prod.ext (c.g.comm a)
          have hc := c.α.cond1 a
          change Q.obj1.add Q.obj1.zero (c.α.h.toFun (A.d.toFun a)) = f.f1.toFun (c.g.f1.toFun a) at hc
          rw [Q.obj1.zero_add] at hc
          exact hc }
    refine ⟨u, ?_⟩
    have hobj :
        ({ g := PicCat21.comp1 (picKerMap f) u
           α := PicCat21.comp2 (picKerCell f) ((PicCat21.Hom A (picKer f)).id u) } : KerConeObj f A) = c := by
      cases c with
      | mk g α =>
        dsimp only [u]
        have hg : PicCat21.comp1 (picKerMap f) u = g := picHom_ext (fun _ => rfl) (fun _ => rfl)
        congr 1
        · exact pic2Cell_ext (fun x => by
            dsimp only [PicCat21, picHomGpd, homAb, picKerCell, u]
            rw [ab_hom_zero (picKerMap f).f1, ab_hom_zero f.f1, Q.obj1.zero_add])
    dsimp only
    rw [hobj]
    exact ⟨(kerConeGpd f A).id c⟩

private theorem cokerConeObj_ext {P Q B : PicObj.{u}} {f : PicHom P Q}
    {c1 c2 : CokerConeObj f B} (hg : c1.g = c2.g)
    (hβ : ∀ x, c1.β.h.toFun x = c2.β.h.toFun x) : c1 = c2 := by
  cases c1 with
  | mk g1 β1 =>
    cases c2 with
    | mk g2 β2 =>
      dsimp only at hg hβ
      subst hg
      congr 1
      exact pic2Cell_ext hβ

private theorem pic_isCokernel {P Q : PicObj.{u}} (f : PicHom P Q) :
    IsCokernel21 f (picCoker f) (picCokerMap f) (picCokerCell f) := by
  intro B
  constructor
  · intro u1 u2 m
    let u1' : PicHom (picCoker f) B := u1
    let u2' : PicHom (picCoker f) B := u2
    let θ : Pic2Cell u1' u2' :=
      { h := m.θ.h
        cond0 := fun y => m.θ.cond0 y
        cond1 := fun z => by
          induction z using Quot.ind with | _ p =>
          have hc : B.obj1.add (u1'.f1.toFun (Quot.mk (CokerRel f) (p.1, Q.obj1.zero)))
              (B.obj1.add (u2'.f1.toFun (picCoker f).obj1.zero) (m.θ.h.toFun (f.f0.toFun p.1))) =
            u2'.f1.toFun (Quot.mk (CokerRel f) (p.1, Q.obj1.zero)) :=
            congrArg (fun β => β.h.toFun p.1) m.compat
          rw [ab_hom_zero u2'.f1, B.obj1.zero_add] at hc
          let q1 : (picCoker f).obj1.Carrier := Quot.mk (CokerRel f) (p.1, Q.obj1.zero)
          let q2 : (picCoker f).obj1.Carrier := Quot.mk (CokerRel f) (P.obj0.zero, p.2)
          have hq : B.obj1.add (u1'.f1.toFun q2) (m.θ.h.toFun (Q.d.toFun p.2)) = u2'.f1.toFun q2 :=
            m.θ.cond1 p.2
          have hsplit : (Quot.mk (CokerRel f) p : (picCoker f).obj1.Carrier) =
              (picCoker f).obj1.add q1 q2 :=
            congrArg (Quot.mk (CokerRel f))
              (Prod.ext (ab_add_zero P.obj0 p.1).symm (Q.obj1.zero_add p.2).symm)
          change B.obj1.add (u1'.f1.toFun (Quot.mk (CokerRel f) p))
              (m.θ.h.toFun (Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2))) =
            u2'.f1.toFun (Quot.mk (CokerRel f) p)
          rw [hsplit, u1'.f1.map_add q1 q2, u2'.f1.map_add q1 q2, m.θ.h.map_add,
              ← hc, ← hq, B.obj1.add_assoc, B.obj1.add_assoc]
          apply congrArg (B.obj1.add (u1'.f1.toFun q1))
          rw [← B.obj1.add_assoc, B.obj1.add_comm (u1'.f1.toFun q2), B.obj1.add_assoc] }
    refine ⟨θ, ?_, ?_⟩
    · dsimp only [cokerConeGpd]
      congr 1
      exact pic2Cell_ext (fun y => by
        change B.obj1.add (u2'.f1.toFun (picCoker f).obj1.zero) (θ.h.toFun y) = m.θ.h.toFun y
        rw [ab_hom_zero u2'.f1, B.obj1.zero_add])
    · intro θ' hθ'
      apply pic2Cell_ext; intro y
      have h1 : B.obj1.add (u2'.f1.toFun (picCoker f).obj1.zero) (θ'.h.toFun y) = m.θ.h.toFun y :=
        congrArg (fun n => n.θ.h.toFun y) hθ'
      rw [ab_hom_zero u2'.f1, B.obj1.zero_add] at h1
      exact h1
  · intro c
    let u : PicHom (picCoker f) B :=
      { f1 :=
          { toFun := Quot.lift (r := CokerRel f)
              (fun p => B.obj1.add (c.β.h.toFun p.1) (c.g.f1.toFun p.2))
              (fun p1 p2 h => by
                rcases h with ⟨a, h1, h2⟩
                rw [← h1, ← h2, c.β.h.map_add, c.g.f1.map_add, ab_hom_neg c.g.f1]
                have hc := c.β.cond1 a
                change B.obj1.add B.obj1.zero (c.β.h.toFun (P.d.toFun a)) =
                  c.g.f1.toFun (f.f1.toFun a) at hc
                rw [B.obj1.zero_add] at hc
                rw [hc, B.obj1.add_assoc, ← B.obj1.add_assoc (c.g.f1.toFun (f.f1.toFun a)),
                    B.obj1.add_comm (c.g.f1.toFun (f.f1.toFun a)) (c.g.f1.toFun p1.2),
                    B.obj1.add_assoc (c.g.f1.toFun p1.2), ab_add_right_neg, ab_add_zero])
            map_add := fun z1 z2 => by
              induction z1 using Quot.ind with | _ p1 =>
              induction z2 using Quot.ind with | _ p2 =>
              change B.obj1.add (c.β.h.toFun (P.obj0.add p1.1 p2.1))
                  (c.g.f1.toFun (Q.obj1.add p1.2 p2.2)) =
                B.obj1.add (B.obj1.add (c.β.h.toFun p1.1) (c.g.f1.toFun p1.2))
                  (B.obj1.add (c.β.h.toFun p2.1) (c.g.f1.toFun p2.2))
              rw [c.β.h.map_add, c.g.f1.map_add, B.obj1.add_assoc, B.obj1.add_assoc]
              apply congrArg (B.obj1.add (c.β.h.toFun p1.1))
              rw [← B.obj1.add_assoc, B.obj1.add_comm (c.β.h.toFun p2.1), B.obj1.add_assoc] }
        f0 := c.g.f0
        comm := fun z => by
          induction z using Quot.ind with | _ p =>
          change c.g.f0.toFun (Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2)) =
            B.d.toFun (B.obj1.add (c.β.h.toFun p.1) (c.g.f1.toFun p.2))
          rw [c.g.f0.map_add, B.d.map_add, c.g.comm]
          have hc := c.β.cond0 p.1
          change B.obj0.add B.obj0.zero (B.d.toFun (c.β.h.toFun p.1)) =
            c.g.f0.toFun (f.f0.toFun p.1) at hc
          rw [B.obj0.zero_add] at hc
          rw [hc] }
    refine ⟨u, ?_⟩
    have hg : PicCat21.comp1 u (picCokerMap f) = c.g :=
      picHom_ext
        (fun b => by
          change B.obj1.add (c.β.h.toFun P.obj0.zero) (c.g.f1.toFun b) = c.g.f1.toFun b
          rw [ab_hom_zero c.β.h, B.obj1.zero_add])
        (fun _ => rfl)
    have hobj :
        ({ g := PicCat21.comp1 u (picCokerMap f)
           β :=
             { h := ⟨fun x => u.f1.toFun ((picCokerCell f).h.toFun x),
                     fun x y => by rw [(picCokerCell f).h.map_add, u.f1.map_add]⟩
               cond0 := fun x => by
                 change B.obj0.add B.obj0.zero (B.d.toFun (u.f1.toFun ((picCokerCell f).h.toFun x))) =
                   u.f0.toFun ((picCokerMap f).f0.toFun (f.f0.toFun x))
                 rw [B.obj0.zero_add, ← u.comm]
                 have hc := (picCokerCell f).cond0 x
                 change (picCoker f).obj0.add (picCoker f).obj0.zero ((picCoker f).d.toFun ((picCokerCell f).h.toFun x)) =
                   (picCokerMap f).f0.toFun (f.f0.toFun x) at hc
                 rw [(picCoker f).obj0.zero_add] at hc
                 rw [hc]
               cond1 := fun a => by
                 change B.obj1.add B.obj1.zero (u.f1.toFun ((picCokerCell f).h.toFun (P.d.toFun a))) =
                   u.f1.toFun ((picCokerMap f).f1.toFun (f.f1.toFun a))
                 rw [B.obj1.zero_add]
                 have hc := (picCokerCell f).cond1 a
                 change (picCoker f).obj1.add (picCoker f).obj1.zero ((picCokerCell f).h.toFun (P.d.toFun a)) =
                   (picCokerMap f).f1.toFun (f.f1.toFun a) at hc
                 rw [(picCoker f).obj1.zero_add] at hc
                 rw [hc] } } : CokerConeObj f B) = c := by
      exact cokerConeObj_ext hg (fun x => by
        change B.obj1.add (c.β.h.toFun x) (c.g.f1.toFun Q.obj1.zero) = c.β.h.toFun x
        rw [ab_hom_zero c.g.f1, ab_add_zero])
    dsimp only
    rw [hobj]
    exact ⟨(cokerConeGpd f B).id c⟩

/-! ### Section 4: Truncated Stability and Postnikov Fiber-Cofiber Sequence in $\mathbf{Pic}$ -/

private theorem picOmega_isHomotopyLoop (P : PicObj.{u}) :
    IsHomotopyLoop21 PicCat21 P (picOmega P) := by
  intro A
  let F : GpdFunctor (PicCat21.Hom A (picOmega P))
      (loopGpd (PicCat21.Hom A P) (zeroMor21 PicCat21 A P)) :=
    { obj := fun u =>
        { h :=
            { toFun := fun x => (u.f0.toFun x).1.2
              map_add := fun x y => congrArg (fun p => p.1.2) (u.f0.map_add x y) }
          cond0 := fun x => by
            change P.obj0.add P.obj0.zero (P.d.toFun (u.f0.toFun x).1.2) = P.obj0.zero
            rw [P.obj0.zero_add]
            exact (u.f0.toFun x).2.symm
          cond1 := fun a => by
            change P.obj1.add P.obj1.zero (u.f0.toFun (A.d.toFun a)).1.2 = P.obj1.zero
            rw [P.obj1.zero_add]
            exact congrArg (fun p => p.1.2) (u.comm a) }
      map := fun {u1 u2} θ =>
        ⟨⟨pic2Cell_ext (fun x => by
          have hc : P.obj1.add (u1.f0.toFun x).1.2 P.obj1.zero = (u2.f0.toFun x).1.2 :=
            congrArg (fun p => p.1.2) (θ.cond0 x)
          exact (ab_add_zero P.obj1 _).symm.trans hc)⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨F, ?_, ?_⟩
  · intro u1 u2 β
    have hu : u1 = u2 := picHom_ext (fun _ => rfl) (fun x => by
      apply Subtype.ext; apply Prod.ext; · rfl
      · exact congrArg (fun α => α.h.toFun x) β.down.down)
    subst hu
    refine ⟨(PicCat21.Hom A (picOmega P)).id u1, rfl, ?_⟩
    intro α' _
    exact pic2Cell_ext (fun _ => rfl)
  · intro α
    let u : PicHom A (picOmega P) :=
      { f1 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
        f0 :=
          { toFun := fun x =>
              ⟨(PUnit.unit, α.h.toFun x), by
                have hc := α.cond0 x
                change P.obj0.add P.obj0.zero (P.d.toFun (α.h.toFun x)) = P.obj0.zero at hc
                rw [P.obj0.zero_add] at hc
                exact hc.symm⟩
            map_add := fun x y => Subtype.ext (Prod.ext rfl (α.h.map_add x y)) }
        comm := fun a => by
          apply Subtype.ext; apply Prod.ext; · rfl
          have hc := α.cond1 a
          change P.obj1.add P.obj1.zero (α.h.toFun (A.d.toFun a)) = P.obj1.zero at hc
          rw [P.obj1.zero_add] at hc
          exact hc }
    refine ⟨u, ⟨⟨⟨pic2Cell_ext (fun _ => rfl)⟩⟩⟩⟩

private theorem picOmega_sq_zero (P : PicObj.{u}) :
    Nonempty (Equiv21 PicCat21.toCat21 (picOmega (picOmega P)) PicCat21.zero) := by
  refine ⟨{
    toFun := PicCat21.toZero _
    invFun := PicCat21.fromZero _
    leftInv := by
      have h : PicCat21.comp1 (PicCat21.fromZero (picOmega (picOmega P)))
          (PicCat21.toZero (picOmega (picOmega P))) =
          PicCat21.id1 (picOmega (picOmega P)) :=
        picHom_ext (fun _ => rfl) (fun x => by
          cases x with | mk p hp => cases p with | mk p1 p2 => cases p1; cases p2; rfl)
      rw [h]
      exact (PicCat21.Hom _ _).id _
    rightInv := (PicCat21.Hom _ _).id _
  }⟩

private theorem picSigma_sq_zero (P : PicObj.{u}) :
    Nonempty (Equiv21 PicCat21.toCat21 (picSigma (picSigma P)) PicCat21.zero) := by
  refine ⟨{
    toFun := PicCat21.toZero _
    invFun := PicCat21.fromZero _
    leftInv := by
      have h : PicCat21.comp1 (PicCat21.fromZero (picSigma (picSigma P)))
          (PicCat21.toZero (picSigma (picSigma P))) =
          PicCat21.id1 (picSigma (picSigma P)) :=
        picHom_ext
          (fun z => by
            induction z using Quot.ind with | _ p =>
            cases p with | mk p1 p2 => cases p1; cases p2; rfl)
          (fun _ => rfl)
      rw [h]
      exact (PicCat21.Hom _ _).id _
    rightInv := (PicCat21.Hom _ _).id _
  }⟩

private theorem pic_sigma_omega_adj (P Q : PicObj.{u}) :
    ∃ Adj : GpdFunctor (PicCat21.Hom (picSigma P) Q) (PicCat21.Hom P (picOmega Q)),
      IsGpdEquiv Adj := by
  let Adj : GpdFunctor (PicCat21.Hom (picSigma P) Q) (PicCat21.Hom P (picOmega Q)) :=
    { obj := fun u =>
        let u' : PicHom (picSigma P) Q := u
        { f1 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
          f0 :=
            { toFun := fun x =>
                ⟨(PUnit.unit, u'.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit))), by
                  have h := u'.comm (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit))
                  have h0 : u'.f0.toFun (picSigma P).obj0.zero = Q.obj0.zero := ab_hom_zero u'.f0
                  change Q.obj0.zero = Q.d.toFun (u'.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit)))
                  exact h0.symm.trans h⟩
              map_add := fun x y => by
                apply Subtype.ext; apply Prod.ext; · rfl
                exact u'.f1.map_add
                  (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit))
                  (Quot.mk (CokerRel (PicCat21.toZero P)) (y, PUnit.unit)) }
          comm := fun a => by
            apply Subtype.ext; apply Prod.ext; · rfl
            have hq : Quot.mk (CokerRel (PicCat21.toZero P)) (P.d.toFun a, PUnit.unit) =
                (picSigma P).obj1.zero := by
              symm; apply Quot.sound; exact ⟨a, P.obj0.zero_add (P.d.toFun a), rfl⟩
            change u'.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (P.d.toFun a, PUnit.unit)) = Q.obj1.zero
            rw [hq, ab_hom_zero u'.f1] }
      map := fun {u1 u2} θ =>
        let θ' : Pic2Cell u1 u2 := θ
        { h := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
          cond0 := fun x => by
            apply Subtype.ext; apply Prod.ext; · rfl
            have hc := θ'.cond1 (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit))
            have h0 : θ'.h.toFun (picSigma P).obj0.zero = Q.obj1.zero := ab_hom_zero θ'.h
            have hc' : Q.obj1.add (u1.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit)))
                Q.obj1.zero =
              u2.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit)) := by
              rw [← h0]; exact hc
            exact hc'
          cond1 := fun _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨Adj, ?_, ?_⟩
  · intro u1 u2 β
    let u1' : PicHom (picSigma P) Q := u1
    let u2' : PicHom (picSigma P) Q := u2
    have hu : u1' = u2' := picHom_ext
      (fun z => by
        induction z using Quot.ind with | _ p =>
        cases p with
        | mk x u =>
          cases u
          have hc : Q.obj1.add (u1'.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit)))
              Q.obj1.zero =
            u2'.f1.toFun (Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit)) :=
            congrArg (fun t => t.1.2) (β.cond0 x)
          exact (ab_add_zero Q.obj1 _).symm.trans hc)
      (fun u => by
        cases u
        exact (ab_hom_zero u1'.f0).trans (ab_hom_zero u2'.f0).symm)
    subst hu
    refine ⟨(PicCat21.Hom (picSigma P) Q).id u1, pic2Cell_ext (fun _ => rfl), ?_⟩
    intro α' _
    exact pic2Cell_ext (fun u => by cases u; exact ab_hom_zero α'.h)
  · intro v
    let u : PicHom (picSigma P) Q :=
      { f1 :=
          { toFun := Quot.lift (r := CokerRel (PicCat21.toZero P))
              (fun p => (v.f0.toFun p.1).1.2)
              (fun p1 p2 h => by
                rcases h with ⟨a, h1, _⟩
                rw [← h1]
                have hadd := congrArg (fun t => t.1.2) (v.f0.map_add p1.1 (P.d.toFun a))
                have hcomm := congrArg (fun t => t.1.2) (v.comm a)
                change (v.f0.toFun (P.obj0.add p1.1 (P.d.toFun a))).1.2 =
                  Q.obj1.add (v.f0.toFun p1.1).1.2 (v.f0.toFun (P.d.toFun a)).1.2 at hadd
                change (v.f0.toFun (P.d.toFun a)).1.2 = Q.obj1.zero at hcomm
                rw [hadd, hcomm, ab_add_zero])
            map_add := fun z1 z2 => by
              induction z1 using Quot.ind with | _ p1 =>
              induction z2 using Quot.ind with | _ p2 =>
              exact congrArg (fun t => t.1.2) (v.f0.map_add p1.1 p2.1) }
        f0 := ⟨fun _ => Q.obj0.zero, fun _ _ => (Q.obj0.zero_add Q.obj0.zero).symm⟩
        comm := fun z => by
          induction z using Quot.ind with | _ p =>
          exact (v.f0.toFun p.1).2 }
    have huv : Adj.obj u = v := picHom_ext (fun _ => rfl) (fun x => Subtype.ext (Prod.ext rfl rfl))
    refine ⟨u, ?_⟩
    rw [huv]
    exact ⟨(PicCat21.Hom P (picOmega Q)).id v⟩

private theorem picPostnikovProj_weq (P : PicObj.{u})
    (h1 : ∀ a : (pi1 P).Carrier, a = (pi1 P).zero) : IsWeakEquivPic (picPostnikovProj P) := by
  constructor
  · constructor
    · intro a b _
      exact (h1 a).trans (h1 b).symm
    · intro y
      refine ⟨(pi1 P).zero, ?_⟩
      cases y with | mk u _ => cases u; rfl
  · constructor
    · intro x y hxy
      induction x using Quot.ind with | _ x0 =>
      induction y using Quot.ind with | _ y0 =>
      have hrel := pi0Rel_exact (picOmega (picSigma P)) hxy
      rcases hrel with ⟨_, ha⟩
      have hq : Quot.mk (CokerRel (PicCat21.toZero P)) (x0, PUnit.unit) =
          Quot.mk (CokerRel (PicCat21.toZero P)) (y0, PUnit.unit) := by
        have h2 : (picSigma P).obj1.add (Quot.mk (CokerRel (PicCat21.toZero P)) (x0, PUnit.unit))
            (picSigma P).obj1.zero =
          Quot.mk (CokerRel (PicCat21.toZero P)) (y0, PUnit.unit) := congrArg (fun t => t.1.2) ha
        exact (ab_add_zero (picSigma P).obj1 _).symm.trans h2
      rcases cokerRel_exact (PicCat21.toZero P) hq with ⟨a, ha1, _⟩
      exact Quot.sound ⟨a, ha1⟩
    · intro y
      induction y using Quot.ind with | _ q =>
      cases q with
      | mk p hp =>
        cases p with
        | mk u z =>
          cases u
          induction z using Quot.ind with | _ r =>
          cases r with
          | mk x u' =>
            cases u'
            exact ⟨Quot.mk (Pi0Rel P) x, rfl⟩

private theorem picPostnikovIncl_weq (P : PicObj.{u})
    (h0 : ∀ x : (pi0 P).Carrier, x = (pi0 P).zero) : IsWeakEquivPic (picPostnikovIncl P) := by
  constructor
  · constructor
    · intro a b hab
      cases a with
      | mk za hza =>
        cases b with
        | mk zb hzb =>
          induction za using Quot.ind with | _ pa =>
          induction zb using Quot.ind with | _ pb =>
          cases pa with
          | mk qa ua =>
            cases pb with
            | mk qb ub =>
              cases ua; cases ub
              cases qa with | mk p1 hp1 =>
              cases qb with | mk p2 hp2 =>
              cases p1 with | mk u1 v1 =>
              cases p2 with | mk u2 v2 =>
              cases u1; cases u2
              have hval : v1 = v2 := congrArg (fun (x : (pi1 P).Carrier) => x.1) hab
              subst hval
              rfl
    · intro b
      let q : (picKerObj0 (PicCat21.fromZero P)).Carrier := ⟨(PUnit.unit, b.1), b.2.symm⟩
      refine ⟨⟨Quot.mk (CokerRel (PicCat21.toZero (picOmega P))) (q, PUnit.unit), rfl⟩, ?_⟩
      exact Subtype.ext rfl
  · constructor
    · intro x y _
      induction x using Quot.ind with | _ u1 =>
      induction y using Quot.ind with | _ u2 =>
      cases u1; cases u2; rfl
    · intro y
      refine ⟨Quot.mk (Pi0Rel (picSigma (picOmega P))) PUnit.unit, ?_⟩
      exact (h0 y).symm

private theorem picPostnikovKerComp_weq (P : PicObj.{u}) :
    IsWeakEquivPic (picPostnikovKerComp P) := by
  constructor
  · constructor
    · intro a b hab
      cases a with
      | mk za _ =>
        cases b with
        | mk zb _ =>
          induction za using Quot.ind with | _ pa =>
          induction zb using Quot.ind with | _ pb =>
          cases pa with
          | mk qa ua =>
            cases pb with
            | mk qb ub =>
              cases ua; cases ub
              cases qa with | mk p1 hp1 =>
              cases qb with | mk p2 hp2 =>
              cases p1 with | mk u1 v1 =>
              cases p2 with | mk u2 v2 =>
              cases u1; cases u2
              have hval : v1 = v2 := congrArg (fun (x : (pi1 (picKer (picPostnikovProj P))).Carrier) => x.1) hab
              subst hval
              rfl
    · intro b
      have hb0 : P.d.toFun b.1 = P.obj0.zero := congrArg (fun p => p.1.1) b.2
      let q : (picKerObj0 (PicCat21.fromZero P)).Carrier := ⟨(PUnit.unit, b.1), hb0.symm⟩
      exact ⟨⟨Quot.mk (CokerRel (PicCat21.toZero (picOmega P))) (q, PUnit.unit), rfl⟩, Subtype.ext rfl⟩
  · constructor
    · intro x y _
      induction x using Quot.ind with | _ u1 =>
      induction y using Quot.ind with | _ u2 =>
      cases u1; cases u2; rfl
    · intro y
      induction y using Quot.ind with | _ q =>
      cases q with
      | mk pair hpair =>
        cases pair with
        | mk x u =>
          cases u
          have hq : Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit) =
              Quot.mk (CokerRel (PicCat21.toZero P)) (P.obj0.zero, PUnit.unit) :=
            congrArg (fun t => t.1.2) hpair
          rcases cokerRel_exact (PicCat21.toZero P) hq.symm with ⟨a, ha, _⟩
          rw [P.obj0.zero_add] at ha
          refine ⟨Quot.mk (Pi0Rel (picSigma (picOmega P))) PUnit.unit, ?_⟩
          apply Quot.sound
          refine ⟨a, ?_⟩
          apply Subtype.ext
          exact Prod.ext (by change P.obj0.add P.obj0.zero (P.d.toFun a) = x; rw [P.obj0.zero_add]; exact ha) rfl

private theorem picPostnikovCokerComp_weq (P : PicObj.{u}) :
    IsWeakEquivPic (picPostnikovCokerComp P) := by
  constructor
  · constructor
    · intro a b _
      cases a with
      | mk za hza =>
        cases b with
        | mk zb hzb =>
          have hzero : ∀ (z : (pi1 (picCoker (picPostnikovIncl P))).Carrier),
              z.1 = Quot.mk (CokerRel (picPostnikovIncl P)) (PUnit.unit, P.obj1.zero) := by
            intro z
            cases z with
            | mk w hw =>
              induction w using Quot.ind with | _ p =>
              cases p with
              | mk u b1 =>
                cases u
                change P.obj0.add P.obj0.zero (P.d.toFun b1) = P.obj0.zero at hw
                rw [P.obj0.zero_add] at hw
                symm
                apply Quot.sound
                let q : (picKerObj0 (PicCat21.fromZero P)).Carrier :=
                  ⟨(PUnit.unit, P.obj1.neg b1), by change P.obj0.zero = P.d.toFun (P.obj1.neg b1); rw [ab_hom_neg, hw, ab_neg_zero]⟩
                refine ⟨Quot.mk (CokerRel (PicCat21.toZero (picOmega P))) (q, PUnit.unit), rfl, ?_⟩
                change P.obj1.add P.obj1.zero (P.obj1.neg (P.obj1.neg b1)) = b1
                rw [P.obj1.zero_add, ab_neg_neg]
          exact Subtype.ext ((hzero ⟨za, hza⟩).trans (hzero ⟨zb, hzb⟩).symm)
    · intro y
      cases y with
      | mk u _ =>
        cases u
        exact ⟨(pi1 (picCoker (picPostnikovIncl P))).zero, rfl⟩
  · constructor
    · intro x y hxy
      induction x using Quot.ind with | _ x0 =>
      induction y using Quot.ind with | _ y0 =>
      have hrel := pi0Rel_exact (picOmega (picSigma P)) hxy
      rcases hrel with ⟨_, ha⟩
      have hq : Quot.mk (CokerRel (PicCat21.toZero P)) (x0, PUnit.unit) =
          Quot.mk (CokerRel (PicCat21.toZero P)) (y0, PUnit.unit) := by
        have h2 : (picSigma P).obj1.add (Quot.mk (CokerRel (PicCat21.toZero P)) (x0, PUnit.unit))
            (picSigma P).obj1.zero =
          Quot.mk (CokerRel (PicCat21.toZero P)) (y0, PUnit.unit) := congrArg (fun t => t.1.2) ha
        exact (ab_add_zero (picSigma P).obj1 _).symm.trans h2
      rcases cokerRel_exact (PicCat21.toZero P) hq with ⟨a, ha1, _⟩
      apply Quot.sound
      refine ⟨Quot.mk (CokerRel (picPostnikovIncl P)) (PUnit.unit, a), ?_⟩
      change P.obj0.add x0 (P.obj0.add P.obj0.zero (P.d.toFun a)) = y0
      rw [P.obj0.zero_add, ha1]
    · intro y
      induction y using Quot.ind with | _ q =>
      cases q with
      | mk p hp =>
        cases p with
        | mk u z =>
          cases u
          induction z using Quot.ind with | _ r =>
          cases r with
          | mk x u' =>
            cases u'
            exact ⟨Quot.mk (Pi0Rel (picCoker (picPostnikovIncl P))) x, rfl⟩

/-! ### Section 5: Dupont–Vitale 6-Term Exactness, 2-Abelian Laws, and Separation -/

private theorem pic_ker_coker_exactness {P Q : PicObj.{u}} (f : PicHom P Q) :
    (∀ a b, (pi1Map (picKerMap f)).toFun a = (pi1Map (picKerMap f)).toFun b → a = b) ∧
    IsExactAt (pi1Map (picKerMap f)) (pi1Map f) ∧
    IsExactAt (pi1Map f) (kerConnect f) ∧
    IsExactAt (kerConnect f) (pi0Map (picKerMap f)) ∧
    IsExactAt (pi0Map (picKerMap f)) (pi0Map f) ∧
    IsExactAt (pi1Map f) (pi1Map (picCokerMap f)) ∧
    IsExactAt (pi1Map (picCokerMap f)) (cokerConnect f) ∧
    IsExactAt (cokerConnect f) (pi0Map f) ∧
    IsExactAt (pi0Map f) (pi0Map (picCokerMap f)) ∧
    (∀ y, ∃ x, (pi0Map (picCokerMap f)).toFun x = y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) π₁(ker f) → π₁(P) is injective
    intro a b hab
    have hval : a.1 = b.1 := congrArg (fun (x : (pi1 P).Carrier) => x.1) hab
    exact Subtype.ext hval
  · -- (2) Exact at π₁(P)
    apply isExactAt_of_iff
    intro a
    constructor
    · intro h
      have hf1 : f.f1.toFun a.1 = Q.obj1.zero := congrArg Subtype.val h
      exact ⟨⟨a.1, Subtype.ext (Prod.ext a.2 hf1)⟩, Subtype.ext rfl⟩
    · rintro ⟨a', ha'⟩
      have h1 : f.f1.toFun a'.1 = Q.obj1.zero := congrArg (fun p => p.1.2) a'.2
      have h2 : a'.1 = a.1 := congrArg Subtype.val ha'
      exact Subtype.ext (by change f.f1.toFun a.1 = Q.obj1.zero; rw [← h2]; exact h1)
  · -- (3) Exact at π₁(Q)
    apply isExactAt_of_iff
    intro b
    constructor
    · intro h
      rcases pi0Rel_exact (picKer f) h.symm with ⟨a, ha⟩
      have ha1 : P.d.toFun a = P.obj0.zero := by
        have h1 := congrArg (fun p => p.1.1) ha
        dsimp only [picKer, picKerObj0] at h1
        rw [P.obj0.zero_add] at h1
        exact h1
      have ha2 : f.f1.toFun a = b.1 := by
        have h2 := congrArg (fun p => p.1.2) ha
        dsimp only [picKer, picKerObj0] at h2
        rw [Q.obj1.zero_add] at h2
        exact h2
      exact ⟨⟨a, ha1⟩, Subtype.ext ha2⟩
    · rintro ⟨a, ha⟩
      symm
      apply Quot.sound
      refine ⟨a.1, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change P.obj0.add P.obj0.zero (P.d.toFun a.1) = P.obj0.zero
        rw [P.obj0.zero_add, a.2]
      · change Q.obj1.add Q.obj1.zero (f.f1.toFun a.1) = b.1
        rw [Q.obj1.zero_add]
        exact congrArg Subtype.val ha
  · -- (4) Exact at π₀(ker f)
    apply isExactAt_of_iff
    intro z
    induction z using Quot.ind with | _ q =>
    constructor
    · intro h
      rcases pi0Rel_exact P h.symm with ⟨a, ha⟩
      rw [P.obj0.zero_add] at ha
      have ha' : P.d.toFun a = q.1.1 := ha
      let b1 : Q.obj1.Carrier := Q.obj1.add q.1.2 (Q.obj1.neg (f.f1.toFun a))
      have hb1 : Q.d.toFun b1 = Q.obj0.zero := by
        dsimp only [b1]
        rw [Q.d.map_add, ab_hom_neg Q.d, ← q.2, ← f.comm, ha', ab_add_right_neg]
      refine ⟨⟨b1, hb1⟩, ?_⟩
      apply Quot.sound
      refine ⟨a, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change P.obj0.add P.obj0.zero (P.d.toFun a) = q.1.1
        rw [P.obj0.zero_add, ha']
      · change Q.obj1.add b1 (f.f1.toFun a) = q.1.2
        dsimp only [b1]
        rw [Q.obj1.add_assoc, Q.obj1.add_left_neg, ab_add_zero]
    · rintro ⟨b, hb⟩
      have hrel := pi0Rel_exact (picKer f) hb
      rcases hrel with ⟨a, ha⟩
      have ha1 := congrArg (fun p => p.1.1) ha
      dsimp only [picKer, picKerObj0] at ha1
      rw [P.obj0.zero_add] at ha1
      symm
      exact Quot.sound ⟨a, by rw [P.obj0.zero_add]; exact ha1⟩
  · -- (5) Exact at π₀(P)
    apply isExactAt_of_iff
    intro x
    induction x using Quot.ind with | _ x0 =>
    constructor
    · intro h
      rcases pi0Rel_exact Q h.symm with ⟨b, hb⟩
      rw [Q.obj0.zero_add] at hb
      refine ⟨Quot.mk (Pi0Rel (picKer f)) ⟨(x0, b), hb.symm⟩, rfl⟩
    · rintro ⟨z, hz⟩
      induction z using Quot.ind with | _ q =>
      rcases pi0Rel_exact P hz with ⟨a, ha⟩
      have ha' : P.obj0.add q.1.1 (P.d.toFun a) = x0 := ha
      symm
      apply Quot.sound
      refine ⟨Q.obj1.add q.1.2 (f.f1.toFun a), ?_⟩
      rw [Q.obj0.zero_add, Q.d.map_add, ← q.2, ← f.comm, ← f.f0.map_add, ha']
  · -- (6) Exact at π₁(Q) in cokernel sequence
    apply isExactAt_of_iff
    intro b
    constructor
    · intro h
      have hq : Quot.mk (CokerRel f) (P.obj0.zero, b.1) =
          Quot.mk (CokerRel f) (P.obj0.zero, Q.obj1.zero) := congrArg Subtype.val h
      rcases cokerRel_exact f hq with ⟨a, h1, h2⟩
      rw [P.obj0.zero_add] at h1
      have hb : b.1 = f.f1.toFun a := ab_eq_of_add_neg_zero Q.obj1 h2
      exact ⟨⟨a, h1⟩, Subtype.ext hb.symm⟩
    · rintro ⟨a, ha⟩
      apply Subtype.ext
      change Quot.mk (CokerRel f) (P.obj0.zero, b.1) =
        Quot.mk (CokerRel f) (P.obj0.zero, Q.obj1.zero)
      apply Quot.sound
      refine ⟨a.1, by rw [P.obj0.zero_add, a.2], ?_⟩
      have hb : f.f1.toFun a.1 = b.1 := congrArg Subtype.val ha
      rw [hb, ab_add_right_neg]
  · -- (7) Exact at π₁(coker f)
    apply isExactAt_of_iff
    intro z
    cases z with
    | mk w hw =>
      induction w using Quot.ind with | _ p =>
      constructor
      · intro h
        rcases pi0Rel_exact P h.symm with ⟨a, ha⟩
        rw [P.obj0.zero_add] at ha
        let b1 : Q.obj1.Carrier := Q.obj1.add p.2 (f.f1.toFun a)
        have hb1 : Q.d.toFun b1 = Q.obj0.zero := by
          dsimp only [b1]
          rw [Q.d.map_add, ← f.comm, ha, Q.obj0.add_comm]
          exact hw
        refine ⟨⟨b1, hb1⟩, Subtype.ext ?_⟩
        change Quot.mk (CokerRel f) (P.obj0.zero, b1) = Quot.mk (CokerRel f) p
        apply Quot.sound
        refine ⟨a, by rw [P.obj0.zero_add, ha], ?_⟩
        dsimp only [b1]
        rw [Q.obj1.add_assoc, ab_add_right_neg, ab_add_zero]
      · rintro ⟨b, hb⟩
        have hq : Quot.mk (CokerRel f) (P.obj0.zero, b.1) = Quot.mk (CokerRel f) p :=
          congrArg Subtype.val hb
        rcases cokerRel_exact f hq with ⟨a, h1, _⟩
        symm
        exact Quot.sound ⟨a, h1⟩
  · -- (8) Exact at π₀(P) in cokernel sequence
    apply isExactAt_of_iff
    intro x
    induction x using Quot.ind with | _ x0 =>
    constructor
    · intro h
      rcases pi0Rel_exact Q h with ⟨b, hb⟩
      have h0 : Q.obj0.add (f.f0.toFun x0) (Q.d.toFun b) = Q.obj0.zero := hb
      exact ⟨⟨Quot.mk (CokerRel f) (x0, b), h0⟩, rfl⟩
    · rintro ⟨z, hz⟩
      cases z with
      | mk w hw =>
        induction w using Quot.ind with | _ p =>
        rcases pi0Rel_exact P hz with ⟨a, ha⟩
        apply Quot.sound
        refine ⟨Q.obj1.add p.2 (Q.obj1.neg (f.f1.toFun a)), ?_⟩
        rw [Q.d.map_add, ab_hom_neg Q.d, ← f.comm, ← ha, f.f0.map_add]
        rw [Q.obj0.add_assoc, ← Q.obj0.add_assoc (f.f0.toFun (P.d.toFun a)),
            Q.obj0.add_comm (f.f0.toFun (P.d.toFun a)) (Q.d.toFun p.2),
            Q.obj0.add_assoc (Q.d.toFun p.2), ab_add_right_neg, ab_add_zero]
        exact hw
  · -- (9) Exact at π₀(Q) in cokernel sequence
    apply isExactAt_of_iff
    intro y
    induction y using Quot.ind with | _ y0 =>
    constructor
    · intro h
      rcases pi0Rel_exact (picCoker f) h.symm with ⟨z, hz⟩
      induction z using Quot.ind with | _ p =>
      change Q.obj0.add Q.obj0.zero (Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2)) = y0 at hz
      rw [Q.obj0.zero_add] at hz
      exact ⟨Quot.mk (Pi0Rel P) p.1, Quot.sound ⟨p.2, hz⟩⟩
    · rintro ⟨x, hx⟩
      induction x using Quot.ind with | _ x0 =>
      rcases pi0Rel_exact Q hx with ⟨b, hb⟩
      symm
      apply Quot.sound
      refine ⟨Quot.mk (CokerRel f) (x0, b), ?_⟩
      change Q.obj0.add Q.obj0.zero (Q.obj0.add (f.f0.toFun x0) (Q.d.toFun b)) = y0
      rw [Q.obj0.zero_add, hb]
  · -- (10) π₀(Q) → π₀(coker f) is surjective
    intro y
    induction y using Quot.ind with | _ y0 =>
    exact ⟨Quot.mk (Pi0Rel Q) y0, rfl⟩

private theorem pic_toKerCoker_weq {P Q : PicObj.{u}} (f : PicHom P Q)
    (hker : IsWeaklyTrivialPic (picKer f)) : IsWeakEquivPic (toKerCoker f) := by
  have hker1 : ∀ a : P.obj1.Carrier, P.d.toFun a = P.obj0.zero → f.f1.toFun a = Q.obj1.zero →
      a = P.obj1.zero := by
    intro a h1 h2
    exact congrArg Subtype.val (hker.1 ⟨a, Subtype.ext (Prod.ext h1 h2)⟩)
  constructor
  · -- π₁(P) → π₁(ker (cokerMap f)) is an isomorphism
    constructor
    · intro a1 a2 heq
      have hf1 : f.f1.toFun (P.obj1.add a1.1 (P.obj1.neg a2.1)) = Q.obj1.zero := by
        have heq' : f.f1.toFun a1.1 = f.f1.toFun a2.1 := congrArg Subtype.val heq
        rw [f.f1.map_add, ab_hom_neg f.f1, heq', ab_add_right_neg]
      have hd : P.d.toFun (P.obj1.add a1.1 (P.obj1.neg a2.1)) = P.obj0.zero := by
        rw [P.d.map_add, ab_hom_neg P.d, a1.2, a2.2, ab_neg_zero, P.obj0.zero_add]
      exact Subtype.ext (ab_eq_of_add_neg_zero P.obj1 (hker1 _ hd hf1))
    · intro b
      have hq : Quot.mk (CokerRel f) (P.obj0.zero, b.1) =
          Quot.mk (CokerRel f) (P.obj0.zero, Q.obj1.zero) := congrArg (fun p => p.1.2) b.2
      rcases cokerRel_exact f hq with ⟨a, h1, h2⟩
      rw [P.obj0.zero_add] at h1
      have hf1 : f.f1.toFun a = b.1 := (ab_eq_of_add_neg_zero Q.obj1 h2).symm
      exact ⟨⟨a, h1⟩, Subtype.ext hf1⟩
  · -- π₀(P) → π₀(ker (cokerMap f)) is an isomorphism
    constructor
    · intro x1 x2 heq
      induction x1 using Quot.ind with | _ a1 =>
      induction x2 using Quot.ind with | _ a2 =>
      rcases pi0Rel_exact (picKer (picCokerMap f)) heq with ⟨b, hb⟩
      let b' : Q.obj1.Carrier := b
      have hb2 : Quot.mk (CokerRel f) (P.obj0.add a1 P.obj0.zero, Q.obj1.add Q.obj1.zero b') =
          Quot.mk (CokerRel f) (a2, Q.obj1.zero) := congrArg (fun p => p.1.2) hb
      rw [ab_add_zero P.obj0, Q.obj1.zero_add] at hb2
      rcases cokerRel_exact f hb2 with ⟨c, hc1, _⟩
      exact Quot.sound ⟨c, hc1⟩
    · intro z
      induction z using Quot.ind with | _ q =>
      cases q with
      | mk pair hpair =>
        cases pair with
        | mk y w =>
          induction w using Quot.ind with | _ p =>
          change y = Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2) at hpair
          refine ⟨Quot.mk (Pi0Rel P) p.1, ?_⟩
          apply Quot.sound
          refine ⟨p.2, Subtype.ext (Prod.ext ?_ ?_)⟩
          · change Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2) = y
            exact hpair.symm
          · change Quot.mk (CokerRel f) (P.obj0.add p.1 P.obj0.zero, Q.obj1.add Q.obj1.zero p.2) =
              Quot.mk (CokerRel f) p
            rw [ab_add_zero P.obj0, Q.obj1.zero_add]

private theorem pic_fromCokerKer_weq {P Q : PicObj.{u}} (f : PicHom P Q)
    (hcok : IsWeaklyTrivialPic (picCoker f)) : IsWeakEquivPic (fromCokerKer f) := by
  have hcok0 : ∀ y : Q.obj0.Carrier,
      ∃ (x : P.obj0.Carrier) (b : Q.obj1.Carrier),
        Q.obj0.add (f.f0.toFun x) (Q.d.toFun b) = y := by
    intro y
    have hq := hcok.2 (Quot.mk (Pi0Rel (picCoker f)) y)
    rcases pi0Rel_exact (picCoker f) hq.symm with ⟨z, hz⟩
    induction z using Quot.ind with | _ p =>
    change Q.obj0.add Q.obj0.zero (Q.obj0.add (f.f0.toFun p.1) (Q.d.toFun p.2)) = y at hz
    rw [Q.obj0.zero_add] at hz
    exact ⟨p.1, p.2, hz⟩
  constructor
  · -- π₁(coker (kerMap f)) → π₁(Q) is an isomorphism
    constructor
    · intro z1 z2 heq
      cases z1 with
      | mk w1 hw1 =>
        cases z2 with
        | mk w2 hw2 =>
          induction w1 using Quot.ind with | _ p1 =>
          induction w2 using Quot.ind with | _ p2 =>
          have hval : Q.obj1.add p1.1.1.2 (f.f1.toFun p1.2) =
              Q.obj1.add p2.1.1.2 (f.f1.toFun p2.2) := congrArg Subtype.val heq
          have hp1 : P.obj0.add p1.1.1.1 (P.d.toFun p1.2) = P.obj0.zero := hw1
          have hp2 : P.obj0.add p2.1.1.1 (P.d.toFun p2.2) = P.obj0.zero := hw2
          let a : P.obj1.Carrier := P.obj1.add p1.2 (P.obj1.neg p2.2)
          apply Subtype.ext
          apply Quot.sound
          refine ⟨a, ?_, ?_⟩
          · apply Subtype.ext
            apply Prod.ext
            · change P.obj0.add p1.1.1.1 (P.d.toFun (P.obj1.add p1.2 (P.obj1.neg p2.2))) = p2.1.1.1
              rw [P.d.map_add, ab_hom_neg P.d, ← P.obj0.add_assoc, hp1, P.obj0.zero_add]
              have h2 := congrArg (fun t => P.obj0.add t (P.obj0.neg (P.d.toFun p2.2))) hp2
              rw [P.obj0.zero_add, P.obj0.add_assoc, ab_add_right_neg, ab_add_zero] at h2
              exact h2.symm
            · change Q.obj1.add p1.1.1.2 (f.f1.toFun (P.obj1.add p1.2 (P.obj1.neg p2.2))) = p2.1.1.2
              rw [f.f1.map_add, ab_hom_neg f.f1, ← Q.obj1.add_assoc, hval,
                  Q.obj1.add_assoc, ab_add_right_neg, ab_add_zero]
          · change P.obj1.add p1.2 (P.obj1.neg (P.obj1.add p1.2 (P.obj1.neg p2.2))) = p2.2
            rw [← ab_neg_add, ab_neg_neg, ← P.obj1.add_assoc, ab_add_right_neg, P.obj1.zero_add]
    · intro b
      let q : (picKerObj0 f).Carrier := ⟨(P.obj0.zero, b.1), by rw [ab_hom_zero f.f0, b.2]⟩
      refine ⟨⟨Quot.mk (CokerRel (picKerMap f)) (q, P.obj1.zero), ?_⟩, Subtype.ext ?_⟩
      · change P.obj0.add P.obj0.zero (P.d.toFun P.obj1.zero) = P.obj0.zero
        rw [ab_hom_zero P.d, P.obj0.zero_add]
      · change Q.obj1.add b.1 (f.f1.toFun P.obj1.zero) = b.1
        rw [ab_hom_zero f.f1, ab_add_zero]
  · -- π₀(coker (kerMap f)) → π₀(Q) is an isomorphism
    constructor
    · intro x1 x2 heq
      induction x1 using Quot.ind with | _ a1 =>
      induction x2 using Quot.ind with | _ a2 =>
      let a1' : P.obj0.Carrier := a1
      let a2' : P.obj0.Carrier := a2
      rcases pi0Rel_exact Q heq with ⟨b, hb⟩
      have hb' : Q.obj0.add (f.f0.toFun a1') (Q.d.toFun b) = f.f0.toFun a2' := hb
      let q : (picKerObj0 f).Carrier :=
        ⟨(P.obj0.add a2' (P.obj0.neg a1'), b), by
          dsimp only
          rw [f.f0.map_add, ab_hom_neg f.f0, ← hb',
              Q.obj0.add_comm (f.f0.toFun a1') (Q.d.toFun b),
              Q.obj0.add_assoc, ab_add_right_neg, ab_add_zero]⟩
      apply Quot.sound
      refine ⟨Quot.mk (CokerRel (picKerMap f)) (q, P.obj1.zero), ?_⟩
      change P.obj0.add a1' (P.obj0.add (P.obj0.add a2' (P.obj0.neg a1')) (P.d.toFun P.obj1.zero)) = a2'
      rw [ab_hom_zero P.d, ab_add_zero, P.obj0.add_comm a2' (P.obj0.neg a1'),
          ← P.obj0.add_assoc, ab_add_right_neg, P.obj0.zero_add]
    · intro y
      induction y using Quot.ind with | _ y0 =>
      rcases hcok0 y0 with ⟨x, b, hxb⟩
      exact ⟨Quot.mk (Pi0Rel (picCoker (picKerMap f))) x, Quot.sound ⟨b, hxb⟩⟩

/-! ### Non-Triviality & Separation from 1-Abelian Categories -/

private theorem picZ0_nontrivial : ¬ IsWeaklyTrivialPic picZ0 := by
  intro h
  have h1 := h.2 (Quot.mk (Pi0Rel picZ0) (1 : Int))
  rcases pi0Rel_exact picZ0 h1 with ⟨u, hu⟩
  cases u
  change (1 : Int) + (0 : Int) = (0 : Int) at hu
  cases hu

private theorem picZ1_nontrivial : ¬ IsWeaklyTrivialPic picZ1 := by
  intro h
  have h1 := congrArg Subtype.val (h.1 ⟨(1 : Int), rfl⟩)
  change (1 : Int) = (0 : Int) at h1
  cases h1

private theorem picZ0_separation :
    IsWeaklyTrivialPic (picCoker (picKerMap (PicCat21.toZero picZ0))) ∧
    ¬ IsWeaklyTrivialPic (picKer (picCokerMap (PicCat21.toZero picZ0))) := by
  let f : PicHom picZ0 picZero := PicCat21.toZero picZ0
  constructor
  · constructor
    · intro z
      cases z with
      | mk w hw =>
        induction w using Quot.ind with | _ p =>
        cases p with
        | mk q u =>
          cases u
          cases q with
          | mk pair hpair =>
            cases pair with
            | mk x v =>
              cases v
              let x' : Int := x
              have hw' : intAb.add x' intAb.zero = intAb.zero := hw
              have hx : x' = (0 : Int) := (ab_add_zero intAb x').symm.trans hw'
              apply Subtype.ext
              change Quot.mk (CokerRel (picKerMap f)) (⟨(x', PUnit.unit), rfl⟩, PUnit.unit) =
                Quot.mk (CokerRel (picKerMap f)) (⟨((0 : Int), PUnit.unit), rfl⟩, PUnit.unit)
              rw [hx]
    · intro y
      induction y using Quot.ind with | _ x =>
      let x' : intAb.Carrier := x
      symm
      apply Quot.sound
      let q : (picKerObj0 f).Carrier := ⟨(x', PUnit.unit), rfl⟩
      refine ⟨Quot.mk (CokerRel (picKerMap f)) (q, PUnit.unit), ?_⟩
      change intAb.add intAb.zero (intAb.add x' intAb.zero) = x'
      rw [intAb.zero_add, ab_add_zero intAb]
  · intro h
    let q : (picKerObj0 (picCokerMap f)).Carrier :=
      ⟨(PUnit.unit, Quot.mk (CokerRel f) ((1 : Int), PUnit.unit)), rfl⟩
    have h0 := h.2 (Quot.mk (Pi0Rel (picKer (picCokerMap f))) q)
    rcases pi0Rel_exact (picKer (picCokerMap f)) h0 with ⟨u, hu⟩
    cases u
    have hq : Quot.mk (CokerRel f) ((1 : Int), PUnit.unit) =
        Quot.mk (CokerRel f) ((0 : Int), PUnit.unit) := by
      have h2 : (picCokerObj1 f).add (Quot.mk (CokerRel f) ((1 : Int), PUnit.unit))
          (picCokerObj1 f).zero = (picCokerObj1 f).zero := congrArg (fun p => p.1.2) hu
      exact (ab_add_zero (picCokerObj1 f) _).symm.trans h2
    rcases cokerRel_exact f hq with ⟨v, hv, _⟩
    cases v
    change (1 : Int) + (0 : Int) = (0 : Int) at hv
    cases hv

end OMA.P_mo_180746

/-- Main proof matching `OMA.S_mo_180746.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_180746.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C Ω hΩ
    exact OMA.P_mo_180746.part1_proof C Ω hΩ
  · intro C Ω hΩ
    exact OMA.P_mo_180746.part2_proof C Ω hΩ
  · intro P Q
    exact ⟨OMA.P_mo_180746.pic_self_enriched P Q,
           OMA.P_mo_180746.pic_isBiproduct P Q,
           fun f => ⟨OMA.P_mo_180746.pic_isKernel f, OMA.P_mo_180746.pic_isCokernel f⟩⟩
  · intro P Q
    exact ⟨OMA.P_mo_180746.picOmega_isHomotopyLoop P,
           OMA.P_mo_180746.picOmega_sq_zero P,
           OMA.P_mo_180746.picSigma_sq_zero P,
           OMA.P_mo_180746.pic_sigma_omega_adj P Q,
           OMA.P_mo_180746.picPostnikovProj_weq P,
           OMA.P_mo_180746.picPostnikovIncl_weq P,
           OMA.P_mo_180746.picPostnikovKerComp_weq P,
           OMA.P_mo_180746.picPostnikovCokerComp_weq P⟩
  · refine ⟨?_, OMA.P_mo_180746.picZ0_nontrivial, OMA.P_mo_180746.picZ1_nontrivial,
            OMA.P_mo_180746.picZ0_separation.1, OMA.P_mo_180746.picZ0_separation.2⟩
    intro P Q f
    rcases OMA.P_mo_180746.pic_ker_coker_exactness f with
      ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
           OMA.P_mo_180746.pic_toKerCoker_weq f,
           OMA.P_mo_180746.pic_fromCokerKer_weq f⟩
