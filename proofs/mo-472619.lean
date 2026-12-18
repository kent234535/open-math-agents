import OMAStatements.S_mo_472619
import Mathlib.Init

/-!
# Proof of MathOverflow 472619: Derived Functors from Localization vs. Animation

Complete, first-principles proof of `OMA.S_mo_472619.main`:
- Section 1: Abelian group & natural transformation toolkit.
- Section 2: Part 1 (`Ran_Q(F) ≃ F ∘ L` for any adjunction `L ⊣ Q`) and
  Part 2 (canonical comparison `Lan_j(F ∘ i) => Ran_Q(F)` and exact agreement
  criterion under projective coequalizer generation + colimit preservation).
- Section 3: Part 3 (discrete animation equivalence `Ab ≃ P_Sigma(FreeAb_fg)`).
- Section 4: Free abelian group universal property, chain-complex homology
  functors `H_0`, `F_1 = H_0(C / 2)`, `F_2 = H_1(C / 2) = Tor_1(-, Z/2)`,
  functorial free resolution `P_• ⊣ H_0`, and Part 4 (agreement for `F_1` vs.
  strict non-agreement for `F_2` at `Z/2`).
-/

namespace OMA.P_mo_472619

open OMA.S_mo_472619

noncomputable section

/-! ## Section 1: Basic Toolkit for Categories and Abelian Groups -/

private theorem natTrans_ext.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α with | mk a ha =>
  cases β with | mk b hb =>
  have hab : a = b := funext h
  subst hab
  rfl

private theorem abHom_ext {A B : AbGrp} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk tf ma =>
  cases g with | mk tg mb =>
  have hfg : tf = tg := funext h
  subst hfg
  rfl

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_unique (A : AbGrp) {a b : A.Carrier}
    (h : A.add b a = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [A.add_comm a b, h, ab_add_right_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_neg_unique A (ab_add_right_neg A a)).symm

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique
  rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.add_left_neg, ab_add_zero, A.add_left_neg]

private theorem ab_add_sub_cancel (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem ab_sub_add_cancel (A : AbGrp) (a b : A.Carrier) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, ab_add_zero]

private theorem ab_sub_self (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero :=
  ab_add_right_neg A a

private theorem ab_sub_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun t => A.add t b) h
  rw [ab_sub_add_cancel, A.zero_add] at h1
  exact h1

private theorem ab_sub_add_sub (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.neg (A.add c d)) =
    A.add (A.add a (A.neg c)) (A.add b (A.neg d)) := by
  rw [ab_neg_add, A.add_assoc, A.add_assoc, ← A.add_assoc b (A.neg c) (A.neg d),
      A.add_comm b (A.neg c), A.add_assoc (A.neg c) b (A.neg d), ← A.add_assoc]

private theorem ab_sub_trans (A : AbGrp) (a b c : A.Carrier) :
    A.add a (A.neg c) = A.add (A.add a (A.neg b)) (A.add b (A.neg c)) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg b) b (A.neg c), A.add_left_neg, A.zero_add]

private theorem ab_add_add_add (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem chainMap_ext {C D : ChainComplex} {φ ψ : ChainMap C D}
    (h : ∀ n, φ.f n = ψ.f n) : φ = ψ := by
  cases φ with | mk f₁ c₁ =>
  cases ψ with | mk f₂ c₂ =>
  have hf : f₁ = f₂ := funext h
  subst hf
  rfl

private theorem abHom_map_zero {A B : AbGrp} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_neg_unique
  rw [← f.map_add, A.add_left_neg, abHom_map_zero]

private theorem abHom_map_sub {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (A.add a (A.neg b)) = B.add (f.toFun a) (B.neg (f.toFun b)) := by
  rw [f.map_add, abHom_map_neg]

private def zsmulNat (A : AbGrp) (a : A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (zsmulNat A a n) a

private def zsmul (A : AbGrp) (k : Int) (a : A.Carrier) : A.Carrier :=
  match k with
  | Int.ofNat n => zsmulNat A a n
  | Int.negSucc n => A.neg (zsmulNat A a (n + 1))


private theorem zsmul_one (A : AbGrp) (a : A.Carrier) : zsmul A 1 a = a := A.zero_add a

private theorem zsmulNat_add (A : AbGrp) (a : A.Carrier) (k₁ k₂ : Nat) :
    zsmulNat A a (k₁ + k₂) = A.add (zsmulNat A a k₁) (zsmulNat A a k₂) := by
  induction k₂ with
  | zero => exact (ab_add_zero A (zsmulNat A a k₁)).symm
  | succ k₂ ih =>
    change A.add (zsmulNat A a (k₁ + k₂)) a = A.add (zsmulNat A a k₁) (A.add (zsmulNat A a k₂) a)
    rw [ih, A.add_assoc]

private theorem zsmul_add_left (A : AbGrp) (x y : Int) (a : A.Carrier) :
    zsmul A (x + y) a = A.add (zsmul A x a) (zsmul A y a) := by
  have hsub : ∀ p q : Nat,
      zsmul A ((p : Int) - (q : Int)) a = A.add (zsmulNat A a p) (A.neg (zsmulNat A a q)) := by
    intro p q
    by_cases h : q ≤ p
    · obtain ⟨d, rfl⟩ : ∃ d, p = q + d := ⟨p - q, by omega⟩
      have heq : ((q + d : Nat) : Int) - (q : Int) = Int.ofNat d := by
        change ((q + d : Nat) : Int) - (q : Int) = (d : Int); omega
      rw [heq]
      change zsmulNat A a d = A.add (zsmulNat A a (q + d)) (A.neg (zsmulNat A a q))
      rw [zsmulNat_add, A.add_comm (zsmulNat A a q) (zsmulNat A a d), ab_add_sub_cancel]
    · obtain ⟨d, rfl⟩ : ∃ d, q = p + (d + 1) := ⟨q - p - 1, by omega⟩
      have heq : (p : Int) - ((p + (d + 1) : Nat) : Int) = Int.negSucc d := by
        rw [Int.negSucc_eq]; omega
      rw [heq]
      change A.neg (zsmulNat A a (d + 1)) = A.add (zsmulNat A a p) (A.neg (zsmulNat A a (p + (d + 1))))
      rw [zsmulNat_add A a p (d + 1), ab_neg_add, A.add_comm (A.neg (zsmulNat A a p)),
          ← A.add_assoc, A.add_comm (zsmulNat A a p), A.add_assoc,
          ab_add_right_neg, ab_add_zero]
  cases x with
  | ofNat p =>
    cases y with
    | ofNat q => exact zsmulNat_add A a p q
    | negSucc q =>
      have heq : Int.ofNat p + Int.negSucc q = (p : Int) - ((q + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]; change (p : Int) + -((q + 1 : Nat) : Int) = _; omega
      rw [heq]; exact hsub p (q + 1)
  | negSucc p =>
    cases y with
    | ofNat q =>
      have heq : Int.negSucc p + Int.ofNat q = (q : Int) - ((p + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]; change -((p + 1 : Nat) : Int) + (q : Int) = _; omega
      rw [heq, A.add_comm]; exact hsub q (p + 1)
    | negSucc q =>
      have heq : Int.negSucc p + Int.negSucc q = Int.negSucc (p + q + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]
      change A.neg (zsmulNat A a (p + q + 1 + 1)) =
        A.add (A.neg (zsmulNat A a (p + 1))) (A.neg (zsmulNat A a (q + 1)))
      have hadd : p + q + 1 + 1 = (p + 1) + (q + 1) := by omega
      rw [hadd, zsmulNat_add, ab_neg_add]

private theorem zsmul_add_right (A : AbGrp) (k : Int) (a b : A.Carrier) :
    zsmul A k (A.add a b) = A.add (zsmul A k a) (zsmul A k b) := by
  have hnat : ∀ n : Nat, zsmulNat A (A.add a b) n = A.add (zsmulNat A a n) (zsmulNat A b n) := by
    intro n
    induction n with
    | zero => exact (A.zero_add A.zero).symm
    | succ n ih =>
      change A.add (zsmulNat A (A.add a b) n) (A.add a b) =
        A.add (A.add (zsmulNat A a n) a) (A.add (zsmulNat A b n) b)
      rw [ih, ab_add_add_add]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change A.neg (zsmulNat A (A.add a b) (n + 1)) =
           A.add (A.neg (zsmulNat A a (n + 1))) (A.neg (zsmulNat A b (n + 1)))
    rw [hnat (n + 1), ab_neg_add]

private theorem abHom_map_zsmul {A B : AbGrp} (f : AbHom A B) (k : Int) (a : A.Carrier) :
    f.toFun (zsmul A k a) = zsmul B k (f.toFun a) := by
  have hnat : ∀ n : Nat, f.toFun (zsmulNat A a n) = zsmulNat B (f.toFun a) n := by
    intro n
    induction n with
    | zero => exact abHom_map_zero f
    | succ n ih =>
      change f.toFun (A.add (zsmulNat A a n) a) = B.add (zsmulNat B (f.toFun a) n) (f.toFun a)
      rw [f.map_add, ih]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change f.toFun (A.neg (zsmulNat A a (n + 1))) = B.neg (zsmulNat B (f.toFun a) (n + 1))
    rw [abHom_map_neg, hnat (n + 1)]

private theorem quot_rel_of_eq {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (hsymm : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    {x y : α} (h : Quot.mk R x = Quot.mk R y) : R x y := by
  let P : Quot R → Prop := Quot.lift (fun z => R x z) (fun z₁ z₂ hz =>
    propext ⟨fun h1 => htrans x z₁ z₂ h1 hz, fun h2 => htrans x z₂ z₁ h2 (hsymm z₁ z₂ hz)⟩)
  have hpx : P (Quot.mk R x) := hrefl x
  rw [h] at hpx
  exact hpx

/-! ## Section 2: Part 1 (Right Kan Extension via Left Adjoint) and Part 2 (Comparison & Agreement) -/

private theorem part1_ran_via_left_adjoint :
    ∀ (K D E : Cat.{1}) (L : Functor D K) (Q : Functor K D)
      (adj : Adjunction L Q)
      (_hff : ∀ X : D.Obj, ∃ inv : D.Hom (Q.obj (L.obj X)) X,
        D.comp (adj.unit.app X) inv = D.id (Q.obj (L.obj X)) ∧
        D.comp inv (adj.unit.app X) = D.id X)
      (F : Functor K E),
      IsRightKanExt Q F (F.compCat L) (NatTrans.whiskerLeft F adj.counit) := by
  intro K D E L Q adj _hff F G α
  let β : NatTrans G (F.compCat L) := {
    app := fun X => E.comp (α.app (L.obj X)) (G.map (adj.unit.app X))
    naturality := fun {X Y} f => by
      dsimp [Functor.compCat]
      have hα := α.naturality (L.map f)
      dsimp [Functor.compCat] at hα
      have hu := adj.unit.naturality f
      dsimp [Functor.idCat, Functor.compCat] at hu
      erw [E.assoc, hα, ← E.assoc, ← G.map_comp, hu, G.map_comp, E.assoc]
  }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext
    intro Y
    dsimp [β, NatTrans.vcomp, NatTrans.whiskerLeft, NatTrans.whiskerRight, Functor.compCat]
    have hα := α.naturality (adj.counit.app Y)
    dsimp [Functor.compCat] at hα
    erw [E.assoc, hα, ← E.assoc, ← G.map_comp, adj.right_triangle Y, G.map_id, E.comp_id]; rfl
  · intro β' hβ'
    apply natTrans_ext
    intro X
    have hcomp : ∀ Y, E.comp (F.map (adj.counit.app Y)) (β'.app (Q.obj Y)) = α.app Y := by
      intro Y
      have := congrArg (fun t => t.app Y) hβ'
      exact this
    dsimp [β]
    rw [← hcomp (L.obj X)]; erw [← E.assoc]
    have hnat := β'.naturality (adj.unit.app X)
    dsimp [Functor.compCat] at hnat
    erw [← hnat, E.assoc, ← F.map_comp, adj.left_triangle X, F.map_id, E.id_comp]; rfl

private theorem part2_comparison_and_agreement :
    ∀ (P K D E : Cat.{1}) (L : Functor D K) (Q : Functor K D)
      (adj : Adjunction L Q)
      (i : Functor P K)
      (hproj : ∀ A : P.Obj, CatIso K (L.obj (Q.obj (i.obj A))) (i.obj A))
      (hproj_eq : ∀ A : P.Obj, (hproj A).hom = adj.counit.app (i.obj A))
      (F : Functor K E),
      let j := Q.compCat i
      let phi : NatTrans (F.compCat i) ((F.compCat L).compCat j) := {
        app := fun A => F.map (hproj A).inv
        naturality := fun {A B} f => by
          dsimp [j, Functor.compCat]
          rw [← F.map_comp, ← F.map_comp]
          apply congrArg F.map
          have hnat := adj.counit.naturality (i.map f)
          dsimp [Functor.idCat, Functor.compCat] at hnat
          rw [← hproj_eq A, ← hproj_eq B] at hnat
          have h1 : K.comp (hproj B).inv (K.comp (i.map f) (hproj A).hom) =
                    L.map (Q.map (i.map f)) := by
            rw [hnat, K.assoc, (hproj B).inv_hom, K.id_comp]
          have h2 : K.comp (K.comp (hproj B).inv (i.map f)) (K.comp (hproj A).hom (hproj A).inv) =
                    K.comp (L.map (Q.map (i.map f))) (hproj A).inv := by
            rw [K.assoc, ← K.assoc (hproj B).inv (i.map f) (hproj A).hom, h1]
          rw [(hproj A).hom_inv, K.comp_id] at h2
          exact h2.symm
      }
      (∀ (H : Functor D E) (ups : NatTrans (F.compCat i) (H.compCat j)),
        IsLeftKanExt j (F.compCat i) H ups →
        ∃ (theta : NatTrans H (F.compCat L)),
          NatTrans.vcomp (NatTrans.whiskerRight theta j) ups = phi ∧
          ∀ (theta' : NatTrans H (F.compCat L)),
            NatTrans.vcomp (NatTrans.whiskerRight theta' j) ups = phi → theta' = theta) ∧
      (∀ (gen : ProjectiveGeneration j),
        (∀ X : D.Obj,
          IsCoequalizer E ((F.compCat L).map (j.map (gen.u X)))
            ((F.compCat L).map (j.map (gen.v X)))
            ((F.compCat L).map (gen.q X))) →
        IsLeftKanExt j (F.compCat i) (F.compCat L) phi ∧
        ∀ (H : Functor D E) (ups : NatTrans (F.compCat i) (H.compCat j)),
          IsLeftKanExt j (F.compCat i) H ups →
          ∃ (iso : NatIso H (F.compCat L)),
            NatTrans.vcomp (NatTrans.whiskerRight iso.hom j) ups = phi) := by
  intro P K D E L Q adj i hproj hproj_eq F j phi
  refine ⟨fun H ups hLan => hLan (F.compCat L) phi, fun gen hpres => ?_⟩
  have hphi_inv_nat : ∀ {A B : P.Obj} (f : P.Hom A B),
      E.comp ((F.compCat i).map f) (F.map (hproj A).hom) =
      E.comp (F.map (hproj B).hom) (((F.compCat L).compCat j).map f) := by
    intro A B f
    dsimp [j, Functor.compCat]
    rw [← F.map_comp, ← F.map_comp]
    apply congrArg F.map
    have hnat := adj.counit.naturality (i.map f)
    dsimp [Functor.idCat, Functor.compCat] at hnat
    rw [← hproj_eq A, ← hproj_eq B] at hnat
    exact hnat
  have hFL_lan : IsLeftKanExt j (F.compCat i) (F.compCat L) phi := by
    intro G α
    have hcoeq_data : ∀ X : D.Obj,
        ∃ (k : E.Hom ((F.compCat L).obj X) (G.obj X)),
          E.comp k ((F.compCat L).map (gen.q X)) =
            E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) ∧
          ∀ (k' : E.Hom ((F.compCat L).obj X) (G.obj X)),
            E.comp k' ((F.compCat L).map (gen.q X)) =
              E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) →
            k' = k := by
      intro X
      have hcomm :
          E.comp (E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)))
            ((F.compCat L).map (j.map (gen.u X))) =
          E.comp (E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)))
            ((F.compCat L).map (j.map (gen.v X))) := by
        have hstep : ∀ (w : P.Hom (gen.p1 X) (gen.p0 X)),
            E.comp (E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)))
              ((F.compCat L).map (j.map w)) =
            E.comp (G.map (D.comp (gen.q X) (j.map w)))
              (E.comp (α.app (gen.p1 X)) (F.map (hproj (gen.p1 X)).hom)) := by
          intro w
          have h1 := hphi_inv_nat w
          dsimp [Functor.compCat] at h1
          have h2 := α.naturality w
          dsimp [Functor.compCat] at h2
          erw [← E.assoc, ← E.assoc, ← h1, E.assoc (α.app (gen.p0 X)), ← h2, E.assoc (G.map (gen.q X)), E.assoc (G.map (gen.q X)), ← G.map_comp, ← E.assoc]; rfl
        rw [hstep (gen.u X), hstep (gen.v X), (gen.isCoequalizer X).1]
      exact (hpres X).2 _ hcomm
    let β_app : (X : D.Obj) → E.Hom ((F.compCat L).obj X) (G.obj X) :=
      fun X => Classical.choose (hcoeq_data X)
    have hβ_spec : ∀ X, E.comp (β_app X) ((F.compCat L).map (gen.q X)) =
        E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) :=
      fun X => (Classical.choose_spec (hcoeq_data X)).1
    have hβ_uniq : ∀ X (k' : E.Hom ((F.compCat L).obj X) (G.obj X)),
        E.comp k' ((F.compCat L).map (gen.q X)) =
          E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) →
        k' = β_app X :=
      fun X => (Classical.choose_spec (hcoeq_data X)).2
    have hβ_nat : ∀ {X Y : D.Obj} (f : D.Hom X Y),
        E.comp (G.map f) (β_app X) = E.comp (β_app Y) ((F.compCat L).map f) := by
      intro X Y f
      rcases gen.projective_lift (gen.p0 X) Y (D.comp f (gen.q X)) with ⟨h, hh⟩
      have hcomm : E.comp (E.comp (G.map f) (β_app X)) ((F.compCat L).map (gen.q X)) =
                   E.comp (E.comp (β_app Y) ((F.compCat L).map f)) ((F.compCat L).map (gen.q X)) := by
        have h1 : E.comp (E.comp (G.map f) (β_app X)) ((F.compCat L).map (gen.q X)) =
            E.comp (G.map (D.comp f (gen.q X))) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) := by
          erw [← E.assoc, hβ_spec X, E.assoc, ← G.map_comp]; rfl
        have h2 : E.comp (E.comp (β_app Y) ((F.compCat L).map f)) ((F.compCat L).map (gen.q X)) =
            E.comp (G.map (D.comp (gen.q Y) (j.map h)))
              (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) := by
          rw [← E.assoc, ← (F.compCat L).map_comp, ← hh, (F.compCat L).map_comp,
              E.assoc, hβ_spec Y]
          have hn1 := hphi_inv_nat h
          dsimp [Functor.compCat] at hn1
          have hn2 := α.naturality h
          dsimp [Functor.compCat] at hn2
          erw [← E.assoc, ← E.assoc, ← hn1, E.assoc (α.app (gen.p0 Y)), ← hn2, E.assoc (G.map (gen.q Y)), E.assoc (G.map (gen.q Y)), ← G.map_comp, ← E.assoc]; rfl
        rw [h1, h2, hh]
      have hcoeq := (hpres X).2 (E.comp (E.comp (G.map f) (β_app X)) ((F.compCat L).map (gen.q X))) (by
        rw [← E.assoc, ← (F.compCat L).map_comp, (gen.isCoequalizer X).1, (F.compCat L).map_comp, E.assoc])
      rcases hcoeq with ⟨k, _, hkuniq⟩
      have heq1 := hkuniq (E.comp (G.map f) (β_app X)) rfl
      have heq2 := hkuniq (E.comp (β_app Y) ((F.compCat L).map f)) hcomm.symm
      rw [heq1, heq2]
    let β : NatTrans (F.compCat L) G := {
      app := β_app
      naturality := fun f => hβ_nat f
    }
    refine ⟨β, ?_, ?_⟩
    · apply natTrans_ext
      intro A
      dsimp [β, j, NatTrans.vcomp, NatTrans.whiskerRight, Functor.compCat, phi]
      rcases gen.projective_lift A (j.obj A) (D.id (j.obj A)) with ⟨h, hh⟩
      have h1 : E.comp (β_app (j.obj A)) (F.map (hproj A).inv) =
          E.comp (E.comp (β_app (j.obj A)) ((F.compCat L).map (D.comp (gen.q (j.obj A)) (j.map h))))
            (F.map (hproj A).inv) := by
        rw [hh, (F.compCat L).map_id, E.comp_id]
      erw [h1, (F.compCat L).map_comp, E.assoc (β_app (j.obj A)), hβ_spec (j.obj A)]
      have hn1 := hphi_inv_nat h
      dsimp [Functor.compCat] at hn1
      have hn2 := α.naturality h
      dsimp [Functor.compCat] at hn2
      have hstep : E.comp (E.comp (G.map (gen.q (j.obj A))) (E.comp (α.app (gen.p0 (j.obj A))) (F.map (hproj (gen.p0 (j.obj A))).hom)))
            ((F.compCat L).map (j.map h)) =
          E.comp (G.map (D.comp (gen.q (j.obj A)) (j.map h))) (E.comp (α.app A) (F.map (hproj A).hom)) := by
        erw [← E.assoc, ← E.assoc, ← hn1, E.assoc (α.app (gen.p0 (j.obj A))), ← hn2,
            E.assoc (G.map (gen.q (j.obj A))), E.assoc (G.map (gen.q (j.obj A))),
            ← G.map_comp, ← E.assoc]; rfl
      erw [← E.assoc, E.assoc (E.comp (G.map (gen.q (j.obj A))) _), hstep, hh, G.map_id, E.id_comp,
          ← E.assoc, ← F.map_comp, (hproj A).hom_inv, F.map_id, E.comp_id]
    · intro β' hβ'
      apply natTrans_ext
      intro X
      apply hβ_uniq X (β'.app X)
      have hnat := β'.naturality (gen.q X)
      rw [← hnat]
      have hA := congrArg (fun t => t.app (gen.p0 X)) hβ'
      dsimp [j, NatTrans.vcomp, NatTrans.whiskerRight, Functor.compCat, phi] at hA ⊢
      have hinv : E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom) =
          β'.app (j.obj (gen.p0 X)) := by
        dsimp [j, Functor.compCat] at hA ⊢; rw [← hA, ← E.assoc, ← F.map_comp, (hproj (gen.p0 X)).inv_hom, F.map_id, E.comp_id]
      erw [hinv]; rfl
  refine ⟨hFL_lan, fun H ups hLan => ?_⟩
  rcases hLan (F.compCat L) phi with ⟨hom, hhom, _⟩
  rcases hFL_lan H ups with ⟨inv, hinv, _⟩
  have hidH : NatTrans.vcomp inv hom =
      { app := fun X => E.id (H.obj X)
        naturality := fun f => by rw [E.comp_id, E.id_comp] } := by
    rcases hLan H ups with ⟨uH, _, huH⟩
    have h1 := huH (NatTrans.vcomp inv hom) (by
      apply natTrans_ext
      intro A
      dsimp [NatTrans.vcomp, NatTrans.whiskerRight]
      erw [← E.assoc]
      have hhomA := congrArg (fun t => t.app A) hhom
      dsimp [NatTrans.vcomp, NatTrans.whiskerRight] at hhomA
      erw [hhomA]
      exact congrArg (fun t => t.app A) hinv)
    have h2 := huH
      { app := fun X => E.id (H.obj X)
        naturality := fun f => by rw [E.comp_id, E.id_comp] }
      (by
        apply natTrans_ext
        intro A
        dsimp [NatTrans.vcomp, NatTrans.whiskerRight]
        exact E.id_comp (ups.app A))
    rw [h1, h2]
  have hidFL : NatTrans.vcomp hom inv =
      { app := fun X => E.id ((F.compCat L).obj X)
        naturality := fun f => by rw [E.comp_id, E.id_comp] } := by
    rcases hFL_lan (F.compCat L) phi with ⟨uFL, _, huFL⟩
    have h1 := huFL (NatTrans.vcomp hom inv) (by
      apply natTrans_ext
      intro A
      dsimp [NatTrans.vcomp, NatTrans.whiskerRight]
      erw [← E.assoc]
      have hinvA := congrArg (fun t => t.app A) hinv
      dsimp [NatTrans.vcomp, NatTrans.whiskerRight] at hinvA
      erw [hinvA]
      exact congrArg (fun t => t.app A) hhom)
    have h2 := huFL
      { app := fun X => E.id ((F.compCat L).obj X)
        naturality := fun f => by rw [E.comp_id, E.id_comp] }
      (by
        apply natTrans_ext
        intro A
        dsimp [NatTrans.vcomp, NatTrans.whiskerRight]
        exact E.id_comp (phi.app A))
    rw [h1, h2]
  refine ⟨{ hom := hom, inv := inv,
            hom_inv := fun X => congrArg (fun t => t.app X) hidFL,
            inv_hom := fun X => congrArg (fun t => t.app X) hidH }, hhom⟩

/-! ## Section 3: Part 3 (Discrete Animation Equivalence `Ab ≃ P_Sigma(FreeAb_fg)`) -/

private def stdBasis (n : Nat) (i : Fin n) : Fin n → Int :=
  fun j => if j = i then 1 else 0

private def basisHom (n : Nat) (i : Fin n) : AbHom (FinIntGrp 1) (FinIntGrp n) where
  toFun v j := if j = i then v ⟨0, Nat.zero_lt_one⟩ else 0
  map_add v w := funext fun j => by
    change (if j = i then v ⟨0, _⟩ + w ⟨0, _⟩ else (0 : Int)) =
      (if j = i then v ⟨0, _⟩ else 0) + (if j = i then w ⟨0, _⟩ else 0)
    by_cases h : j = i <;> simp [h]

private def zeroHom10 : AbHom (FinIntGrp 1) (FinIntGrp 0) where
  toFun _ i := Fin.elim0 i
  map_add _ _ := funext fun i => Fin.elim0 i

private def diagHom12 : AbHom (FinIntGrp 1) (FinIntGrp 2) where
  toFun v _ := v ⟨0, Nat.zero_lt_one⟩
  map_add _ _ := rfl

private def negHom11 : AbHom (FinIntGrp 1) (FinIntGrp 1) where
  toFun v i := -v i
  map_add _ _ := funext fun _ => Int.neg_add

private def swapHom22 : AbHom (FinIntGrp 2) (FinIntGrp 2) where
  toFun v i := if i.val = 0 then v ⟨1, by omega⟩ else v ⟨0, by omega⟩
  map_add v w := funext fun i => by
    change (if i.val = 0 then v ⟨1, _⟩ + w ⟨1, _⟩ else v ⟨0, _⟩ + w ⟨0, _⟩) =
      (if i.val = 0 then v ⟨1, _⟩ else v ⟨0, _⟩) + (if i.val = 0 then w ⟨1, _⟩ else w ⟨0, _⟩)
    by_cases h : i.val = 0 <;> simp [h]

private def proj2To1R : AbHom (FinIntGrp 2) (FinIntGrp 1) where
  toFun v _ := v ⟨1, by omega⟩
  map_add _ _ := rfl

private def subHom21 : AbHom (FinIntGrp 2) (FinIntGrp 1) where
  toFun v _ := -v ⟨0, by omega⟩ + v ⟨1, by omega⟩
  map_add v w := funext fun _ => by
    change -(v ⟨0, _⟩ + w ⟨0, _⟩) + (v ⟨1, _⟩ + w ⟨1, _⟩) =
      (-v ⟨0, _⟩ + v ⟨1, _⟩) + (-w ⟨0, _⟩ + w ⟨1, _⟩)
    omega

private def assocLHom : AbHom (FinIntGrp 2) (FinIntGrp 3) where
  toFun v i := if i.val < 2 then v ⟨0, by omega⟩ else v ⟨1, by omega⟩
  map_add v w := funext fun i => by
    change (if i.val < 2 then v ⟨0, _⟩ + w ⟨0, _⟩ else v ⟨1, _⟩ + w ⟨1, _⟩) =
      (if i.val < 2 then v ⟨0, _⟩ else v ⟨1, _⟩) + (if i.val < 2 then w ⟨0, _⟩ else w ⟨1, _⟩)
    by_cases h : i.val < 2 <;> simp [h]

private def assocRHom : AbHom (FinIntGrp 2) (FinIntGrp 3) where
  toFun v i := if i.val = 0 then v ⟨0, by omega⟩ else v ⟨1, by omega⟩
  map_add v w := funext fun i => by
    change (if i.val = 0 then v ⟨0, _⟩ + w ⟨0, _⟩ else v ⟨1, _⟩ + w ⟨1, _⟩) =
      (if i.val = 0 then v ⟨0, _⟩ else v ⟨1, _⟩) + (if i.val = 0 then w ⟨0, _⟩ else w ⟨1, _⟩)
    by_cases h : i.val = 0 <;> simp [h]

private def evalVecHom {n : Nat} (v : Fin n → Int) : AbHom (FinIntGrp 1) (FinIntGrp n) where
  toFun t i := v i * t ⟨0, Nat.zero_lt_one⟩
  map_add t₁ t₂ := funext fun i => Int.mul_add (v i) (t₁ ⟨0, _⟩) (t₂ ⟨0, _⟩)

private def pairVecHom {n : Nat} (v w : Fin n → Int) : AbHom (FinIntGrp 2) (FinIntGrp n) where
  toFun t i := v i * t ⟨0, by omega⟩ + w i * t ⟨1, by omega⟩
  map_add t₁ t₂ := funext fun i => by
    change v i * (t₁ ⟨0, _⟩ + t₂ ⟨0, _⟩) + w i * (t₁ ⟨1, _⟩ + t₂ ⟨1, _⟩) =
      (v i * t₁ ⟨0, _⟩ + w i * t₁ ⟨1, _⟩) + (v i * t₂ ⟨0, _⟩ + w i * t₂ ⟨1, _⟩)
    rw [Int.mul_add, Int.mul_add]
    omega

private def psigmaPair (X : PSigmaObj) (a b : X.val 1) : X.val 2 :=
  Classical.choose (X.preserves_prod 1 1 a b)

private theorem psigmaPair_inl (X : PSigmaObj) (a b : X.val 1) :
    X.map (finInl 1 1) (psigmaPair X a b) = a :=
  (Classical.choose_spec (X.preserves_prod 1 1 a b)).1.1

private theorem psigmaPair_inr (X : PSigmaObj) (a b : X.val 1) :
    X.map (finInr 1 1) (psigmaPair X a b) = b :=
  (Classical.choose_spec (X.preserves_prod 1 1 a b)).1.2

private theorem psigmaPair_uniq (X : PSigmaObj) {a b : X.val 1} {c : X.val 2}
    (hl : X.map (finInl 1 1) c = a) (hr : X.map (finInr 1 1) c = b) :
    c = psigmaPair X a b :=
  (Classical.choose_spec (X.preserves_prod 1 1 a b)).2 c ⟨hl, hr⟩

private def psigmaZero (X : PSigmaObj) : X.val 1 :=
  X.map zeroHom10 (Classical.choose X.preserves_terminal)

private theorem psigma_val0_eq (X : PSigmaObj) (x y : X.val 0) : x = y := by
  have hu := Classical.choose_spec X.preserves_terminal
  rw [hu x, hu y]

private def psigmaAdd (X : PSigmaObj) (a b : X.val 1) : X.val 1 :=
  X.map diagHom12 (psigmaPair X a b)

private def psigmaNeg (X : PSigmaObj) (a : X.val 1) : X.val 1 :=
  X.map negHom11 a

private theorem psigma_eq_of_coords (X : PSigmaObj) :
    ∀ (n : Nat) (x y : X.val n),
      (∀ i : Fin n, X.map (basisHom n i) x = X.map (basisHom n i) y) → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y _
    exact psigma_val0_eq X x y
  | succ k ih =>
    intro x y h
    have hx := (Classical.choose_spec (X.preserves_prod k 1 (X.map (finInl k 1) x) (X.map (finInr k 1) x))).2
    have hL : X.map (finInl k 1) x = X.map (finInl k 1) y := by
      apply ih
      intro i
      have hcomp : FreeAbFgCat.comp (finInl k 1) (basisHom k i) = basisHom (k + 1) ⟨i.val, by omega⟩ := by
        apply abHom_ext
        intro v
        funext j
        change (if hlt : j.val < k then (if (⟨j.val, hlt⟩ : Fin k) = i then v ⟨0, _⟩ else 0) else 0) =
          (if j = ⟨i.val, _⟩ then v ⟨0, _⟩ else 0)
        by_cases hlt : j.val < k
        · by_cases heq : j.val = i.val
          · have h1 : (⟨j.val, hlt⟩ : Fin k) = i := Fin.ext heq
            have h2 : j = ⟨i.val, by omega⟩ := Fin.ext heq
            simp [h2]
          · have h1 : (⟨j.val, hlt⟩ : Fin k) ≠ i := fun hc => heq (congrArg Fin.val hc)
            have h2 : j ≠ ⟨i.val, by omega⟩ := fun hc => heq (congrArg Fin.val hc)
            simp [hlt, h1, h2]
        · have h2 : j ≠ ⟨i.val, by omega⟩ := by
            intro hc
            have := congrArg Fin.val hc; dsimp only at this; have := i.isLt; omega
          simp [hlt, h2]
      erw [← X.map_comp, ← X.map_comp, hcomp]
      exact h ⟨i.val, by omega⟩
    have hR : X.map (finInr k 1) x = X.map (finInr k 1) y := by
      have hcomp : finInr k 1 = basisHom (k + 1) ⟨k, Nat.lt_succ_self k⟩ := by
        apply abHom_ext
        intro v
        funext j
        change (if hge : k ≤ j.val then v ⟨j.val - k, by omega⟩ else 0) =
          (if j = ⟨k, _⟩ then v ⟨0, _⟩ else 0)
        by_cases hge : k ≤ j.val
        · have hj : j.val = k := by omega
          have h1 : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
          have h2 : (⟨j.val - k, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          simp [h1]
        · have h1 : j ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro hc
            have := congrArg Fin.val hc; dsimp only at this; omega
          simp [hge, h1]
      rw [hcomp]
      exact h ⟨k, Nat.lt_succ_self k⟩
    have h1 := hx x ⟨rfl, rfl⟩
    have h2 := hx y ⟨hL.symm, hR.symm⟩
    rw [h1, h2]

private def psigmaTuple (X : PSigmaObj) : (n : Nat) → (Fin n → X.val 1) → X.val n
  | 0, _ => Classical.choose X.preserves_terminal
  | k + 1, f =>
    Classical.choose (X.preserves_prod k 1
      (psigmaTuple X k (fun i => f ⟨i.val, by omega⟩))
      (f ⟨k, Nat.lt_succ_self k⟩))

private theorem psigmaTuple_coord (X : PSigmaObj) :
    ∀ (n : Nat) (f : Fin n → X.val 1) (i : Fin n),
      X.map (basisHom n i) (psigmaTuple X n f) = f i := by
  intro n
  induction n with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro f i
    have hspec := (Classical.choose_spec (X.preserves_prod k 1
      (psigmaTuple X k (fun j => f ⟨j.val, by omega⟩))
      (f ⟨k, Nat.lt_succ_self k⟩))).1
    by_cases hlt : i.val < k
    · have hcomp : FreeAbFgCat.comp (finInl k 1) (basisHom k ⟨i.val, hlt⟩) = basisHom (k + 1) i := by
        apply abHom_ext
        intro v
        funext j
        change (if hj : j.val < k then (if (⟨j.val, hj⟩ : Fin k) = ⟨i.val, hlt⟩ then v ⟨0, _⟩ else 0) else 0) =
          (if j = i then v ⟨0, _⟩ else 0)
        by_cases hj : j.val < k
        · by_cases heq : j.val = i.val
          · have h1 : (⟨j.val, hj⟩ : Fin k) = ⟨i.val, hlt⟩ := Fin.ext heq
            have h2 : j = i := Fin.ext heq
            rw [dif_pos hj, if_pos h1, if_pos h2]
          · have h1 : (⟨j.val, hj⟩ : Fin k) ≠ ⟨i.val, hlt⟩ := fun hc => heq (Fin.mk.inj hc)
            have h2 : j ≠ i := fun hc => heq (congrArg Fin.val hc)
            simp [hj, h1, h2]
        · have h2 : j ≠ i := by intro hc; have := congrArg Fin.val hc; omega
          simp [hj, h2]
      erw [← hcomp, X.map_comp]
      change X.map (basisHom k ⟨i.val, hlt⟩) (X.map (finInl k 1) (psigmaTuple X (k + 1) f)) = f i
      erw [hspec.1, ih]
    · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      subst hik
      have hcomp : finInr k 1 = basisHom (k + 1) ⟨k, Nat.lt_succ_self k⟩ := by
        apply abHom_ext
        intro v
        funext j
        change (if hge : k ≤ j.val then v ⟨j.val - k, by omega⟩ else 0) =
          (if j = ⟨k, _⟩ then v ⟨0, _⟩ else 0)
        by_cases hge : k ≤ j.val
        · have hj : j.val = k := by omega
          have h1 : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
          have h2 : (⟨j.val - k, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          simp [h1]
        · have h1 : j ≠ ⟨k, Nat.lt_succ_self k⟩ := by intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
          simp [hge, h1]
      rw [← hcomp]
      exact hspec.2

private abbrev psigmaToAbGrp (X : PSigmaObj) : AbGrp where
  Carrier := X.val 1
  zero := psigmaZero X
  add := psigmaAdd X
  neg := psigmaNeg X
  add_assoc a b c := by
    let t : X.val 3 := Classical.choose (X.preserves_prod 2 1 (psigmaPair X a b) c)
    have ht := (Classical.choose_spec (X.preserves_prod 2 1 (psigmaPair X a b) c)).1
    have hL : X.map assocLHom t = psigmaPair X (psigmaAdd X a b) c := by
      apply psigmaPair_uniq
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp assocLHom (finInl 1 1) = FreeAbFgCat.comp (finInl 2 1) diagHom12 := by
          apply abHom_ext; intro v; funext i
          change (if i.val < 2 then (if h : (0 : Nat) < 1 then v ⟨0, h⟩ else 0) else 0) =
            (if h : i.val < 2 then v ⟨0, _⟩ else 0)
          by_cases h : i.val < 2 <;> simp [h]
        erw [hcomp, X.map_comp, ht.1]; rfl
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp assocLHom (finInr 1 1) = finInr 2 1 := by
          apply abHom_ext; intro v; funext i
          change (if i.val < 2 then 0 else (if h : 1 ≤ (1 : Nat) then v ⟨1 - 1, by omega⟩ else 0)) =
            (if h : 2 ≤ i.val then v ⟨i.val - 2, by omega⟩ else 0)
          by_cases h : i.val < 2
          · have h2 : ¬ (2 ≤ i.val) := by omega
            simp [h, h2]
          · have h2 : 2 ≤ i.val := by omega
            have hi : (⟨i.val - 2, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            simp [h, h2, hi]
        rw [hcomp, ht.2]
    have hR : X.map assocRHom t = psigmaPair X a (psigmaAdd X b c) := by
      apply psigmaPair_uniq
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp assocRHom (finInl 1 1) = FreeAbFgCat.comp (finInl 2 1) (finInl 1 1) := by
          apply abHom_ext; intro v; funext i
          change (if i.val = 0 then v ⟨0, _⟩ else 0) =
            (if h1 : i.val < 2 then (if h2 : i.val < 1 then v ⟨i.val, h2⟩ else 0) else 0)
          by_cases h0 : i.val = 0
          · have h1 : i.val < 2 := by omega
            have h2 : i.val < 1 := by omega
            have hi : (⟨i.val, h2⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext h0
            simp [h0]
          · by_cases h1 : i.val < 2
            · have h2 : ¬ (i.val < 1) := by omega
              simp [h0, h1, h2]
            · simp [h0, h1]
        erw [hcomp, X.map_comp, ht.1, psigmaPair_inl]
      · erw [← X.map_comp]
        let rPair : AbHom (FinIntGrp 2) (FinIntGrp 3) := {
          toFun := fun v i => if i.val = 0 then 0 else if i.val = 1 then v ⟨0, by omega⟩ else v ⟨1, by omega⟩
          map_add := fun v w => funext fun i => by
            change (if i.val = 0 then (0 : Int) else if i.val = 1 then v ⟨0, _⟩ + w ⟨0, _⟩ else v ⟨1, _⟩ + w ⟨1, _⟩) =
              (if i.val = 0 then 0 else if i.val = 1 then v ⟨0, _⟩ else v ⟨1, _⟩) +
              (if i.val = 0 then 0 else if i.val = 1 then w ⟨0, _⟩ else w ⟨1, _⟩)
            by_cases h0 : i.val = 0
            · simp [h0]
            · by_cases h1 : i.val = 1 <;> simp [h0, h1]
        }
        have hrp : X.map rPair t = psigmaPair X b c := by
          apply psigmaPair_uniq
          · erw [← X.map_comp]
            have hcomp : FreeAbFgCat.comp rPair (finInl 1 1) = FreeAbFgCat.comp (finInl 2 1) (finInr 1 1) := by
              apply abHom_ext; intro v; funext i
              change (if i.val = 0 then 0 else if i.val = 1 then v ⟨0, _⟩ else 0) =
                (if h1 : i.val < 2 then (if h2 : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) else 0)
              by_cases h0 : i.val = 0
              · have h1 : i.val < 2 := by omega
                have h2 : ¬ (1 ≤ i.val) := by omega
                simp [h0]
              · by_cases h1 : i.val = 1
                · have hlt : i.val < 2 := by omega
                  have hge : 1 ≤ i.val := by omega
                  have hi : (⟨i.val - 1, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
                  simp [h1]
                · have hlt : ¬ (i.val < 2) := by omega
                  simp [h0, h1, hlt]
            erw [hcomp, X.map_comp, ht.1, psigmaPair_inr]
          · erw [← X.map_comp]
            have hcomp : FreeAbFgCat.comp rPair (finInr 1 1) = finInr 2 1 := by
              apply abHom_ext; intro v; funext i
              change (if i.val = 0 then 0 else if i.val = 1 then 0 else v ⟨0, _⟩) =
                (if hge : 2 ≤ i.val then v ⟨i.val - 2, by omega⟩ else 0)
              by_cases h0 : i.val = 0
              · have hge : ¬ (2 ≤ i.val) := by omega
                simp [h0]
              · by_cases h1 : i.val = 1
                · have hge : ¬ (2 ≤ i.val) := by omega
                  simp [h1]
                · have hge : 2 ≤ i.val := by omega
                  have hi : (⟨i.val - 2, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
                  simp [h0, h1, hge, hi]
            rw [hcomp, ht.2]
        have hcomp : FreeAbFgCat.comp assocRHom (finInr 1 1) = FreeAbFgCat.comp rPair diagHom12 := by
          apply abHom_ext; intro v; funext i
          change (if i.val = 0 then 0 else v ⟨0, _⟩) =
            (if i.val = 0 then 0 else if i.val = 1 then v ⟨0, _⟩ else v ⟨0, _⟩)
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = 1 <;> simp [h0, h1]
        erw [hcomp, X.map_comp, hrp]; rfl
    change X.map diagHom12 (psigmaPair X (psigmaAdd X a b) c) =
           X.map diagHom12 (psigmaPair X a (psigmaAdd X b c))
    erw [← hL, ← hR, ← X.map_comp, ← X.map_comp]
    have hlr : FreeAbFgCat.comp assocLHom diagHom12 = FreeAbFgCat.comp assocRHom diagHom12 := by
      apply abHom_ext; intro v; funext i
      change (if i.val < 2 then v ⟨0, _⟩ else v ⟨0, _⟩) = (if i.val = 0 then v ⟨0, _⟩ else v ⟨0, _⟩)
      by_cases h1 : i.val < 2 <;> by_cases h2 : i.val = 0 <;> simp [h1, h2]
    rw [hlr]
  zero_add a := by
    have hp : X.map proj2To1R a = psigmaPair X (psigmaZero X) a := by
      apply psigmaPair_uniq
      · erw [← X.map_comp]
        have h0' : FreeAbFgCat.comp proj2To1R (finInl 1 1) =
            FreeAbFgCat.comp (AbHom.mk (fun _ _ => 0) (fun _ _ => rfl) : AbHom (FinIntGrp 0) (FinIntGrp 1)) zeroHom10 := by
          apply abHom_ext; intro v; funext i; rfl
        erw [h0', X.map_comp]
        exact congrArg (X.map zeroHom10) (psigma_val0_eq X _ _)
      · erw [← X.map_comp]
        have hid : FreeAbFgCat.comp proj2To1R (finInr 1 1) = FreeAbFgCat.id (1 : Nat) := by
          apply abHom_ext; intro v; funext i
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst hi; rfl
        rw [hid, X.map_id]
    change X.map diagHom12 (psigmaPair X (psigmaZero X) a) = a
    erw [← hp, ← X.map_comp]
    have hid : FreeAbFgCat.comp proj2To1R diagHom12 = FreeAbFgCat.id (1 : Nat) := by
      apply abHom_ext; intro v; funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi; rfl
    rw [hid, X.map_id]
  add_comm a b := by
    have hs : X.map swapHom22 (psigmaPair X a b) = psigmaPair X b a := by
      apply psigmaPair_uniq
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp swapHom22 (finInl 1 1) = finInr 1 1 := by
          apply abHom_ext; intro v; funext i
          change (if i.val = 0 then (if (1 : Nat) < 1 then (0 : Int) else 0) else (if (0 : Nat) < 1 then v ⟨0, _⟩ else 0)) =
            (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0)
          by_cases h0 : i.val = 0
          · simp [h0]
          · have h1 : 1 ≤ i.val := by omega
            have hi : (⟨i.val - 1, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
            rw [if_neg h0, dif_pos h1, hi]; rfl
        rw [hcomp, psigmaPair_inr]
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp swapHom22 (finInr 1 1) = finInl 1 1 := by
          apply abHom_ext; intro v; funext i
          change (if i.val = 0 then v ⟨0, _⟩ else 0) = (if h : i.val < 1 then v ⟨i.val, h⟩ else 0)
          by_cases h0 : i.val = 0
          · have h1 : i.val < 1 := by omega
            have hi : (⟨i.val, h1⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext h0
            simp [h0]
          · have h1 : ¬ (i.val < 1) := by omega
            simp [h0, h1]
        rw [hcomp, psigmaPair_inl]
    change X.map diagHom12 (psigmaPair X a b) = X.map diagHom12 (psigmaPair X b a)
    erw [← hs, ← X.map_comp]
    have hcomp : FreeAbFgCat.comp swapHom22 diagHom12 = diagHom12 := by
      apply abHom_ext; intro v; funext i
      change (if i.val = 0 then v ⟨0, _⟩ else v ⟨0, _⟩) = v ⟨0, _⟩
      by_cases h0 : i.val = 0 <;> simp [h0]
    rw [hcomp]
  add_left_neg a := by
    have hs : X.map subHom21 a = psigmaPair X (psigmaNeg X a) a := by
      apply psigmaPair_uniq
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp subHom21 (finInl 1 1) = negHom11 := by
          apply abHom_ext; intro v; funext i
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst hi
          change -v ⟨0, _⟩ + 0 = -v ⟨0, _⟩
          omega
        rw [hcomp]; rfl
      · erw [← X.map_comp]
        have hcomp : FreeAbFgCat.comp subHom21 (finInr 1 1) = FreeAbFgCat.id (1 : Nat) := by
          apply abHom_ext; intro v; funext i
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst hi
          change -(0 : Int) + v ⟨0, _⟩ = v ⟨0, _⟩
          omega
        rw [hcomp, X.map_id]
    change X.map diagHom12 (psigmaPair X (psigmaNeg X a) a) = psigmaZero X
    erw [← hs, ← X.map_comp]
    have hcomp : FreeAbFgCat.comp subHom21 diagHom12 =
        FreeAbFgCat.comp (AbHom.mk (fun _ _ => 0) (fun _ _ => rfl) : AbHom (FinIntGrp 0) (FinIntGrp 1)) zeroHom10 := by
      apply abHom_ext; intro v; funext i
      change -v ⟨0, _⟩ + v ⟨0, _⟩ = 0
      omega
    erw [hcomp, X.map_comp]
    exact congrArg (X.map zeroHom10) (psigma_val0_eq X _ _)

private abbrev abToPSigmaObj (A : AbGrp) : PSigmaObj where
  val n := AbHom (FinIntGrp n) A
  map f φ := AbHom.compAb φ f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  preserves_terminal :=
    ⟨{ toFun := fun _ => A.zero, map_add := fun _ _ => (A.zero_add A.zero).symm },
     fun φ => by
       apply abHom_ext
       intro v
       have hv : v = (FinIntGrp 0).zero := funext fun i => Fin.elim0 i
       rw [hv, abHom_map_zero]⟩
  preserves_prod m n a b := by
    let c : AbHom (FinIntGrp (m + n)) A := {
      toFun := fun v => A.add (a.toFun (fun i => v ⟨i.val, by omega⟩))
                              (b.toFun (fun j => v ⟨m + j.val, by omega⟩))
      map_add := fun v w => by
        change A.add (a.toFun (fun i => v ⟨i.val, _⟩ + w ⟨i.val, _⟩))
                     (b.toFun (fun j => v ⟨m + j.val, _⟩ + w ⟨m + j.val, _⟩)) =
          A.add (A.add (a.toFun (fun i => v ⟨i.val, _⟩)) (b.toFun (fun j => v ⟨m + j.val, _⟩)))
                (A.add (a.toFun (fun i => w ⟨i.val, _⟩)) (b.toFun (fun j => w ⟨m + j.val, _⟩)))
        erw [a.map_add, b.map_add]
        exact ab_add_add_add A _ _ _ _
    }
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · apply abHom_ext; intro v
      change A.add (a.toFun (fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0))
                   (b.toFun (fun j => if h : m + j.val < m then v ⟨m + j.val, h⟩ else 0)) = a.toFun v
      have h1 : (fun i : Fin m => if h : i.val < m then v ⟨i.val, h⟩ else 0) = v :=
        funext fun i => by simp [i.isLt]
      have h2 : (fun j : Fin n => if h : m + j.val < m then v ⟨m + j.val, h⟩ else 0) = (FinIntGrp n).zero :=
        funext fun j => by
          have : ¬ (m + j.val < m) := by omega
          simp [this]
          rfl
      rw [h1, h2, abHom_map_zero, ab_add_zero]
    · apply abHom_ext; intro v
      change A.add (a.toFun (fun i => if h : m ≤ i.val then v ⟨i.val - m, by omega⟩ else 0))
                   (b.toFun (fun j => if h : m ≤ m + j.val then v ⟨m + j.val - m, by omega⟩ else 0)) = b.toFun v
      have h1 : (fun i : Fin m => if h : m ≤ i.val then v ⟨i.val - m, by omega⟩ else 0) = (FinIntGrp m).zero :=
        funext fun i => by
          have : ¬ (m ≤ i.val) := by omega
          simp [this]
          rfl
      have h2 : (fun j : Fin n => if h : m ≤ m + j.val then v ⟨m + j.val - m, by omega⟩ else 0) = v :=
        funext fun j => by
          have hge : m ≤ m + j.val := by omega
          have hj : (⟨m + j.val - m, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          simp [hge]
      rw [h1, h2, abHom_map_zero, A.zero_add]
    · intro c' ⟨hl, hr⟩
      apply abHom_ext; intro v
      have hv : v = (FinIntGrp (m + n)).add
          ((finInl m n).toFun (fun i => v ⟨i.val, by omega⟩))
          ((finInr m n).toFun (fun j => v ⟨m + j.val, by omega⟩)) := by
        funext k
        change v k = (if h : k.val < m then v ⟨k.val, by omega⟩ else 0) +
                     (if h : m ≤ k.val then v ⟨m + (k.val - m), by omega⟩ else 0)
        by_cases h : k.val < m
        · have hge : ¬ (m ≤ k.val) := by omega
          simp [h, hge]
        · have hge : m ≤ k.val := by omega
          have hk : (⟨m + (k.val - m), by omega⟩ : Fin (m + n)) = k := Fin.ext (by dsimp only; omega)
          simp [h, hge]
      have hce := congrArg c'.toFun hv
      rw [hce, c'.map_add]
      have hl' := congrArg (fun f => f.toFun (fun i => v ⟨i.val, by omega⟩)) hl
      have hr' := congrArg (fun f => f.toFun (fun j => v ⟨m + j.val, by omega⟩)) hr
      erw [hl', hr']

private abbrev abToPSigmaFunctor : Functor AbCat PSigmaCat where
  obj := abToPSigmaObj
  map f := { app := fun _ φ => AbHom.compAb f φ, naturality := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev psigmaToAbFunctor : Functor PSigmaCat AbCat where
  obj := psigmaToAbGrp
  map {X Y} α := {
    toFun := α.app 1
    map_add := fun a b => by
      change α.app 1 (X.map diagHom12 (psigmaPair X a b)) =
             Y.map diagHom12 (psigmaPair Y (α.app 1 a) (α.app 1 b))
      rw [← α.naturality diagHom12]
      apply congrArg (Y.map diagHom12)
      apply psigmaPair_uniq
      · erw [α.naturality, psigmaPair_inl]
      · erw [α.naturality, psigmaPair_inr]
  }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem part3_animation_equiv : Nonempty (CatEquiv AbCat PSigmaCat) := by
  let unitHom : NatTrans (Functor.idCat AbCat) (psigmaToAbFunctor.compCat abToPSigmaFunctor) := {
    app := fun A => {
      toFun := fun a => {
        toFun := fun v => zsmul A (v ⟨0, Nat.zero_lt_one⟩) a
        map_add := fun v w => zsmul_add_left A (v ⟨0, Nat.zero_lt_one⟩) (w ⟨0, Nat.zero_lt_one⟩) a
      }
      map_add := fun a b => by
        apply abHom_ext; intro v
        let fa : AbHom (FinIntGrp 1) A :=
          { toFun := fun t => zsmul A (t ⟨0, Nat.zero_lt_one⟩) a
            map_add := fun t₁ t₂ => zsmul_add_left A (t₁ ⟨0, Nat.zero_lt_one⟩) (t₂ ⟨0, Nat.zero_lt_one⟩) a }
        let fb : AbHom (FinIntGrp 1) A :=
          { toFun := fun t => zsmul A (t ⟨0, Nat.zero_lt_one⟩) b
            map_add := fun t₁ t₂ => zsmul_add_left A (t₁ ⟨0, Nat.zero_lt_one⟩) (t₂ ⟨0, Nat.zero_lt_one⟩) b }
        have hv2 : diagHom12.toFun v = (FinIntGrp 2).add ((finInl 1 1).toFun v) ((finInr 1 1).toFun v) := by
          funext i
          change v ⟨0, _⟩ = (if h : i.val < 1 then v ⟨i.val, h⟩ else 0) +
                            (if h : 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0)
          by_cases h : i.val < 1
          · have h1 : ¬ (1 ≤ i.val) := by omega
            have hi : (⟨i.val, h⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            simp [h, h1, hi]
          · have h1 : 1 ≤ i.val := by omega
            have hi : (⟨i.val - 1, by omega⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
            simp [h, h1, hi]
        change zsmul A (v ⟨0, Nat.zero_lt_one⟩) (A.add a b) =
               (psigmaPair (abToPSigmaObj A) fa fb).toFun (diagHom12.toFun v)
        rw [hv2, (psigmaPair (abToPSigmaObj A) fa fb).map_add]
        have h1 : (psigmaPair (abToPSigmaObj A) fa fb).toFun ((finInl 1 1).toFun v) = fa.toFun v :=
          congrArg (fun f => f.toFun v) (psigmaPair_inl (abToPSigmaObj A) fa fb)
        have h2 : (psigmaPair (abToPSigmaObj A) fa fb).toFun ((finInr 1 1).toFun v) = fb.toFun v :=
          congrArg (fun f => f.toFun v) (psigmaPair_inr (abToPSigmaObj A) fa fb)
        rw [h1, h2]
        exact zsmul_add_right A (v ⟨0, Nat.zero_lt_one⟩) a b
    }
    naturality := fun {A B} f => by
      apply abHom_ext; intro a; apply abHom_ext; intro v
      exact abHom_map_zsmul f (v ⟨0, Nat.zero_lt_one⟩) a
  }
  let unitInv : NatTrans (psigmaToAbFunctor.compCat abToPSigmaFunctor) (Functor.idCat AbCat) := {
    app := fun A => {
      toFun := fun φ => φ.toFun (fun _ => 1)
      map_add := fun φ ψ => by
        have hv2 : diagHom12.toFun (fun _ => 1) =
            (FinIntGrp 2).add ((finInl 1 1).toFun (fun _ => 1)) ((finInr 1 1).toFun (fun _ => 1)) := by
          funext i
          change (1 : Int) = (if i.val < 1 then 1 else 0) + (if 1 ≤ i.val then 1 else 0)
          by_cases h : i.val < 1
          · have h1 : ¬ (1 ≤ i.val) := by omega
            simp [h, h1]
          · have h1 : 1 ≤ i.val := by omega
            simp [h, h1]
        change (psigmaPair (abToPSigmaObj A) φ ψ).toFun (diagHom12.toFun (fun _ => 1)) =
               A.add (φ.toFun (fun _ => 1)) (ψ.toFun (fun _ => 1))
        rw [hv2, (psigmaPair (abToPSigmaObj A) φ ψ).map_add]
        have h1 : (psigmaPair (abToPSigmaObj A) φ ψ).toFun ((finInl 1 1).toFun (fun _ => 1)) = φ.toFun (fun _ => 1) :=
          congrArg (fun f => f.toFun (fun _ => 1)) (psigmaPair_inl (abToPSigmaObj A) φ ψ)
        have h2 : (psigmaPair (abToPSigmaObj A) φ ψ).toFun ((finInr 1 1).toFun (fun _ => 1)) = ψ.toFun (fun _ => 1) :=
          congrArg (fun f => f.toFun (fun _ => 1)) (psigmaPair_inr (abToPSigmaObj A) φ ψ)
        rw [h1, h2]
    }
    naturality := fun _ => rfl
  }
  let unitIso : NatIso (Functor.idCat AbCat) (psigmaToAbFunctor.compCat abToPSigmaFunctor) := {
    hom := unitHom
    inv := unitInv
    hom_inv := fun A => by
      apply abHom_ext; intro φ; apply abHom_ext; intro v
      have h1 : ∀ k : Int, zsmul A k (φ.toFun (fun _ => 1)) = φ.toFun (fun _ => k) := by
        intro k
        rw [← abHom_map_zsmul φ k (fun _ => 1)]
        apply congrArg φ.toFun
        funext i
        have hnat : ∀ n : Nat, zsmulNat (FinIntGrp 1) (fun _ => 1) n ⟨0, Nat.zero_lt_one⟩ = Int.ofNat n := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            change zsmulNat (FinIntGrp 1) (fun _ => 1) n ⟨0, Nat.zero_lt_one⟩ + 1 = Int.ofNat (n + 1)
            rw [ih]; change (n : Int) + 1 = ((n + 1 : Nat) : Int); omega
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
        cases k with
        | ofNat n =>
          change zsmulNat (FinIntGrp 1) (fun _ => 1) n i = Int.ofNat n
          rw [hi]; exact hnat n
        | negSucc n =>
          change -(zsmulNat (FinIntGrp 1) (fun _ => 1) (n + 1) i) = Int.negSucc n
          rw [hi, hnat (n + 1), Int.negSucc_eq]; rfl
      have hv : v = fun _ => v ⟨0, Nat.zero_lt_one⟩ := funext fun i => by
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi]
      change zsmul A (v ⟨0, Nat.zero_lt_one⟩) (φ.toFun (fun _ => 1)) = φ.toFun v
      rw [h1 (v ⟨0, Nat.zero_lt_one⟩), ← hv]
    inv_hom := fun A => by
      apply abHom_ext; intro a
      exact zsmul_one A a
  }
  let counitHom : NatTrans (abToPSigmaFunctor.compCat psigmaToAbFunctor) (Functor.idCat PSigmaCat) := {
    app := fun X => {
      app := fun n φ => psigmaTuple X n (fun i => φ.toFun (stdBasis n i))
      naturality := fun {m n} f φ => by
        apply psigma_eq_of_coords X m
        intro i
        erw [psigmaTuple_coord]
        erw [← X.map_comp]
        -- Show X.map (f ∘ basisHom m i) (psigmaTuple X n (fun j => φ (stdBasis n j))) = φ (f (stdBasis m i))
        have hlin : ∀ (v : Fin n → Int),
            X.map (evalVecHom v) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j))) = φ.toFun v := by
          intro v
          -- Prove by induction on coordinate prefix using pairVecHom
          have hadd : ∀ (v₁ v₂ : Fin n → Int),
              X.map (evalVecHom ((FinIntGrp n).add v₁ v₂)) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j))) =
              psigmaAdd X (X.map (evalVecHom v₁) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j))))
                          (X.map (evalVecHom v₂) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j)))) := by
            intro v₁ v₂
            have hp : X.map (pairVecHom v₁ v₂) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j))) =
                psigmaPair X (X.map (evalVecHom v₁) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j))))
                             (X.map (evalVecHom v₂) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j)))) := by
              apply psigmaPair_uniq
              · erw [← X.map_comp]
                have hc : FreeAbFgCat.comp (pairVecHom v₁ v₂) (finInl 1 1) = evalVecHom v₁ := by
                  apply abHom_ext; intro t; funext j
                  change v₁ j * t ⟨0, _⟩ + v₂ j * 0 = v₁ j * t ⟨0, _⟩
                  omega
                rw [hc]
              · erw [← X.map_comp]
                have hc : FreeAbFgCat.comp (pairVecHom v₁ v₂) (finInr 1 1) = evalVecHom v₂ := by
                  apply abHom_ext; intro t; funext j
                  change v₁ j * 0 + v₂ j * t ⟨0, _⟩ = v₂ j * t ⟨0, _⟩
                  omega
                rw [hc]
            change _ = X.map diagHom12 (psigmaPair X _ _)
            erw [← hp, ← X.map_comp]
            have hc : FreeAbFgCat.comp (pairVecHom v₁ v₂) diagHom12 = evalVecHom ((FinIntGrp n).add v₁ v₂) := by
              apply abHom_ext; intro t; funext j
              change v₁ j * t ⟨0, _⟩ + v₂ j * t ⟨0, _⟩ = (v₁ j + v₂ j) * t ⟨0, _⟩
              rw [Int.add_mul]
            rw [hc]
          let ψ : AbHom (FinIntGrp n) (psigmaToAbGrp X) := {
            toFun := fun w => X.map (evalVecHom w) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j)))
            map_add := hadd
          }
          have hbasis : ∀ j : Fin n, ψ.toFun (stdBasis n j) = φ.toFun (stdBasis n j) := by
            intro j
            have hc : evalVecHom (stdBasis n j) = basisHom n j := by
              apply abHom_ext; intro t; funext k
              change (if k = j then 1 else 0) * t ⟨0, _⟩ = if k = j then t ⟨0, _⟩ else 0
              by_cases h : k = j <;> simp [h]
            change X.map (evalVecHom (stdBasis n j)) _ = _
            erw [hc, psigmaTuple_coord]
          have hsmul : ∀ (k : Int) (j : Fin n),
              ψ.toFun (fun r => if r = j then k else 0) = φ.toFun (fun r => if r = j then k else 0) := by
            intro k j
            have hnat : ∀ m : Nat,
                ψ.toFun (fun r => if r = j then Int.ofNat m else 0) =
                φ.toFun (fun r => if r = j then Int.ofNat m else 0) := by
              intro m
              induction m with
              | zero =>
                have hz : (fun r : Fin n => if r = j then Int.ofNat 0 else 0) = (FinIntGrp n).zero :=
                  funext fun r => by change (if r = j then (0 : Int) else 0) = 0; by_cases h : r = j <;> simp [h]
                erw [hz, abHom_map_zero, abHom_map_zero]
              | succ m ih =>
                have hsp : (fun r : Fin n => if r = j then Int.ofNat (m + 1) else 0) =
                    (FinIntGrp n).add (fun r => if r = j then Int.ofNat m else 0) (stdBasis n j) := by
                  funext r
                  change (if r = j then Int.ofNat (m + 1) else 0) =
                    (if r = j then Int.ofNat m else 0) + (if r = j then 1 else 0)
                  by_cases h : r = j <;> simp [h]
                erw [hsp, ψ.map_add, φ.map_add, ih, hbasis j]
            cases k with
            | ofNat m => exact hnat m
            | negSucc m =>
              have hneg : (fun r : Fin n => if r = j then Int.negSucc m else 0) =
                  (FinIntGrp n).neg (fun r => if r = j then Int.ofNat (m + 1) else 0) := by
                funext r
                change (if r = j then Int.negSucc m else 0) = -(if r = j then Int.ofNat (m + 1) else 0)
                by_cases h : r = j
                · simp [h]; rw [Int.negSucc_eq]
                · simp [h]
              erw [hneg, abHom_map_neg, abHom_map_neg, hnat (m + 1)]
          -- Decompose v as a sum of its n coordinates by induction on prefix length
          have hpref : ∀ (r : Nat) (hr : r ≤ n),
              ψ.toFun (fun j => if j.val < r then v j else 0) =
              φ.toFun (fun j => if j.val < r then v j else 0) := by
            intro r
            induction r with
            | zero =>
              intro _
              have hz : (fun j : Fin n => if j.val < 0 then v j else 0) = (FinIntGrp n).zero :=
                funext fun j => by change (if j.val < 0 then v j else 0) = 0; simp
              erw [hz, abHom_map_zero, abHom_map_zero]
            | succ r ih =>
              intro hr
              have hsp : (fun j : Fin n => if j.val < r + 1 then v j else 0) =
                  (FinIntGrp n).add (fun j => if j.val < r then v j else 0)
                                    (fun j => if j = ⟨r, by omega⟩ then v ⟨r, by omega⟩ else 0) := by
                funext j
                change (if j.val < r + 1 then v j else 0) =
                  (if j.val < r then v j else 0) + (if j = ⟨r, by omega⟩ then v ⟨r, by omega⟩ else 0)
                by_cases h1 : j.val < r
                · have h2 : j.val < r + 1 := by omega
                  have h3 : j ≠ ⟨r, by omega⟩ := by intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
                  simp [h1, h2, h3]
                · by_cases h2 : j.val = r
                  · have h4 : j = ⟨r, by omega⟩ := Fin.ext h2
                    simp [h4]
                  · have h3 : ¬ (j.val < r + 1) := by omega
                    have h4 : j ≠ ⟨r, by omega⟩ := by intro hc; exact h2 (congrArg Fin.val hc)
                    simp [h1, h3, h4]
              erw [hsp, ψ.map_add, φ.map_add, ih (by omega), hsmul]
          have hfull : (fun j : Fin n => if j.val < n then v j else 0) = v :=
            funext fun j => by simp [j.isLt]
          have hres := hpref n (Nat.le_refl n)
          rw [hfull] at hres
          exact hres
        have hcomp : FreeAbFgCat.comp f (basisHom m i) = evalVecHom (f.toFun (stdBasis m i)) := by
          apply abHom_ext; intro t
          have hsmul : ∀ (k : Int),
              f.toFun (fun r => if r = i then k else 0) =
              fun j => f.toFun (stdBasis m i) j * k := by
            intro k
            have hnat : ∀ p : Nat,
                f.toFun (fun r => if r = i then Int.ofNat p else 0) =
                fun j => f.toFun (stdBasis m i) j * Int.ofNat p := by
              intro p
              induction p with
              | zero =>
                have hz : (fun r : Fin m => if r = i then Int.ofNat 0 else 0) = (FinIntGrp m).zero :=
                  funext fun r => by change (if r = i then (0 : Int) else 0) = 0; by_cases h : r = i <;> simp [h]
                erw [hz, abHom_map_zero]
                funext j; change 0 = _ * 0; omega
              | succ p ih =>
                have hsp : (fun r : Fin m => if r = i then Int.ofNat (p + 1) else 0) =
                    (FinIntGrp m).add (fun r => if r = i then Int.ofNat p else 0) (stdBasis m i) := by
                  funext r
                  change (if r = i then Int.ofNat (p + 1) else 0) =
                    (if r = i then Int.ofNat p else 0) + (if r = i then 1 else 0)
                  by_cases h : r = i <;> simp [h]
                erw [hsp, f.map_add, ih]
                funext j
                change f.toFun (stdBasis m i) j * Int.ofNat p + f.toFun (stdBasis m i) j =
                       f.toFun (stdBasis m i) j * Int.ofNat (p + 1)
                have : Int.ofNat (p + 1) = Int.ofNat p + 1 := by
                  change ((p + 1 : Nat) : Int) = (p : Int) + 1; omega
                rw [this, Int.mul_add, Int.mul_one]
            cases k with
            | ofNat p => exact hnat p
            | negSucc p =>
              have hneg : (fun r : Fin m => if r = i then Int.negSucc p else 0) =
                  (FinIntGrp m).neg (fun r => if r = i then Int.ofNat (p + 1) else 0) := by
                funext r
                change (if r = i then Int.negSucc p else 0) = -(if r = i then Int.ofNat (p + 1) else 0)
                by_cases h : r = i
                · simp [h]; rw [Int.negSucc_eq]
                · simp [h]
              erw [hneg, abHom_map_neg, hnat (p + 1)]
              funext j
              change -(f.toFun (stdBasis m i) j * Int.ofNat (p + 1)) =
                     f.toFun (stdBasis m i) j * Int.negSucc p
              rw [Int.negSucc_eq, Int.mul_neg]; rfl
          exact hsmul (t ⟨0, Nat.zero_lt_one⟩)
        erw [hcomp, hlin]
        rfl
    }
    naturality := fun {X Y} α => by
      cases α with | mk app nat =>
      change PSigmaHom.mk _ _ = PSigmaHom.mk _ _
      congr 1
      funext n φ
      apply psigma_eq_of_coords Y n
      intro i
      change Y.map (basisHom n i) (app n (psigmaTuple X n (fun j => φ.toFun (stdBasis n j)))) =
        Y.map (basisHom n i) (psigmaTuple Y n (fun j => app 1 (φ.toFun (stdBasis n j))))
      erw [nat, psigmaTuple_coord, psigmaTuple_coord]
  }
  let counitInv : NatTrans (Functor.idCat PSigmaCat) (abToPSigmaFunctor.compCat psigmaToAbFunctor) := {
    app := fun X => {
      app := fun n x => {
        toFun := fun v => X.map (evalVecHom v) x
        map_add := fun v w => by
          have hp : X.map (pairVecHom v w) x = psigmaPair X (X.map (evalVecHom v) x) (X.map (evalVecHom w) x) := by
            apply psigmaPair_uniq
            · erw [← X.map_comp]
              have hc : FreeAbFgCat.comp (pairVecHom v w) (finInl 1 1) = evalVecHom v := by
                apply abHom_ext; intro t; funext j
                change v j * t ⟨0, _⟩ + w j * 0 = v j * t ⟨0, _⟩; omega
              rw [hc]
            · erw [← X.map_comp]
              have hc : FreeAbFgCat.comp (pairVecHom v w) (finInr 1 1) = evalVecHom w := by
                apply abHom_ext; intro t; funext j
                change v j * 0 + w j * t ⟨0, _⟩ = w j * t ⟨0, _⟩; omega
              rw [hc]
          change _ = X.map diagHom12 (psigmaPair X _ _)
          erw [← hp, ← X.map_comp]
          have hc : FreeAbFgCat.comp (pairVecHom v w) diagHom12 = evalVecHom ((FinIntGrp n).add v w) := by
            apply abHom_ext; intro t; funext j
            change v j * t ⟨0, _⟩ + w j * t ⟨0, _⟩ = (v j + w j) * t ⟨0, _⟩
            rw [Int.add_mul]
          rw [hc]
      }
      naturality := fun {m n} f x => by
        apply abHom_ext; intro v
        change X.map (evalVecHom (f.toFun v)) x = X.map (evalVecHom v) (X.map f x)
        have hcomp : FreeAbFgCat.comp f (evalVecHom v) = evalVecHom (f.toFun v) := by
          apply abHom_ext; intro t
          have hnat : ∀ p : Nat,
              f.toFun (fun r => v r * Int.ofNat p) = fun j => f.toFun v j * Int.ofNat p := by
            intro p
            induction p with
            | zero =>
              have hz : (fun r : Fin m => v r * Int.ofNat 0) = (FinIntGrp m).zero := funext fun r => by
                change v r * 0 = 0; omega
              erw [hz, abHom_map_zero]; funext _; change 0 = _ * 0; omega
            | succ p ih =>
              have hp1 : Int.ofNat (p + 1) = Int.ofNat p + 1 := by
                change ((p + 1 : Nat) : Int) = (p : Int) + 1; omega
              have hsp : (fun r : Fin m => v r * Int.ofNat (p + 1)) =
                  (FinIntGrp m).add (fun r => v r * Int.ofNat p) v := by
                funext r
                change v r * Int.ofNat (p + 1) = v r * Int.ofNat p + v r
                rw [hp1, Int.mul_add, Int.mul_one]
              erw [hsp, f.map_add, ih]
              funext j
              change f.toFun v j * Int.ofNat p + f.toFun v j = f.toFun v j * Int.ofNat (p + 1)
              rw [hp1, Int.mul_add, Int.mul_one]
          change f.toFun (fun r => v r * t ⟨0, Nat.zero_lt_one⟩) = fun j => f.toFun v j * t ⟨0, Nat.zero_lt_one⟩
          cases t ⟨0, Nat.zero_lt_one⟩ with
          | ofNat p => exact hnat p
          | negSucc p =>
            have hneg : (fun r : Fin m => v r * Int.negSucc p) =
                (FinIntGrp m).neg (fun r => v r * Int.ofNat (p + 1)) := by
              funext r
              change v r * Int.negSucc p = -(v r * Int.ofNat (p + 1))
              rw [Int.negSucc_eq, Int.mul_neg]; rfl
            erw [hneg, abHom_map_neg, hnat (p + 1)]
            funext j
            change -(f.toFun v j * Int.ofNat (p + 1)) = f.toFun v j * Int.negSucc p
            rw [Int.negSucc_eq, Int.mul_neg]; rfl
        rw [← hcomp]; exact X.map_comp f (evalVecHom v) x
    }
    naturality := fun {X Y} α => by
      cases α with | mk app nat =>
      change PSigmaHom.mk _ _ = PSigmaHom.mk _ _
      congr 1
      funext n x
      apply abHom_ext; intro v
      exact (nat (evalVecHom v) x).symm
  }
  let counitIso : NatIso (abToPSigmaFunctor.compCat psigmaToAbFunctor) (Functor.idCat PSigmaCat) := {
    hom := counitHom
    inv := counitInv
    hom_inv := fun X => by
      change PSigmaHom.mk _ _ = PSigmaHom.mk _ _
      congr 1
      funext n x
      apply psigma_eq_of_coords X n
      intro i
      erw [psigmaTuple_coord]
      have hc : evalVecHom (stdBasis n i) = basisHom n i := by
        apply abHom_ext; intro t; funext j
        change (if j = i then 1 else 0) * t ⟨0, _⟩ = if j = i then t ⟨0, _⟩ else 0
        by_cases h : j = i <;> simp [h]
      exact congrArg (fun g => X.map g x) hc
    inv_hom := fun X => by
      change PSigmaHom.mk _ _ = PSigmaHom.mk _ _
      congr 1
      funext n φ
      apply abHom_ext; intro v
      -- Both sides are AbHom (FinIntGrp n) (psigmaToAbGrp X) agreeing on stdBasis n i
      have hagree : ∀ (i : Fin n),
          X.map (evalVecHom (stdBasis n i)) (psigmaTuple X n (fun j => φ.toFun (stdBasis n j))) =
          φ.toFun (stdBasis n i) := by
        intro i
        have hc : evalVecHom (stdBasis n i) = basisHom n i := by
          apply abHom_ext; intro t; funext j
          change (if j = i then 1 else 0) * t ⟨0, _⟩ = if j = i then t ⟨0, _⟩ else 0
          by_cases h : j = i <;> simp [h]
        erw [hc, psigmaTuple_coord]
      let ψ : AbHom (FinIntGrp n) (psigmaToAbGrp X) :=
        (counitInv.app X).app n (psigmaTuple X n (fun j => φ.toFun (stdBasis n j)))
      have hsmul : ∀ (k : Int) (j : Fin n),
          ψ.toFun (fun r => if r = j then k else 0) = φ.toFun (fun r => if r = j then k else 0) := by
        intro k j
        have hnat : ∀ m : Nat,
            ψ.toFun (fun r => if r = j then Int.ofNat m else 0) =
            φ.toFun (fun r => if r = j then Int.ofNat m else 0) := by
          intro m
          induction m with
          | zero =>
            have hz : (fun r : Fin n => if r = j then Int.ofNat 0 else 0) = (FinIntGrp n).zero :=
              funext fun r => by change (if r = j then (0 : Int) else 0) = 0; by_cases h : r = j <;> simp [h]
            erw [hz, abHom_map_zero, abHom_map_zero]
          | succ m ih =>
            have hsp : (fun r : Fin n => if r = j then Int.ofNat (m + 1) else 0) =
                (FinIntGrp n).add (fun r => if r = j then Int.ofNat m else 0) (stdBasis n j) := by
              funext r
              change (if r = j then Int.ofNat (m + 1) else 0) =
                (if r = j then Int.ofNat m else 0) + (if r = j then 1 else 0)
              by_cases h : r = j <;> simp [h]
            erw [hsp, ψ.map_add, φ.map_add, ih]
            exact congrArg ((psigmaToAbGrp X).add _) (hagree j)
        cases k with
        | ofNat m => exact hnat m
        | negSucc m =>
          have hneg : (fun r : Fin n => if r = j then Int.negSucc m else 0) =
              (FinIntGrp n).neg (fun r => if r = j then Int.ofNat (m + 1) else 0) := by
            funext r
            change (if r = j then Int.negSucc m else 0) = -(if r = j then Int.ofNat (m + 1) else 0)
            by_cases h : r = j
            · simp [h]; rw [Int.negSucc_eq]
            · simp [h]
          erw [hneg, abHom_map_neg, abHom_map_neg, hnat (m + 1)]
      have hpref : ∀ (r : Nat) (hr : r ≤ n),
          ψ.toFun (fun j => if j.val < r then v j else 0) =
          φ.toFun (fun j => if j.val < r then v j else 0) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hz : (fun j : Fin n => if j.val < 0 then v j else 0) = (FinIntGrp n).zero :=
            funext fun j => by change (if j.val < 0 then v j else 0) = 0; simp
          erw [hz, abHom_map_zero, abHom_map_zero]
        | succ r ih =>
          intro hr
          have hsp : (fun j : Fin n => if j.val < r + 1 then v j else 0) =
              (FinIntGrp n).add (fun j => if j.val < r then v j else 0)
                                (fun j => if j = ⟨r, by omega⟩ then v ⟨r, by omega⟩ else 0) := by
            funext j
            change (if j.val < r + 1 then v j else 0) =
              (if j.val < r then v j else 0) + (if j = ⟨r, by omega⟩ then v ⟨r, by omega⟩ else 0)
            by_cases h1 : j.val < r
            · have h2 : j.val < r + 1 := by omega
              have h3 : j ≠ ⟨r, by omega⟩ := by intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
              simp [h1, h2, h3]
            · by_cases h2 : j.val = r
              · have h4 : j = ⟨r, by omega⟩ := Fin.ext h2
                simp [h4]
              · have h3 : ¬ (j.val < r + 1) := by omega
                have h4 : j ≠ ⟨r, by omega⟩ := by intro hc; exact h2 (congrArg Fin.val hc)
                simp [h1, h3, h4]
          erw [hsp, ψ.map_add, φ.map_add, ih (by omega), hsmul]
      have hfull : (fun j : Fin n => if j.val < n then v j else 0) = v :=
        funext fun j => by simp [j.isLt]
      have hres := hpref n (Nat.le_refl n)
      rw [hfull] at hres
      exact hres
  }
  exact ⟨{ toFun := abToPSigmaFunctor, invFun := psigmaToAbFunctor,
           unitIso := unitIso, counitIso := counitIso }⟩

/-! ## Section 4: Free Abelian Groups, Homology Functors, Functorial Free Resolution, and Part 4 -/

private noncomputable def freeOf {S : Type} (s : S) : FinSuppInt S :=
  ⟨fun t => @ite _ (t = s) (Classical.propDecidable _) 1 0,
   ⟨[s], fun t ht => by
     by_cases h : t = s
     · subst h; exact List.Mem.head []
     · exfalso; apply ht; simp [h]⟩⟩

private noncomputable def dedupList {S : Type} : List S → List S
  | [] => []
  | a :: l =>
    let l' := dedupList l
    @ite _ (a ∈ l') (Classical.propDecidable _) l' (a :: l')

private theorem mem_dedupList {S : Type} (l : List S) (x : S) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a l ih =>
    dsimp [dedupList]
    by_cases h : a ∈ dedupList l
    · rw [if_pos h]
      constructor
      · intro hx; exact List.Mem.tail a (ih.mp hx)
      · intro hx
        cases hx with
        | head => exact h
        | tail _ hxl => exact ih.mpr hxl
    · rw [if_neg h]
      constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head l
        | tail _ hxl => exact List.Mem.tail a (ih.mp hxl)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hxl => exact List.Mem.tail a (ih.mpr hxl)

private theorem nodup_dedupList {S : Type} (l : List S) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    dsimp [dedupList]
    by_cases h : a ∈ dedupList l
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact List.Pairwise.cons (fun b hb heq => h (heq ▸ hb)) ih

private noncomputable def listSum (A : AbGrp) : List A.Carrier → A.Carrier
  | [] => A.zero
  | a :: l => A.add a (listSum A l)

private theorem listSum_map_zero {S : Type} (A : AbGrp) (g : S → A.Carrier)
    (l : List S) (h : ∀ s ∈ l, g s = A.zero) :
    listSum A (l.map g) = A.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    dsimp [List.map, listSum]
    rw [h a (List.Mem.head l), A.zero_add]
    exact ih (fun s hs => h s (List.Mem.tail a hs))

private theorem listSum_map_add {S : Type} (A : AbGrp) (g₁ g₂ : S → A.Carrier) (l : List S) :
    listSum A (l.map (fun s => A.add (g₁ s) (g₂ s))) =
    A.add (listSum A (l.map g₁)) (listSum A (l.map g₂)) := by
  induction l with
  | nil => exact (A.zero_add A.zero).symm
  | cons a l ih =>
    dsimp [List.map, listSum]
    rw [ih, A.add_assoc, ← A.add_assoc (g₂ a), A.add_comm (g₂ a) (listSum A (l.map g₁)),
        A.add_assoc (listSum A (l.map g₁)), ← A.add_assoc]

private theorem listSum_erase_mem {S : Type} (A : AbGrp) (g : S → A.Carrier)
    (l : List S) (a : S) (ha : a ∈ l) (hnd : l.Nodup) :
    ∃ l' : List S, l'.Nodup ∧ (∀ x, x ∈ l' ↔ x ∈ l ∧ x ≠ a) ∧
      listSum A (l.map g) = A.add (g a) (listSum A (l'.map g)) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    cases hnd with | cons hnb hndl =>
    cases ha with
    | head =>
      refine ⟨l, hndl, fun x => ?_, rfl⟩
      constructor
      · intro hx
        exact ⟨List.Mem.tail a hx, fun heq => hnb x hx heq.symm⟩
      · intro ⟨hx, hne⟩
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ hxl => exact hxl
    | tail _ hal =>
      rcases ih hal hndl with ⟨l', hndl', hmem', hsum'⟩
      have hba : b ≠ a := fun heq => hnb a hal heq
      have hnb' : ∀ x ∈ l', b ≠ x := fun x hx => hnb x (hmem' x |>.mp hx).1
      refine ⟨b :: l', List.Pairwise.cons hnb' hndl', fun x => ?_, ?_⟩
      · constructor
        · intro hx
          cases hx with
          | head => exact ⟨List.Mem.head l, hba⟩
          | tail _ hxl' =>
            have ⟨hxl, hne⟩ := (hmem' x).mp hxl'
            exact ⟨List.Mem.tail b hxl, hne⟩
        · intro ⟨hx, hne⟩
          cases hx with
          | head => exact List.Mem.head l'
          | tail _ hxl => exact List.Mem.tail b ((hmem' x).mpr ⟨hxl, hne⟩)
      · dsimp [List.map, listSum]
        rw [hsum', ← A.add_assoc, A.add_comm (g b) (g a), A.add_assoc]

private theorem listSum_nodup_eq' {S : Type} (A : AbGrp) (g : S → A.Carrier)
    (l₁ l₂ : List S) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (h1 : ∀ s, g s ≠ A.zero → s ∈ l₁) (h2 : ∀ s, g s ≠ A.zero → s ∈ l₂) :
    listSum A (l₁.map g) = listSum A (l₂.map g) := by
  induction l₁ generalizing l₂ g with
  | nil =>
    symm
    apply listSum_map_zero
    intro s _
    by_cases h0 : g s = A.zero
    · exact h0
    · exfalso; have := h1 s h0; cases this
  | cons a l₁ ih =>
    cases hnd₁ with | cons hna hndl₁ =>
    by_cases h0 : g a = A.zero
    · dsimp [List.map, listSum]
      rw [h0, A.zero_add]
      apply ih g l₂ hndl₁ hnd₂
      · intro s hs
        cases h1 s hs with
        | head => exact False.elim (hs h0)
        | tail _ h => exact h
      · exact h2
    · have ha₂ : a ∈ l₂ := h2 a h0
      rcases listSum_erase_mem A g l₂ a ha₂ hnd₂ with ⟨l₂', hndl₂', hmem₂', hsum₂⟩
      dsimp [List.map, listSum]
      rw [hsum₂]
      apply congrArg (A.add (g a))
      let g' : S → A.Carrier := fun s => @ite _ (s = a) (Classical.propDecidable _) A.zero (g s)
      have hl₁eq : l₁.map g = l₁.map g' := by
        apply List.map_congr_left
        intro s hs
        have hne : s ≠ a := fun heq => hna s hs heq.symm
        simp [g', hne]
      have hl₂eq : l₂'.map g = l₂'.map g' := by
        apply List.map_congr_left
        intro s hs
        have hne : s ≠ a := ((hmem₂' s).mp hs).2
        simp [g', hne]
      rw [hl₁eq, hl₂eq]
      apply ih g' l₂' hndl₁ hndl₂'
      · intro s hs
        by_cases hsa : s = a
        · exfalso; apply hs; simp [g', hsa]
        · have hgs : g s ≠ A.zero := by intro hc; apply hs; simp [g', hsa, hc]
          cases h1 s hgs with
          | head => exact False.elim (hsa rfl)
          | tail _ h => exact h
      · intro s hs
        by_cases hsa : s = a
        · exfalso; apply hs; simp [g', hsa]
        · have hgs : g s ≠ A.zero := by intro hc; apply hs; simp [g', hsa, hc]
          exact (hmem₂' s).mpr ⟨h2 s hgs, hsa⟩

private noncomputable def freeLiftFun {S : Type} {A : AbGrp} (φ : S → A.Carrier)
    (f : FinSuppInt S) : A.Carrier :=
  listSum A ((dedupList (Classical.choose f.property)).map (fun s => zsmul A (f.val s) (φ s)))

private theorem freeLiftFun_eq_of_list {S : Type} {A : AbGrp} (φ : S → A.Carrier)
    (f : FinSuppInt S) (l : List S) (hl : ∀ s, f.val s ≠ 0 → s ∈ l) :
    freeLiftFun φ f = listSum A ((dedupList l).map (fun s => zsmul A (f.val s) (φ s))) := by
  apply listSum_nodup_eq' A (fun s => zsmul A (f.val s) (φ s))
    (dedupList (Classical.choose f.property)) (dedupList l)
    (nodup_dedupList _) (nodup_dedupList _)
  · intro s hs
    apply (mem_dedupList _ s).mpr
    apply Classical.choose_spec f.property s
    intro h0; apply hs; rw [h0]; rfl
  · intro s hs
    apply (mem_dedupList _ s).mpr
    apply hl s
    intro h0; apply hs; rw [h0]; rfl

private noncomputable def freeLift {S : Type} {A : AbGrp} (φ : S → A.Carrier) :
    AbHom (FreeAbGrp S) A where
  toFun := freeLiftFun φ
  map_add f g := by
    rcases f.property with ⟨lf, hlf⟩
    rcases g.property with ⟨lg, hlg⟩
    let l := lf ++ lg
    have hf : ∀ s, f.val s ≠ 0 → s ∈ l := fun s hs => List.mem_append_left lg (hlf s hs)
    have hg : ∀ s, g.val s ≠ 0 → s ∈ l := fun s hs => List.mem_append_right lf (hlg s hs)
    have hfg : ∀ s, ((FreeAbGrp S).add f g).val s ≠ 0 → s ∈ l := by
      intro s hs
      by_cases h0 : f.val s = 0
      · apply hg s; intro h1; apply hs; change f.val s + g.val s = 0; rw [h0, h1]; rfl
      · exact hf s h0
    rw [freeLiftFun_eq_of_list φ ((FreeAbGrp S).add f g) l hfg,
        freeLiftFun_eq_of_list φ f l hf,
        freeLiftFun_eq_of_list φ g l hg,
        ← listSum_map_add]
    apply congrArg (listSum A)
    apply List.map_congr_left
    intro s _
    exact zsmul_add_left A (f.val s) (g.val s) (φ s)

private theorem freeLift_of {S : Type} {A : AbGrp} (φ : S → A.Carrier) (s : S) :
    (freeLift φ).toFun (freeOf s) = φ s := by
  change freeLiftFun φ (freeOf s) = φ s
  rw [freeLiftFun_eq_of_list φ (freeOf s) [s] (fun t ht => by
    by_cases h : t = s
    · subst h; exact List.Mem.head []
    · exfalso; apply ht; simp [freeOf, h])]
  simp [dedupList, listSum, freeOf, zsmul_one, ab_add_zero]

private theorem freeAb_ext {S : Type} {A : AbGrp} {f g : AbHom (FreeAbGrp S) A}
    (h : ∀ s : S, f.toFun (freeOf s) = g.toFun (freeOf s)) : f = g := by
  apply abHom_ext
  intro x
  have hx : x = (freeLift freeOf).toFun x := by
    rcases x.property with ⟨l, hl⟩
    symm
    change freeLiftFun (A := FreeAbGrp S) freeOf x = x
    rw [freeLiftFun_eq_of_list (A := FreeAbGrp S) freeOf x l hl]
    apply Subtype.ext
    funext s
    have hsum : ∀ (m : List S), m.Nodup →
        (listSum (FreeAbGrp S) (m.map (fun t => zsmul (FreeAbGrp S) (x.val t) (freeOf t)))).val s =
        @ite _ (s ∈ m) (Classical.propDecidable _) (x.val s) 0 := by
      intro m hnd
      induction m with
      | nil => simp [listSum, FreeAbGrp]
      | cons a m ih =>
        cases hnd with | cons hna hndm =>
        dsimp [listSum]
        change (zsmul (FreeAbGrp S) (x.val a) (freeOf a)).val s +
          (listSum (FreeAbGrp S) (m.map (fun t => zsmul (FreeAbGrp S) (x.val t) (freeOf t)))).val s = _
        rw [ih hndm]
        have hzs : ∀ (k : Int),
            (zsmul (FreeAbGrp S) k (freeOf a)).val s =
            @ite _ (s = a) (Classical.propDecidable _) k 0 := by
          intro k
          have hnat : ∀ p : Nat,
              (zsmulNat (FreeAbGrp S) (freeOf a) p).val s =
              @ite _ (s = a) (Classical.propDecidable _) (Int.ofNat p) 0 := by
            intro p
            induction p with
            | zero =>
              change (0 : Int) = @ite _ (s = a) (Classical.propDecidable _) 0 0
              by_cases hsa : s = a <;> simp [hsa]
            | succ p ihp =>
              change (zsmulNat (FreeAbGrp S) (freeOf a) p).val s +
                     (freeOf a).val s = @ite _ (s = a) (Classical.propDecidable _) (Int.ofNat (p + 1)) 0
              rw [ihp]
              by_cases hsa : s = a <;> simp [hsa, freeOf]
          cases k with
          | ofNat p => exact hnat p
          | negSucc p =>
            change -(zsmulNat (FreeAbGrp S) (freeOf a) (p + 1)).val s =
              @ite _ (s = a) (Classical.propDecidable _) (Int.negSucc p) 0
            rw [hnat (p + 1)]
            by_cases hsa : s = a
            · simp [hsa]; rw [Int.negSucc_eq]
            · simp [hsa]
        rw [hzs (x.val a)]
        by_cases hsa : s = a
        · subst hsa
          have hnm : s ∉ m := fun hm => hna s hm rfl
          simp [hnm]
        · have hmem : (s ∈ a :: m) ↔ (s ∈ m) := by
            constructor
            · intro hm; cases hm with | head => exact False.elim (hsa rfl) | tail _ h => exact h
            · intro hm; exact List.Mem.tail a hm
          by_cases hsm : s ∈ m
          · have h1 : s ∈ a :: m := hmem.mpr hsm
            simp [hsa, hsm, h1]
          · have h1 : s ∉ a :: m := fun hc => hsm (hmem.mp hc)
            simp [hsa, hsm, h1]
    rw [hsum (dedupList l) (nodup_dedupList l)]
    by_cases hsm : s ∈ dedupList l
    · rw [if_pos hsm]
    · rw [if_neg hsm]
      by_cases h0 : x.val s = 0
      · exact h0.symm
      · exfalso; exact hsm ((mem_dedupList l s).mpr (hl s h0))
  have hmap : ∀ (φ : AbHom (FreeAbGrp S) A) (l : List S),
      φ.toFun (listSum (FreeAbGrp S) (l.map (fun t => zsmul (FreeAbGrp S) (x.val t) (freeOf t)))) =
      listSum A (l.map (fun t => zsmul A (x.val t) (φ.toFun (freeOf t)))) := by
    intro φ l
    induction l with
    | nil => exact abHom_map_zero φ
    | cons a l ih =>
      dsimp [List.map, listSum]
      erw [φ.map_add, abHom_map_zsmul, ih]
  have hf := congrArg f.toFun hx
  have hg := congrArg g.toFun hx
  rw [hf, hg]
  change f.toFun (freeLiftFun freeOf x) = g.toFun (freeLiftFun freeOf x)
  dsimp [freeLiftFun]
  rw [hmap f, hmap g]
  apply congrArg (listSum A)
  apply List.map_congr_left
  intro s _
  rw [h s]

private noncomputable def freeMap {S T : Type} (f : S → T) :
    AbHom (FreeAbGrp S) (FreeAbGrp T) :=
  freeLift (fun s => freeOf (f s))

private theorem freeMap_of {S T : Type} (f : S → T) (s : S) :
    (freeMap f).toFun (freeOf s) = freeOf (f s) :=
  freeLift_of _ s

/-! ### Quotient Abelian Groups for `H_0`, `H_0(C / 2)`, `H_1(C / 2)` -/

private theorem h0Rel_add (C : ChainComplex) {x₁ x₂ y₁ y₂ : (C.deg 0).Carrier}
    (h₁ : H0Rel C x₁ y₁) (h₂ : H0Rel C x₂ y₂) :
    H0Rel C ((C.deg 0).add x₁ x₂) ((C.deg 0).add y₁ y₂) := by
  rcases h₁ with ⟨z₁, hz₁⟩
  rcases h₂ with ⟨z₂, hz₂⟩
  refine ⟨(C.deg 1).add z₁ z₂, ?_⟩
  rw [ab_sub_add_sub, hz₁, hz₂, (C.d 0).map_add]

private theorem h0Rel_neg (C : ChainComplex) {x y : (C.deg 0).Carrier}
    (h : H0Rel C x y) : H0Rel C ((C.deg 0).neg x) ((C.deg 0).neg y) := by
  rcases h with ⟨z, hz⟩
  refine ⟨(C.deg 1).neg z, ?_⟩
  rw [abHom_map_neg, ← hz, ab_neg_add, ab_neg_neg]

private abbrev H0Grp (C : ChainComplex) : AbGrp where
  Carrier := Quot (H0Rel C)
  zero := Quot.mk _ (C.deg 0).zero
  add := fun a b =>
    Quot.lift (fun x =>
      Quot.lift (fun y => Quot.mk (H0Rel C) ((C.deg 0).add x y))
        (fun y₁ y₂ hy => Quot.sound (h0Rel_add C ⟨(C.deg 1).zero, by rw [ab_sub_self, abHom_map_zero]⟩ hy)) b)
      (fun x₁ x₂ hx => by
        induction b using Quot.ind with | _ y =>
        exact Quot.sound (h0Rel_add C hx ⟨(C.deg 1).zero, by rw [ab_sub_self, abHom_map_zero]⟩)) a
  neg := Quot.lift (fun x => Quot.mk (H0Rel C) ((C.deg 0).neg x))
    (fun _ _ h => Quot.sound (h0Rel_neg C h))
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_assoc x y z)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((C.deg 0).zero_add x)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_comm x y)
  add_left_neg a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_left_neg x)

private theorem h0Rel_equiv (C : ChainComplex) :
    (∀ x, H0Rel C x x) ∧
    (∀ x y, H0Rel C x y → H0Rel C y x) ∧
    (∀ x y z, H0Rel C x y → H0Rel C y z → H0Rel C x z) := by
  refine ⟨fun x => ⟨(C.deg 1).zero, by rw [ab_sub_self, abHom_map_zero]⟩,
          fun x y ⟨z, hz⟩ => ⟨(C.deg 1).neg z, by rw [abHom_map_neg, ← hz, ab_neg_add, ab_neg_neg, (C.deg 0).add_comm]⟩,
          fun x y z ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ⟨(C.deg 1).add w₁ w₂, by rw [ab_sub_trans (C.deg 0) x y z, hw₁, hw₂, (C.d 0).map_add]⟩⟩

private theorem h0Rel_of_quot_eq (C : ChainComplex) {x y : (C.deg 0).Carrier}
    (h : Quot.mk (H0Rel C) x = Quot.mk (H0Rel C) y) : H0Rel C x y := by
  have ⟨hrefl, hsymm, htrans⟩ := h0Rel_equiv C
  exact quot_rel_of_eq hrefl hsymm htrans h

private def H0Map {C D : ChainComplex} (φ : ChainMap C D) : AbHom (H0Grp C) (H0Grp D) where
  toFun := Quot.lift (fun x => Quot.mk (H0Rel D) ((φ.f 0).toFun x))
    (fun x y ⟨z, hz⟩ => by
      apply Quot.sound
      refine ⟨(φ.f 1).toFun z, ?_⟩
      rw [← abHom_map_sub, hz, ← φ.comm 0])
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) ((φ.f 0).map_add x y)

private abbrev H0Functor : Functor KAbCat AbCat where
  obj C := H0Grp C.toComplex
  map {C D} := Quot.lift (fun φ => H0Map φ) (fun φ ψ ⟨h, h0, _⟩ => by
    apply abHom_ext
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    exact ⟨(h 0).toFun x, h0 x⟩)
  map_id _ := by
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ _ => rfl
  map_comp g f := by
    induction g using Quot.ind with | _ _ =>
    induction f using Quot.ind with | _ _ =>
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ _ => rfl

/-! ### `F_1(C_•) = H_0(C_• / 2 C_•)` -/

private theorem h0Mod2Rel_add (C : ChainComplex) {x₁ x₂ y₁ y₂ : (C.deg 0).Carrier}
    (h₁ : H0Mod2Rel C x₁ y₁) (h₂ : H0Mod2Rel C x₂ y₂) :
    H0Mod2Rel C ((C.deg 0).add x₁ x₂) ((C.deg 0).add y₁ y₂) := by
  rcases h₁ with ⟨w₁, z₁, h₁⟩
  rcases h₂ with ⟨w₂, z₂, h₂⟩
  refine ⟨(C.deg 1).add w₁ w₂, (C.deg 0).add z₁ z₂, ?_⟩
  rw [ab_sub_add_sub, h₁, h₂, (C.d 0).map_add]
  rw [ab_add_add_add (C.deg 0), ab_add_add_add (C.deg 0) z₁ z₁ z₂ z₂]

private theorem h0Mod2Rel_neg (C : ChainComplex) {x y : (C.deg 0).Carrier}
    (h : H0Mod2Rel C x y) : H0Mod2Rel C ((C.deg 0).neg x) ((C.deg 0).neg y) := by
  rcases h with ⟨w, z, h⟩
  refine ⟨(C.deg 1).neg w, (C.deg 0).neg z, ?_⟩
  rw [abHom_map_neg, ← ab_neg_add (C.deg 0) z z, ← ab_neg_add (C.deg 0) ((C.d 0).toFun w), ← h, ab_neg_add, ab_neg_neg]

private abbrev H0Mod2Grp (C : ChainComplex) : AbGrp where
  Carrier := Quot (H0Mod2Rel C)
  zero := Quot.mk _ (C.deg 0).zero
  add := fun a b =>
    Quot.lift (fun x =>
      Quot.lift (fun y => Quot.mk (H0Mod2Rel C) ((C.deg 0).add x y))
        (fun _ _ hy => Quot.sound (h0Mod2Rel_add C
          ⟨(C.deg 1).zero, (C.deg 0).zero, by rw [ab_sub_self, abHom_map_zero, (C.deg 0).zero_add, (C.deg 0).zero_add]⟩ hy)) b)
      (fun _ _ hx => by
        induction b using Quot.ind with | _ _ =>
        exact Quot.sound (h0Mod2Rel_add C hx
          ⟨(C.deg 1).zero, (C.deg 0).zero, by rw [ab_sub_self, abHom_map_zero, (C.deg 0).zero_add, (C.deg 0).zero_add]⟩)) a
  neg := Quot.lift (fun x => Quot.mk (H0Mod2Rel C) ((C.deg 0).neg x))
    (fun _ _ h => Quot.sound (h0Mod2Rel_neg C h))
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_assoc x y z)
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((C.deg 0).zero_add x)
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_comm x y)
  add_left_neg a := by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_left_neg x)

private def F1Map {C D : ChainComplex} (φ : ChainMap C D) : AbHom (H0Mod2Grp C) (H0Mod2Grp D) where
  toFun := Quot.lift (fun x => Quot.mk (H0Mod2Rel D) ((φ.f 0).toFun x))
    (fun x y ⟨w, z, h⟩ => by
      apply Quot.sound
      refine ⟨(φ.f 1).toFun w, (φ.f 0).toFun z, ?_⟩
      rw [← abHom_map_sub, h, (φ.f 0).map_add, (φ.f 0).map_add, ← φ.comm 0])
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) ((φ.f 0).map_add x y)

private abbrev F1Functor : Functor KAbCat AbCat where
  obj C := H0Mod2Grp C.toComplex
  map {C D} := Quot.lift (fun φ => F1Map φ) (fun φ ψ ⟨h, h0, _⟩ => by
    apply abHom_ext
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    refine ⟨(h 0).toFun x, (D.toComplex.deg 0).zero, ?_⟩
    rw [(D.toComplex.deg 0).zero_add, ab_add_zero]
    exact h0 x)
  map_id _ := by
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ _ => rfl
  map_comp g f := by
    induction g using Quot.ind with | _ _ =>
    induction f using Quot.ind with | _ _ =>
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ _ => rfl

/-! ### `F_2(C_•) = H_1(C_• / 2 C_•)` -/

private def h1CycleZero (C : ChainComplex) : H1Mod2Cycle C :=
  ⟨(C.deg 1).zero, ⟨(C.deg 0).zero, by rw [abHom_map_zero, (C.deg 0).zero_add]⟩⟩

private def h1CycleAdd (C : ChainComplex) (x y : H1Mod2Cycle C) : H1Mod2Cycle C :=
  ⟨(C.deg 1).add x.val y.val, by
    rcases x.property with ⟨zx, hzx⟩
    rcases y.property with ⟨zy, hzy⟩
    refine ⟨(C.deg 0).add zx zy, ?_⟩
    rw [(C.d 0).map_add, hzx, hzy]
    exact ab_add_add_add (C.deg 0) zx zx zy zy⟩

private def h1CycleNeg (C : ChainComplex) (x : H1Mod2Cycle C) : H1Mod2Cycle C :=
  ⟨(C.deg 1).neg x.val, by
    rcases x.property with ⟨zx, hzx⟩
    refine ⟨(C.deg 0).neg zx, ?_⟩
    rw [abHom_map_neg, hzx, ab_neg_add]⟩

private theorem h1Mod2Rel_add (C : ChainComplex) {x₁ x₂ y₁ y₂ : H1Mod2Cycle C}
    (h₁ : H1Mod2Rel C x₁ y₁) (h₂ : H1Mod2Rel C x₂ y₂) :
    H1Mod2Rel C (h1CycleAdd C x₁ x₂) (h1CycleAdd C y₁ y₂) := by
  rcases h₁ with ⟨w₁, z₁, h₁⟩
  rcases h₂ with ⟨w₂, z₂, h₂⟩
  refine ⟨(C.deg 2).add w₁ w₂, (C.deg 1).add z₁ z₂, ?_⟩
  change (C.deg 1).add ((C.deg 1).add x₁.val x₂.val) ((C.deg 1).neg ((C.deg 1).add y₁.val y₂.val)) = _
  rw [ab_sub_add_sub, h₁, h₂, (C.d 1).map_add]
  rw [ab_add_add_add (C.deg 1), ab_add_add_add (C.deg 1) z₁ z₁ z₂ z₂]

private theorem h1Mod2Rel_neg (C : ChainComplex) {x y : H1Mod2Cycle C}
    (h : H1Mod2Rel C x y) : H1Mod2Rel C (h1CycleNeg C x) (h1CycleNeg C y) := by
  rcases h with ⟨w, z, h⟩
  refine ⟨(C.deg 2).neg w, (C.deg 1).neg z, ?_⟩
  change (C.deg 1).add ((C.deg 1).neg x.val) ((C.deg 1).neg ((C.deg 1).neg y.val)) = _
  rw [abHom_map_neg, ← ab_neg_add (C.deg 1) z z, ← ab_neg_add (C.deg 1) ((C.d 1).toFun w), ← h, ab_neg_add, ab_neg_neg]

private abbrev H1Mod2Grp (C : ChainComplex) : AbGrp where
  Carrier := Quot (H1Mod2Rel C)
  zero := Quot.mk _ (h1CycleZero C)
  add := fun a b =>
    Quot.lift (fun x =>
      Quot.lift (fun y => Quot.mk (H1Mod2Rel C) (h1CycleAdd C x y))
        (fun _ _ hy => Quot.sound (h1Mod2Rel_add C
          ⟨(C.deg 2).zero, (C.deg 1).zero, by rw [ab_sub_self, abHom_map_zero, (C.deg 1).zero_add, (C.deg 1).zero_add]⟩ hy)) b)
      (fun _ _ hx => by
        induction b using Quot.ind with | _ _ =>
        exact Quot.sound (h1Mod2Rel_add C hx
          ⟨(C.deg 2).zero, (C.deg 1).zero, by rw [ab_sub_self, abHom_map_zero, (C.deg 1).zero_add, (C.deg 1).zero_add]⟩)) a
  neg := Quot.lift (fun x => Quot.mk (H1Mod2Rel C) (h1CycleNeg C x))
    (fun _ _ h => Quot.sound (h1Mod2Rel_neg C h))
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply congrArg (Quot.mk _); apply Subtype.ext; exact (C.deg 1).add_assoc x.val y.val z.val
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _); apply Subtype.ext; exact (C.deg 1).zero_add x.val
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply congrArg (Quot.mk _); apply Subtype.ext; exact (C.deg 1).add_comm x.val y.val
  add_left_neg a := by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _); apply Subtype.ext; exact (C.deg 1).add_left_neg x.val

private theorem h1Mod2Rel_equiv (C : ChainComplex) :
    (∀ x, H1Mod2Rel C x x) ∧
    (∀ x y, H1Mod2Rel C x y → H1Mod2Rel C y x) ∧
    (∀ x y z, H1Mod2Rel C x y → H1Mod2Rel C y z → H1Mod2Rel C x z) := by
  refine ⟨fun x => ⟨(C.deg 2).zero, (C.deg 1).zero, by rw [ab_sub_self, abHom_map_zero, (C.deg 1).zero_add, (C.deg 1).zero_add]⟩,
          fun x y ⟨w, z, h⟩ => ⟨(C.deg 2).neg w, (C.deg 1).neg z, by
            rw [abHom_map_neg, ← ab_neg_add, ← ab_neg_add, ← h, ab_neg_add, ab_neg_neg, (C.deg 1).add_comm]⟩,
          fun x y z ⟨w₁, z₁, h₁⟩ ⟨w₂, z₂, h₂⟩ => ⟨(C.deg 2).add w₁ w₂, (C.deg 1).add z₁ z₂, by
            rw [ab_sub_trans (C.deg 1) x.val y.val z.val, h₁, h₂, (C.d 1).map_add]
            rw [ab_add_add_add (C.deg 1), ab_add_add_add (C.deg 1) z₁ z₁ z₂ z₂]⟩⟩

private theorem h1Mod2Rel_of_quot_eq (C : ChainComplex) {x y : H1Mod2Cycle C}
    (h : Quot.mk (H1Mod2Rel C) x = Quot.mk (H1Mod2Rel C) y) : H1Mod2Rel C x y := by
  have ⟨hrefl, hsymm, htrans⟩ := h1Mod2Rel_equiv C
  exact quot_rel_of_eq hrefl hsymm htrans h

private def F2Map {C D : ChainComplex} (φ : ChainMap C D) : AbHom (H1Mod2Grp C) (H1Mod2Grp D) where
  toFun := Quot.lift
    (fun x => Quot.mk (H1Mod2Rel D) ⟨(φ.f 1).toFun x.val, by
      rcases x.property with ⟨z, hz⟩
      refine ⟨(φ.f 0).toFun z, ?_⟩
      rw [φ.comm 0, hz, (φ.f 0).map_add]⟩)
    (fun x y ⟨w, z, h⟩ => by
      apply Quot.sound
      refine ⟨(φ.f 2).toFun w, (φ.f 1).toFun z, ?_⟩
      change (D.deg 1).add ((φ.f 1).toFun x.val) ((D.deg 1).neg ((φ.f 1).toFun y.val)) = _
      rw [← abHom_map_sub, h, (φ.f 1).map_add, (φ.f 1).map_add, ← φ.comm 1])
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply congrArg (Quot.mk _); apply Subtype.ext; exact (φ.f 1).map_add x.val y.val

private abbrev F2Functor : Functor KAbCat AbCat where
  obj C := H1Mod2Grp C.toComplex
  map {C D} := Quot.lift (fun φ => F2Map φ) (fun φ ψ ⟨h, _, hs⟩ => by
    apply abHom_ext
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    rcases x.property with ⟨z, hz⟩
    refine ⟨(h 1).toFun x.val, (h 0).toFun z, ?_⟩
    change (D.toComplex.deg 1).add ((φ.f 1).toFun x.val) ((D.toComplex.deg 1).neg ((ψ.f 1).toFun x.val)) =
      (D.toComplex.deg 1).add ((D.toComplex.d 1).toFun ((h 1).toFun x.val))
        ((D.toComplex.deg 1).add ((h 0).toFun z) ((h 0).toFun z))
    rw [hs 0 x.val, hz, (h 0).map_add])
  map_id _ := by
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _); apply Subtype.ext; rfl
  map_comp g f := by
    induction g using Quot.ind with | _ _ =>
    induction f using Quot.ind with | _ _ =>
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ _ =>
    apply congrArg (Quot.mk _); apply Subtype.ext; rfl

/-! ### Functorial Free Resolution `P_• : Ab -> K_ab` and Adjunction `P_• ⊣ H_0` -/

private structure FreeResStep where
  Gen : Type
  Prev : AbGrp
  diff : AbHom (FreeAbGrp Gen) Prev

private noncomputable def freeResStep (M : AbGrp) : Nat → FreeResStep
  | 0 => { Gen := M.Carrier, Prev := M, diff := freeLift id }
  | n + 1 =>
    let st := freeResStep M n
    { Gen := { x : FinSuppInt st.Gen // st.diff.toFun x = st.Prev.zero }
      Prev := FreeAbGrp st.Gen
      diff := freeLift Subtype.val }

private noncomputable def freeResComplex (M : AbGrp) : AcyclicComplex where
  toComplex := {
    deg := fun n => FreeAbGrp (freeResStep M n).Gen
    d := fun n => (freeResStep M (n + 1)).diff
    d_sq := fun n x => by
      have h0 : AbHom.compAb (freeResStep M (n + 1)).diff (freeResStep M (n + 2)).diff =
          AbHom.mk (fun _ => (FreeAbGrp (freeResStep M n).Gen).zero)
            (fun _ _ => ((FreeAbGrp (freeResStep M n).Gen).zero_add _).symm) := by
        apply freeAb_ext
        intro y
        change (freeResStep M (n + 1)).diff.toFun ((freeResStep M (n + 2)).diff.toFun (freeOf y)) = _
        erw [freeLift_of]
        exact y.property
      exact congrArg (fun f => f.toFun x) h0
  }
  acyclic := fun n x hx => by
    refine ⟨freeOf ⟨x, hx⟩, ?_⟩
    exact freeLift_of Subtype.val ⟨x, hx⟩

private structure FreeResMapRec (M N : AbGrp) (n : Nat) where
  gen : (freeResStep M n).Gen → (freeResStep N n).Gen
  prevMap : AbHom (freeResStep M n).Prev (freeResStep N n).Prev
  comm : ∀ x, (freeResStep N n).diff.toFun ((freeMap gen).toFun x) =
              prevMap.toFun ((freeResStep M n).diff.toFun x)

private def freeResMapRec {M N : AbGrp} (f : AbHom M N) : (n : Nat) → FreeResMapRec M N n
  | 0 =>
    { gen := f.toFun
      prevMap := f
      comm := fun x => by
        have hcomm : AbHom.compAb (freeResStep N 0).diff (freeMap f.toFun) =
            AbHom.compAb f (freeResStep M 0).diff := by
          apply freeAb_ext; intro m
          change (freeLift id).toFun ((freeMap f.toFun).toFun (freeOf m)) =
                 f.toFun ((freeLift id).toFun (freeOf m))
          rw [freeMap_of, freeLift_of, freeLift_of]; rfl
        exact congrArg (fun g => g.toFun x) hcomm }
  | n + 1 =>
    let prev := freeResMapRec f n
    let g : (freeResStep M (n + 1)).Gen → (freeResStep N (n + 1)).Gen :=
      fun ⟨x, hx⟩ => ⟨(freeMap prev.gen).toFun x, by rw [prev.comm x, hx, abHom_map_zero]⟩
    { gen := g
      prevMap := freeMap prev.gen
      comm := fun x => by
        have hcomm : AbHom.compAb (freeResStep N (n + 1)).diff (freeMap g) =
            AbHom.compAb (freeMap prev.gen) (freeResStep M (n + 1)).diff := by
          apply freeAb_ext; intro y
          change (freeResStep N (n + 1)).diff.toFun ((freeMap g).toFun (freeOf y)) =
                 (freeMap prev.gen).toFun ((freeResStep M (n + 1)).diff.toFun (freeOf y))
          erw [freeMap_of, freeLift_of, freeLift_of]; rfl
        exact congrArg (fun h => h.toFun x) hcomm }

private def freeResMapGen {M N : AbGrp} (f : AbHom M N) (n : Nat) :
    (freeResStep M n).Gen → (freeResStep N n).Gen :=
  (freeResMapRec f n).gen

private def freeResChainMap {M N : AbGrp} (f : AbHom M N) :
    ChainMap (freeResComplex M).toComplex (freeResComplex N).toComplex where
  f n := freeMap (freeResMapGen f n)
  comm n x := (freeResMapRec f (n + 1)).comm x

private noncomputable abbrev PResFunctor : Functor AbCat KAbCat where
  obj := freeResComplex
  map f := Quot.mk _ (freeResChainMap f)
  map_id M := by
    have hid : ∀ n (x : (freeResStep M n).Gen), freeResMapGen (AbHom.idAb M) n x = x := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro ⟨x, hx⟩
        apply Subtype.ext
        have hfm : freeMap (freeResMapGen (AbHom.idAb M) k) = AbHom.idAb (FreeAbGrp (freeResStep M k).Gen) := by
          apply freeAb_ext; intro s; rw [freeMap_of, ih s]; rfl
        exact congrArg (fun g => g.toFun x) hfm
    have hch : freeResChainMap (AbHom.idAb M) = ChainMap.idCh (freeResComplex M).toComplex := by
      cases h : freeResChainMap (AbHom.idAb M) with | mk fs hcs =>
      have hfeq : fs = fun n => AbHom.idAb ((freeResComplex M).toComplex.deg n) := by
        funext n
        have : fs n = freeMap (freeResMapGen (AbHom.idAb M) n) := by
          have := congrArg (fun t => t.f n) h; exact this.symm
        rw [this]
        apply freeAb_ext; intro s; rw [freeMap_of, hid n s]; rfl
      subst hfeq; rfl
    erw [hch]; rfl
  map_comp {M N P} g f := by
    have hcomp : ∀ n (x : (freeResStep M n).Gen),
        freeResMapGen (AbHom.compAb g f) n x = freeResMapGen g n (freeResMapGen f n x) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro ⟨x, hx⟩
        apply Subtype.ext
        have hfm : freeMap (freeResMapGen (AbHom.compAb g f) k) =
            AbHom.compAb (freeMap (freeResMapGen g k)) (freeMap (freeResMapGen f k)) := by
          apply freeAb_ext; intro s
          rw [freeMap_of]; change _ = (freeMap (freeResMapGen g k)).toFun ((freeMap (freeResMapGen f k)).toFun (freeOf s))
          rw [freeMap_of, freeMap_of, ih s]
        exact congrArg (fun h => h.toFun x) hfm
    have hch : freeResChainMap (AbHom.compAb g f) =
        ChainMap.compCh (freeResChainMap g) (freeResChainMap f) := by
      cases h : freeResChainMap (AbHom.compAb g f) with | mk fs hcs =>
      have hfeq : fs = fun n => AbHom.compAb ((freeResChainMap g).f n) ((freeResChainMap f).f n) := by
        funext n
        have : fs n = freeMap (freeResMapGen (AbHom.compAb g f) n) := by
          have := congrArg (fun t => t.f n) h; exact this.symm
        rw [this]
        apply freeAb_ext; intro s
        rw [freeMap_of]; change _ = (freeMap (freeResMapGen g n)).toFun ((freeMap (freeResMapGen f n)).toFun (freeOf s))
        rw [freeMap_of, freeMap_of, hcomp n s]
      subst hfeq; rfl
    erw [hch]; rfl

/-! ### Comparison Theorem for `P_•(M) → C` -/

private def LiftBundle (M : AbGrp) (C : AcyclicComplex) (g : AbHom M (H0Grp C.toComplex)) :
    (n : Nat) → Σ (T : Type), (T → AbHom ((freeResComplex M).toComplex.deg n) (C.toComplex.deg n))
  | 0 => ⟨{ φ : AbHom ((freeResComplex M).toComplex.deg 0) (C.toComplex.deg 0) //
            ∀ x, Quot.mk (H0Rel C.toComplex) (φ.toFun x) = g.toFun ((freeResStep M 0).diff.toFun x) },
          Subtype.val⟩
  | k + 1 =>
    let b := LiftBundle M C g k
    ⟨Σ (prev : b.1),
       { φ : AbHom ((freeResComplex M).toComplex.deg (k + 1)) (C.toComplex.deg (k + 1)) //
         ∀ x, (C.toComplex.d k).toFun (φ.toFun x) =
              (b.2 prev).toFun (((freeResComplex M).toComplex.d k).toFun x) },
     fun p => p.2.1⟩

private def liftChainMapData (M : AbGrp) (C : AcyclicComplex)
    (g : AbHom M (H0Grp C.toComplex)) : (n : Nat) → (LiftBundle M C g n).1
  | 0 =>
    let lift0 : M.Carrier → (C.toComplex.deg 0).Carrier :=
      fun m => Classical.choose (Quot.exists_rep (g.toFun m))
    ⟨freeLift lift0, fun x => by
      have hhom : AbHom.compAb
          (AbHom.mk (Quot.mk (H0Rel C.toComplex)) (fun _ _ => rfl) : AbHom (C.toComplex.deg 0) (H0Grp C.toComplex))
          (freeLift lift0) =
          AbHom.compAb g (freeResStep M 0).diff := by
        apply freeAb_ext; intro m
        change Quot.mk (H0Rel C.toComplex) ((freeLift lift0).toFun (freeOf m)) =
          g.toFun ((freeLift id).toFun (freeOf m))
        rw [freeLift_of, freeLift_of]
        exact Classical.choose_spec (Quot.exists_rep (g.toFun m))
      exact congrArg (fun h => h.toFun x) hhom⟩
  | 1 =>
    let prev := liftChainMapData M C g 0
    let lift1 : (freeResStep M 1).Gen → (C.toComplex.deg 1).Carrier := fun y =>
      Classical.choose (h0Rel_of_quot_eq C.toComplex (by
        change Quot.mk (H0Rel C.toComplex) (prev.1.toFun y.val) = Quot.mk (H0Rel C.toComplex) (C.toComplex.deg 0).zero
        rw [prev.2 y.val, y.property]
        exact abHom_map_zero g))
    ⟨prev, ⟨freeLift lift1, fun x => by
      have hhom : AbHom.compAb (C.toComplex.d 0) (freeLift lift1) =
          AbHom.compAb prev.1 ((freeResComplex M).toComplex.d 0) := by
        apply freeAb_ext; intro y
        change (C.toComplex.d 0).toFun ((freeLift lift1).toFun (freeOf y)) =
          prev.1.toFun ((freeResStep M 1).diff.toFun (freeOf y))
        erw [freeLift_of, freeLift_of]
        have hspec : (C.toComplex.deg 0).add (prev.1.toFun y.val) ((C.toComplex.deg 0).neg (C.toComplex.deg 0).zero) =
            (C.toComplex.d 0).toFun (lift1 y) :=
          Classical.choose_spec (h0Rel_of_quot_eq C.toComplex (by
            rw [prev.2 y.val, y.property]
            exact abHom_map_zero g))
        rw [ab_neg_zero (C.toComplex.deg 0), ab_add_zero (C.toComplex.deg 0)] at hspec
        exact hspec.symm
      exact congrArg (fun h => h.toFun x) hhom⟩⟩
  | k + 2 =>
    let prev := liftChainMapData M C g (k + 1)
    let liftK : (freeResStep M (k + 2)).Gen → (C.toComplex.deg (k + 2)).Carrier := fun y =>
      Classical.choose (C.acyclic k (prev.2.1.toFun y.val) (by
        rw [prev.2.2 y.val]
        change ((LiftBundle M C g k).2 prev.1).toFun ((freeResStep M (k + 1)).diff.toFun y.val) = _
        erw [y.property, abHom_map_zero]))
    ⟨prev, ⟨freeLift liftK, fun x => by
      have hhom : AbHom.compAb (C.toComplex.d (k + 1)) (freeLift liftK) =
          AbHom.compAb prev.2.1 ((freeResComplex M).toComplex.d (k + 1)) := by
        apply freeAb_ext; intro y
        change (C.toComplex.d (k + 1)).toFun ((freeLift liftK).toFun (freeOf y)) =
          prev.2.1.toFun ((freeResStep M (k + 2)).diff.toFun (freeOf y))
        erw [freeLift_of, freeLift_of]
        exact Classical.choose_spec (C.acyclic k (prev.2.1.toFun y.val) (by
          rw [prev.2.2 y.val]
          change ((LiftBundle M C g k).2 prev.1).toFun ((freeResStep M (k + 1)).diff.toFun y.val) = _
          erw [y.property, abHom_map_zero]))
      exact congrArg (fun h => h.toFun x) hhom⟩⟩

private theorem liftChainMapData_zero (M : AbGrp) (C : AcyclicComplex)
    (g : AbHom M (H0Grp C.toComplex)) (x : ((freeResComplex M).toComplex.deg 0).Carrier) :
    Quot.mk (H0Rel C.toComplex) (((LiftBundle M C g 0).2 (liftChainMapData M C g 0)).toFun x) =
    g.toFun ((freeResStep M 0).diff.toFun x) :=
  (liftChainMapData M C g 0).2 x

private def liftChainMap (M : AbGrp) (C : AcyclicComplex)
    (g : AbHom M (H0Grp C.toComplex)) :
    ChainMap (freeResComplex M).toComplex C.toComplex where
  f n := (LiftBundle M C g n).2 (liftChainMapData M C g n)
  comm n x := by
    cases n with
    | zero => exact (liftChainMapData M C g 1).2.2 x
    | succ k => exact (liftChainMapData M C g (k + 2)).2.2 x

private def HomotopyBundle (M : AbGrp) (C : AcyclicComplex)
    (φ ψ : ChainMap (freeResComplex M).toComplex C.toComplex) :
    (n : Nat) → Σ (T : Type), (T → AbHom ((freeResComplex M).toComplex.deg n) (C.toComplex.deg (n + 1)))
  | 0 => ⟨{ h : AbHom ((freeResComplex M).toComplex.deg 0) (C.toComplex.deg 1) //
            ∀ x, (C.toComplex.deg 0).add ((φ.f 0).toFun x) ((C.toComplex.deg 0).neg ((ψ.f 0).toFun x)) =
                 (C.toComplex.d 0).toFun (h.toFun x) },
          Subtype.val⟩
  | k + 1 =>
    let b := HomotopyBundle M C φ ψ k
    ⟨Σ (prev : b.1),
       { h : AbHom ((freeResComplex M).toComplex.deg (k + 1)) (C.toComplex.deg (k + 2)) //
         ∀ x, (C.toComplex.deg (k + 1)).add ((φ.f (k + 1)).toFun x) ((C.toComplex.deg (k + 1)).neg ((ψ.f (k + 1)).toFun x)) =
              (C.toComplex.deg (k + 1)).add ((C.toComplex.d (k + 1)).toFun (h.toFun x))
                ((b.2 prev).toFun (((freeResComplex M).toComplex.d k).toFun x)) },
     fun p => p.2.1⟩

private def homotopyData (M : AbGrp) (C : AcyclicComplex)
    (φ ψ : ChainMap (freeResComplex M).toComplex C.toComplex)
    (h0eq : H0Map φ = H0Map ψ) : (n : Nat) → (HomotopyBundle M C φ ψ n).1
  | 0 =>
    let s0 : M.Carrier → (C.toComplex.deg 1).Carrier := fun m =>
      Classical.choose (h0Rel_of_quot_eq C.toComplex
        (congrArg (fun t => t.toFun (Quot.mk _ (freeOf m))) h0eq))
    ⟨freeLift s0, fun x => by
      let δ0 : AbHom ((freeResComplex M).toComplex.deg 0) (C.toComplex.deg 0) := {
        toFun := fun y => (C.toComplex.deg 0).add ((φ.f 0).toFun y) ((C.toComplex.deg 0).neg ((ψ.f 0).toFun y))
        map_add := fun y₁ y₂ => by
          rw [(φ.f 0).map_add, (ψ.f 0).map_add, ab_sub_add_sub]
      }
      have hhom : δ0 = AbHom.compAb (C.toComplex.d 0) (freeLift s0) := by
        apply freeAb_ext; intro m
        change (C.toComplex.deg 0).add ((φ.f 0).toFun (freeOf m)) ((C.toComplex.deg 0).neg ((ψ.f 0).toFun (freeOf m))) =
          (C.toComplex.d 0).toFun ((freeLift s0).toFun (freeOf m))
        erw [freeLift_of]
        exact Classical.choose_spec (h0Rel_of_quot_eq C.toComplex
          (congrArg (fun t => t.toFun (Quot.mk _ (freeOf m))) h0eq))
      exact congrArg (fun t => t.toFun x) hhom⟩
  | 1 =>
    let prev := homotopyData M C φ ψ h0eq 0
    let D := C.toComplex.deg 1
    let rem : AbHom ((freeResComplex M).toComplex.deg 1) D := {
      toFun := fun y =>
        D.add (D.add ((φ.f 1).toFun y) (D.neg ((ψ.f 1).toFun y)))
              (D.neg (prev.1.toFun (((freeResComplex M).toComplex.d 0).toFun y)))
      map_add := fun y₁ y₂ => by
        rw [(φ.f 1).map_add, (ψ.f 1).map_add, ab_sub_add_sub,
            ((freeResComplex M).toComplex.d 0).map_add, prev.1.map_add, ab_sub_add_sub]
    }
    have hker : ∀ y : (freeResStep M 1).Gen,
        (C.toComplex.d 0).toFun (rem.toFun (freeOf y)) = (C.toComplex.deg 0).zero := by
      intro y
      change (C.toComplex.d 0).toFun (D.add (D.add ((φ.f 1).toFun (freeOf y)) (D.neg ((ψ.f 1).toFun (freeOf y))))
        (D.neg (prev.1.toFun (((freeResComplex M).toComplex.d 0).toFun (freeOf y))))) = _
      rw [abHom_map_sub, abHom_map_sub]
      erw [φ.comm 0, ψ.comm 0, ← prev.2 (((freeResComplex M).toComplex.d 0).toFun (freeOf y)), ab_sub_self]
    let s1 : (freeResStep M 1).Gen → (C.toComplex.deg 2).Carrier := fun y =>
      Classical.choose (C.acyclic 0 (rem.toFun (freeOf y)) (hker y))
    ⟨prev, ⟨freeLift s1, fun x => by
      have hhom : rem = AbHom.compAb (C.toComplex.d 1) (freeLift s1) := by
        apply freeAb_ext; intro y
        change rem.toFun (freeOf y) = (C.toComplex.d 1).toFun ((freeLift s1).toFun (freeOf y))
        erw [freeLift_of]
        exact (Classical.choose_spec (C.acyclic 0 (rem.toFun (freeOf y)) (hker y))).symm
      have hx := congrArg (fun t => t.toFun x) hhom
      have h1 := congrArg (fun t => D.add t (prev.1.toFun (((freeResComplex M).toComplex.d 0).toFun x))) hx
      rw [ab_sub_add_cancel] at h1
      exact h1⟩⟩
  | j + 2 =>
    let prev := homotopyData M C φ ψ h0eq (j + 1)
    let D := C.toComplex.deg (j + 2)
    let rem : AbHom ((freeResComplex M).toComplex.deg (j + 2)) D := {
      toFun := fun y =>
        D.add (D.add ((φ.f (j + 2)).toFun y) (D.neg ((ψ.f (j + 2)).toFun y)))
              (D.neg (prev.2.1.toFun (((freeResComplex M).toComplex.d (j + 1)).toFun y)))
      map_add := fun y₁ y₂ => by
        rw [(φ.f (j + 2)).map_add, (ψ.f (j + 2)).map_add, ab_sub_add_sub,
            ((freeResComplex M).toComplex.d (j + 1)).map_add, prev.2.1.map_add, ab_sub_add_sub]
    }
    have hker : ∀ y : (freeResStep M (j + 2)).Gen,
        (C.toComplex.d (j + 1)).toFun (rem.toFun (freeOf y)) = (C.toComplex.deg (j + 1)).zero := by
      intro y
      change (C.toComplex.d (j + 1)).toFun (D.add (D.add ((φ.f (j + 2)).toFun (freeOf y)) (D.neg ((ψ.f (j + 2)).toFun (freeOf y))))
        (D.neg (prev.2.1.toFun (((freeResComplex M).toComplex.d (j + 1)).toFun (freeOf y))))) = _
      rw [abHom_map_sub, abHom_map_sub]
      erw [φ.comm (j + 1), ψ.comm (j + 1)]
      have hprev := prev.2.2 (((freeResComplex M).toComplex.d (j + 1)).toFun (freeOf y))
      rw [(freeResComplex M).toComplex.d_sq j (freeOf y), abHom_map_zero, ab_add_zero] at hprev
      erw [← hprev, ab_sub_self]
    let sk : (freeResStep M (j + 2)).Gen → (C.toComplex.deg (j + 3)).Carrier := fun y =>
      Classical.choose (C.acyclic (j + 1) (rem.toFun (freeOf y)) (hker y))
    ⟨prev, ⟨freeLift sk, fun x => by
      have hhom : rem = AbHom.compAb (C.toComplex.d (j + 2)) (freeLift sk) := by
        apply freeAb_ext; intro y
        change rem.toFun (freeOf y) = (C.toComplex.d (j + 2)).toFun ((freeLift sk).toFun (freeOf y))
        erw [freeLift_of]
        exact (Classical.choose_spec (C.acyclic (j + 1) (rem.toFun (freeOf y)) (hker y))).symm
      have hx := congrArg (fun t => t.toFun x) hhom
      have h1 := congrArg (fun t => D.add t (prev.2.1.toFun (((freeResComplex M).toComplex.d (j + 1)).toFun x))) hx
      rw [ab_sub_add_cancel] at h1
      exact h1⟩⟩

private theorem comparison_unique (M : AbGrp) (C : AcyclicComplex)
    (φ ψ : ChainMap (freeResComplex M).toComplex C.toComplex)
    (h0eq : H0Map φ = H0Map ψ) : ChainHomotopic φ ψ :=
  ⟨fun n => (HomotopyBundle M C φ ψ n).2 (homotopyData M C φ ψ h0eq n),
   fun x => (homotopyData M C φ ψ h0eq 0).2 x,
   fun n x => by
     cases n with
     | zero => exact (homotopyData M C φ ψ h0eq 1).2.2 x
     | succ j => exact (homotopyData M C φ ψ h0eq (j + 2)).2.2 x⟩

private noncomputable def unitPRes (M : AbGrp) : AbHom M (H0Grp (freeResComplex M).toComplex) where
  toFun m := Quot.mk (H0Rel (freeResComplex M).toComplex) (freeOf m)
  map_add m₁ m₂ := by
    apply Quot.sound
    have hker : (freeResStep M 0).diff.toFun
        ((FreeAbGrp M.Carrier).add (freeOf (M.add m₁ m₂))
          ((FreeAbGrp M.Carrier).neg ((FreeAbGrp M.Carrier).add (freeOf m₁) (freeOf m₂)))) = M.zero := by
      erw [abHom_map_sub, (freeResStep M 0).diff.map_add, freeLift_of, freeLift_of, freeLift_of]
      exact ab_sub_self M (M.add m₁ m₂)
    let x0 : (freeResStep M 1).Gen := ⟨_, hker⟩
    refine ⟨freeOf x0, ?_⟩
    exact (freeLift_of (A := FreeAbGrp M.Carrier) (fun y : (freeResStep M 1).Gen => y.val) x0).symm

private noncomputable def unitPResInv (M : AbGrp) : AbHom (H0Grp (freeResComplex M).toComplex) M where
  toFun := Quot.lift (fun x => (freeResStep M 0).diff.toFun x) (fun x y ⟨z, hz⟩ => by
    have h0 : AbHom.compAb (freeResStep M 0).diff ((freeResComplex M).toComplex.d 0) =
        AbHom.mk (fun _ => M.zero) (fun _ _ => (M.zero_add M.zero).symm) := by
      apply freeAb_ext; intro w
      change (freeResStep M 0).diff.toFun ((freeLift Subtype.val).toFun (freeOf w)) = M.zero
      erw [freeLift_of]; exact w.property
    have hdiff : M.add ((freeResStep M 0).diff.toFun x) (M.neg ((freeResStep M 0).diff.toFun y)) = M.zero := by
      erw [← abHom_map_sub, hz]
      exact congrArg (fun t => t.toFun z) h0
    exact ab_sub_eq_zero M hdiff)
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact (freeResStep M 0).diff.map_add x y

private theorem unitPRes_inv_hom (M : AbGrp) :
    AbHom.compAb (unitPResInv M) (unitPRes M) = AbHom.idAb M := by
  apply abHom_ext; intro m
  exact freeLift_of id m

private theorem unitPRes_hom_inv (M : AbGrp) :
    AbHom.compAb (unitPRes M) (unitPResInv M) = AbHom.idAb (H0Grp (freeResComplex M).toComplex) := by
  apply abHom_ext; intro a
  induction a using Quot.ind with | _ x =>
  change Quot.mk (H0Rel (freeResComplex M).toComplex) (freeOf ((freeResStep M 0).diff.toFun x)) =
         Quot.mk (H0Rel (freeResComplex M).toComplex) x
  apply Quot.sound
  have hker : (freeResStep M 0).diff.toFun
      ((FreeAbGrp M.Carrier).add (freeOf ((freeResStep M 0).diff.toFun x)) ((FreeAbGrp M.Carrier).neg x)) = M.zero := by
    erw [abHom_map_sub, freeLift_of]
    exact ab_sub_self M _
  let x0 : (freeResStep M 1).Gen := ⟨_, hker⟩
  refine ⟨freeOf x0, ?_⟩
  exact (freeLift_of (A := FreeAbGrp M.Carrier) (fun y : (freeResStep M 1).Gen => y.val) x0).symm

private noncomputable def adjPResH0 : Adjunction PResFunctor H0Functor where
  unit := {
    app := unitPRes
    naturality := fun {M N} f => by
      apply abHom_ext; intro m
      change Quot.mk _ ((freeMap (freeResMapGen f 0)).toFun (freeOf m)) = Quot.mk _ (freeOf (f.toFun m))
      erw [freeMap_of]; rfl
  }
  counit := {
    app := fun C => Quot.mk _ (liftChainMap (H0Grp C.toComplex) C (AbHom.idAb (H0Grp C.toComplex)))
    naturality := fun {C D} fq => by
      induction fq using Quot.ind with | _ φ =>
      apply Quot.sound
      apply comparison_unique
      apply abHom_ext; intro a
      induction a using Quot.ind with | _ x =>
      change Quot.mk _ ((φ.f 0).toFun ((liftChainMap (H0Grp C.toComplex) C (AbHom.idAb _)).f 0 |>.toFun x)) =
             Quot.mk _ ((liftChainMap (H0Grp D.toComplex) D (AbHom.idAb _)).f 0 |>.toFun ((freeMap (freeResMapGen (H0Map φ) 0)).toFun x))
      have h1 : Quot.mk (H0Rel D.toComplex) ((φ.f 0).toFun ((liftChainMap (H0Grp C.toComplex) C (AbHom.idAb _)).f 0 |>.toFun x)) =
          (H0Map φ).toFun (Quot.mk (H0Rel C.toComplex) ((liftChainMap (H0Grp C.toComplex) C (AbHom.idAb _)).f 0 |>.toFun x)) := rfl
      erw [h1, liftChainMapData_zero (H0Grp C.toComplex) C (AbHom.idAb _) x,
          liftChainMapData_zero (H0Grp D.toComplex) D (AbHom.idAb _)]
      have hcomm : AbHom.compAb (freeResStep (H0Grp D.toComplex) 0).diff (freeMap (H0Map φ).toFun) =
          AbHom.compAb (H0Map φ) (freeResStep (H0Grp C.toComplex) 0).diff := by
        apply freeAb_ext; intro c
        change (freeLift id).toFun ((freeMap (H0Map φ).toFun).toFun (freeOf c)) =
          (H0Map φ).toFun ((freeLift id).toFun (freeOf c))
        rw [freeMap_of, freeLift_of, freeLift_of]; rfl
      exact (congrArg (fun t => t.toFun x) hcomm).symm
  }
  left_triangle := fun M => by
    apply Quot.sound
    apply comparison_unique
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ x =>
    change Quot.mk _ ((liftChainMap (H0Grp (freeResComplex M).toComplex) (freeResComplex M) (AbHom.idAb _)).f 0 |>.toFun
      ((freeMap (freeResMapGen (unitPRes M) 0)).toFun x)) = Quot.mk _ x
    erw [liftChainMapData_zero _ (freeResComplex M) (AbHom.idAb _)]
    have hcomm : AbHom.compAb (freeResStep (H0Grp (freeResComplex M).toComplex) 0).diff (freeMap (unitPRes M).toFun) =
        AbHom.compAb (unitPRes M) (freeResStep M 0).diff := by
      apply freeAb_ext; intro m
      change (freeLift id).toFun ((freeMap (unitPRes M).toFun).toFun (freeOf m)) =
        (unitPRes M).toFun ((freeLift id).toFun (freeOf m))
      erw [freeMap_of, freeLift_of, freeLift_of]; rfl
    have h1 := congrArg (fun t => t.toFun x) hcomm
    change (freeResStep (H0Grp (freeResComplex M).toComplex) 0).diff.toFun ((freeMap (unitPRes M).toFun).toFun x) = _
    erw [h1]
    exact congrArg (fun t => t.toFun (Quot.mk _ x)) (unitPRes_hom_inv M)
  right_triangle := fun C => by
    apply abHom_ext; intro a
    change Quot.mk (H0Rel C.toComplex) ((liftChainMap (H0Grp C.toComplex) C (AbHom.idAb _)).f 0 |>.toFun (freeOf a)) = a
    erw [liftChainMapData_zero (H0Grp C.toComplex) C (AbHom.idAb _) (freeOf a), freeLift_of]
    rfl

/-! ### Degree-0 Embedding `iFree : FreeAb -> K_ab` and Counit Isomorphism on `FreeAb` -/

private def deg0ChainMap {A B : AbGrp} (f : AbHom A B) :
    ChainMap (deg0Complex A).toComplex (deg0Complex B).toComplex where
  f n := match n with | 0 => f | _ + 1 => AbHom.idAb ZeroAbGrp
  comm n x := by
    cases n with
    | zero => exact (abHom_map_zero f).symm
    | succ _ => rfl

private abbrev iFreeFunctor : Functor FreeAbCat KAbCat where
  obj S := deg0Complex (FreeAbGrp S)
  map f := Quot.mk _ (deg0ChainMap f)
  map_id _ := by
    apply congrArg (Quot.mk _)
    apply chainMap_ext; intro n
    cases n <;> rfl
  map_comp g f := by
    apply congrArg (Quot.mk _)
    apply chainMap_ext; intro n
    cases n <;> rfl

private noncomputable def counitFreeIso (S : Type) :
    CatIso KAbCat (PResFunctor.obj (H0Functor.obj (iFreeFunctor.obj S))) (iFreeFunctor.obj S) := by
  let C := deg0Complex (FreeAbGrp S)
  let h0C := H0Grp C.toComplex
  let inv0 : AbHom (FreeAbGrp S) (FreeAbGrp h0C.Carrier) :=
    freeLift (fun s => freeOf (Quot.mk (H0Rel C.toComplex) (freeOf s)))
  let invCh : ChainMap C.toComplex (freeResComplex h0C).toComplex := {
    f := fun n => match n with
      | 0 => inv0
      | k + 1 => { toFun := fun _ => ((freeResComplex h0C).toComplex.deg (k + 1)).zero
                   map_add := fun _ _ => (((freeResComplex h0C).toComplex.deg (k + 1)).zero_add _).symm }
    comm := fun n x => by
      cases n with
      | zero => exact (abHom_map_zero inv0).symm ▸ (abHom_map_zero ((freeResComplex h0C).toComplex.d 0))
      | succ k => exact abHom_map_zero ((freeResComplex h0C).toComplex.d (k + 1))
  }
  refine ⟨adjPResH0.counit.app C, Quot.mk _ invCh, ?_, ?_⟩
  · -- counit ∘ invCh = id on deg0Complex (FreeAbGrp S)
    apply Quot.sound
    have h0eq : AbHom.compAb ((liftChainMap h0C C (AbHom.idAb h0C)).f 0) inv0 = AbHom.idAb (FreeAbGrp S) := by
      apply freeAb_ext; intro s
      have hq : Quot.mk (H0Rel C.toComplex) (((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun (inv0.toFun (freeOf s))) =
          Quot.mk (H0Rel C.toComplex) (freeOf s) := by
        erw [liftChainMapData_zero h0C C (AbHom.idAb h0C)]
        change (freeResStep h0C 0).diff.toFun ((freeLift _).toFun (freeOf s)) = _
        erw [freeLift_of, freeLift_of]; rfl
      rcases h0Rel_of_quot_eq C.toComplex hq with ⟨_, hz⟩
      exact ab_sub_eq_zero (FreeAbGrp S) hz
    let hzero : (n : Nat) → AbHom (C.toComplex.deg n) (C.toComplex.deg (n + 1)) := fun n =>
      { toFun := fun _ => (C.toComplex.deg (n + 1)).zero
        map_add := fun _ _ => ((C.toComplex.deg (n + 1)).zero_add _).symm }
    refine ⟨hzero, fun x => ?_, fun n x => ?_⟩
    · change (FreeAbGrp S).add (((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun (inv0.toFun x))
        ((FreeAbGrp S).neg x) = (FreeAbGrp S).zero
      have hx := congrArg (fun t => t.toFun x) h0eq
      change ((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun (inv0.toFun x) = x at hx
      erw [hx, ab_sub_self]
    · rfl
  · -- invCh ∘ counit = id on freeResComplex h0C (by Comparison Theorem!)
    apply Quot.sound
    apply comparison_unique
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ x =>
    have hq : ∀ s : S,
        Quot.mk (H0Rel (freeResComplex h0C).toComplex) (inv0.toFun (freeOf s)) =
        (unitPRes h0C).toFun (Quot.mk (H0Rel C.toComplex) (freeOf s)) := by
      intro s
      change Quot.mk _ ((freeLift _).toFun (freeOf s)) = _
      erw [freeLift_of]; rfl
    have hinv_hom : AbHom.compAb
        (AbHom.mk (Quot.mk (H0Rel (freeResComplex h0C).toComplex)) (fun _ _ => rfl) :
          AbHom (FreeAbGrp h0C.Carrier) (H0Grp (freeResComplex h0C).toComplex)) inv0 =
        AbHom.compAb (unitPRes h0C)
          (AbHom.mk (Quot.mk (H0Rel C.toComplex)) (fun _ _ => rfl) :
            AbHom (FreeAbGrp S) h0C) := by
      apply freeAb_ext; intro s; exact hq s
    change Quot.mk (H0Rel (freeResComplex h0C).toComplex)
        (inv0.toFun (((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun x)) =
      Quot.mk (H0Rel (freeResComplex h0C).toComplex) x
    have h1 := congrArg (fun t => t.toFun (((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun x)) hinv_hom
    change Quot.mk (H0Rel (freeResComplex h0C).toComplex)
        (inv0.toFun (((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun x)) =
      (unitPRes h0C).toFun (Quot.mk (H0Rel C.toComplex) (((liftChainMap h0C C (AbHom.idAb h0C)).f 0).toFun x)) at h1
    erw [h1, liftChainMapData_zero h0C C (AbHom.idAb h0C) x]
    exact congrArg (fun t => t.toFun (Quot.mk _ x)) (unitPRes_hom_inv h0C)

/-! ### Part 4b: Agreement for `F_1 = H_0(C / 2)` via Part 2b -/

private noncomputable def h0Deg0ToSelf (A : AbGrp) : AbHom (H0Grp (deg0Complex A).toComplex) A where
  toFun := Quot.lift id (fun _ _ ⟨_, hz⟩ => ab_sub_eq_zero A hz)
  map_add a b := by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ => rfl

private noncomputable abbrev freeAbGen : ProjectiveGeneration (H0Functor.compCat iFreeFunctor) where
  p0 M := M.Carrier
  p1 M := (freeResStep M 1).Gen
  u M := (freeResStep M 1).diff
  v M := { toFun := fun _ => (FreeAbGrp M.Carrier).zero
           map_add := fun _ _ => ((FreeAbGrp M.Carrier).zero_add _).symm }
  q M := AbHom.compAb (freeResStep M 0).diff (h0Deg0ToSelf (FreeAbGrp M.Carrier))
  isCoequalizer M := by
    refine ⟨?_, ?_⟩
    · apply abHom_ext; intro a
      induction a using Quot.ind with | _ x =>
      change (freeResStep M 0).diff.toFun ((freeResStep M 1).diff.toFun x) =
             (freeResStep M 0).diff.toFun (FreeAbGrp M.Carrier).zero
      erw [abHom_map_zero]
      have h0 : AbHom.compAb (freeResStep M 0).diff (freeResStep M 1).diff =
          AbHom.mk (fun _ => M.zero) (fun _ _ => (M.zero_add M.zero).symm) := by
        apply freeAb_ext; intro y
        change (freeResStep M 0).diff.toFun ((freeLift Subtype.val).toFun (freeOf y)) = M.zero
        erw [freeLift_of]; exact y.property
      exact congrArg (fun t => t.toFun x) h0
    · intro Z h hcomm
      let k : AbHom M Z := {
        toFun := fun m => h.toFun (Quot.mk _ (freeOf m))
        map_add := fun m₁ m₂ => by
          have hker : (freeResStep M 0).diff.toFun
              ((FreeAbGrp M.Carrier).add (freeOf (M.add m₁ m₂))
                ((FreeAbGrp M.Carrier).neg ((FreeAbGrp M.Carrier).add (freeOf m₁) (freeOf m₂)))) = M.zero := by
            erw [abHom_map_sub, (freeResStep M 0).diff.map_add, freeLift_of, freeLift_of, freeLift_of]
            exact ab_sub_self M _
          let x0 : (freeResStep M 1).Gen := ⟨_, hker⟩
          have hc := congrArg (fun t => t.toFun (Quot.mk _ (freeOf x0))) hcomm
          change h.toFun (Quot.mk _ ((freeResStep M 1).diff.toFun (freeOf x0))) =
                 h.toFun (Quot.mk _ (FreeAbGrp M.Carrier).zero) at hc
          erw [freeLift_of] at hc
          have h0 : h.toFun (Quot.mk _ (FreeAbGrp M.Carrier).zero) = Z.zero := abHom_map_zero h
          rw [h0] at hc
          have hsub : Z.add (h.toFun (Quot.mk _ (freeOf (M.add m₁ m₂))))
              (Z.neg (Z.add (h.toFun (Quot.mk _ (freeOf m₁))) (h.toFun (Quot.mk _ (freeOf m₂))))) = Z.zero := by
            erw [← h.map_add, ← abHom_map_sub]; exact hc
          exact ab_sub_eq_zero Z hsub
      }
      refine ⟨k, ?_, ?_⟩
      · apply abHom_ext; intro a
        induction a using Quot.ind with | _ x =>
        have hhom : AbHom.compAb k (freeResStep M 0).diff =
            AbHom.compAb h (AbHom.mk (Quot.mk (H0Rel (iFreeFunctor.obj M.Carrier).toComplex)) (fun _ _ => rfl)) := by
          apply freeAb_ext; intro m
          change k.toFun ((freeLift id).toFun (freeOf m)) = h.toFun (Quot.mk _ (freeOf m))
          erw [freeLift_of]; rfl
        exact congrArg (fun t => t.toFun x) hhom
      · intro k' hk'
        apply abHom_ext; intro m
        have := congrArg (fun t => t.toFun (Quot.mk _ (freeOf m))) hk'
        change k'.toFun ((freeLift id).toFun (freeOf m)) = h.toFun (Quot.mk _ (freeOf m)) at this
        erw [freeLift_of] at this
        exact this
  projective_lift S Y f := by
    let h : AbHom (FreeAbGrp S) (FreeAbGrp Y.Carrier) :=
      freeLift (fun s => freeOf (f.toFun (Quot.mk _ (freeOf s))))
    refine ⟨h, ?_⟩
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ x =>
    have hhom : AbHom.compAb (freeResStep Y 0).diff h =
        AbHom.compAb f (AbHom.mk (Quot.mk _) (fun _ _ => rfl)) := by
      apply freeAb_ext; intro s
      change (freeLift id).toFun ((freeLift _).toFun (freeOf s)) = f.toFun (Quot.mk _ (freeOf s))
      erw [freeLift_of, freeLift_of]; rfl
    exact congrArg (fun t => t.toFun x) hhom

private theorem f1_preserves_freeAbGen_coeq (M : AbGrp) :
    IsCoequalizer AbCat
      ((F1Functor.compCat PResFunctor).map ((H0Functor.compCat iFreeFunctor).map (freeAbGen.u M)))
      ((F1Functor.compCat PResFunctor).map ((H0Functor.compCat iFreeFunctor).map (freeAbGen.v M)))
      ((F1Functor.compCat PResFunctor).map (freeAbGen.q M)) := by
  refine ⟨?_, ?_⟩
  · erw [← (F1Functor.compCat PResFunctor).map_comp, ← (F1Functor.compCat PResFunctor).map_comp,
        (freeAbGen.isCoequalizer M).1]
  · intro Z h hcomm
    -- Helper: quotient map FreeAb(M) -> F1(P_•(M))
    let qM : AbGrp := H0Mod2Grp (freeResComplex M).toComplex
    let k : AbHom qM Z := {
      toFun := Quot.lift
        (fun x => h.toFun (Quot.mk _ (freeOf (Quot.mk _ x))))
        (fun x y ⟨w, z, hwz⟩ => by
          have hsub : Z.add (h.toFun (Quot.mk _ (freeOf (Quot.mk _ x))))
                            (Z.neg (h.toFun (Quot.mk _ (freeOf (Quot.mk _ y))))) = Z.zero := by
            erw [← abHom_map_sub]
            -- Step 1: relate freeOf (Quot.mk x) - freeOf (Quot.mk y) to freeOf (Quot.mk (x - y)) in F1(P_•(H0(FreeAb(M)[0])))
            have hrel1 : Quot.mk (H0Mod2Rel (freeResComplex (H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex)).toComplex)
                ((FreeAbGrp _).add (freeOf (Quot.mk _ x)) ((FreeAbGrp _).neg (freeOf (Quot.mk _ y)))) =
                Quot.mk _ (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add x ((FreeAbGrp M.Carrier).neg y)))) := by
              apply Quot.sound
              let B := H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex
              have hker : (freeResStep B 0).diff.toFun
                  ((FreeAbGrp B.Carrier).add
                    ((FreeAbGrp B.Carrier).add (freeOf (Quot.mk _ x)) ((FreeAbGrp B.Carrier).neg (freeOf (Quot.mk _ y))))
                    ((FreeAbGrp B.Carrier).neg (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add x ((FreeAbGrp M.Carrier).neg y)))))) = B.zero := by
                erw [abHom_map_sub, abHom_map_sub, freeLift_of, freeLift_of, freeLift_of]
                exact ab_sub_self B _
              let x0 : (freeResStep B 1).Gen := ⟨_, hker⟩
              refine ⟨freeOf x0, (FreeAbGrp B.Carrier).zero, ?_⟩
              erw [freeLift_of (A := FreeAbGrp B.Carrier) (fun w : (freeResStep B 1).Gen => w.val) x0,
                   (FreeAbGrp B.Carrier).zero_add, ab_add_zero]; rfl
            have hstep1 : h.toFun (((F1Functor.compCat PResFunctor).obj ((H0Functor.compCat iFreeFunctor).obj (freeAbGen.p0 M))).add
                (Quot.mk _ (freeOf (Quot.mk _ x)))
                (((F1Functor.compCat PResFunctor).obj ((H0Functor.compCat iFreeFunctor).obj (freeAbGen.p0 M))).neg
                  (Quot.mk _ (freeOf (Quot.mk _ y))))) =
              h.toFun (Quot.mk (H0Mod2Rel (freeResComplex (H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex)).toComplex)
                (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add x ((FreeAbGrp M.Carrier).neg y))))) :=
              congrArg h.toFun hrel1
            rw [hstep1]; erw [hwz]
            -- Step 2: split d_0(w) + (z + z)
            have hrel2 : Quot.mk (H0Mod2Rel (freeResComplex (H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex)).toComplex)
                (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add (((freeResComplex M).toComplex.d 0).toFun w)
                  ((FreeAbGrp M.Carrier).add z z)))) =
                Quot.mk _ (freeOf (Quot.mk _ (((freeResComplex M).toComplex.d 0).toFun w))) := by
              apply Quot.sound
              let B := H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex
              have hker : (freeResStep B 0).diff.toFun
                  ((FreeAbGrp B.Carrier).add
                    ((FreeAbGrp B.Carrier).add
                      (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add (((freeResComplex M).toComplex.d 0).toFun w)
                        ((FreeAbGrp M.Carrier).add z z))))
                      ((FreeAbGrp B.Carrier).neg (freeOf (Quot.mk _ (((freeResComplex M).toComplex.d 0).toFun w)))))
                    ((FreeAbGrp B.Carrier).neg ((FreeAbGrp B.Carrier).add (freeOf (Quot.mk _ z)) (freeOf (Quot.mk _ z))))) = B.zero := by
                erw [abHom_map_sub, abHom_map_sub, (freeResStep B 0).diff.map_add,
                    freeLift_of, freeLift_of, freeLift_of]
                change B.add (B.add (B.add (Quot.mk _ (((freeResComplex M).toComplex.d 0).toFun w)) (B.add (Quot.mk _ z) (Quot.mk _ z)))
                  (B.neg (Quot.mk _ (((freeResComplex M).toComplex.d 0).toFun w))))
                  (B.neg (B.add (Quot.mk _ z) (Quot.mk _ z))) = B.zero
                rw [B.add_comm (Quot.mk _ (((freeResComplex M).toComplex.d 0).toFun w)), ab_add_sub_cancel, ab_sub_self]
              let x0 : (freeResStep B 1).Gen := ⟨_, hker⟩
              refine ⟨freeOf x0, freeOf (Quot.mk _ z), ?_⟩
              erw [freeLift_of (A := FreeAbGrp B.Carrier) (fun u : (freeResStep B 1).Gen => u.val) x0, ab_sub_add_cancel]; rfl
            erw [hrel2]
            -- Step 3: apply hcomm at w!
            have hc := congrArg (fun t => t.toFun (Quot.mk _ (freeOf (Quot.mk _ w)))) hcomm
            have hlhs : ((F1Functor.compCat PResFunctor).map ((H0Functor.compCat iFreeFunctor).map (freeAbGen.u M))).toFun
                (Quot.mk _ (freeOf (Quot.mk _ w))) =
                Quot.mk _ (freeOf (Quot.mk _ (((freeResComplex M).toComplex.d 0).toFun w))) := by
              change Quot.mk _ ((freeMap _).toFun (freeOf (Quot.mk _ w))) = _
              erw [freeMap_of]; rfl
            have hrhs : ((F1Functor.compCat PResFunctor).map ((H0Functor.compCat iFreeFunctor).map (freeAbGen.v M))).toFun
                (Quot.mk _ (freeOf (Quot.mk _ w))) =
                (H0Mod2Grp (freeResComplex (H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex)).toComplex).zero := by
              change Quot.mk _ ((freeMap _).toFun (freeOf (Quot.mk _ w))) = Quot.mk _ (FreeAbGrp _).zero
              erw [freeMap_of]
              apply Quot.sound
              let B := H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex
              have hker : (freeResStep B 0).diff.toFun
                  ((FreeAbGrp B.Carrier).add (freeOf B.zero) ((FreeAbGrp B.Carrier).neg (FreeAbGrp B.Carrier).zero)) = B.zero := by
                erw [abHom_map_sub, freeLift_of, abHom_map_zero]
                exact ab_sub_self B _
              let z0 : (freeResStep B 1).Gen := ⟨_, hker⟩
              refine ⟨freeOf z0, (FreeAbGrp B.Carrier).zero, ?_⟩
              erw [freeLift_of (A := FreeAbGrp B.Carrier) (fun u : (freeResStep B 1).Gen => u.val) z0,
                   (FreeAbGrp B.Carrier).zero_add]
              exact (ab_add_zero (FreeAbGrp B.Carrier) z0.val).symm
            exact (congrArg h.toFun hlhs.symm).trans (hc.trans ((congrArg h.toFun hrhs).trans (abHom_map_zero h)))
          exact ab_sub_eq_zero Z hsub)
      map_add a b := by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        change h.toFun (Quot.mk _ (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add x y)))) =
               Z.add (h.toFun (Quot.mk _ (freeOf (Quot.mk _ x)))) (h.toFun (Quot.mk _ (freeOf (Quot.mk _ y))))
        erw [← h.map_add]
        apply congrArg h.toFun
        apply Quot.sound
        let B := H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex
        have hker : (freeResStep B 0).diff.toFun
            ((FreeAbGrp B.Carrier).add (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add x y)))
              ((FreeAbGrp B.Carrier).neg ((FreeAbGrp B.Carrier).add (freeOf (Quot.mk _ x)) (freeOf (Quot.mk _ y))))) = B.zero := by
          erw [abHom_map_sub, (freeResStep B 0).diff.map_add, freeLift_of, freeLift_of, freeLift_of]
          exact ab_sub_self B _
        let x0 : (freeResStep B 1).Gen := ⟨_, hker⟩
        refine ⟨freeOf x0, (FreeAbGrp B.Carrier).zero, ?_⟩
        erw [freeLift_of (A := FreeAbGrp B.Carrier) (fun w : (freeResStep B 1).Gen => w.val) x0,
             (FreeAbGrp B.Carrier).zero_add, ab_add_zero]; rfl
    }
    refine ⟨k, ?_, ?_⟩
    · apply abHom_ext; intro a
      induction a using Quot.ind with | _ x =>
      let B := H0Grp (deg0Complex (FreeAbGrp M.Carrier)).toComplex
      have hhom : AbHom.compAb (AbHom.compAb k ((F1Functor.compCat PResFunctor).map (freeAbGen.q M)))
          (AbHom.mk (Quot.mk (H0Mod2Rel (freeResComplex B).toComplex)) (fun _ _ => rfl)) =
          AbHom.compAb h (AbHom.mk (Quot.mk (H0Mod2Rel (freeResComplex B).toComplex)) (fun _ _ => rfl)) := by
        apply freeAb_ext; intro b
        induction b using Quot.ind with | _ y =>
        change k.toFun (Quot.mk _ ((freeMap _).toFun (freeOf (Quot.mk _ y)))) =
               h.toFun (Quot.mk _ (freeOf (Quot.mk _ y)))
        erw [freeMap_of]
        change h.toFun (Quot.mk _ (freeOf (Quot.mk _ (freeOf ((freeResStep M 0).diff.toFun y))))) =
               h.toFun (Quot.mk _ (freeOf (Quot.mk _ y)))
        apply ab_sub_eq_zero Z
        erw [← abHom_map_sub]
        have hkerM : (freeResStep M 0).diff.toFun
            ((FreeAbGrp M.Carrier).add (freeOf ((freeResStep M 0).diff.toFun y))
              ((FreeAbGrp M.Carrier).neg y)) = M.zero := by
          erw [abHom_map_sub, freeLift_of]
          exact ab_sub_self M _
        have hrel : Quot.mk (H0Mod2Rel (freeResComplex B).toComplex)
            ((FreeAbGrp B.Carrier).add (freeOf (Quot.mk _ (freeOf ((freeResStep M 0).diff.toFun y))))
              ((FreeAbGrp B.Carrier).neg (freeOf (Quot.mk _ y)))) =
            Quot.mk _ (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add (freeOf ((freeResStep M 0).diff.toFun y))
              ((FreeAbGrp M.Carrier).neg y)))) := by
          apply Quot.sound
          have hkerB : (freeResStep B 0).diff.toFun
              ((FreeAbGrp B.Carrier).add
                ((FreeAbGrp B.Carrier).add (freeOf (Quot.mk _ (freeOf ((freeResStep M 0).diff.toFun y))))
                  ((FreeAbGrp B.Carrier).neg (freeOf (Quot.mk _ y))))
                ((FreeAbGrp B.Carrier).neg (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add (freeOf ((freeResStep M 0).diff.toFun y))
                  ((FreeAbGrp M.Carrier).neg y)))))) = B.zero := by
            erw [abHom_map_sub, abHom_map_sub, freeLift_of, freeLift_of, freeLift_of]
            exact ab_sub_self B _
          let x0 : (freeResStep B 1).Gen := ⟨_, hkerB⟩
          refine ⟨freeOf x0, (FreeAbGrp B.Carrier).zero, ?_⟩
          erw [freeLift_of (A := FreeAbGrp B.Carrier) (fun w : (freeResStep B 1).Gen => w.val) x0,
               (FreeAbGrp B.Carrier).zero_add, ab_add_zero]; rfl
        have hstep1 : h.toFun (((F1Functor.compCat PResFunctor).obj ((H0Functor.compCat iFreeFunctor).obj (freeAbGen.p0 M))).add
            (Quot.mk _ (freeOf (Quot.mk _ (freeOf ((freeResStep M 0).diff.toFun y)))))
            (((F1Functor.compCat PResFunctor).obj ((H0Functor.compCat iFreeFunctor).obj (freeAbGen.p0 M))).neg
              (Quot.mk _ (freeOf (Quot.mk _ y))))) =
          h.toFun (Quot.mk (H0Mod2Rel (freeResComplex B).toComplex)
            (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add (freeOf ((freeResStep M 0).diff.toFun y))
              ((FreeAbGrp M.Carrier).neg y))))) :=
          congrArg h.toFun hrel
        rw [hstep1]
        let y0 : (freeResStep M 1).Gen := ⟨_, hkerM⟩
        have hc := congrArg (fun t => t.toFun (Quot.mk _ (freeOf (Quot.mk _ (freeOf y0))))) hcomm
        have hlhs : ((F1Functor.compCat PResFunctor).map ((H0Functor.compCat iFreeFunctor).map (freeAbGen.u M))).toFun
            (Quot.mk _ (freeOf (Quot.mk _ (freeOf y0)))) =
            Quot.mk _ (freeOf (Quot.mk _ ((FreeAbGrp M.Carrier).add (freeOf ((freeResStep M 0).diff.toFun y))
              ((FreeAbGrp M.Carrier).neg y)))) := by
          change Quot.mk _ ((freeMap _).toFun (freeOf (Quot.mk _ (freeOf y0)))) = _
          erw [freeMap_of]
          exact congrArg (fun t => Quot.mk _ (freeOf (Quot.mk _ t)))
            (freeLift_of (A := FreeAbGrp M.Carrier) (fun w : (freeResStep M 1).Gen => w.val) y0)
        have hrhs : ((F1Functor.compCat PResFunctor).map ((H0Functor.compCat iFreeFunctor).map (freeAbGen.v M))).toFun
            (Quot.mk _ (freeOf (Quot.mk _ (freeOf y0)))) =
            (H0Mod2Grp (freeResComplex B).toComplex).zero := by
          change Quot.mk _ ((freeMap _).toFun (freeOf (Quot.mk _ (freeOf y0)))) = Quot.mk _ (FreeAbGrp _).zero
          erw [freeMap_of]
          apply Quot.sound
          have hkerB : (freeResStep B 0).diff.toFun
              ((FreeAbGrp B.Carrier).add (freeOf B.zero) ((FreeAbGrp B.Carrier).neg (FreeAbGrp B.Carrier).zero)) = B.zero := by
            erw [abHom_map_sub, freeLift_of, abHom_map_zero]
            exact ab_sub_self B _
          let z0 : (freeResStep B 1).Gen := ⟨_, hkerB⟩
          refine ⟨freeOf z0, (FreeAbGrp B.Carrier).zero, ?_⟩
          erw [freeLift_of (A := FreeAbGrp B.Carrier) (fun w : (freeResStep B 1).Gen => w.val) z0,
               (FreeAbGrp B.Carrier).zero_add]
          exact (ab_add_zero (FreeAbGrp B.Carrier) z0.val).symm
        exact (congrArg h.toFun hlhs.symm).trans (hc.trans ((congrArg h.toFun hrhs).trans (abHom_map_zero h)))
      exact congrArg (fun t => t.toFun x) hhom
    · intro k' hk'
      apply abHom_ext; intro a
      induction a using Quot.ind with | _ x =>
      have hhom : AbHom.compAb k' (AbHom.mk (Quot.mk (H0Mod2Rel (freeResComplex M).toComplex)) (fun _ _ => rfl)) =
          AbHom.compAb k (AbHom.mk (Quot.mk (H0Mod2Rel (freeResComplex M).toComplex)) (fun _ _ => rfl)) := by
        apply freeAb_ext; intro m
        have := congrArg (fun t => t.toFun (Quot.mk _ (freeOf (Quot.mk _ (freeOf m))))) hk'
        change k'.toFun (Quot.mk _ ((freeMap _).toFun (freeOf (Quot.mk _ (freeOf m))))) =
               h.toFun (Quot.mk _ (freeOf (Quot.mk _ (freeOf m)))) at this
        erw [freeMap_of] at this
        change k'.toFun (Quot.mk _ (freeOf ((freeLift id).toFun (freeOf m)))) = _ at this
        erw [freeLift_of] at this
        exact this
      exact congrArg (fun t => t.toFun x) hhom

/-! ### Part 4c: Strict Obstruction for `F_2 = H_1(C / 2) = Tor_1(-, Z/2)` -/

private abbrev ZeroFunctor : Functor AbCat AbCat where
  obj _ := ZeroAbGrp
  map _ := AbHom.idAb ZeroAbGrp
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem zeroFunctor_is_lan_F2 :
    ∃ (ups2 : NatTrans (F2Functor.compCat iFreeFunctor)
        (ZeroFunctor.compCat (H0Functor.compCat iFreeFunctor))),
      IsLeftKanExt (H0Functor.compCat iFreeFunctor) (F2Functor.compCat iFreeFunctor) ZeroFunctor ups2 := by
  let ups2 : NatTrans (F2Functor.compCat iFreeFunctor)
      (ZeroFunctor.compCat (H0Functor.compCat iFreeFunctor)) := {
    app := fun _ => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
    naturality := fun _ => rfl
  }
  refine ⟨ups2, fun G α => ?_⟩
  let β : NatTrans ZeroFunctor G := {
    app := fun M => { toFun := fun _ => (G.obj M).zero
                      map_add := fun _ _ => ((G.obj M).zero_add _).symm }
    naturality := fun f => by
      apply abHom_ext; intro _
      exact abHom_map_zero (G.map f)
  }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext; intro S
    apply abHom_ext; intro a
    induction a using Quot.ind with | _ x =>
    have hx : x = h1CycleZero (deg0Complex (FreeAbGrp S)).toComplex := by
      apply Subtype.ext; cases x.val; rfl
    rw [hx]
    exact (abHom_map_zero (α.app S)).symm
  · intro β' _
    apply natTrans_ext; intro M
    apply abHom_ext; intro u
    cases u
    exact abHom_map_zero (β'.app M)

/-- Explicit 2-term free resolution of `Z/2Z`: `... -> 0 -> Z --(x2)--> Z`. -/
private def zmod2Res : AcyclicComplex where
  toComplex := {
    deg := fun n => match n with | 0 => FinIntGrp 1 | 1 => FinIntGrp 1 | _ + 2 => ZeroAbGrp
    d := fun n => match n with
      | 0 => { toFun := fun v i => v i + v i
               map_add := fun v w => funext fun i => by
                 change (v i + w i) + (v i + w i) = (v i + v i) + (w i + w i); omega }
      | 1 => { toFun := fun _ => (FinIntGrp 1).zero
               map_add := fun _ _ => ((FinIntGrp 1).zero_add _).symm }
      | _ + 2 => AbHom.idAb ZeroAbGrp
    d_sq := fun n x => by
      cases n with
      | zero => funext _; rfl
      | succ k => cases k <;> rfl
  }
  acyclic := fun n x hx => by
    cases n with
    | zero =>
      refine ⟨PUnit.unit, ?_⟩
      funext i
      have h0 := congrFun hx i
      change x i + x i = 0 at h0
      change 0 = x i
      omega
    | succ k =>
      refine ⟨PUnit.unit, ?_⟩
      cases x; rfl

private theorem f2_pres_zmod2_nontrivial :
    ∃ y : ((F2Functor.compCat PResFunctor).obj ZMod2Grp).Carrier,
      y ≠ ((F2Functor.compCat PResFunctor).obj ZMod2Grp).zero := by
  -- Map g : Z/2Z -> H_0(zmod2Res) sending false ↦ [0], true ↦ [1]
  let g : AbHom ZMod2Grp (H0Grp zmod2Res.toComplex) := {
    toFun := fun (b : Bool) => Quot.mk _ (fun _ => if b then 1 else 0)
    map_add := fun a b => by
      cases a <;> cases b
      · rfl
      · rfl
      · rfl
      · apply Quot.sound
        refine ⟨fun _ => -1, ?_⟩
        funext _; change (0 : Int) + -((1 : Int) + 1) = -1 + -1; omega
  }
  let φ : ChainMap (freeResComplex ZMod2Grp).toComplex zmod2Res.toComplex :=
    liftChainMap ZMod2Grp zmod2Res g
  -- Reverse chain map ψ : zmod2Res -> P_•(Z/2Z)
  have hker2 : (freeResStep ZMod2Grp 0).diff.toFun
      ((FreeAbGrp Bool).add (freeOf true) (freeOf true)) = ZMod2Grp.zero := by
    erw [(freeResStep ZMod2Grp 0).diff.map_add, freeLift_of]; rfl
  let ψ0 : AbHom (FinIntGrp 1) (FreeAbGrp Bool) := {
    toFun := fun v => zsmul (FreeAbGrp Bool) (v ⟨0, Nat.zero_lt_one⟩) (freeOf true)
    map_add := fun v w => zsmul_add_left (FreeAbGrp Bool) (v ⟨0, _⟩) (w ⟨0, _⟩) (freeOf true)
  }
  let k2gen : (freeResStep ZMod2Grp 1).Gen := ⟨(FreeAbGrp Bool).add (freeOf true) (freeOf true), hker2⟩
  let ψ1 : AbHom (FinIntGrp 1) (FreeAbGrp (freeResStep ZMod2Grp 1).Gen) := {
    toFun := fun v => zsmul (FreeAbGrp _) (v ⟨0, Nat.zero_lt_one⟩) (freeOf k2gen)
    map_add := fun v w => zsmul_add_left (FreeAbGrp _) (v ⟨0, _⟩) (w ⟨0, _⟩) (freeOf k2gen)
  }
  let ψ : ChainMap zmod2Res.toComplex (freeResComplex ZMod2Grp).toComplex := {
    f := fun n => match n with
      | 0 => ψ0
      | 1 => ψ1
      | k + 2 => { toFun := fun _ => ((freeResComplex ZMod2Grp).toComplex.deg (k + 2)).zero
                   map_add := fun _ _ => (((freeResComplex ZMod2Grp).toComplex.deg (k + 2)).zero_add _).symm }
    comm := fun n x => by
      cases n with
      | zero =>
        change ((freeResComplex ZMod2Grp).toComplex.d 0).toFun (zsmul _ (x ⟨0, _⟩) (freeOf k2gen)) =
          zsmul (FreeAbGrp Bool) (x ⟨0, _⟩ + x ⟨0, _⟩) (freeOf true)
        erw [abHom_map_zsmul, freeLift_of, zsmul_add_left]
        have hnat : ∀ k : Nat,
            zsmulNat (FreeAbGrp Bool) ((FreeAbGrp Bool).add (freeOf true) (freeOf true)) k =
            (FreeAbGrp Bool).add
              (zsmulNat (FreeAbGrp Bool) (freeOf true) k)
              (zsmulNat (FreeAbGrp Bool) (freeOf true) k) := by
          intro k
          induction k with
          | zero => exact ((FreeAbGrp Bool).zero_add _).symm
          | succ k ih =>
            change (FreeAbGrp Bool).add (zsmulNat (FreeAbGrp Bool) ((FreeAbGrp Bool).add (freeOf true) (freeOf true)) k)
                ((FreeAbGrp Bool).add (freeOf true) (freeOf true)) =
              (FreeAbGrp Bool).add ((FreeAbGrp Bool).add (zsmulNat (FreeAbGrp Bool) (freeOf true) k) (freeOf true))
                ((FreeAbGrp Bool).add (zsmulNat (FreeAbGrp Bool) (freeOf true) k) (freeOf true))
            rw [ih]
            let u := zsmulNat (FreeAbGrp Bool) (freeOf true) k
            let t := freeOf true
            change (FreeAbGrp Bool).add ((FreeAbGrp Bool).add u u) ((FreeAbGrp Bool).add t t) =
              (FreeAbGrp Bool).add ((FreeAbGrp Bool).add u t) ((FreeAbGrp Bool).add u t)
            rw [(FreeAbGrp Bool).add_assoc u u ((FreeAbGrp Bool).add t t),
                ← (FreeAbGrp Bool).add_assoc u t t,
                (FreeAbGrp Bool).add_comm u t,
                (FreeAbGrp Bool).add_assoc t u t,
                ← (FreeAbGrp Bool).add_assoc u t ((FreeAbGrp Bool).add u t),
                (FreeAbGrp Bool).add_comm u t]
        cases x ⟨0, Nat.zero_lt_one⟩ with
        | ofNat k => exact hnat k
        | negSucc k =>
          change (FreeAbGrp Bool).neg (zsmulNat (FreeAbGrp Bool) ((FreeAbGrp Bool).add (freeOf true) (freeOf true)) (k + 1)) =
            (FreeAbGrp Bool).add ((FreeAbGrp Bool).neg (zsmulNat (FreeAbGrp Bool) (freeOf true) (k + 1)))
              ((FreeAbGrp Bool).neg (zsmulNat (FreeAbGrp Bool) (freeOf true) (k + 1)))
          rw [hnat (k + 1), ab_neg_add]
      | succ k => cases k <;> exact abHom_map_zero _
  }
  -- Show φ ∘ ψ ~ id on zmod2Res!
  have hcomp_htpy : ChainHomotopic (ChainMap.compCh φ ψ) (ChainMap.idCh zmod2Res.toComplex) := by
    have hq0 : Quot.mk (H0Rel zmod2Res.toComplex) (((φ.f 0).toFun (ψ0.toFun (fun _ => 1)))) =
        Quot.mk (H0Rel zmod2Res.toComplex) (fun _ => 1) := by
      erw [liftChainMapData_zero ZMod2Grp zmod2Res g]
      change g.toFun ((freeResStep ZMod2Grp 0).diff.toFun (zsmul _ 1 (freeOf true))) = _
      erw [zsmul_one, freeLift_of]; rfl
    rcases h0Rel_of_quot_eq zmod2Res.toComplex hq0 with ⟨kvec, hkvec⟩
    let k : Int := kvec ⟨0, Nat.zero_lt_one⟩
    have h0_at_1 : ((AbHom.compAb (φ.f 0) ψ0).toFun (fun _ => 1)) ⟨0, Nat.zero_lt_one⟩ - 1 = k + k := by
      have := congrFun hkvec ⟨0, Nat.zero_lt_one⟩
      change ((AbHom.compAb (φ.f 0) ψ0).toFun (fun _ => 1)) ⟨0, Nat.zero_lt_one⟩ + -1 = k + k at this
      omega
    let h0 : AbHom (FinIntGrp 1) (FinIntGrp 1) := {
      toFun := fun v _ => k * v ⟨0, Nat.zero_lt_one⟩
      map_add := fun v w => funext fun _ => Int.mul_add k (v ⟨0, _⟩) (w ⟨0, _⟩)
    }
    have hlin1 : ∀ (F : AbHom (FinIntGrp 1) (FinIntGrp 1)) (v : Fin 1 → Int),
        F.toFun v ⟨0, Nat.zero_lt_one⟩ = F.toFun (fun _ => 1) ⟨0, Nat.zero_lt_one⟩ * v ⟨0, Nat.zero_lt_one⟩ := by
      intro F v
      have hnat : ∀ n : Nat,
          F.toFun (fun _ => Int.ofNat n) ⟨0, Nat.zero_lt_one⟩ =
          F.toFun (fun _ => 1) ⟨0, Nat.zero_lt_one⟩ * Int.ofNat n := by
        intro n
        induction n with
        | zero =>
          have hz : (fun _ : Fin 1 => Int.ofNat 0) = (FinIntGrp 1).zero := rfl
          rw [hz, abHom_map_zero]; change 0 = _ * 0; omega
        | succ n ih =>
          have hn1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
            change ((n + 1 : Nat) : Int) = (n : Int) + 1; omega
          have hsp : (fun _ : Fin 1 => Int.ofNat (n + 1)) =
              (FinIntGrp 1).add (fun _ => Int.ofNat n) (fun _ => 1) := funext fun _ => hn1
          erw [hsp, F.map_add]; change F.toFun (fun _ => Int.ofNat n) ⟨0, _⟩ + F.toFun (fun _ => 1) ⟨0, _⟩ = _
          rw [ih, hn1, Int.mul_add, Int.mul_one]
      have hv : v = fun _ => v ⟨0, Nat.zero_lt_one⟩ := funext fun i => by
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); rw [hi]
      have hfe := congrArg (fun t => F.toFun t ⟨0, Nat.zero_lt_one⟩) hv
      rw [hfe]
      cases v ⟨0, Nat.zero_lt_one⟩ with
      | ofNat n => exact hnat n
      | negSucc n =>
        have hneg : (fun _ : Fin 1 => Int.negSucc n) = (FinIntGrp 1).neg (fun _ => Int.ofNat (n + 1)) :=
          funext fun _ => Int.negSucc_eq n
        erw [hneg, abHom_map_neg]
        change -(F.toFun (fun _ => Int.ofNat (n + 1)) ⟨0, _⟩) = _
        rw [hnat (n + 1), Int.negSucc_eq, Int.mul_neg]; rfl
    refine ⟨fun n => match n with
      | 0 => h0
      | k + 1 => { toFun := fun _ => (zmod2Res.toComplex.deg (k + 2)).zero
                   map_add := fun _ _ => ((zmod2Res.toComplex.deg (k + 2)).zero_add _).symm },
      fun x => ?_, fun n x => ?_⟩
    · funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi
      change ((AbHom.compAb (φ.f 0) ψ0).toFun x) ⟨0, _⟩ + -x ⟨0, _⟩ =
             k * x ⟨0, _⟩ + k * x ⟨0, _⟩
      erw [hlin1 (AbHom.compAb (φ.f 0) ψ0) x]
      have hval : ((AbHom.compAb (φ.f 0) ψ0).toFun (fun _ => 1)) ⟨0, Nat.zero_lt_one⟩ = 1 + (k + k) := by omega
      erw [hval, Int.add_mul, Int.one_mul, Int.add_mul]
      omega
    · cases n with
      | zero =>
        funext i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi
        have hcomm1 := congrFun ((ChainMap.compCh φ ψ).comm 0 (fun _ => 1)) ⟨0, Nat.zero_lt_one⟩
        change ((AbHom.compAb (φ.f 1) ψ1).toFun (fun _ => 1)) ⟨0, _⟩ + ((AbHom.compAb (φ.f 1) ψ1).toFun (fun _ => 1)) ⟨0, _⟩ =
               ((AbHom.compAb (φ.f 0) ψ0).toFun (fun _ => 1 + 1)) ⟨0, _⟩ at hcomm1
        erw [hlin1 (AbHom.compAb (φ.f 0) ψ0) (fun _ => 1 + 1)] at hcomm1
        have h0val : ((AbHom.compAb (φ.f 0) ψ0).toFun (fun _ => 1)) ⟨0, Nat.zero_lt_one⟩ = 1 + (k + k) := by omega
        erw [h0val] at hcomm1
        have h1eq : ((AbHom.compAb (φ.f 1) ψ1).toFun (fun _ => 1)) ⟨0, Nat.zero_lt_one⟩ = 1 + (k + k) := by omega
        change ((AbHom.compAb (φ.f 1) ψ1).toFun x) ⟨0, _⟩ + -x ⟨0, _⟩ =
               0 + k * (x ⟨0, _⟩ + x ⟨0, _⟩)
        erw [hlin1 (AbHom.compAb (φ.f 1) ψ1) x, h1eq, Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_add]
        omega
      | succ _ => rfl
  -- Non-zero cycle in H_1(zmod2Res / 2)
  let c : H1Mod2Cycle zmod2Res.toComplex := ⟨fun _ => 1, ⟨fun _ => 1, rfl⟩⟩
  let y : ((F2Functor.compCat PResFunctor).obj ZMod2Grp).Carrier :=
    (F2Functor.map (Quot.mk _ ψ)).toFun (Quot.mk _ c)
  refine ⟨y, fun hy0 => ?_⟩
  have hback : (F2Functor.map (Quot.mk _ φ)).toFun y = Quot.mk (H1Mod2Rel zmod2Res.toComplex) c := by
    have hfc : AbHom.compAb (F2Functor.map (Quot.mk (@ChainHomotopic _ _) φ))
        (F2Functor.map (Quot.mk (@ChainHomotopic _ _) ψ)) =
        F2Functor.map (KAbCat.comp (Quot.mk (@ChainHomotopic _ _) φ) (Quot.mk (@ChainHomotopic _ _) ψ)) :=
      (F2Functor.map_comp (Quot.mk (@ChainHomotopic _ _) φ) (Quot.mk (@ChainHomotopic _ _) ψ)).symm
    change (AbHom.compAb (F2Functor.map (Quot.mk (@ChainHomotopic _ _) φ))
      (F2Functor.map (Quot.mk (@ChainHomotopic _ _) ψ))).toFun (Quot.mk _ c) = _
    rw [hfc]
    have hcomp_eq : KAbCat.comp (Quot.mk (@ChainHomotopic _ _) φ) (Quot.mk (@ChainHomotopic _ _) ψ) =
        KAbCat.id zmod2Res := Quot.sound hcomp_htpy
    rw [hcomp_eq]; erw [F2Functor.map_id]; rfl
  erw [hy0, abHom_map_zero] at hback
  rcases h1Mod2Rel_of_quot_eq zmod2Res.toComplex hback.symm with ⟨_, z, hz⟩
  have h1 := congrFun hz ⟨0, Nat.zero_lt_one⟩
  change (1 : Int) + -(0 : Int) = 0 + (z ⟨0, _⟩ + z ⟨0, _⟩) at h1
  omega

private theorem part4_homological_instantiation :
    ∃ (Q : Functor KAbCat AbCat) (L : Functor AbCat KAbCat)
      (adj : Adjunction L Q) (i : Functor FreeAbCat KAbCat)
      (F1 F2 : Functor KAbCat AbCat),
      (∀ C : AcyclicComplex, (Q.obj C).Carrier = Quot (H0Rel C.toComplex)) ∧
      (∀ S : Type, i.obj S = deg0Complex (FreeAbGrp S)) ∧
      (∀ M : AbGrp, ∃ inv : AbHom (Q.obj (L.obj M)) M,
        AbHom.compAb (adj.unit.app M) inv = AbHom.idAb (Q.obj (L.obj M)) ∧
        AbHom.compAb inv (adj.unit.app M) = AbHom.idAb M) ∧
      (∀ S : Type, ∃ iso : CatIso KAbCat (L.obj (Q.obj (i.obj S))) (i.obj S),
        iso.hom = adj.counit.app (i.obj S)) ∧
      (∀ C : AcyclicComplex, (F1.obj C).Carrier = Quot (H0Mod2Rel C.toComplex)) ∧
      (∃ (ups1 : NatTrans (F1.compCat i) ((F1.compCat L).compCat (Q.compCat i))),
        IsLeftKanExt (Q.compCat i) (F1.compCat i) (F1.compCat L) ups1) ∧
      (∀ C : AcyclicComplex, (F2.obj C).Carrier = Quot (H1Mod2Rel C.toComplex)) ∧
      (∃ (H2 : Functor AbCat AbCat) (ups2 : NatTrans (F2.compCat i) (H2.compCat (Q.compCat i))),
        IsLeftKanExt (Q.compCat i) (F2.compCat i) H2 ups2 ∧
        (∀ x : (H2.obj ZMod2Grp).Carrier, x = (H2.obj ZMod2Grp).zero) ∧
        (∃ y : ((F2.compCat L).obj ZMod2Grp).Carrier, y ≠ ((F2.compCat L).obj ZMod2Grp).zero) ∧
        ¬ Nonempty (NatIso H2 (F2.compCat L))) := by
  refine ⟨H0Functor, PResFunctor, adjPResH0, iFreeFunctor, F1Functor, F2Functor,
          fun _ => rfl, fun _ => rfl,
          fun M => ⟨unitPResInv M, unitPRes_hom_inv M, unitPRes_inv_hom M⟩,
          fun S => ⟨counitFreeIso S, rfl⟩,
          fun _ => rfl, ?_, fun _ => rfl, ?_⟩
  · have hp2 := (part2_comparison_and_agreement FreeAbCat KAbCat AbCat AbCat
      PResFunctor H0Functor adjPResH0 iFreeFunctor counitFreeIso (fun _ => rfl) F1Functor).2
      freeAbGen f1_preserves_freeAbGen_coeq
    exact ⟨_, hp2.1⟩
  · rcases zeroFunctor_is_lan_F2 with ⟨ups2, hLan2⟩
    refine ⟨ZeroFunctor, ups2, hLan2, fun x => by cases x; rfl, f2_pres_zmod2_nontrivial, ?_⟩
    rintro ⟨iso⟩
    rcases f2_pres_zmod2_nontrivial with ⟨y, hy⟩
    apply hy
    have h1 := congrArg (fun t => t.toFun y) (iso.hom_inv ZMod2Grp)
    change (iso.hom.app ZMod2Grp).toFun ((iso.inv.app ZMod2Grp).toFun y) = y at h1
    have hu : (iso.inv.app ZMod2Grp).toFun y = PUnit.unit := by cases ((iso.inv.app ZMod2Grp).toFun y); rfl
    erw [hu, abHom_map_zero] at h1
    exact h1.symm

end

end OMA.P_mo_472619

/-! ### Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_472619.main :=
  ⟨OMA.P_mo_472619.part1_ran_via_left_adjoint,
   OMA.P_mo_472619.part2_comparison_and_agreement,
   OMA.P_mo_472619.part3_animation_equiv,
   OMA.P_mo_472619.part4_homological_instantiation⟩
