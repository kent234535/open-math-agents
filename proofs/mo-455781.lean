import OMAStatements.S_mo_455781
import Mathlib.Init

/-!
# Proof of MO-455781: Preservation of (Co)limits under Taking Derived Categories

Complete, self-contained constructive proof of `OMA.S_mo_455781.main` using only
`Mathlib.Init` (zero `Classical.choice`):
- Section 1: Basic `QVec`, `QLinMap`, `PolyQ`, and `PolyModHom` utilities.
- Section 2: Part 1 — `catRat` is the exact 1-categorical colimit of `spanDiagram`.
- Section 3: Part 2 — 1-categorical module limit equivalence `Mod(Q) ~= lim Mod(A_i)`.
- Section 4: Part 3 — Koszul resolution quasi-isomorphism and `H^*(rHomPolyQ)`.
- Section 5: Part 4 — Homotopy pullback `H^*(holimRHom)` and `¬ IsQiso comparisonMap`.
- Section 6: Part 5 — Constructive brick rigidity in `D(Q)` and non-equivalence.
-/

open OMA.S_mo_455781

/-! ### Section 1: Basic `QVec`, `QLinMap`, `PolyQ`, and `PolyModHom` utilities -/

private lemma qvec_add_zero (V : QVec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma qvec_smul_zero (V : QVec) (c : Rat) : V.smul c V.zero = V.zero := by
  have h1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (fun t => V.add t (V.neg (V.smul c V.zero))) h1
  rw [V.add_assoc, V.add_neg, qvec_add_zero] at h2
  exact h2

private lemma qvec_zero_smul (V : QVec) (x : V.Carrier) : V.smul 0 x = V.zero := by
  have h1 : V.add (V.smul 0 x) (V.smul 0 x) = V.smul 0 x := by
    rw [← V.add_smul, Rat.add_zero]
  have h2 := congrArg (fun t => V.add t (V.neg (V.smul 0 x))) h1
  rw [V.add_assoc, V.add_neg, qvec_add_zero] at h2
  exact h2

private lemma qvec_map_zero {V W : QVec} (f : QLinMap V W) : f.toFun V.zero = W.zero := by
  have h1 : W.add (f.toFun V.zero) (f.toFun V.zero) = f.toFun V.zero := by
    rw [← f.map_add, V.zero_add]
  have h2 := congrArg (fun t => W.add t (W.neg (f.toFun V.zero))) h1
  rw [W.add_assoc, W.add_neg, qvec_add_zero] at h2
  exact h2

private lemma qlin_ext {V W : QVec} {f g : QLinMap V W}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [QLinMap.mk.injEq]
  exact funext h

private lemma poly_ext {p q : PolyQ} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  simp only [PolyQ.mk.injEq]
  exact funext h

private lemma polymodhom_ext {M : ModPoly} {f g : PolyModHom M}
    (h : ∀ p, f.lin.toFun p = g.lin.toFun p) : f = g := by
  cases f; cases g
  simp only [PolyModHom.mk.injEq]
  exact qlin_ext h

private def polyDivX (p : PolyQ) : PolyQ where
  coeff := fun k => p.coeff (k + 1)
  supportBound := by
    rcases p.supportBound with ⟨N, hN⟩
    exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩

private lemma poly_decomp (p : PolyQ) :
    p = PolyQ.add (PolyQ.smul p.evalZero (PolyQ.const 1)) (PolyQ.mulX (polyDivX p)) := by
  apply poly_ext
  intro k
  cases k with
  | zero =>
    show p.coeff 0 = p.coeff 0 * 1 + 0
    grind
  | succ m =>
    show p.coeff (m + 1) = p.coeff 0 * 0 + p.coeff (m + 1)
    grind

private lemma polymodhom_resMod_apply {V : QVec} (f : PolyModHom (resMod V)) (p : PolyQ) :
    f.lin.toFun p = V.smul p.evalZero (f.lin.toFun (PolyQ.const 1)) := by
  have hp : (p : qVecPoly.Carrier) =
      qVecPoly.add (qVecPoly.smul p.evalZero (PolyQ.const 1)) (PolyQ.mulX (polyDivX p)) :=
    poly_decomp p
  have h1 : f.lin.toFun p =
      V.add (V.smul p.evalZero (f.lin.toFun (PolyQ.const 1))) (f.lin.toFun (PolyQ.mulX (polyDivX p))) :=
    (congrArg f.lin.toFun hp).trans
      ((f.lin.map_add _ _).trans (congrArg (fun t => V.add t _) (f.lin.map_smul _ _)))
  rw [f.comm_X] at h1
  exact h1.trans (qvec_add_zero V _)

private lemma polymodhom_resMod_zero_eq (f : PolyModHom (resMod qVecZero)) :
    f = (qVecPolyModHom (resMod qVecZero)).zero := by
  apply polymodhom_ext
  intro _
  rfl

private def mkResRatHom (q : Rat) : PolyModHom (resMod qVecRat) where
  lin :=
    { toFun := fun p => q * p.evalZero
      map_add := fun p₁ p₂ => Rat.mul_add q p₁.evalZero p₂.evalZero
      map_smul := fun c p => by
        show q * (c * p.evalZero) = c * (q * p.evalZero)
        rw [← Rat.mul_assoc, Rat.mul_comm q c, Rat.mul_assoc] }
  comm_X := fun _ => Rat.mul_zero q

private lemma resRatHom_eq_mk (f : PolyModHom (resMod qVecRat)) :
    f = mkResRatHom (f.lin.toFun (PolyQ.const 1)) := by
  apply polymodhom_ext
  intro p
  have h := polymodhom_resMod_apply f p
  let q : Rat := f.lin.toFun (PolyQ.const 1)
  show f.lin.toFun p = q * p.evalZero
  rw [h]
  exact Rat.mul_comm p.evalZero q

private lemma cohom_eq_zero_of_subsingleton (X : CochainQ) (n : Int)
    (hsub : ∀ a b : (X.obj n).Carrier, a = b) (x : Cohom X n) :
    x = (cohomQVec X n).zero := by
  refine Quot.inductionOn x (fun c => ?_)
  show Quot.mk (CoboundaryRel X n) c = Quot.mk (CoboundaryRel X n) (cocycleZero X n)
  congr 1
  apply Subtype.ext
  exact hsub c.1 (X.obj n).zero

private lemma carrier_subsingleton_of_eq_zero {V : QVec} (h : V = qVecZero)
    (a b : V.Carrier) : a = b := by
  subst h
  rfl

private lemma carrier_subsingleton_of_eq {V W : QVec} (h : V = W)
    (hW : ∀ a b : W.Carrier, a = b) (a b : V.Carrier) : a = b := by
  subst h
  exact hW a b

private lemma transport_cochain_eq_iff (X : CochainQ) {a b : Int} (hab : a = b)
    (x : (X.obj a).Carrier) (y : (X.obj b).Carrier) :
    (hab ▸ x) = y ↔ x = (hab.symm ▸ y) := by
  cases hab
  rfl

private lemma transport_zero (X : CochainQ) {a b : Int} (hab : a = b) :
    (hab ▸ (X.obj a).zero) = (X.obj b).zero := by
  cases hab
  rfl

private lemma transport_eq_zero_iff (X : CochainQ) {a b : Int} (hab : a = b)
    (x : (X.obj a).Carrier) :
    (hab ▸ x) = (X.obj b).zero ↔ x = (X.obj a).zero := by
  cases hab
  rfl

/-! ### Section 2: Part 1 — 1-Categorical Colimit in `QLinearCat` -/

private lemma functor_comp_id_right {A B : QLinearCat} (F : QLinearFunctor A B) :
    F.comp (QLinearFunctor.id A) = F := by
  cases F
  rfl

private lemma qlinearFunctor_catRat_ext {C : QLinearCat}
    {F G : QLinearFunctor catRat C}
    (hobj : F.obj () = G.obj ())
    (hmap : ∀ q : Rat,
      F.map (X := ()) (Y := ()) q =
      (congrArg (fun x => (C.Hom x x).Carrier) hobj.symm) ▸ G.map (X := ()) (Y := ()) q) :
    F = G := by
  have hobjFun : F.obj = G.obj := by
    funext u; cases u; exact hobj
  cases F with
  | mk o1 m1 _ _ _ _ =>
    cases G with
    | mk o2 m2 _ _ _ _ =>
      dsimp only at hobjFun hobj hmap
      cases hobjFun
      have hm : @m1 = @m2 := by
        funext X Y q
        cases X; cases Y
        exact hmap q
      cases hm
      rfl

private theorem part1_colimit :
    ∀ (C : QLinearCat)
      (F0 : QLinearFunctor (spanDiagram .i0) C)
      (F1 : QLinearFunctor (spanDiagram .i1) C)
      (F2 : QLinearFunctor (spanDiagram .i2) C),
      F1.comp (spanTransition .i0 .i1 trivial) = F0 →
      F2.comp (spanTransition .i0 .i2 trivial) = F0 →
      ∃ H : QLinearFunctor catRat C,
        H.comp (QLinearFunctor.id catRat) = F1 ∧
        H.comp (QLinearFunctor.id catRat) = F2 ∧
        H.comp evalZeroFunctor = F0 ∧
        ∀ H' : QLinearFunctor catRat C,
          H'.comp (QLinearFunctor.id catRat) = F1 → H' = H := by
  intro C F0 F1 F2 h1 h2
  have h12 : F1.comp evalZeroFunctor = F2.comp evalZeroFunctor := h1.trans h2.symm
  have hF12 : F1 = F2 := by
    have hobj : F1.obj () = F2.obj () := congrArg (fun F => F.obj ()) h12
    apply qlinearFunctor_catRat_ext hobj
    intro q
    cases F1 with
    | mk o1 m1 mid1 mc1 ma1 ms1 =>
      cases F2 with
      | mk o2 m2 mid2 mc2 ma2 ms2 =>
        dsimp only at h12 hobj
        have hobjFun : o1 = o2 := by funext u; cases u; exact hobj
        cases hobjFun
        simp only [QLinearFunctor.comp, evalZeroFunctor, QLinearFunctor.mk.injEq] at h12
        have h12' := eq_of_heq h12.2
        have hmq := congrFun (congrFun (congrFun h12' ()) ()) (PolyQ.const q)
        exact hmq
  refine ⟨F1, functor_comp_id_right F1, (functor_comp_id_right F1).trans hF12, h1, ?_⟩
  intro H' hH'
  exact (functor_comp_id_right H').symm.trans hH'

/-! ### Section 3: Part 2 — 1-Categorical Module Limit Equivalence -/

private theorem part2_modLimit_equiv :
    (∀ (V W : QVec), IsBijective (@modLimitDiagHom V W)) ∧
    (∀ X : ModLimitObj,
      ∃ (V : QVec) (α : ModLimitHom (modLimitDiagObj V) X)
        (β : ModLimitHom X (modLimitDiagObj V)),
        (∀ x, β.f1.toFun (α.f1.toFun x) = x) ∧
        (∀ x, β.f2.toFun (α.f2.toFun x) = x) ∧
        (∀ y, α.f1.toFun (β.f1.toFun y) = y) ∧
        (∀ y, α.f2.toFun (β.f2.toFun y) = y)) := by
  constructor
  · intro V W
    constructor
    · intro f g hfg
      exact congrArg ModLimitHom.f1 hfg
    · intro φ
      refine ⟨φ.f1, ?_⟩
      have hf : φ.f1 = φ.f2 := qlin_ext (fun x => φ.comm x)
      cases φ with
      | mk f1 f2 comm =>
        dsimp only at hf
        cases hf
        rfl
  · intro X
    refine ⟨X.M1,
      { f1 := QLinMap.id X.M1, f2 := X.iso.toMap, comm := fun _ => rfl },
      { f1 := QLinMap.id X.M1, f2 := X.iso.invMap, comm := fun x => (X.iso.left_inv x).symm },
      fun _ => rfl, fun x => X.iso.left_inv x, fun _ => rfl, fun y => X.iso.right_inv y⟩

/-! ### Section 4: Part 3 — Koszul Resolution & `H^*(rHomPolyQ)` -/

private def cohomUnit0ToRat : Cohom unitCochain 0 → Rat :=
  Quot.lift (fun c => (c.1 : Rat)) (by
    intro a b hab
    rcases hab with ⟨w, hw⟩
    have h0 : (unitCochain.d (0 - 1)).toFun w = (unitCochain.obj (0 - 1 + 1)).zero := rfl
    rw [h0] at hw
    have hw' : (unitCochain.obj 0).add a.1 ((unitCochain.obj 0).neg b.1) = (unitCochain.obj 0).zero :=
      (transport_eq_zero_iff unitCochain (Int.sub_add_cancel (0 : Int) 1).symm _).mp hw.symm
    let av : Rat := a.1
    let bv : Rat := b.1
    change av + (-bv) = (0 : Rat) at hw'
    show av = bv
    grind)

private lemma koszulAug_qiso : IsQiso koszulAug := by
  intro n
  by_cases h0 : n = 0
  · subst h0
    constructor
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
      intro hab
      have hev : a.1.evalZero = b.1.evalZero := congrArg cohomUnit0ToRat hab
      apply Quot.sound
      let diff : PolyQ := PolyQ.add a.1 (PolyQ.neg b.1)
      let w : (koszulBase.obj (0 - 1)).Carrier := polyDivX diff
      refine ⟨w, ?_⟩
      have hdiff0 : diff.evalZero = 0 := by
        show a.1.evalZero + (-b.1.evalZero) = 0
        rw [hev]
        grind
      have hmul : PolyQ.mulX (polyDivX diff) = diff := by
        apply poly_ext
        intro k
        cases k with
        | zero =>
          show (0 : Rat) = diff.coeff 0
          exact hdiff0.symm
        | succ m =>
          rfl
      exact hmul
    · intro y
      refine Quot.inductionOn y (fun b => ?_)
      refine ⟨Quot.mk (CoboundaryRel koszulBase 0) ⟨PolyQ.const b.1, rfl⟩, ?_⟩
      show Quot.mk (CoboundaryRel unitCochain 0) ⟨(PolyQ.const b.1).evalZero, rfl⟩ =
        Quot.mk (CoboundaryRel unitCochain 0) b
      congr 1
  · by_cases hm1 : n = -1
    · subst hm1
      have hdom : ∀ x : Cohom koszulBase (-1), x = (cohomQVec koszulBase (-1)).zero := by
        intro x
        refine Quot.inductionOn x (fun c => ?_)
        show Quot.mk _ c = Quot.mk _ (cocycleZero koszulBase (-1))
        congr 1
        apply Subtype.ext
        have hc : PolyQ.mulX c.1 = PolyQ.zero := c.2
        apply poly_ext
        intro k
        exact congrArg (fun p => p.coeff (k + 1)) hc
      have hcod : ∀ y : Cohom unitCochain (-1), y = (cohomQVec unitCochain (-1)).zero :=
        cohom_eq_zero_of_subsingleton unitCochain (-1) (fun _ _ => rfl)
      constructor
      · intro x y _; rw [hdom x, hdom y]
      · intro y
        refine ⟨(cohomQVec koszulBase (-1)).zero, ?_⟩
        exact (hcod _).trans (hcod y).symm
    · have hdom : ∀ x : Cohom koszulBase n, x = (cohomQVec koszulBase n).zero := by
        apply cohom_eq_zero_of_subsingleton koszulBase n
        have hcond : ¬ (n = -1 ∨ n = 0) := by omega
        have hobj : koszulBase.obj n = qVecZero := by simp [koszulBase, hcond]
        exact carrier_subsingleton_of_eq_zero hobj
      have hcod : ∀ y : Cohom unitCochain n, y = (cohomQVec unitCochain n).zero := by
        apply cohom_eq_zero_of_subsingleton unitCochain n
        have hobj : unitCochain.obj n = qVecZero := by simp [unitCochain, h0]
        exact carrier_subsingleton_of_eq_zero hobj
      constructor
      · intro x y _; rw [hdom x, hdom y]
      · intro y
        refine ⟨(cohomQVec koszulBase n).zero, ?_⟩
        exact (hcod _).trans (hcod y).symm

private def rHomCohom0Iso : QLinIso (cohomQVec rHomPolyQ 0) qVecRat where
  toMap :=
    { toFun := Quot.lift (fun c => c.1.1.lin.toFun (PolyQ.const 1)) (by
        intro a b hab
        rcases hab with ⟨w, hw⟩
        have h0 : (rHomPolyQ.d (0 - 1)).toFun w = (rHomPolyQ.obj (0 - 1 + 1)).zero := rfl
        rw [h0] at hw
        have hw' : (rHomPolyQ.obj 0).add a.1 ((rHomPolyQ.obj 0).neg b.1) = (rHomPolyQ.obj 0).zero :=
          (transport_eq_zero_iff rHomPolyQ (Int.sub_add_cancel (0 : Int) 1).symm _).mp hw.symm
        have h1 := congrArg (fun p => p.1.lin.toFun (PolyQ.const 1)) hw'
        let av : Rat := a.1.1.lin.toFun (PolyQ.const 1)
        let bv : Rat := b.1.1.lin.toFun (PolyQ.const 1)
        change av + (-bv) = (0 : Rat) at h1
        show av = bv
        grind)
      map_add := fun x y =>
        Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))
      map_smul := fun _ x =>
        Quot.inductionOn x (fun _ => rfl) }
  invMap :=
    { toFun := fun q =>
        Quot.mk (CoboundaryRel rHomPolyQ 0)
          ⟨(mkResRatHom q, (qVecPolyModHom (resMod qVecZero)).zero), rfl⟩
      map_add := fun q₁ q₂ => by
        show Quot.mk _ _ = Quot.mk _ _
        congr 1; apply Subtype.ext; apply Prod.ext
        · apply polymodhom_ext; intro p
          exact Rat.add_mul q₁ q₂ p.evalZero
        · exact (polymodhom_resMod_zero_eq _).symm
      map_smul := fun c q => by
        show Quot.mk _ _ = Quot.mk _ _
        congr 1; apply Subtype.ext; apply Prod.ext
        · apply polymodhom_ext; intro p
          exact Rat.mul_assoc c q p.evalZero
        · exact (polymodhom_resMod_zero_eq _).symm }
  left_inv := fun x => by
    refine Quot.inductionOn x (fun c => ?_)
    show Quot.mk _ _ = Quot.mk _ c
    congr 1; apply Subtype.ext; apply Prod.ext
    · exact (resRatHom_eq_mk c.1.1).symm
    · exact (polymodhom_resMod_zero_eq c.1.2).symm
  right_inv := fun q => by
    let qv : Rat := q
    show qv * 1 = qv
    exact Rat.mul_one qv

private def rHomCohom1Iso : QLinIso (cohomQVec rHomPolyQ 1) qVecRat where
  toMap :=
    { toFun := Quot.lift (fun c => c.1.2.lin.toFun (PolyQ.const 1)) (by
        intro a b hab
        rcases hab with ⟨w, hw⟩
        have h0 : (rHomPolyQ.d (1 - 1)).toFun w = (rHomPolyQ.obj (1 - 1 + 1)).zero := rfl
        rw [h0] at hw
        have hw' : (rHomPolyQ.obj 1).add a.1 ((rHomPolyQ.obj 1).neg b.1) = (rHomPolyQ.obj 1).zero :=
          (transport_eq_zero_iff rHomPolyQ (Int.sub_add_cancel (1 : Int) 1).symm _).mp hw.symm
        have h1 := congrArg (fun p => p.2.lin.toFun (PolyQ.const 1)) hw'
        let av : Rat := a.1.2.lin.toFun (PolyQ.const 1)
        let bv : Rat := b.1.2.lin.toFun (PolyQ.const 1)
        change av + (-bv) = (0 : Rat) at h1
        show av = bv
        grind)
      map_add := fun x y =>
        Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))
      map_smul := fun _ x =>
        Quot.inductionOn x (fun _ => rfl) }
  invMap :=
    { toFun := fun q =>
        Quot.mk (CoboundaryRel rHomPolyQ 1)
          ⟨((qVecPolyModHom (resMod qVecZero)).zero, mkResRatHom q), rfl⟩
      map_add := fun q₁ q₂ => by
        show Quot.mk _ _ = Quot.mk _ _
        congr 1; apply Subtype.ext; apply Prod.ext
        · exact (polymodhom_resMod_zero_eq _).symm
        · apply polymodhom_ext; intro p
          exact Rat.add_mul q₁ q₂ p.evalZero
      map_smul := fun c q => by
        show Quot.mk _ _ = Quot.mk _ _
        congr 1; apply Subtype.ext; apply Prod.ext
        · exact (polymodhom_resMod_zero_eq _).symm
        · apply polymodhom_ext; intro p
          exact Rat.mul_assoc c q p.evalZero }
  left_inv := fun x => by
    refine Quot.inductionOn x (fun c => ?_)
    show Quot.mk _ _ = Quot.mk _ c
    congr 1; apply Subtype.ext; apply Prod.ext
    · exact (polymodhom_resMod_zero_eq c.1.1).symm
    · exact (resRatHom_eq_mk c.1.2).symm
  right_inv := fun q => by
    let qv : Rat := q
    show qv * 1 = qv
    exact Rat.mul_one qv

private lemma rHomPolyQ_cohom_vanish (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1)
    (x : Cohom rHomPolyQ n) : x = (cohomQVec rHomPolyQ n).zero := by
  apply cohom_eq_zero_of_subsingleton rHomPolyQ n
  have h1' : n - 1 ≠ 0 := by omega
  have hu0 : unitCochain.obj n = qVecZero := by simp [unitCochain, h0]
  have hu1 : unitCochain.obj (n - 1) = qVecZero := by simp [unitCochain, h1']
  have hobj : rHomPolyQ.obj n =
      qVecProd (qVecPolyModHom (resMod qVecZero)) (qVecPolyModHom (resMod qVecZero)) := by
    simp only [rHomPolyQ, hu0, hu1]
  refine carrier_subsingleton_of_eq hobj (fun a b => ?_)
  apply Prod.ext
  · exact (polymodhom_resMod_zero_eq a.1).trans (polymodhom_resMod_zero_eq b.1).symm
  · exact (polymodhom_resMod_zero_eq a.2).trans (polymodhom_resMod_zero_eq b.2).symm

private theorem part3_koszul_and_rHom :
    IsQiso koszulAug ∧
    Nonempty (QLinIso (cohomQVec rHomPolyQ 0) qVecRat) ∧
    Nonempty (QLinIso (cohomQVec rHomPolyQ 1) qVecRat) ∧
    (∀ n : Int, n ≠ 0 → n ≠ 1 → ∀ x : Cohom rHomPolyQ n, x = (cohomQVec rHomPolyQ n).zero) :=
  ⟨koszulAug_qiso, ⟨rHomCohom0Iso⟩, ⟨rHomCohom1Iso⟩, rHomPolyQ_cohom_vanish⟩

/-! ### Section 5: Part 4 — Homotopy Pullback `H^*(holimRHom)` & Non-Quasi-Isomorphism -/

private def holimH0ToRat : Cohom holimRHom 0 → Rat :=
  Quot.lift (fun c => (c.1.1.1 : Rat)) (by
    intro a b hab
    rcases hab with ⟨w, hw⟩
    have h0 : (holimRHom.d (0 - 1)).toFun w = (holimRHom.obj (0 - 1 + 1)).zero := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact polymodhom_resMod_zero_eq _
        · exact polymodhom_resMod_zero_eq _
    rw [h0] at hw
    have hw' : (holimRHom.obj 0).add a.1 ((holimRHom.obj 0).neg b.1) = (holimRHom.obj 0).zero :=
      (transport_eq_zero_iff holimRHom (Int.sub_add_cancel (0 : Int) 1).symm _).mp hw.symm
    have h1 := congrArg (fun p => (p.1.1 : Rat)) hw'
    let av : Rat := a.1.1.1
    let bv : Rat := b.1.1.1
    change av + (-bv) = (0 : Rat) at h1
    show av = bv
    grind)

private lemma holimH0_prop :
    holimIdClass ≠ (cohomQVec holimRHom 0).zero ∧
    ∀ x : Cohom holimRHom 0, ∃ c : Rat, x = (cohomQVec holimRHom 0).smul c holimIdClass := by
  constructor
  · intro heq
    have h1 := congrArg holimH0ToRat heq
    change (1 : Rat) = 0 at h1
    grind
  · intro x
    refine Quot.inductionOn x (fun c => ?_)
    let q1 : Rat := c.1.1.1
    let q2 : Rat := c.1.1.2
    have hq : q1 = q2 := by
      have hc2 := congrArg (fun p => p.2.1.lin.toFun (PolyQ.const 1)) c.2
      change (q1 - q2) * 1 + (-0) = (0 : Rat) at hc2
      grind
    refine ⟨q1, ?_⟩
    show Quot.mk _ c = Quot.mk _ (cocycleSmul holimRHom 0 q1 _)
    congr 1; apply Subtype.ext; apply Prod.ext
    · apply Prod.ext
      · show q1 = q1 * 1; exact (Rat.mul_one q1).symm
      · show q2 = q1 * 1; rw [← hq, Rat.mul_one]
    · apply Prod.ext
      · exact (polymodhom_resMod_zero_eq _).trans (polymodhom_resMod_zero_eq _).symm
      · exact (polymodhom_resMod_zero_eq _).trans (polymodhom_resMod_zero_eq _).symm

private lemma holimH1_vanish (x : Cohom holimRHom 1) : x = (cohomQVec holimRHom 1).zero := by
  refine Quot.inductionOn x (fun c => ?_)
  apply Quot.sound
  let q : Rat := c.1.2.1.lin.toFun (PolyQ.const 1)
  let w : (holimRHom.obj (1 - 1)).Carrier := ((q, (0 : Rat)), (rHomPolyQ.obj (1 - 1 - 1)).zero)
  refine ⟨w, ?_⟩
  show (holimRHom.d 0).toFun w =
    (holimRHom.obj 1).add c.1 ((holimRHom.obj 1).neg (holimRHom.obj 1).zero)
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply polymodhom_ext; intro p
      have hc := polymodhom_resMod_apply c.1.2.1 p
      let cv : Rat := c.1.2.1.lin.toFun p
      have hcv : cv = p.evalZero * q := hc
      show (q - 0) * p.evalZero + (-0) = cv + (-0)
      rw [hcv]
      grind
    · exact (polymodhom_resMod_zero_eq _).trans (polymodhom_resMod_zero_eq _).symm

private def holimH2ToRat : Cohom holimRHom 2 → Rat :=
  Quot.lift (fun c => c.1.2.2.lin.toFun (PolyQ.const 1)) (by
    intro a b hab
    rcases hab with ⟨w, hw⟩
    have h0 : (holimRHom.d (2 - 1)).toFun w = (holimRHom.obj (2 - 1 + 1)).zero := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact polymodhom_resMod_zero_eq _
        · apply polymodhom_ext; intro p
          show (0 : Rat) + (-0) = 0
          grind
    rw [h0] at hw
    have hw' : (holimRHom.obj 2).add a.1 ((holimRHom.obj 2).neg b.1) = (holimRHom.obj 2).zero :=
      (transport_eq_zero_iff holimRHom (Int.sub_add_cancel (2 : Int) 1).symm _).mp hw.symm
    have h1 := congrArg (fun p => p.2.2.lin.toFun (PolyQ.const 1)) hw'
    let av : Rat := a.1.2.2.lin.toFun (PolyQ.const 1)
    let bv : Rat := b.1.2.2.lin.toFun (PolyQ.const 1)
    change av + (-bv) = (0 : Rat) at h1
    show av = bv
    grind)

private lemma holimH2_prop :
    holimExt2Class ≠ (cohomQVec holimRHom 2).zero ∧
    ∀ x : Cohom holimRHom 2, ∃ c : Rat, x = (cohomQVec holimRHom 2).smul c holimExt2Class := by
  constructor
  · intro heq
    have h1 := congrArg holimH2ToRat heq
    change (1 : Rat) = 0 at h1
    grind
  · intro x
    refine Quot.inductionOn x (fun c => ?_)
    let q : Rat := c.1.2.2.lin.toFun (PolyQ.const 1)
    refine ⟨q, ?_⟩
    show Quot.mk _ c = Quot.mk _ (cocycleSmul holimRHom 2 q _)
    congr 1; apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (polymodhom_resMod_zero_eq _).trans (polymodhom_resMod_zero_eq _).symm
      · apply polymodhom_ext; intro p
        have hc := polymodhom_resMod_apply c.1.2.2 p
        rw [hc]
        exact Rat.mul_comm p.evalZero q

private lemma holimRHom_other_vanish (n : Int) (h0 : n ≠ 0) (h2 : n ≠ 2)
    (x : Cohom holimRHom n) : x = (cohomQVec holimRHom n).zero := by
  by_cases h1 : n = 1
  · subst h1; exact holimH1_vanish x
  · apply cohom_eq_zero_of_subsingleton holimRHom n
    have hn1 : n - 1 ≠ 0 := by omega
    have hn2 : n - 1 - 1 ≠ 0 := by omega
    have hu0 : unitCochain.obj n = qVecZero := by simp [unitCochain, h0]
    have hu1 : unitCochain.obj (n - 1) = qVecZero := by simp [unitCochain, hn1]
    have hu2 : unitCochain.obj (n - 1 - 1) = qVecZero := by simp [unitCochain, hn2]
    have hobj : holimRHom.obj n =
        qVecProd (qVecProd qVecZero qVecZero)
          (qVecProd (qVecPolyModHom (resMod qVecZero)) (qVecPolyModHom (resMod qVecZero))) := by
      simp only [holimRHom, homotopyFiber, prodCochain, rHomPolyQ, hu0, hu1, hu2]
    refine carrier_subsingleton_of_eq hobj (fun a b => ?_)
    apply Prod.ext
    · exact Prod.ext rfl rfl
    · apply Prod.ext
      · exact (polymodhom_resMod_zero_eq a.2.1).trans (polymodhom_resMod_zero_eq b.2.1).symm
      · exact (polymodhom_resMod_zero_eq a.2.2).trans (polymodhom_resMod_zero_eq b.2.2).symm

private lemma comparisonMap_not_qiso : ¬ IsQiso comparisonMap := by
  intro hqiso
  rcases (hqiso 2).2 holimExt2Class with ⟨u, hu⟩
  have hu0 : u = (cohomQVec unitCochain 2).zero :=
    cohom_eq_zero_of_subsingleton unitCochain 2 (fun _ _ => rfl) u
  rw [hu0] at hu
  have h1 := congrArg holimH2ToRat hu
  change (0 : Rat) = 1 at h1
  grind

private theorem part4_holimRHom :
    (holimIdClass ≠ (cohomQVec holimRHom 0).zero ∧
      ∀ x : Cohom holimRHom 0, ∃ c : Rat, x = (cohomQVec holimRHom 0).smul c holimIdClass) ∧
    (∀ x : Cohom holimRHom 1, x = (cohomQVec holimRHom 1).zero) ∧
    (holimExt2Class ≠ (cohomQVec holimRHom 2).zero ∧
      ∀ x : Cohom holimRHom 2, ∃ c : Rat, x = (cohomQVec holimRHom 2).smul c holimExt2Class) ∧
    (∀ n : Int, n ≠ 0 → n ≠ 2 → ∀ x : Cohom holimRHom n, x = (cohomQVec holimRHom n).zero) ∧
    ¬ IsQiso comparisonMap :=
  ⟨holimH0_prop, holimH1_vanish, holimH2_prop, holimRHom_other_vanish, comparisonMap_not_qiso⟩

/-! ### Section 6: Part 5 — Constructive Brick Rigidity in `D(Q)` & Non-Equivalence -/

private def cohomShiftTo (Y : CochainQ) (n j : Int) :
    Cohom (shiftCochain Y n) j → Cohom Y (j + n) :=
  Quot.lift
    (fun c => Quot.mk (CoboundaryRel Y (j + n))
      ⟨c.1, (transport_eq_zero_iff Y (show j + n + 1 = j + 1 + n by omega)
        ((Y.d (j + n)).toFun c.1)).mp c.2⟩)
    (by
      intro a b hab
      apply Quot.sound
      rcases hab with ⟨w, hw⟩
      have hidx : j - 1 + n = j + n - 1 := by omega
      refine ⟨hidx ▸ w, ?_⟩
      have hstep : ∀ (p q r : Int) (hpq : p = q) (hp1 : p + 1 = r) (hq1 : q + 1 = r)
          (u : (Y.obj p).Carrier),
          hq1 ▸ (Y.d q).toFun (hpq ▸ u) = hp1 ▸ (Y.d p).toFun u := by
        intro p q r hpq hp1 hq1 u
        cases hpq; cases hp1; rfl
      have hsub1 : (j - 1 + n) + 1 = j + n := by omega
      have hsub2 : (j + n - 1) + 1 = j + n := Int.sub_add_cancel (j + n) 1
      have hw' : hsub1 ▸ (Y.d (j - 1 + n)).toFun w =
          (Y.obj (j + n)).add a.1 ((Y.obj (j + n)).neg b.1) := by
        have htr : ∀ (m1 m2 m3 : Int) (h12 : m1 = m2) (h23 : m2 = m3) (h13 : m1 = m3)
            (u : (Y.obj m1).Carrier),
            h23 ▸ (h12 ▸ u) = h13 ▸ u := by
          intro m1 m2 m3 h12 h23 h13 u; cases h12; cases h23; rfl
        have hw0 : (show j - 1 + n + 1 = j - 1 + 1 + n by omega) ▸ (Y.d (j - 1 + n)).toFun w =
            (Int.sub_add_cancel j 1).symm ▸ (Y.obj (j + n)).add a.1 ((Y.obj (j + n)).neg b.1) := hw
        have hw1 := congrArg (fun t => (show j - 1 + 1 + n = j + n by omega) ▸ t) hw0
        rw [htr (j - 1 + n + 1) (j - 1 + 1 + n) (j + n) (by omega) (by omega) hsub1] at hw1
        have hcancel : ∀ (k1 k2 : Int) (hk : k1 = k2) (v : (Y.obj (k2 + n)).Carrier),
            (show k1 + n = k2 + n by omega) ▸ (hk.symm ▸ v) = v := by
          intro k1 k2 hk v; cases hk; rfl
        rw [hcancel (j - 1 + 1) j (Int.sub_add_cancel j 1)] at hw1
        exact hw1
      have hres := hstep (j - 1 + n) (j + n - 1) (j + n) hidx hsub1 hsub2 w
      rw [hw'] at hres
      exact (transport_cochain_eq_iff Y hsub2 ((Y.d (j + n - 1)).toFun (hidx ▸ w))
        ((Y.obj (j + n)).add a.1 ((Y.obj (j + n)).neg b.1))).mp hres)

private def cohomShiftFrom (Y : CochainQ) (n j : Int) :
    Cohom Y (j + n) → Cohom (shiftCochain Y n) j :=
  Quot.lift
    (fun c => Quot.mk (CoboundaryRel (shiftCochain Y n) j)
      ⟨c.1, by
        show (show j + n + 1 = j + 1 + n by omega) ▸ (Y.d (j + n)).toFun c.1 =
          (Y.obj (j + 1 + n)).zero
        rw [c.2, transport_zero Y]⟩)
    (by
      intro a b hab
      apply Quot.sound
      rcases hab with ⟨w, hw⟩
      have hidx : j + n - 1 = j - 1 + n := by omega
      let w' : ((shiftCochain Y n).obj (j - 1)).Carrier := (hidx ▸ w : (Y.obj (j - 1 + n)).Carrier)
      refine ⟨w', ?_⟩
      have hstep : ∀ (p q r : Int) (hpq : p = q) (hp1 : p + 1 = r) (hq1 : q + 1 = r)
          (u : (Y.obj p).Carrier),
          hq1 ▸ (Y.d q).toFun (hpq ▸ u) = hp1 ▸ (Y.d p).toFun u := by
        intro p q r hpq hp1 hq1 u
        cases hpq; cases hp1; rfl
      have hsub1 : (j + n - 1) + 1 = j - 1 + 1 + n := by omega
      have hsub2 : (j - 1 + n) + 1 = j - 1 + 1 + n := by omega
      have hres := hstep (j + n - 1) (j - 1 + n) (j - 1 + 1 + n) hidx hsub1 hsub2 w
      have hw' : hsub1 ▸ (Y.d (j + n - 1)).toFun w =
          (Int.sub_add_cancel j 1).symm ▸ (Y.obj (j + n)).add a.1 ((Y.obj (j + n)).neg b.1) := by
        rw [hw]
        have htr : ∀ (k1 k2 a0 : Int) (hk : k1 = k2) (ha : a0 = k2 + n)
            (hb : a0 = k1 + n) (v : (Y.obj (k2 + n)).Carrier),
            hb ▸ (ha.symm ▸ v) = hk.symm ▸ v := by
          intro k1 k2 a0 hk ha hb v; cases hk; cases ha; rfl
        exact htr (j - 1 + 1) j (j + n - 1 + 1) (Int.sub_add_cancel j 1)
          (Int.sub_add_cancel (j + n) 1) hsub1 _
      exact hres.trans hw')

private lemma cohomShift_left_inv (Y : CochainQ) (n j : Int) (u : Cohom (shiftCochain Y n) j) :
    cohomShiftFrom Y n j (cohomShiftTo Y n j u) = u := by
  refine Quot.inductionOn u (fun _ => rfl)

private lemma brick_rigidity :
    ∀ (Y : CochainQ) (n : Int),
      HasScalarEndQ Y → n ≠ 0 →
      ∀ f : (derivedHomQ Y (shiftCochain Y n)).Carrier,
        f = (derivedHomQ Y (shiftCochain Y n)).zero := by
  intro Y n hscalar hn f
  funext j
  apply qlin_ext
  intro v
  let proj : (derivedHomQ Y Y).Carrier := fun k =>
    if k = j then QLinMap.id (cohomQVec Y k) else QLinMap.zero (cohomQVec Y k) (cohomQVec Y k)
  rcases hscalar proj with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · have hv : v = (cohomQVec Y j).zero := by
      have hj := congrArg (fun g => (g j).toFun v) hc
      simp only [proj, ↓reduceIte, QLinMap.id, derivedHomQ, derivedId, hc0] at hj
      rw [qvec_zero_smul] at hj
      exact hj
    rw [hv]
    exact qvec_map_zero (f j)
  · have hall : ∀ w : (cohomQVec Y (j + n)).Carrier, w = (cohomQVec Y (j + n)).zero := by
      intro w
      have hne : j + n ≠ j := by omega
      have hjn := congrArg (fun g => (g (j + n)).toFun w) hc
      simp only [proj, hne, ↓reduceIte, QLinMap.zero, derivedHomQ, derivedId, QLinMap.id] at hjn
      have hmul : (cohomQVec Y (j + n)).smul c⁻¹ (cohomQVec Y (j + n)).zero =
          (cohomQVec Y (j + n)).smul c⁻¹ ((cohomQVec Y (j + n)).smul c w) :=
        congrArg ((cohomQVec Y (j + n)).smul c⁻¹) hjn
      rw [qvec_smul_zero, ← (cohomQVec Y (j + n)).mul_smul, Rat.inv_mul_cancel c hc0,
        (cohomQVec Y (j + n)).one_smul] at hmul
      exact hmul.symm
    have hshift : ∀ u : Cohom (shiftCochain Y n) j, u = (cohomQVec (shiftCochain Y n) j).zero := by
      intro u
      have hu := cohomShift_left_inv Y n j u
      rw [hall (cohomShiftTo Y n j u)] at hu
      exact hu.symm
    exact hshift ((f j).toFun v)

private lemma no_matching_object_in_DQ :
    ¬ ∃ (Y : CochainQ),
        Nonempty (QLinIso (derivedHomQ Y Y) (cohomQVec holimRHom 0)) ∧
        Nonempty (QLinIso (derivedHomQ Y (shiftCochain Y 2)) (cohomQVec holimRHom 2)) := by
  rintro ⟨Y, ⟨iso0⟩, ⟨iso2⟩⟩
  let idC : (cohomQVec holimRHom 0).Carrier := holimIdClass
  let ext2C : (cohomQVec holimRHom 2).Carrier := holimExt2Class
  have hscalar : HasScalarEndQ Y := by
    rcases holimH0_prop.2 (iso0.toMap.toFun (derivedId Y)) with ⟨a, ha⟩
    have ha' : iso0.toMap.toFun (derivedId Y) = (cohomQVec holimRHom 0).smul a idC := ha
    by_cases ha0 : a = 0
    · rw [ha0, qvec_zero_smul] at ha'
      have hid0 : derivedId Y = (derivedHomQ Y Y).zero := by
        have h1 := congrArg iso0.invMap.toFun ha'
        rw [iso0.left_inv, qvec_map_zero] at h1
        exact h1
      intro f
      refine ⟨0, ?_⟩
      rw [qvec_zero_smul]
      funext j; apply qlin_ext; intro v
      have hv : v = (cohomQVec Y j).zero := congrArg (fun g => (g j).toFun v) hid0
      rw [hv]; exact qvec_map_zero (f j)
    · intro f
      rcases holimH0_prop.2 (iso0.toMap.toFun f) with ⟨b, hb⟩
      have hb' : iso0.toMap.toFun f = (cohomQVec holimRHom 0).smul b idC := hb
      refine ⟨b * a⁻¹, ?_⟩
      have hmap : iso0.toMap.toFun f =
          iso0.toMap.toFun ((derivedHomQ Y Y).smul (b * a⁻¹) (derivedId Y)) := by
        rw [iso0.toMap.map_smul, ha', hb', ← (cohomQVec holimRHom 0).mul_smul]
        have hba : (b * a⁻¹) * a = b := by
          rw [Rat.mul_assoc, Rat.inv_mul_cancel a ha0, Rat.mul_one]
        rw [hba]
      have hinv := congrArg iso0.invMap.toFun hmap
      rw [iso0.left_inv, iso0.left_inv] at hinv
      exact hinv
  have hzero := brick_rigidity Y 2 hscalar (by omega) (iso2.invMap.toFun ext2C)
  have hcontra : ext2C = (cohomQVec holimRHom 2).zero := by
    have h1 := congrArg iso2.toMap.toFun hzero
    rw [iso2.right_inv, qvec_map_zero] at h1
    exact h1
  exact holimH2_prop.1 hcontra

private theorem part5_brick_rigidity_and_nonequiv :
    (∀ (Y : CochainQ) (n : Int),
      HasScalarEndQ Y → n ≠ 0 →
      ∀ f : (derivedHomQ Y (shiftCochain Y n)).Carrier,
        f = (derivedHomQ Y (shiftCochain Y n)).zero) ∧
    ¬ ∃ (Y : CochainQ),
        Nonempty (QLinIso (derivedHomQ Y Y) (cohomQVec holimRHom 0)) ∧
        Nonempty (QLinIso (derivedHomQ Y (shiftCochain Y 2)) (cohomQVec holimRHom 2)) :=
  ⟨brick_rigidity, no_matching_object_in_DQ⟩

/-! ### Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_455781.main :=
  ⟨part1_colimit, part2_modLimit_equiv, part3_koszul_and_rHom,
    part4_holimRHom, part5_brick_rigidity_and_nonequiv⟩
