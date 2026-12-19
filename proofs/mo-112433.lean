import OMAStatements.S_mo_112433
import Mathlib.Init

/-!
# Proof of MathOverflow 112433
Right Notion of Localizing Subcategory in Quasicategory

Complete first-principles proof of `OMA.S_mo_112433.main`:
- Section 1: General triangulated category theorems (Parts 1a, 1b, 1c).
- Section 2: Abelian groups, products, countable coproducts, and cokernels.
- Section 3: Homotopy category `K(Ab)` as a triangulated category with countable
  coproducts and products.
- Section 4: Counterexample 1 in `K(Ab)` (Part 2): `D_{≥ 0}` is reflective and
  closed under countable coproducts, yet not triangulated and not localizing.
- Section 5: Homotopy category `K(Star(Ab))` as a triangulated category with
  countable coproducts and products, plus the constructive cone 5-lemma.
- Section 6: Counterexample 2 in `K(Star(Ab))` (Part 3): `D_prod` is exact
  (triangulated), reflective, and colocalizing, yet not localizing, while its
  left orthogonal `^⊥ D_prod` is localizing.
-/

namespace OMA.P_mo_112433

open OMA.S_mo_112433

universe u

private theorem quot_exact_of_equiv {α : Type u} {r : α → α → Prop}
    (heq : Equivalence r) {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun _ _ hxy => propext ⟨fun hax => heq.trans hax hxy, fun hay => heq.trans hay (heq.symm hxy)⟩)
  have hP : P (Quot.mk r a) = P (Quot.mk r b) := congrArg P h
  exact hP.mp (heq.refl a)

/-! ## Section 1: General Triangulated Category Theorems (Parts 1a, 1b, 1c) -/

private def isoRefl {C : PreCat.{u}} (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

private def isoSymm {C : PreCat.{u}} {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoTrans {C : PreCat.{u}} {X Y Z : C.Obj}
    (e₁ : Iso C X Y) (e₂ : Iso C Y Z) : Iso C X Z where
  hom := C.comp e₁.hom e₂.hom
  inv := C.comp e₂.inv e₁.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.hom, e₂.hom_inv, C.id_comp, e₁.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.inv, e₁.inv_hom, C.id_comp, e₂.inv_hom]

private theorem comp_zeroHom {C : TriCat.{u}} {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.zeroHom Y Z) = C.zeroHom X Z := by
  unfold TriCat.zeroHom
  rw [← C.comp_assoc, C.toZero_unique (C.comp f (C.toZero Y))]

private theorem zeroHom_comp {C : TriCat.{u}} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.zeroHom X Y) g = C.zeroHom X Z := by
  unfold TriCat.zeroHom
  rw [C.comp_assoc, C.fromZero_unique (C.comp (C.fromZero Y) g)]

private theorem isZero_iff_id_eq_zeroHom {C : TriCat.{u}} {X : C.Obj} :
    C.IsZero X ↔ C.id X = C.zeroHom X X := by
  constructor
  · rintro ⟨e⟩
    have h : C.comp e.hom e.inv = C.zeroHom X X := by
      unfold TriCat.zeroHom
      rw [C.toZero_unique e.hom, C.fromZero_unique e.inv]
    rw [← e.hom_inv, h]
  · intro hid
    refine ⟨{
      hom := C.toZero X
      inv := C.fromZero X
      hom_inv := hid.symm
      inv_hom := by
        rw [C.toZero_unique (C.comp (C.fromZero X) (C.toZero X)),
            C.toZero_unique (C.id C.zero)]
    }⟩

/-- Part 1a: Coreflective + triangulated implies localizing (closed under all `I`-coproducts). -/
private theorem part1a (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type)
    (hTri : IsTriSubcat C D) (hCoref : IsCoreflective C D) :
    IsLocalizing C D I := by
  refine ⟨hTri, ?_⟩
  rcases hCoref with ⟨R⟩
  intro F P hF
  let j : (i : I) → C.Hom (F i) (R.obj P.obj) := fun i => R.lift (hF i) (P.inj i)
  let s : C.Hom P.obj (R.obj P.obj) := P.desc j
  have hs_counit : C.comp s (R.counit P.obj) = C.id P.obj := by
    apply P.uniq
    intro i
    rw [← C.comp_assoc, P.fac, R.lift_fac, C.comp_id]
  have hcounit_s : C.comp (R.counit P.obj) s = C.id (R.obj P.obj) := by
    apply R.lift_uniq (R.mem_obj P.obj)
    rw [C.comp_assoc, hs_counit, C.comp_id, C.id_comp]
  exact D.replete {
    hom := R.counit P.obj
    inv := s
    hom_inv := hcounit_s
    inv_hom := hs_counit
  } (R.mem_obj P.obj)

/-- Dual of Part 1a: Reflective implies closure under all `I`-products. -/
private theorem reflective_closedUnderProds (C : TriCat.{u}) (D : FullRepleteSubcat C)
    (L : Reflection C D) (I : Type) :
    ClosedUnderProds C D I := by
  intro F P hF
  let p : (i : I) → C.Hom (L.obj P.obj) (F i) := fun i => L.extend (hF i) (P.proj i)
  let r : C.Hom (L.obj P.obj) P.obj := P.lift p
  have hunit_r : C.comp (L.unit P.obj) r = C.id P.obj := by
    apply P.uniq
    intro i
    rw [C.comp_assoc, P.fac, L.extend_fac, C.id_comp]
  have hr_unit : C.comp r (L.unit P.obj) = C.id (L.obj P.obj) := by
    apply L.extend_uniq (L.mem_obj P.obj)
    rw [← C.comp_assoc, hunit_r, C.id_comp, C.comp_id]
  exact D.replete {
    hom := r
    inv := L.unit P.obj
    hom_inv := hr_unit
    inv_hom := hunit_r
  } (L.mem_obj P.obj)

/-- Equivalence between `ker(L)` and the left orthogonal `^⊥ D`. -/
private theorem isZero_L_iff_leftOrth (C : TriCat.{u}) (D : FullRepleteSubcat C)
    (L : Reflection C D) (X : C.Obj) :
    C.IsZero (L.obj X) ↔ (LeftOrthogonal C D).mem X := by
  constructor
  · intro hZ Y hY f
    have hid : C.id (L.obj X) = C.zeroHom (L.obj X) (L.obj X) :=
      isZero_iff_id_eq_zeroHom.mp hZ
    have hfac : C.comp (L.unit X) (L.extend hY f) = f := L.extend_fac hY f
    rw [← hfac, ← C.comp_id (L.unit X), hid, comp_zeroHom, zeroHom_comp]
  · intro hOrth
    rw [isZero_iff_id_eq_zeroHom]
    apply L.extend_uniq (L.mem_obj X)
    rw [C.comp_id, comp_zeroHom]
    exact hOrth (L.obj X) (L.mem_obj X) (L.unit X)

/-- `^⊥ D` is always localizing when `D` is triangulated. -/
private theorem leftOrth_isLocalizing (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type)
    (hTri : IsTriSubcat C D) :
    IsLocalizing C (LeftOrthogonal C D) I := by
  rcases hTri with ⟨_, hShift, hUnshift, _⟩
  have hZeroMem : (LeftOrthogonal C D).mem C.zero := by
    intro Y _ f
    unfold TriCat.zeroHom
    rw [← C.id_comp f, C.toZero_unique (C.id C.zero), C.fromZero_unique f]
  have hShiftMem : ∀ X : C.Obj, (LeftOrthogonal C D).mem X →
      (LeftOrthogonal C D).mem (C.shift X) := by
    intro X hX Y hY f
    let g : C.Hom X (C.unshift Y) := C.comp (C.unshiftShiftInv X) (C.unshiftMap f)
    have hg : g = C.zeroHom X (C.unshift Y) := hX (C.unshift Y) (hUnshift Y hY) g
    have h1 := congrArg (fun k => C.comp (C.shiftMap k) (C.shiftUnshiftHom Y)) hg
    have hsf : C.comp (C.shiftMap (C.unshiftShiftInv X))
        (C.comp (C.shiftMap (C.unshiftMap f)) (C.shiftUnshiftHom Y)) =
        C.comp (C.shiftMap (C.unshiftShiftInv X)) (C.comp (C.shiftUnshiftHom (C.shift X)) f) := by
      rw [C.shiftUnshift_nat f]
    have hzeroS : C.shiftMap (C.zeroHom X (C.unshift Y)) =
        C.zeroHom (C.shift X) (C.shift (C.unshift Y)) := by
      have huniq : ∀ {W : C.Obj} (a b : C.Hom (C.shift C.zero) W), a = b := by
        intro W a b
        have hu : C.unshiftMap a = C.unshiftMap b := by
          have h1' : C.comp (C.unshiftShiftInv C.zero) (C.unshiftMap a) =
              C.comp (C.unshiftShiftInv C.zero) (C.unshiftMap b) := by
            rw [C.fromZero_unique (C.comp (C.unshiftShiftInv C.zero) (C.unshiftMap a)),
                C.fromZero_unique (C.comp (C.unshiftShiftInv C.zero) (C.unshiftMap b))]
          have h2' := congrArg (C.comp (C.unshiftShiftHom C.zero)) h1'
          rw [← C.comp_assoc, ← C.comp_assoc, C.unshiftShift_hom_inv, C.id_comp, C.id_comp] at h2'
          exact h2'
        have hs : C.shiftMap (C.unshiftMap a) = C.shiftMap (C.unshiftMap b) :=
          congrArg C.shiftMap hu
        have h3 := congrArg (fun k => C.comp k (C.shiftUnshiftHom W)) hs
        rw [C.shiftUnshift_nat a, C.shiftUnshift_nat b] at h3
        have h4 := congrArg (C.comp (C.shiftUnshiftInv (C.shift C.zero))) h3
        rw [← C.comp_assoc, ← C.comp_assoc, C.shiftUnshift_inv_hom, C.id_comp, C.id_comp] at h4
        exact h4
      have hS0 : C.IsZero (C.shift C.zero) := by
        rw [isZero_iff_id_eq_zeroHom]
        exact huniq _ _
      rcases hS0 with ⟨e0⟩
      unfold TriCat.zeroHom
      rw [C.shiftMap_comp]
      have hcomp : C.comp (C.shiftMap (C.toZero X)) (C.shiftMap (C.fromZero (C.unshift Y))) =
          C.comp (C.comp (C.shiftMap (C.toZero X)) e0.hom)
            (C.comp e0.inv (C.shiftMap (C.fromZero (C.unshift Y)))) := by
        rw [C.comp_assoc, ← C.comp_assoc e0.hom, e0.hom_inv, C.id_comp]
      rw [hcomp, C.toZero_unique (C.comp (C.shiftMap (C.toZero X)) e0.hom),
          C.fromZero_unique (C.comp e0.inv (C.shiftMap (C.fromZero (C.unshift Y))))]
    let e := isoTrans
      ({ hom := C.shiftMap (C.unshiftShiftInv X)
         inv := C.shiftMap (C.unshiftShiftHom X)
         hom_inv := by rw [← C.shiftMap_comp, C.unshiftShift_inv_hom, C.shiftMap_id]
         inv_hom := by rw [← C.shiftMap_comp, C.unshiftShift_hom_inv, C.shiftMap_id] } :
        Iso C.toPreCat (C.shift X) (C.shift (C.unshift (C.shift X))))
      ({ hom := C.shiftUnshiftHom (C.shift X)
         inv := C.shiftUnshiftInv (C.shift X)
         hom_inv := C.shiftUnshift_hom_inv (C.shift X)
         inv_hom := C.shiftUnshift_inv_hom (C.shift X) } :
        Iso C.toPreCat (C.shift (C.unshift (C.shift X))) (C.shift X))
    have he_f : C.comp e.hom f = C.zeroHom (C.shift X) Y := by
      show C.comp (C.comp (C.shiftMap (C.unshiftShiftInv X)) (C.shiftUnshiftHom (C.shift X))) f = _
      rw [C.comp_assoc, ← hsf, ← C.comp_assoc, ← C.shiftMap_comp]
      rw [h1, hzeroS, zeroHom_comp]
    have hfin := congrArg (C.comp e.inv) he_f
    rw [← C.comp_assoc, e.inv_hom, C.id_comp, comp_zeroHom] at hfin
    exact hfin
  have hUnshiftMem : ∀ X : C.Obj, (LeftOrthogonal C D).mem X →
      (LeftOrthogonal C D).mem (C.unshift X) := by
    intro X hX Y hY f
    let g : C.Hom X (C.shift Y) := C.comp (C.shiftUnshiftInv X) (C.shiftMap f)
    have hg : g = C.zeroHom X (C.shift Y) := hX (C.shift Y) (hShift Y hY) g
    have h1 := congrArg (fun k => C.comp (C.unshiftMap k) (C.unshiftShiftHom Y)) hg
    have huf : C.comp (C.unshiftMap (C.shiftUnshiftInv X))
        (C.comp (C.unshiftMap (C.shiftMap f)) (C.unshiftShiftHom Y)) =
        C.comp (C.unshiftMap (C.shiftUnshiftInv X)) (C.comp (C.unshiftShiftHom (C.unshift X)) f) := by
      rw [C.unshiftShift_nat f]
    have hzeroU : C.unshiftMap (C.zeroHom X (C.shift Y)) =
        C.zeroHom (C.unshift X) (C.unshift (C.shift Y)) := by
      have huniq : ∀ {W : C.Obj} (a b : C.Hom (C.unshift C.zero) W), a = b := by
        intro W a b
        have hs : C.shiftMap a = C.shiftMap b := by
          have h1' : C.comp (C.shiftUnshiftInv C.zero) (C.shiftMap a) =
              C.comp (C.shiftUnshiftInv C.zero) (C.shiftMap b) := by
            rw [C.fromZero_unique (C.comp (C.shiftUnshiftInv C.zero) (C.shiftMap a)),
                C.fromZero_unique (C.comp (C.shiftUnshiftInv C.zero) (C.shiftMap b))]
          have h2' := congrArg (C.comp (C.shiftUnshiftHom C.zero)) h1'
          rw [← C.comp_assoc, ← C.comp_assoc, C.shiftUnshift_hom_inv, C.id_comp, C.id_comp] at h2'
          exact h2'
        have hu : C.unshiftMap (C.shiftMap a) = C.unshiftMap (C.shiftMap b) :=
          congrArg C.unshiftMap hs
        have h3 := congrArg (fun k => C.comp k (C.unshiftShiftHom W)) hu
        rw [C.unshiftShift_nat a, C.unshiftShift_nat b] at h3
        have h4 := congrArg (C.comp (C.unshiftShiftInv (C.unshift C.zero))) h3
        rw [← C.comp_assoc, ← C.comp_assoc, C.unshiftShift_inv_hom, C.id_comp, C.id_comp] at h4
        exact h4
      have hU0 : C.IsZero (C.unshift C.zero) := by
        rw [isZero_iff_id_eq_zeroHom]
        exact huniq _ _
      rcases hU0 with ⟨e0⟩
      unfold TriCat.zeroHom
      rw [C.unshiftMap_comp]
      have hcomp : C.comp (C.unshiftMap (C.toZero X)) (C.unshiftMap (C.fromZero (C.shift Y))) =
          C.comp (C.comp (C.unshiftMap (C.toZero X)) e0.hom)
            (C.comp e0.inv (C.unshiftMap (C.fromZero (C.shift Y)))) := by
        rw [C.comp_assoc, ← C.comp_assoc e0.hom, e0.hom_inv, C.id_comp]
      rw [hcomp, C.toZero_unique (C.comp (C.unshiftMap (C.toZero X)) e0.hom),
          C.fromZero_unique (C.comp e0.inv (C.unshiftMap (C.fromZero (C.shift Y))))]
    let e := isoTrans
      ({ hom := C.unshiftMap (C.shiftUnshiftInv X)
         inv := C.unshiftMap (C.shiftUnshiftHom X)
         hom_inv := by rw [← C.unshiftMap_comp, C.shiftUnshift_inv_hom, C.unshiftMap_id]
         inv_hom := by rw [← C.unshiftMap_comp, C.shiftUnshift_hom_inv, C.unshiftMap_id] } :
        Iso C.toPreCat (C.unshift X) (C.unshift (C.shift (C.unshift X))))
      ({ hom := C.unshiftShiftHom (C.unshift X)
         inv := C.unshiftShiftInv (C.unshift X)
         hom_inv := C.unshiftShift_hom_inv (C.unshift X)
         inv_hom := C.unshiftShift_inv_hom (C.unshift X) } :
        Iso C.toPreCat (C.unshift (C.shift (C.unshift X))) (C.unshift X))
    have he_f : C.comp e.hom f = C.zeroHom (C.unshift X) Y := by
      show C.comp (C.comp (C.unshiftMap (C.shiftUnshiftInv X)) (C.unshiftShiftHom (C.unshift X))) f = _
      rw [C.comp_assoc, ← huf, ← C.comp_assoc, ← C.unshiftMap_comp]
      rw [h1, hzeroU, zeroHom_comp]
    have hfin := congrArg (C.comp e.inv) he_f
    rw [← C.comp_assoc, e.inv_hom, C.id_comp, comp_zeroHom] at hfin
    exact hfin
  have hConeMem : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
      C.isDist f g h → (LeftOrthogonal C D).mem X → (LeftOrthogonal C D).mem Y →
      (LeftOrthogonal C D).mem Z := by
    intro X Y Z f g h hDist hX hY W hW u
    have hgu : C.comp g u = C.comp (C.toZero Y) (C.fromZero W) :=
      hY W hW (C.comp g u)
    rcases C.dist_hom_exact_contra hDist u hgu with ⟨v, hv⟩
    have hv0 : v = C.zeroHom (C.shift X) W := hShiftMem X hX W hW v
    rw [← hv, hv0, comp_zeroHom]
  have hCoprodMem : ClosedUnderCoprods C (LeftOrthogonal C D) I := by
    intro F P hF W hW u
    apply P.uniq
    intro i
    rw [comp_zeroHom]
    exact hF i W hW (C.comp (P.inj i) u)
  exact ⟨⟨hZeroMem, hShiftMem, hUnshiftMem, hConeMem⟩, hCoprodMem⟩

/-- Part 1b: Exact + reflective implies colocalizing, `ker(L) = ^⊥ D`, and `^⊥ D` is localizing. -/
private theorem part1b (C : TriCat.{u}) (D : FullRepleteSubcat C) (L : Reflection C D) (I : Type)
    (hTri : IsTriSubcat C D) :
    IsColocalizing C D I ∧
    (∀ X : C.Obj, C.IsZero (L.obj X) ↔ (LeftOrthogonal C D).mem X) ∧
    IsLocalizing C (LeftOrthogonal C D) I :=
  ⟨⟨hTri, reflective_closedUnderProds C D L I⟩,
   isZero_L_iff_leftOrth C D L,
   leftOrth_isLocalizing C D I hTri⟩

/-- Unit of reflection is an isomorphism on objects in `D`. -/
private def reflectionUnitIso {C : TriCat.{u}} {D : FullRepleteSubcat C}
    (L : Reflection C D) {X : C.Obj} (hX : D.mem X) : Iso C.toPreCat X (L.obj X) where
  hom := L.unit X
  inv := L.extend hX (C.id X)
  hom_inv := L.extend_fac hX (C.id X)
  inv_hom := by
    apply L.extend_uniq (L.mem_obj X)
    rw [← C.comp_assoc, L.extend_fac, C.id_comp, C.comp_id]

/-- Part 1c: Smashing criterion — exact reflective `D` is localizing iff `L` preserves coproducts. -/
private theorem part1c (C : TriCat.{u}) (D : FullRepleteSubcat C) (L : Reflection C D) (I : Type)
    (hCop : HasCoprods C.toPreCat I) (hTri : IsTriSubcat C D) :
    IsLocalizing C D I ↔ L.PreservesCoprods I := by
  constructor
  · rintro ⟨_, hClosed⟩ F P
    rcases hCop (fun i => L.obj (F i)) with ⟨Q⟩
    have hQmem : D.mem Q.obj := hClosed (fun i => L.obj (F i)) Q (fun i => L.mem_obj (F i))
    let α : C.Hom P.obj Q.obj := P.desc (fun i => C.comp (L.unit (F i)) (Q.inj i))
    let φ : C.Hom (L.obj P.obj) Q.obj := L.extend hQmem α
    let ψ : C.Hom Q.obj (L.obj P.obj) := Q.desc (fun i => L.map (P.inj i))
    have hφ_inj : ∀ i : I, C.comp (L.map (P.inj i)) φ = Q.inj i := by
      intro i
      apply L.extend_uniq hQmem
      rw [← C.comp_assoc]
      unfold Reflection.map
      rw [L.extend_fac, C.comp_assoc, L.extend_fac, P.fac]
    have hφψ : C.comp φ ψ = C.id (L.obj P.obj) := by
      apply L.extend_uniq (L.mem_obj P.obj)
      rw [← C.comp_assoc, L.extend_fac, C.comp_id]
      apply P.uniq
      intro i
      rw [← C.comp_assoc, P.fac, C.comp_assoc, Q.fac]
      unfold Reflection.map
      rw [L.extend_fac]
    have hψφ : C.comp ψ φ = C.id Q.obj := by
      apply Q.uniq
      intro i
      rw [← C.comp_assoc, Q.fac, hφ_inj, C.comp_id]
    refine ⟨fun {W} g => C.comp φ (Q.desc g), ?_, ?_⟩
    · intro W g i
      rw [← C.comp_assoc, hφ_inj, Q.fac]
    · intro W h₁ h₂ hh
      have hq : C.comp ψ h₁ = C.comp ψ h₂ := by
        apply Q.uniq
        intro i
        rw [← C.comp_assoc, ← C.comp_assoc, Q.fac]
        exact hh i
      have hfin := congrArg (C.comp φ) hq
      rw [← C.comp_assoc, ← C.comp_assoc, hφψ, C.id_comp, C.id_comp] at hfin
      exact hfin
  · intro hPres
    refine ⟨hTri, ?_⟩
    intro F P hF
    rcases hPres F P with ⟨desc, hfac, huniq⟩
    let invs : (i : I) → C.Hom (L.obj (F i)) (F i) := fun i => (reflectionUnitIso L (hF i)).inv
    let r : C.Hom (L.obj P.obj) P.obj := desc (fun i => C.comp (invs i) (P.inj i))
    have hunit_r : C.comp (L.unit P.obj) r = C.id P.obj := by
      apply P.uniq
      intro i
      have hnat : C.comp (P.inj i) (L.unit P.obj) =
          C.comp (L.unit (F i)) (L.map (P.inj i)) := by
        unfold Reflection.map
        rw [L.extend_fac]
      rw [← C.comp_assoc, hnat, C.comp_assoc, hfac, ← C.comp_assoc]
      have hhi : C.comp (L.unit (F i)) (invs i) = C.id (F i) :=
        (reflectionUnitIso L (hF i)).hom_inv
      rw [hhi, C.id_comp, C.comp_id]
    have hr_unit : C.comp r (L.unit P.obj) = C.id (L.obj P.obj) := by
      apply huniq
      intro i
      rw [← C.comp_assoc, hfac, C.comp_assoc]
      have hnat : C.comp (P.inj i) (L.unit P.obj) =
          C.comp (L.unit (F i)) (L.map (P.inj i)) := by
        unfold Reflection.map
        rw [L.extend_fac]
      rw [hnat, ← C.comp_assoc]
      have hih : C.comp (invs i) (L.unit (F i)) = C.id (L.obj (F i)) :=
        (reflectionUnitIso L (hF i)).inv_hom
      rw [hih, C.id_comp, C.comp_id]
    exact D.replete {
      hom := r
      inv := L.unit P.obj
      hom_inv := hr_unit
      inv_hom := hunit_r
    } (L.mem_obj P.obj)

/-! ## Section 2: Abelian Group Library -/

private theorem ab_add_right_neg (A : AbGrp) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  rw [← A.add_zero (A.neg A.zero), A.add_left_neg]

private theorem ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.neg (A.neg a) := by
    rw [A.add_left_neg, A.add_zero]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1.symm

private theorem ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
        A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 := congrArg (fun x => A.add x (A.neg (A.add a b))) h
  rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_sub_eq_zero_iff (A : AbGrp) {a b : A.carrier} :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => A.add x b) h
    rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
    exact h1
  · intro h
    rw [h, ab_add_right_neg]

private theorem ab_add4 (A : AbGrp) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem ab_cancel_outer (A : AbGrp) (a b c : A.carrier) :
    A.add (A.add a b) (A.add c (A.neg a)) = A.add b c := by
  rw [A.add_comm c (A.neg a), ab_add4, ab_add_right_neg, A.zero_add]

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  have h2 := congrArg (fun z => B.add z (B.neg (f.toFun x))) h
  rw [B.add_assoc, ab_add_right_neg, B.add_zero, B.zero_add] at h2
  exact h2

private def abHomId (A : AbGrp) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

private def abHomComp {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

private def abHomZero (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero B.zero).symm

private def abHomNeg {A B : AbGrp} (f : AbHom A B) : AbHom A B where
  toFun x := B.neg (f.toFun x)
  map_zero := by rw [f.map_zero, ab_neg_zero]
  map_add x y := by rw [f.map_add, ab_neg_add]

private def abHomAdd {A B : AbGrp} (f g : AbHom A B) : AbHom A B where
  toFun x := B.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, B.add_zero]
  map_add x y := by rw [f.map_add, g.map_add, ab_add4]

private def abCast {A B : AbGrp} (h : A = B) : AbHom A B :=
  h ▸ abHomId A

private def zeroAb : AbGrp where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

private def intAb : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

private def binProdAb (A B : AbGrp) : AbGrp where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc a b c := Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_zero a := Prod.ext (A.add_zero a.1) (B.add_zero a.2)
  add_comm a b := Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  add_left_neg a := Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)

private def prodAb (F : Nat → AbGrp) : AbGrp where
  carrier := (n : Nat) → (F n).carrier
  zero := fun n => (F n).zero
  add x y := fun n => (F n).add (x n) (y n)
  neg x := fun n => (F n).neg (x n)
  add_assoc a b c := funext (fun n => (F n).add_assoc (a n) (b n) (c n))
  zero_add a := funext (fun n => (F n).zero_add (a n))
  add_zero a := funext (fun n => (F n).add_zero (a n))
  add_comm a b := funext (fun n => (F n).add_comm (a n) (b n))
  add_left_neg a := funext (fun n => (F n).add_left_neg (a n))

private def coprodAb (F : Nat → AbGrp) : AbGrp where
  carrier := { a : (n : Nat) → (F n).carrier // ∃ N : Nat, ∀ n : Nat, N ≤ n → a n = (F n).zero }
  zero := ⟨fun n => (F n).zero, ⟨0, fun _ _ => rfl⟩⟩
  add x y := ⟨fun n => (F n).add (x.1 n) (y.1 n), by
    rcases x.2 with ⟨N₁, hN₁⟩
    rcases y.2 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    dsimp only
    rw [hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn),
        hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn), (F n).add_zero]⟩
  neg x := ⟨fun n => (F n).neg (x.1 n), by
    rcases x.2 with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hN n hn, ab_neg_zero]⟩
  add_assoc a b c := Subtype.ext (funext (fun n => (F n).add_assoc (a.1 n) (b.1 n) (c.1 n)))
  zero_add a := Subtype.ext (funext (fun n => (F n).zero_add (a.1 n)))
  add_zero a := Subtype.ext (funext (fun n => (F n).add_zero (a.1 n)))
  add_comm a b := Subtype.ext (funext (fun n => (F n).add_comm (a.1 n) (b.1 n)))
  add_left_neg a := Subtype.ext (funext (fun n => (F n).add_left_neg (a.1 n)))

private def finSum (W : AbGrp) (t : Nat → W.carrier) : Nat → W.carrier
  | 0 => W.zero
  | n + 1 => W.add (finSum W t n) (t n)

private theorem finSum_eq_zero_of_lt (W : AbGrp) (t : Nat → W.carrier) (N : Nat)
    (h : ∀ k : Nat, k < N → t k = W.zero) : finSum W t N = W.zero := by
  induction N with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
               h m (Nat.lt_succ_self m), W.add_zero]

private theorem finSum_add (W : AbGrp) (t₁ t₂ : Nat → W.carrier) (N : Nat) :
    finSum W (fun n => W.add (t₁ n) (t₂ n)) N =
      W.add (finSum W t₁ N) (finSum W t₂ N) := by
  induction N with
  | zero => simp [finSum, W.add_zero]
  | succ n ih =>
    simp only [finSum, ih, ab_add4]

private theorem finSum_neg (W : AbGrp) (t : Nat → W.carrier) (N : Nat) :
    finSum W (fun n => W.neg (t n)) N = W.neg (finSum W t N) := by
  induction N with
  | zero => simp [finSum, ab_neg_zero]
  | succ n ih => simp only [finSum, ih, ab_neg_add]

private theorem finSum_map {W₁ W₂ : AbGrp} (φ : AbHom W₁ W₂) (t : Nat → W₁.carrier) (N : Nat) :
    φ.toFun (finSum W₁ t N) = finSum W₂ (fun n => φ.toFun (t n)) N := by
  induction N with
  | zero => exact φ.map_zero
  | succ n ih => simp only [finSum, φ.map_add, ih]

private theorem finSum_eq_of_ge (W : AbGrp) (t : Nat → W.carrier) {N M : Nat}
    (hN : ∀ n : Nat, N ≤ n → t n = W.zero) (hle : N ≤ M) :
    finSum W t M = finSum W t N := by
  induction M with
  | zero =>
    have h0 : N = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; rfl
  | succ m ih =>
    by_cases h : N ≤ m
    · simp only [finSum, ih h, hN m h, W.add_zero]
    · have heq : N = m + 1 := Nat.le_antisymm hle (Nat.lt_of_not_ge h)
      rw [heq]

private theorem finSum_eq_of_bounds (W : AbGrp) (t : Nat → W.carrier) {N₁ N₂ : Nat}
    (h₁ : ∀ n : Nat, N₁ ≤ n → t n = W.zero)
    (h₂ : ∀ n : Nat, N₂ ≤ n → t n = W.zero) :
    finSum W t N₁ = finSum W t N₂ := by
  rw [← finSum_eq_of_ge W t h₁ (Nat.le_max_left N₁ N₂),
      finSum_eq_of_ge W t h₂ (Nat.le_max_right N₁ N₂)]

private theorem finSum_single (W : AbGrp) (i : Nat) (v : W.carrier) (N : Nat) (hi : i < N) :
    finSum W (fun n => if n = i then v else W.zero) N = v := by
  induction N with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    simp only [finSum]
    by_cases h : m = i
    · subst h
      rw [finSum_eq_zero_of_lt W _ m (fun k hk => by simp [Nat.ne_of_lt hk])]
      simp [W.zero_add]
    · have him : i < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (Ne.symm h)
      rw [ih him]
      simp [h, W.add_zero]

private def coprodAbInj (F : Nat → AbGrp) (i : Nat) : AbHom (F i) (coprodAb F) where
  toFun x := ⟨fun n => if h : n = i then h ▸ x else (F n).zero,
    ⟨i + 1, fun n hn => by
      have hne : n ≠ i := Nat.ne_of_gt (Nat.lt_of_succ_le hn)
      simp [hne]⟩⟩
  map_zero := Subtype.ext (funext (fun n => by
    dsimp only [coprodAb]
    by_cases h : n = i
    · subst h; simp
    · simp [h]))
  map_add x y := Subtype.ext (funext (fun n => by
    dsimp only [coprodAb]
    by_cases h : n = i
    · subst h; simp
    · simp [h, (F n).add_zero]))

private noncomputable def coprodAbDesc {F : Nat → AbGrp} {W : AbGrp}
    (g : (n : Nat) → AbHom (F n) W) : AbHom (coprodAb F) W where
  toFun a := finSum W (fun n => (g n).toFun (a.1 n)) (Classical.choose a.2)
  map_zero := by
    dsimp only [coprodAb]
    have h0 : ∀ n : Nat, 0 ≤ n → (g n).toFun ((F n).zero) = W.zero :=
      fun n _ => (g n).map_zero
    have h1 : ∀ n : Nat, Classical.choose (⟨0, fun _ _ => rfl⟩ : ∃ N, ∀ n, N ≤ n → (F n).zero = (F n).zero) ≤ n →
        (g n).toFun ((F n).zero) = W.zero := fun n _ => (g n).map_zero
    rw [finSum_eq_of_bounds W _ h1 h0]
    rfl
  map_add a b := by
    dsimp only [coprodAb]
    let Na := Classical.choose a.2
    let Nb := Classical.choose b.2
    let Nab := Classical.choose ((coprodAb F).add a b).2
    let M := max (max Na Nb) Nab
    have ha : ∀ n : Nat, Na ≤ n → (g n).toFun (a.1 n) = W.zero := fun n hn => by
      rw [Classical.choose_spec a.2 n hn, (g n).map_zero]
    have hb : ∀ n : Nat, Nb ≤ n → (g n).toFun (b.1 n) = W.zero := fun n hn => by
      rw [Classical.choose_spec b.2 n hn, (g n).map_zero]
    have hab : ∀ n : Nat, Nab ≤ n → (g n).toFun ((F n).add (a.1 n) (b.1 n)) = W.zero :=
      fun n hn => by
        have hsp : (F n).add (a.1 n) (b.1 n) = (F n).zero :=
          Classical.choose_spec ((coprodAb F).add a b).2 n hn
        rw [hsp, (g n).map_zero]
    have hfun : (fun n => (g n).toFun ((F n).add (a.1 n) (b.1 n))) =
        (fun n => W.add ((g n).toFun (a.1 n)) ((g n).toFun (b.1 n))) :=
      funext (fun n => (g n).map_add (a.1 n) (b.1 n))
    have h1 : finSum W (fun n => (g n).toFun ((F n).add (a.1 n) (b.1 n))) Nab =
        finSum W (fun n => W.add ((g n).toFun (a.1 n)) ((g n).toFun (b.1 n))) M := by
      rw [← hfun]
      exact (finSum_eq_of_ge W _ hab (Nat.le_max_right _ _)).symm
    change finSum W (fun n => (g n).toFun ((F n).add (a.1 n) (b.1 n))) Nab =
      W.add (finSum W (fun n => (g n).toFun (a.1 n)) Na)
            (finSum W (fun n => (g n).toFun (b.1 n)) Nb)
    rw [h1, finSum_add,
        finSum_eq_of_ge W _ ha (Nat.le_trans (Nat.le_max_left Na Nb) (Nat.le_max_left _ _)),
        finSum_eq_of_ge W _ hb (Nat.le_trans (Nat.le_max_right Na Nb) (Nat.le_max_left _ _))]

private theorem coprodAbDesc_eval {F : Nat → AbGrp} {W : AbGrp}
    (g : (n : Nat) → AbHom (F n) W) (a : (coprodAb F).carrier) {N : Nat}
    (hN : ∀ n : Nat, N ≤ n → a.1 n = (F n).zero) :
    (coprodAbDesc g).toFun a = finSum W (fun n => (g n).toFun (a.1 n)) N := by
  apply finSum_eq_of_bounds W
  · intro n hn; rw [Classical.choose_spec a.2 n hn, (g n).map_zero]
  · intro n hn; rw [hN n hn, (g n).map_zero]

private theorem coprodAbDesc_inj {F : Nat → AbGrp} {W : AbGrp}
    (g : (n : Nat) → AbHom (F n) W) (i : Nat) (x : (F i).carrier) :
    (coprodAbDesc g).toFun ((coprodAbInj F i).toFun x) = (g i).toFun x := by
  rw [coprodAbDesc_eval g _ (N := i + 1)]
  · have hfun : (fun n => (g n).toFun (((coprodAbInj F i).toFun x).1 n)) =
        (fun n => if n = i then (g i).toFun x else W.zero) := by
      funext n
      by_cases h : n = i
      · subst h; simp [coprodAbInj]
      · simp [coprodAbInj, h, (g n).map_zero]
    rw [hfun]
    exact finSum_single W i ((g i).toFun x) (i + 1) (Nat.lt_succ_self i)
  · intro n hn
    have hne : n ≠ i := Nat.ne_of_gt (Nat.lt_of_succ_le hn)
    simp [coprodAbInj, hne]

private theorem coprodAb_finSum_coord (F : Nat → AbGrp) (a : (coprodAb F).carrier) (N k : Nat) :
    (finSum (coprodAb F) (fun n => (coprodAbInj F n).toFun (a.1 n)) N).1 k =
      if k < N then a.1 k else (F k).zero := by
  induction N with
  | zero => simp [finSum, coprodAb]
  | succ m ih =>
    change (F k).add
      ((finSum (coprodAb F) (fun n => (coprodAbInj F n).toFun (a.1 n)) m).1 k)
      (((coprodAbInj F m).toFun (a.1 m)).1 k) = if k < m + 1 then a.1 k else (F k).zero
    rw [ih]
    by_cases hkm : k < m
    · have hne : k ≠ m := Nat.ne_of_lt hkm
      have hksucc : k < m + 1 := Nat.lt_succ_of_lt hkm
      simp [hkm, hksucc, coprodAbInj, hne, (F k).add_zero]
    · by_cases heq : k = m
      · subst heq
        simp [coprodAbInj, (F k).zero_add]
      · have hnot : ¬ k < m + 1 := fun hk =>
          hkm (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq)
        simp [hkm, hnot, coprodAbInj, heq, (F k).add_zero]

private theorem coprodAb_eq_finSum (F : Nat → AbGrp) (a : (coprodAb F).carrier) {N : Nat}
    (hN : ∀ n : Nat, N ≤ n → a.1 n = (F n).zero) :
    a = finSum (coprodAb F) (fun n => (coprodAbInj F n).toFun (a.1 n)) N := by
  apply Subtype.ext
  funext k
  rw [coprodAb_finSum_coord]
  by_cases hk : k < N
  · simp [hk]
  · simp [hk, hN k (Nat.le_of_not_lt hk)]

private theorem coprodAb_hom_eval {F : Nat → AbGrp} {W : AbGrp}
    (φ : AbHom (coprodAb F) W) (a : (coprodAb F).carrier) {N : Nat}
    (hN : ∀ n : Nat, N ≤ n → a.1 n = (F n).zero) :
    φ.toFun a = finSum W (fun n => φ.toFun ((coprodAbInj F n).toFun (a.1 n))) N := by
  have h := congrArg φ.toFun (coprodAb_eq_finSum F a hN)
  rw [finSum_map] at h
  exact h

/-- Cokernel relation for an abelian group homomorphism `d : A → B`. -/
private def cokerRel {A B : AbGrp} (d : AbHom A B) (x y : B.carrier) : Prop :=
  ∃ a : A.carrier, B.add x (B.neg y) = d.toFun a

private theorem cokerRel_add_left {A B : AbGrp} (d : AbHom A B) {x₁ x₂ y : B.carrier}
    (h : cokerRel d x₁ x₂) : cokerRel d (B.add x₁ y) (B.add x₂ y) := by
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ab_neg_add, ab_add4, ab_add_right_neg, B.add_zero, ha]

private theorem cokerRel_add_right {A B : AbGrp} (d : AbHom A B) {x y₁ y₂ : B.carrier}
    (h : cokerRel d y₁ y₂) : cokerRel d (B.add x y₁) (B.add x y₂) := by
  rw [B.add_comm x y₁, B.add_comm x y₂]
  exact cokerRel_add_left d h

private theorem cokerRel_neg {A B : AbGrp} (d : AbHom A B) {x y : B.carrier}
    (h : cokerRel d x y) : cokerRel d (B.neg x) (B.neg y) := by
  rcases h with ⟨a, ha⟩
  refine ⟨A.neg a, ?_⟩
  rw [abHom_map_neg, ← ha, ab_neg_add]

private def cokerAdd {A B : AbGrp} (d : AbHom A B) :
    Quot (cokerRel d) → Quot (cokerRel d) → Quot (cokerRel d) :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (cokerRel d) (B.add x y))
      (fun _ _ h => Quot.sound (cokerRel_add_right d h)))
    (fun x₁ x₂ h => funext (fun q =>
      @Quot.ind B.carrier (cokerRel d)
        (fun q => Quot.lift (fun y => Quot.mk (cokerRel d) (B.add x₁ y))
            (fun _ _ h => Quot.sound (cokerRel_add_right d h)) q =
          Quot.lift (fun y => Quot.mk (cokerRel d) (B.add x₂ y))
            (fun _ _ h => Quot.sound (cokerRel_add_right d h)) q)
        (fun _ => Quot.sound (cokerRel_add_left d h)) q))

private def cokerNeg {A B : AbGrp} (d : AbHom A B) :
    Quot (cokerRel d) → Quot (cokerRel d) :=
  Quot.lift (fun x => Quot.mk (cokerRel d) (B.neg x))
    (fun _ _ h => Quot.sound (cokerRel_neg d h))

private def cokerAb {A B : AbGrp} (d : AbHom A B) : AbGrp where
  carrier := Quot (cokerRel d)
  zero := Quot.mk (cokerRel d) B.zero
  add := cokerAdd d
  neg := cokerNeg d
  add_assoc a b c :=
    @Quot.ind _ _ (fun a => cokerAdd d (cokerAdd d a b) c = cokerAdd d a (cokerAdd d b c))
      (fun x => @Quot.ind _ _ (fun b => cokerAdd d (cokerAdd d (Quot.mk _ x) b) c =
          cokerAdd d (Quot.mk _ x) (cokerAdd d b c))
        (fun y => @Quot.ind _ _ (fun c => cokerAdd d (cokerAdd d (Quot.mk _ x) (Quot.mk _ y)) c =
            cokerAdd d (Quot.mk _ x) (cokerAdd d (Quot.mk _ y) c))
          (fun z => congrArg (Quot.mk (cokerRel d)) (B.add_assoc x y z)) c) b) a
  zero_add a :=
    @Quot.ind _ _ (fun a => cokerAdd d (Quot.mk _ B.zero) a = a)
      (fun x => congrArg (Quot.mk (cokerRel d)) (B.zero_add x)) a
  add_zero a :=
    @Quot.ind _ _ (fun a => cokerAdd d a (Quot.mk _ B.zero) = a)
      (fun x => congrArg (Quot.mk (cokerRel d)) (B.add_zero x)) a
  add_comm a b :=
    @Quot.ind _ _ (fun a => cokerAdd d a b = cokerAdd d b a)
      (fun x => @Quot.ind _ _ (fun b => cokerAdd d (Quot.mk _ x) b = cokerAdd d b (Quot.mk _ x))
        (fun y => congrArg (Quot.mk (cokerRel d)) (B.add_comm x y)) b) a
  add_left_neg a :=
    @Quot.ind _ _ (fun a => cokerAdd d (cokerNeg d a) a = Quot.mk _ B.zero)
      (fun x => congrArg (Quot.mk (cokerRel d)) (B.add_left_neg x)) a

private def cokerProj {A B : AbGrp} (d : AbHom A B) : AbHom B (cokerAb d) where
  toFun x := Quot.mk (cokerRel d) x
  map_zero := rfl
  map_add _ _ := rfl

private def cokerDesc {A B W : AbGrp} (d : AbHom A B) (f : AbHom B W)
    (hf : ∀ a : A.carrier, f.toFun (d.toFun a) = W.zero) : AbHom (cokerAb d) W where
  toFun := Quot.lift f.toFun (fun x y (h : cokerRel d x y) => by
    rcases h with ⟨a, ha⟩
    apply (ab_sub_eq_zero_iff W).mp
    rw [← abHom_map_neg, ← f.map_add, ha, hf a])
  map_zero := f.map_zero
  map_add x y :=
    @Quot.ind B.carrier (cokerRel d)
      (fun x => Quot.lift f.toFun _ (cokerAdd d x y) =
        W.add (Quot.lift f.toFun _ x) (Quot.lift f.toFun _ y))
      (fun a => @Quot.ind B.carrier (cokerRel d)
        (fun y => Quot.lift f.toFun _ (cokerAdd d (Quot.mk _ a) y) =
          W.add (f.toFun a) (Quot.lift f.toFun _ y))
        (fun b => f.map_add a b) y) x

/-! ## Section 3: Homotopy Category `K(Ab)` as a Triangulated Category -/

private def chainMapId (X : ChainCpx) : ChainMap X X where
  map k := abHomId (X.deg k)
  comm _ _ := rfl

private def chainMapComp {X Y Z : ChainCpx} (f : ChainMap X Y) (g : ChainMap Y Z) :
    ChainMap X Z where
  map k := abHomComp (f.map k) (g.map k)
  comm k x := by
    show (Z.diff k).toFun ((g.map k).toFun ((f.map k).toFun x)) =
      (g.map (k + 1)).toFun ((f.map (k + 1)).toFun ((X.diff k).toFun x))
    rw [g.comm, f.comm]

private def chainMapZero (X Y : ChainCpx) : ChainMap X Y where
  map k := abHomZero (X.deg k) (Y.deg k)
  comm k _ := (Y.diff k).map_zero

private def chainMapNeg {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap X Y where
  map k := abHomNeg (f.map k)
  comm k x := by
    show (Y.diff k).toFun ((Y.deg k).neg ((f.map k).toFun x)) =
      (Y.deg (k + 1)).neg ((f.map (k + 1)).toFun ((X.diff k).toFun x))
    rw [abHom_map_neg, f.comm]

private theorem chainMap_ext {X Y : ChainCpx} {f g : ChainMap X Y}
    (h : ∀ (k : Int) (x : (X.deg k).carrier), (f.map k).toFun x = (g.map k).toFun x) :
    f = g := by
  cases f with | mk fm fc =>
  cases g with | mk gm gc =>
  have hm : fm = gm := funext (fun k => by
    cases h1 : fm k; cases h2 : gm k
    have hf : ∀ x, (fm k).toFun x = (gm k).toFun x := h k
    rw [h1, h2] at hf
    have hfun : _ = _ := funext hf
    subst hfun; rfl)
  subst hm; rfl

private def chainHtpyRefl {X Y : ChainCpx} (f : ChainMap X Y) : ChainHtpy f f where
  h k := abHomZero (X.deg (k + 1)) (Y.deg k)
  htpy k x := by
    show (Y.deg (k + 1)).add ((f.map (k + 1)).toFun x)
        ((Y.deg (k + 1)).neg ((f.map (k + 1)).toFun x)) =
      (Y.deg (k + 1)).add ((Y.diff k).toFun (Y.deg k).zero) (Y.deg (k + 1)).zero
    rw [ab_add_right_neg, (Y.diff k).map_zero, (Y.deg (k + 1)).add_zero]

private def chainHtpySymm {X Y : ChainCpx} {f g : ChainMap X Y} (s : ChainHtpy f g) :
    ChainHtpy g f where
  h k := abHomNeg (s.h k)
  htpy k x := by
    have hs := s.htpy k x
    have hneg := congrArg (Y.deg (k + 1)).neg hs
    rw [ab_neg_add, ab_neg_neg, (Y.deg (k + 1)).add_comm, ab_neg_add] at hneg
    show (Y.deg (k + 1)).add ((g.map (k + 1)).toFun x)
        ((Y.deg (k + 1)).neg ((f.map (k + 1)).toFun x)) =
      (Y.deg (k + 1)).add ((Y.diff k).toFun ((Y.deg k).neg ((s.h k).toFun x)))
        ((Y.deg (k + 1)).neg ((s.h (k + 1)).toFun ((X.diff (k + 1)).toFun x)))
    rw [abHom_map_neg, hneg]

private def chainHtpyTrans {X Y : ChainCpx} {f g k : ChainMap X Y}
    (s₁ : ChainHtpy f g) (s₂ : ChainHtpy g k) : ChainHtpy f k where
  h n := abHomAdd (s₁.h n) (s₂.h n)
  htpy n x := by
    have h1 := s₁.htpy n x
    have h2 := s₂.htpy n x
    have hsum : (Y.deg (n + 1)).add ((f.map (n + 1)).toFun x)
        ((Y.deg (n + 1)).neg ((k.map (n + 1)).toFun x)) =
        (Y.deg (n + 1)).add
          ((Y.deg (n + 1)).add ((f.map (n + 1)).toFun x)
            ((Y.deg (n + 1)).neg ((g.map (n + 1)).toFun x)))
          ((Y.deg (n + 1)).add ((g.map (n + 1)).toFun x)
            ((Y.deg (n + 1)).neg ((k.map (n + 1)).toFun x))) := by
      rw [(Y.deg (n + 1)).add_assoc, ← (Y.deg (n + 1)).add_assoc ((Y.deg (n + 1)).neg _),
          (Y.deg (n + 1)).add_left_neg, (Y.deg (n + 1)).zero_add]
    rw [hsum, h1, h2, ab_add4]
    show _ = (Y.deg (n + 1)).add
      ((Y.diff n).toFun ((Y.deg n).add ((s₁.h n).toFun x) ((s₂.h n).toFun x)))
      ((Y.deg (n + 1)).add ((s₁.h (n + 1)).toFun ((X.diff (n + 1)).toFun x))
        ((s₂.h (n + 1)).toFun ((X.diff (n + 1)).toFun x)))
    rw [(Y.diff n).map_add]

private def chainHtpyCompLeft {X Y Z : ChainCpx} {f₁ f₂ : ChainMap X Y}
    (s : ChainHtpy f₁ f₂) (g : ChainMap Y Z) :
    ChainHtpy (chainMapComp f₁ g) (chainMapComp f₂ g) where
  h k := abHomComp (s.h k) (g.map k)
  htpy k x := by
    have hs := congrArg (g.map (k + 1)).toFun (s.htpy k x)
    rw [(g.map (k + 1)).map_add, abHom_map_neg, (g.map (k + 1)).map_add, ← g.comm] at hs
    exact hs

private def chainHtpyCompRight {X Y Z : ChainCpx} (f : ChainMap X Y)
    {g₁ g₂ : ChainMap Y Z} (s : ChainHtpy g₁ g₂) :
    ChainHtpy (chainMapComp f g₁) (chainMapComp f g₂) where
  h k := abHomComp (f.map (k + 1)) (s.h k)
  htpy k x := by
    have hs := s.htpy k ((f.map (k + 1)).toFun x)
    rw [f.comm] at hs
    exact hs

private def chainHtpyNeg {X Y : ChainCpx} {f g : ChainMap X Y} (s : ChainHtpy f g) :
    ChainHtpy (chainMapNeg f) (chainMapNeg g) where
  h k := abHomNeg (s.h k)
  htpy k x := by
    have hs := congrArg (Y.deg (k + 1)).neg (s.htpy k x)
    rw [ab_neg_add, ab_neg_add] at hs
    show (Y.deg (k + 1)).add ((Y.deg (k + 1)).neg ((f.map (k + 1)).toFun x))
        ((Y.deg (k + 1)).neg ((Y.deg (k + 1)).neg ((g.map (k + 1)).toFun x))) =
      (Y.deg (k + 1)).add ((Y.diff k).toFun ((Y.deg k).neg ((s.h k).toFun x)))
        ((Y.deg (k + 1)).neg ((s.h (k + 1)).toFun ((X.diff (k + 1)).toFun x)))
    rw [abHom_map_neg, hs]

private theorem chainRel_equiv {X Y : ChainCpx} : Equivalence (@ChainRel X Y) where
  refl f := ⟨chainHtpyRefl f⟩
  symm := fun ⟨s⟩ => ⟨chainHtpySymm s⟩
  trans := fun ⟨s₁⟩ ⟨s₂⟩ => ⟨chainHtpyTrans s₁ s₂⟩

private def kabMk {X Y : ChainCpx} (f : ChainMap X Y) : KAbHom X Y := Quot.mk _ f

private theorem kabHom_eq_iff {X Y : ChainCpx} {f g : ChainMap X Y} :
    (Quot.mk (@ChainRel X Y) f : KAbHom X Y) = Quot.mk _ g ↔ ChainRel f g :=
  ⟨quot_exact_of_equiv chainRel_equiv, Quot.sound⟩

private def kabComp {X Y Z : ChainCpx} : KAbHom X Y → KAbHom Y Z → KAbHom X Z :=
  Quot.lift
    (fun f => Quot.lift (fun g => Quot.mk (@ChainRel X Z) (chainMapComp f g))
      (fun _ _ ⟨s⟩ => Quot.sound ⟨chainHtpyCompRight f s⟩))
    (fun f₁ f₂ ⟨s⟩ => funext (fun q =>
      @Quot.ind (ChainMap Y Z) (@ChainRel Y Z)
        (fun q => Quot.lift (fun g => Quot.mk (@ChainRel X Z) (chainMapComp f₁ g))
            (fun _ _ ⟨s'⟩ => Quot.sound ⟨chainHtpyCompRight f₁ s'⟩) q =
          Quot.lift (fun g => Quot.mk (@ChainRel X Z) (chainMapComp f₂ g))
            (fun _ _ ⟨s'⟩ => Quot.sound ⟨chainHtpyCompRight f₂ s'⟩) q)
        (fun g => Quot.sound ⟨chainHtpyCompLeft s g⟩) q))

private theorem kabComp_assoc {W X Y Z : ChainCpx}
    (f : KAbHom W X) (g : KAbHom X Y) (h : KAbHom Y Z) :
    kabComp (kabComp f g) h = kabComp f (kabComp g h) := by
  induction f using Quot.ind with
  | _ f' =>
    induction g using Quot.ind with
    | _ g' =>
      induction h using Quot.ind with
      | _ h' => rfl

private theorem kabId_comp {X Y : ChainCpx} (f : KAbHom X Y) :
    kabComp (kabMk (chainMapId X)) f = f := by
  induction f using Quot.ind with | _ _ => rfl

private def kabNeg {X Y : ChainCpx} : KAbHom X Y → KAbHom X Y :=
  Quot.lift (fun f => Quot.mk _ (chainMapNeg f)) (fun _ _ ⟨s⟩ => Quot.sound ⟨chainHtpyNeg s⟩)

private def zeroCpx : ChainCpx where
  deg _ := zeroAb
  diff _ := abHomZero zeroAb zeroAb
  diff_sq _ _ := rfl

private def shiftCpx (X : ChainCpx) : ChainCpx where
  deg k := X.deg (k + 1)
  diff k := abHomNeg (X.diff (k + 1))
  diff_sq k x := by
    show (X.deg ((k + 1 + 1) + 1)).neg
        ((X.diff (k + 1 + 1)).toFun ((X.deg (k + 1 + 1)).neg ((X.diff (k + 1)).toFun x))) =
      (X.deg ((k + 1 + 1) + 1)).zero
    rw [abHom_map_neg, ab_neg_neg, X.diff_sq]

private def shiftChainMap {X Y : ChainCpx} (f : ChainMap X Y) :
    ChainMap (shiftCpx X) (shiftCpx Y) where
  map k := f.map (k + 1)
  comm k x := by
    dsimp only [shiftCpx] at x ⊢
    show (Y.deg (k + 1 + 1)).neg ((Y.diff (k + 1)).toFun ((f.map (k + 1)).toFun x)) =
      (f.map (k + 1 + 1)).toFun ((X.deg (k + 1 + 1)).neg ((X.diff (k + 1)).toFun x))
    rw [abHom_map_neg, f.comm]

private def shiftChainHtpy {X Y : ChainCpx} {f g : ChainMap X Y} (s : ChainHtpy f g) :
    ChainHtpy (shiftChainMap f) (shiftChainMap g) where
  h k := abHomNeg (s.h (k + 1))
  htpy k x := by
    dsimp only [shiftCpx] at x ⊢
    have hs := s.htpy (k + 1) x
    show (Y.deg (k + 1 + 1)).add ((f.map (k + 1 + 1)).toFun x)
        ((Y.deg (k + 1 + 1)).neg ((g.map (k + 1 + 1)).toFun x)) =
      (Y.deg (k + 1 + 1)).add
        ((Y.deg (k + 1 + 1)).neg ((Y.diff (k + 1)).toFun ((Y.deg (k + 1)).neg ((s.h (k + 1)).toFun x))))
        ((Y.deg (k + 1 + 1)).neg ((s.h (k + 1 + 1)).toFun
          ((X.deg (k + 1 + 1 + 1)).neg ((X.diff (k + 1 + 1)).toFun x))))
    rw [abHom_map_neg, ab_neg_neg, abHom_map_neg, ab_neg_neg]
    exact hs

private def unshiftCpx (X : ChainCpx) : ChainCpx where
  deg k := X.deg (k - 1)
  diff k := abHomComp (abHomNeg (X.diff (k - 1))) (abCast (congrArg X.deg (by omega)))
  diff_sq k x := by
    show (abCast (congrArg X.deg (by omega))).toFun
      ((X.deg (k + 1 - 1 + 1)).neg
        ((X.diff (k + 1 - 1)).toFun
          ((abCast (congrArg X.deg (by omega))).toFun
            ((X.deg (k - 1 + 1)).neg ((X.diff (k - 1)).toFun x))))) = _
    have h3 : k + 1 - 1 + 1 = k + 1 + 1 - 1 := by omega
    have hcast : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab)).toFun z = hab ▸ z := by
      intro a b hab z; subst hab; rfl
    rw [hcast _ _ (by omega : k - 1 + 1 = k + 1 - 1), hcast _ _ h3]
    have hgen : ∀ (m : Int) (y : (X.deg m).carrier),
        (X.diff (m + 1)).toFun ((X.deg (m + 1)).neg ((X.diff m).toFun y)) =
          (X.deg (m + 1 + 1)).zero := fun m y => by
      rw [abHom_map_neg, X.diff_sq, ab_neg_zero]
    have hstep : ∀ (p q : Int) (hpq : p = q) (y : (X.deg p).carrier),
        (X.diff q).toFun (hpq ▸ y) = (congrArg (fun t => t + 1) hpq) ▸ (X.diff p).toFun y := by
      intro p q hpq y; subst hpq; rfl
    rw [hstep _ _ (by omega : k - 1 + 1 = k + 1 - 1)]
    rw [hgen (k - 1) x]
    have h0 : ∀ (p q : Int) (hpq : p = q),
        (hpq ▸ (X.deg p).zero : (X.deg q).carrier) = (X.deg q).zero := by
      intro p q hpq; subst hpq; rfl
    rw [h0 _ _ (by omega : k - 1 + 1 + 1 = k + 1 - 1 + 1), ab_neg_zero,
        h0 _ _ h3]

private def unshiftChainMap {X Y : ChainCpx} (f : ChainMap X Y) :
    ChainMap (unshiftCpx X) (unshiftCpx Y) where
  map k := f.map (k - 1)
  comm k x := by
    dsimp only [unshiftCpx] at x ⊢
    show (abCast (congrArg Y.deg (by omega))).toFun
        ((Y.deg (k - 1 + 1)).neg ((Y.diff (k - 1)).toFun ((f.map (k - 1)).toFun x))) =
      (f.map (k + 1 - 1)).toFun
        ((abCast (congrArg X.deg (by omega))).toFun
          ((X.deg (k - 1 + 1)).neg ((X.diff (k - 1)).toFun x)))
    have hcast : ∀ (C : ChainCpx) (a b : Int) (hab : a = b) (z : (C.deg a).carrier),
        (abCast (congrArg C.deg hab)).toFun z = hab ▸ z := by
      intro C a b hab z; subst hab; rfl
    rw [hcast Y _ _ (by omega : k - 1 + 1 = k + 1 - 1),
        hcast X _ _ (by omega : k - 1 + 1 = k + 1 - 1)]
    have hnat : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (f.map b).toFun (hab ▸ z) = hab ▸ (f.map a).toFun z := by
      intro a b hab z; subst hab; rfl
    rw [hnat _ _ (by omega : k - 1 + 1 = k + 1 - 1), abHom_map_neg, f.comm]

private def unshiftChainHtpy {X Y : ChainCpx} {f g : ChainMap X Y} (s : ChainHtpy f g) :
    ChainHtpy (unshiftChainMap f) (unshiftChainMap g) where
  h k := abHomComp (abCast (congrArg X.deg (by omega))) (abHomNeg (s.h (k - 1)))
  htpy k x := by
    dsimp only [unshiftCpx, unshiftChainMap] at x ⊢
    have hcast : ∀ (C : ChainCpx) (a b : Int) (hab : a = b) (z : (C.deg a).carrier),
        (abCast (congrArg C.deg hab)).toFun z = hab ▸ z := by
      intro C a b hab z; subst hab; rfl
    have heq : k + 1 - 1 = k - 1 + 1 := by omega
    have hs := s.htpy (k - 1) (heq ▸ x)
    have htr : ∀ (a b : Int) (hab : a = b) (z : (X.deg b).carrier),
        (Y.deg b).add ((f.map b).toFun z) ((Y.deg b).neg ((g.map b).toFun z)) =
          hab ▸ ((Y.deg a).add ((f.map a).toFun (hab.symm ▸ z))
            ((Y.deg a).neg ((g.map a).toFun (hab.symm ▸ z)))) := by
      intro a b hab z; subst hab; rfl
    show (Y.deg (k + 1 - 1)).add ((f.map (k + 1 - 1)).toFun x)
        ((Y.deg (k + 1 - 1)).neg ((g.map (k + 1 - 1)).toFun x)) =
      (Y.deg (k + 1 - 1)).add
        ((abCast (congrArg Y.deg heq.symm)).toFun
          ((Y.deg (k - 1 + 1)).neg ((Y.diff (k - 1)).toFun
            ((Y.deg (k - 1)).neg ((s.h (k - 1)).toFun ((abCast (congrArg X.deg heq)).toFun x))))))
        ((Y.deg (k + 1 - 1)).neg ((s.h (k + 1 - 1)).toFun
          ((abCast (congrArg X.deg (by omega))).toFun
            ((abCast (congrArg X.deg (by omega))).toFun
              ((X.deg (k + 1 - 1 + 1)).neg ((X.diff (k + 1 - 1)).toFun x))))))
    rw [htr (k - 1 + 1) (k + 1 - 1) heq.symm x, hs]
    rw [hcast Y _ _ heq.symm, hcast X _ _ heq,
        hcast X _ _ (by omega : k + 1 + 1 - 1 = k + 1 - 1 + 1),
        hcast X _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1),
        abHom_map_neg, ab_neg_neg]
    have hgen : ∀ (a b : Int) (hab : a = b) (y₁ y₂ : (Y.deg a).carrier),
        (hab ▸ (Y.deg a).add y₁ y₂ : (Y.deg b).carrier) =
          (Y.deg b).add (hab ▸ y₁) (hab ▸ y₂) := by
      intro a b hab y₁ y₂; subst hab; rfl
    rw [hgen _ _ heq.symm]
    congr 1
    have h2 : ∀ (p q : Int) (hpq : p = q) (z : (X.deg q).carrier),
        (hpq ▸ (s.h p).toFun ((X.diff p).toFun (hpq.symm ▸ z)) : (Y.deg q).carrier) =
          (Y.deg q).neg ((s.h q).toFun
            ((X.deg (q + 1)).neg ((X.diff q).toFun z))) := by
      intro p q hpq z; subst hpq
      rw [abHom_map_neg, ab_neg_neg]
    have hcancel : ∀ (p q : Int) (hpq : p = q) (w : (X.deg p).carrier),
        (hpq.symm ▸ (hpq ▸ w : (X.deg q).carrier) : (X.deg p).carrier) = w := by
      intro p q hpq w; subst hpq; rfl
    rw [hcancel _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1)]
    exact h2 (k - 1 + 1) (k + 1 - 1) heq.symm x

private def shiftUnshiftHomCpx (X : ChainCpx) : ChainMap (shiftCpx (unshiftCpx X)) X where
  map k := abCast (congrArg X.deg (by omega))
  comm k x := by
    dsimp only [shiftCpx, unshiftCpx] at x ⊢
    have hcast : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab)).toFun z = hab ▸ z := by
      intro a b hab z; subst hab; rfl
    show (X.diff k).toFun ((abCast (congrArg X.deg (by omega))).toFun x) =
      (abCast (congrArg X.deg (by omega))).toFun
        ((X.deg (k + 1 + 1 - 1)).neg
          ((abCast (congrArg X.deg (by omega))).toFun
            ((X.deg (k + 1 - 1 + 1)).neg ((X.diff (k + 1 - 1)).toFun x))))
    rw [hcast _ _ (by omega : k + 1 - 1 = k),
        hcast _ _ (by omega : k + 1 + 1 - 1 = k + 1),
        hcast _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1)]
    have hstep : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (X.diff b).toFun (hab ▸ z) =
          (congrArg (fun t => t + 1) hab) ▸ (X.diff a).toFun z := by
      intro a b hab z; subst hab; rfl
    rw [hstep _ _ (by omega : k + 1 - 1 = k)]
    have hneg : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (X.deg b).neg (hab ▸ z) = hab ▸ (X.deg a).neg z := by
      intro a b hab z; subst hab; rfl
    rw [hneg _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1), ab_neg_neg]
    have htr : ∀ (a b c : Int) (h1 : a = b) (h2 : b = c) (z : (X.deg a).carrier),
        (h2 ▸ (h1 ▸ z : (X.deg b).carrier) : (X.deg c).carrier) = (h1.trans h2) ▸ z := by
      intro a b c h1 h2 z; subst h1; subst h2; rfl
    rw [htr _ _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1) (by omega : k + 1 + 1 - 1 = k + 1)]

private def shiftUnshiftInvCpx (X : ChainCpx) : ChainMap X (shiftCpx (unshiftCpx X)) where
  map k := abCast (congrArg X.deg (by omega))
  comm k x := by
    dsimp only [shiftCpx, unshiftCpx] at x ⊢
    have hcast : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab)).toFun z = hab ▸ z := by
      intro a b hab z; subst hab; rfl
    show (X.deg (k + 1 + 1 - 1)).neg
        ((abCast (congrArg X.deg (by omega))).toFun
          ((X.deg (k + 1 - 1 + 1)).neg
            ((X.diff (k + 1 - 1)).toFun ((abCast (congrArg X.deg (by omega))).toFun x)))) =
      (abCast (congrArg X.deg (by omega))).toFun ((X.diff k).toFun x)
    rw [hcast _ _ (by omega : k = k + 1 - 1),
        hcast _ _ (by omega : k + 1 = k + 1 + 1 - 1),
        hcast _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1)]
    have hneg : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (X.deg b).neg (hab ▸ z) = hab ▸ (X.deg a).neg z := by
      intro a b hab z; subst hab; rfl
    rw [hneg _ _ (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1), ab_neg_neg]
    have hstep : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (X.diff b).toFun (hab ▸ z) =
          (congrArg (fun t => t + 1) hab) ▸ (X.diff a).toFun z := by
      intro a b hab z; subst hab; rfl
    rw [hstep _ _ (by omega : k = k + 1 - 1)]
    have htr : ∀ (a b c : Int) (h1 : a = b) (h2 : b = c) (z : (X.deg a).carrier),
        (h2 ▸ (h1 ▸ z : (X.deg b).carrier) : (X.deg c).carrier) = (h1.trans h2) ▸ z := by
      intro a b c h1 h2 z; subst h1; subst h2; rfl
    rw [htr _ _ _ (congrArg (fun t => t + 1) (by omega : k = k + 1 - 1))
          (by omega : k + 1 - 1 + 1 = k + 1 + 1 - 1)]

private def unshiftShiftHomCpx (X : ChainCpx) : ChainMap (unshiftCpx (shiftCpx X)) X where
  map k := abCast (congrArg X.deg (by omega))
  comm k x := by
    dsimp only [shiftCpx, unshiftCpx] at x ⊢
    have hcast : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab)).toFun z = hab ▸ z := by
      intro a b hab z; subst hab; rfl
    show (X.diff k).toFun ((abCast (congrArg X.deg (by omega))).toFun x) =
      (abCast (congrArg X.deg (by omega))).toFun
        ((abCast (congrArg X.deg (by omega))).toFun
          ((X.deg (k - 1 + 1 + 1)).neg
            ((X.deg (k - 1 + 1 + 1)).neg ((X.diff (k - 1 + 1)).toFun x))))
    rw [ab_neg_neg,
        hcast _ _ (by omega : k - 1 + 1 = k),
        hcast _ _ (by omega : k + 1 - 1 + 1 = k + 1),
        hcast _ _ (by omega : k - 1 + 1 + 1 = k + 1 - 1 + 1)]
    have hstep : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (X.diff b).toFun (hab ▸ z) =
          (congrArg (fun t => t + 1) hab) ▸ (X.diff a).toFun z := by
      intro a b hab z; subst hab; rfl
    rw [hstep _ _ (by omega : k - 1 + 1 = k)]
    have htr : ∀ (a b c : Int) (h1 : a = b) (h2 : b = c) (z : (X.deg a).carrier),
        (h2 ▸ (h1 ▸ z : (X.deg b).carrier) : (X.deg c).carrier) = (h1.trans h2) ▸ z := by
      intro a b c h1 h2 z; subst h1; subst h2; rfl
    rw [htr _ _ _ (by omega : k - 1 + 1 + 1 = k + 1 - 1 + 1) (by omega : k + 1 - 1 + 1 = k + 1)]

private def unshiftShiftInvCpx (X : ChainCpx) : ChainMap X (unshiftCpx (shiftCpx X)) where
  map k := abCast (congrArg X.deg (by omega))
  comm k x := by
    dsimp only [shiftCpx, unshiftCpx] at x ⊢
    have hcast : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab)).toFun z = hab ▸ z := by
      intro a b hab z; subst hab; rfl
    show (abCast (congrArg X.deg (by omega))).toFun
        ((X.deg (k - 1 + 1 + 1)).neg
          ((X.deg (k - 1 + 1 + 1)).neg
            ((X.diff (k - 1 + 1)).toFun ((abCast (congrArg X.deg (by omega))).toFun x)))) =
      (abCast (congrArg X.deg (by omega))).toFun ((X.diff k).toFun x)
    rw [ab_neg_neg,
        hcast _ _ (by omega : k = k - 1 + 1),
        hcast _ _ (by omega : k + 1 = k + 1 - 1 + 1),
        hcast _ _ (by omega : k - 1 + 1 + 1 = k + 1 - 1 + 1)]
    have hstep : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (X.diff b).toFun (hab ▸ z) =
          (congrArg (fun t => t + 1) hab) ▸ (X.diff a).toFun z := by
      intro a b hab z; subst hab; rfl
    rw [hstep _ _ (by omega : k = k - 1 + 1)]
    have htr : ∀ (a b c : Int) (h1 : a = b) (h2 : b = c) (z : (X.deg a).carrier),
        (h2 ▸ (h1 ▸ z : (X.deg b).carrier) : (X.deg c).carrier) = (h1.trans h2) ▸ z := by
      intro a b c h1 h2 z; subst h1; subst h2; rfl
    rw [htr _ _ _ (congrArg (fun t => t + 1) (by omega : k = k - 1 + 1))
          (by omega : k - 1 + 1 + 1 = k + 1 - 1 + 1)]

/-- Mapping cone `Cone(u)` of a cochain map `u : A → B`. -/
private def coneCpx {A B : ChainCpx} (u : ChainMap A B) : ChainCpx where
  deg k := binProdAb (B.deg k) (A.deg (k + 1))
  diff k := {
    toFun p := ((B.deg (k + 1)).add ((B.diff k).toFun p.1) ((u.map (k + 1)).toFun p.2),
                (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.2))
    map_zero := by
      dsimp only [binProdAb]
      exact Prod.ext
        (by rw [(B.diff k).map_zero, (u.map (k + 1)).map_zero, (B.deg (k + 1)).add_zero])
        (by rw [(A.diff (k + 1)).map_zero, ab_neg_zero])
    map_add p q := by
      dsimp only [binProdAb] at p q ⊢
      exact Prod.ext
        (by rw [(B.diff k).map_add, (u.map (k + 1)).map_add, ab_add4])
        (by rw [(A.diff (k + 1)).map_add, ab_neg_add])
  }
  diff_sq k p := Prod.ext
    (by
      show (B.deg (k + 1 + 1)).add
        ((B.diff (k + 1)).toFun ((B.deg (k + 1)).add ((B.diff k).toFun p.1) ((u.map (k + 1)).toFun p.2)))
        ((u.map (k + 1 + 1)).toFun ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.2))) =
        (B.deg (k + 1 + 1)).zero
      rw [(B.diff (k + 1)).map_add, B.diff_sq, (B.deg (k + 1 + 1)).zero_add,
          abHom_map_neg, u.comm, ab_add_right_neg])
    (by
      show (A.deg (k + 1 + 1 + 1)).neg
        ((A.diff (k + 1 + 1)).toFun ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.2))) =
        (A.deg (k + 1 + 1 + 1)).zero
      rw [abHom_map_neg, ab_neg_neg, A.diff_sq])

private def coneIn {A B : ChainCpx} (u : ChainMap A B) : ChainMap B (coneCpx u) where
  map k := {
    toFun b := (b, (A.deg (k + 1)).zero)
    map_zero := rfl
    map_add _ _ := Prod.ext rfl ((A.deg (k + 1)).add_zero _).symm
  }
  comm k b := Prod.ext
    (by show (B.deg (k + 1)).add ((B.diff k).toFun b) ((u.map (k + 1)).toFun (A.deg (k + 1)).zero) =
          (B.diff k).toFun b
        rw [(u.map (k + 1)).map_zero, (B.deg (k + 1)).add_zero])
    (by show (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun (A.deg (k + 1)).zero) =
          (A.deg (k + 1 + 1)).zero
        rw [(A.diff (k + 1)).map_zero, ab_neg_zero])

private def coneOut {A B : ChainCpx} (u : ChainMap A B) : ChainMap (coneCpx u) (shiftCpx A) where
  map _ := {
    toFun p := p.2
    map_zero := rfl
    map_add _ _ := rfl
  }
  comm _ _ := rfl

private abbrev KAbPreCat : PreCat.{1} where
  Obj := ChainCpx
  Hom := KAbHom
  id X := Quot.mk _ (chainMapId X)
  comp := kabComp
  id_comp f := by induction f using Quot.ind with | _ _ => rfl
  comp_id f := by induction f using Quot.ind with | _ _ => rfl
  comp_assoc f g h :=
    @Quot.ind _ _ (fun f => kabComp (kabComp f g) h = kabComp f (kabComp g h))
      (fun f' => @Quot.ind _ _ (fun g => kabComp (kabComp (Quot.mk _ f') g) h =
          kabComp (Quot.mk _ f') (kabComp g h))
        (fun g' => @Quot.ind _ _ (fun h => kabComp (kabComp (Quot.mk _ f') (Quot.mk _ g')) h =
            kabComp (Quot.mk _ f') (kabComp (Quot.mk _ g') h))
          (fun _ => rfl) h) g) f

private def KAbShiftMap {X Y : ChainCpx} : KAbHom X Y → KAbHom (shiftCpx X) (shiftCpx Y) :=
  Quot.lift (fun f => Quot.mk _ (shiftChainMap f))
    (fun _ _ ⟨s⟩ => Quot.sound ⟨shiftChainHtpy s⟩)

private def KAbUnshiftMap {X Y : ChainCpx} : KAbHom X Y → KAbHom (unshiftCpx X) (unshiftCpx Y) :=
  Quot.lift (fun f => Quot.mk _ (unshiftChainMap f))
    (fun _ _ ⟨s⟩ => Quot.sound ⟨unshiftChainHtpy s⟩)

private def KAbIsDist {X Y Z : ChainCpx}
    (f : KAbHom X Y) (g : KAbHom Y Z) (h : KAbHom Z (shiftCpx X)) : Prop :=
  ∃ (A B : ChainCpx) (u : ChainMap A B)
    (eX : Iso KAbPreCat A X) (eY : Iso KAbPreCat B Y) (eZ : Iso KAbPreCat (coneCpx u) Z),
    kabComp (kabMk u) eY.hom = kabComp eX.hom f ∧
    kabComp (kabMk (coneIn u)) eZ.hom = kabComp eY.hom g ∧
    kabComp (kabMk (coneOut u)) (KAbShiftMap eX.hom) = kabComp eZ.hom h

private theorem KAb_dist_iso {X Y Z X' Y' Z' : ChainCpx}
    {f : KAbHom X Y} {g : KAbHom Y Z} {h : KAbHom Z (shiftCpx X)}
    {f' : KAbHom X' Y'} {g' : KAbHom Y' Z'} {h' : KAbHom Z' (shiftCpx X')}
    (uIso : Iso KAbPreCat X X') (vIso : Iso KAbPreCat Y Y') (wIso : Iso KAbPreCat Z Z')
    (hD : KAbIsDist f g h)
    (h1 : kabComp f vIso.hom = kabComp uIso.hom f')
    (h2 : kabComp g wIso.hom = kabComp vIso.hom g')
    (h3 : kabComp h (KAbShiftMap uIso.hom) = kabComp wIso.hom h') :
    KAbIsDist f' g' h' := by
  rcases hD with ⟨A, B, u, eX, eY, eZ, hf, hg, hh⟩
  refine ⟨A, B, u, isoTrans eX uIso, isoTrans eY vIso, isoTrans eZ wIso, ?_, ?_, ?_⟩
  · change kabComp (kabMk u) (kabComp eY.hom vIso.hom) = kabComp (kabComp eX.hom uIso.hom) f'
    rw [← kabComp_assoc, hf, kabComp_assoc, h1, ← kabComp_assoc]
  · change kabComp (kabMk (coneIn u)) (kabComp eZ.hom wIso.hom) =
        kabComp (kabComp eY.hom vIso.hom) g'
    rw [← kabComp_assoc, hg, kabComp_assoc, h2, ← kabComp_assoc]
  · change kabComp (kabMk (coneOut u)) (KAbShiftMap (kabComp eX.hom uIso.hom)) =
        kabComp (kabComp eZ.hom wIso.hom) h'
    have hsm : KAbShiftMap (kabComp eX.hom uIso.hom) =
        kabComp (KAbShiftMap eX.hom) (KAbShiftMap uIso.hom) :=
      @Quot.ind _ _ (fun a => KAbShiftMap (kabComp a uIso.hom) =
          kabComp (KAbShiftMap a) (KAbShiftMap uIso.hom))
        (fun a' => @Quot.ind _ _ (fun b => KAbShiftMap (kabComp (Quot.mk _ a') b) =
            kabComp (KAbShiftMap (Quot.mk _ a')) (KAbShiftMap b))
          (fun _ => rfl) uIso.hom) eX.hom
    rw [hsm, ← kabComp_assoc, hh, kabComp_assoc, h3, ← kabComp_assoc]

private theorem KAb_dist_rotate_std {A B : ChainCpx} (u : ChainMap A B) :
    KAbIsDist (kabMk (coneIn u)) (kabMk (coneOut u))
      (kabNeg (KAbShiftMap (kabMk u))) := by
  let i := coneIn u
  let Φ : ChainMap (coneCpx i) (shiftCpx A) := {
    map _ := {
      toFun p := p.1.2
      map_zero := rfl
      map_add _ _ := rfl
    }
    comm k p := by
      show (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.1.2) =
        (A.deg (k + 1 + 1)).add
          ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.1.2))
          (A.deg (k + 1 + 1)).zero
      exact ((A.deg (k + 1 + 1)).add_zero _).symm
  }
  let Ψ : ChainMap (shiftCpx A) (coneCpx i) := {
    map k := {
      toFun a := (((B.deg k).zero, a), (B.deg (k + 1)).neg ((u.map (k + 1)).toFun a))
      map_zero := by
        dsimp only [shiftCpx, coneCpx, binProdAb]
        exact Prod.ext (Prod.ext rfl rfl) (by rw [(u.map (k + 1)).map_zero, ab_neg_zero])
      map_add a₁ a₂ := by
        dsimp only [shiftCpx, coneCpx, binProdAb] at a₁ a₂ ⊢
        exact Prod.ext
          (Prod.ext ((B.deg k).add_zero _).symm rfl)
          (by rw [(u.map (k + 1)).map_add, ab_neg_add])
    }
    comm k a := by
      dsimp only [shiftCpx, coneCpx, binProdAb] at a ⊢
      exact Prod.ext
        (Prod.ext
          (by
            show (B.deg (k + 1)).add
                ((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((u.map (k + 1)).toFun a))
                ((B.deg (k + 1)).neg ((u.map (k + 1)).toFun a)) = (B.deg (k + 1)).zero
            rw [(B.diff k).map_zero, (B.deg (k + 1)).zero_add, ab_add_right_neg])
          (by
            show (A.deg (k + 1 + 1)).add
                ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a))
                (A.deg (k + 1 + 1)).zero =
              (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)
            rw [(A.deg (k + 1 + 1)).add_zero]))
        (by
          show (B.deg (k + 1 + 1)).neg
              ((B.diff (k + 1)).toFun ((B.deg (k + 1)).neg ((u.map (k + 1)).toFun a))) =
            (B.deg (k + 1 + 1)).neg
              ((u.map (k + 1 + 1)).toFun ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)))
          rw [abHom_map_neg, abHom_map_neg, u.comm])
  }
  have hΨΦ : chainMapComp Ψ Φ = chainMapId (shiftCpx A) := chainMap_ext (fun _ _ => rfl)
  have hΦΨ : ChainHtpy (chainMapId (coneCpx i)) (chainMapComp Φ Ψ) := {
    h k := {
      toFun p := (((B.deg k).zero, (A.deg (k + 1)).zero), p.1.1)
      map_zero := rfl
      map_add _ _ := Prod.ext (Prod.ext ((B.deg k).add_zero _).symm ((A.deg (k + 1)).add_zero _).symm) rfl
    }
    htpy k p := by
      dsimp only [coneCpx, binProdAb] at p ⊢
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · show (B.deg (k + 1)).add p.1.1 ((B.deg (k + 1)).neg (B.deg (k + 1)).zero) =
            (B.deg (k + 1)).add
              ((B.deg (k + 1)).add
                ((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero)
                  ((u.map (k + 1)).toFun (A.deg (k + 1)).zero))
                p.1.1)
              (B.deg (k + 1)).zero
        rw [ab_neg_zero, (B.deg (k + 1)).add_zero, (B.diff k).map_zero,
            (u.map (k + 1)).map_zero, (B.deg (k + 1)).add_zero,
            (B.deg (k + 1)).zero_add, (B.deg (k + 1)).zero_add]
      · show (A.deg (k + 1 + 1)).add p.1.2 ((A.deg (k + 1 + 1)).neg p.1.2) =
            (A.deg (k + 1 + 1)).add
              ((A.deg (k + 1 + 1)).add
                ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun (A.deg (k + 1)).zero))
                (A.deg (k + 1 + 1)).zero)
              (A.deg (k + 1 + 1)).zero
        rw [ab_add_right_neg, (A.diff (k + 1)).map_zero, ab_neg_zero,
            (A.deg (k + 1 + 1)).add_zero, (A.deg (k + 1 + 1)).add_zero]
      · show (B.deg (k + 1 + 1)).add p.2
            ((B.deg (k + 1 + 1)).neg ((B.deg (k + 1 + 1)).neg ((u.map (k + 1 + 1)).toFun p.1.2))) =
          (B.deg (k + 1 + 1)).add
            ((B.deg (k + 1 + 1)).neg ((B.diff (k + 1)).toFun p.1.1))
            ((B.deg (k + 1 + 1)).add
              ((B.deg (k + 1 + 1)).add ((B.diff (k + 1)).toFun p.1.1)
                ((u.map (k + 1 + 1)).toFun p.1.2))
              p.2)
        rw [ab_neg_neg, ← (B.deg (k + 1 + 1)).add_assoc,
            ← (B.deg (k + 1 + 1)).add_assoc ((B.deg (k + 1 + 1)).neg _),
            (B.deg (k + 1 + 1)).add_left_neg, (B.deg (k + 1 + 1)).zero_add,
            (B.deg (k + 1 + 1)).add_comm]
  }
  let eZ : Iso KAbPreCat (coneCpx i) (shiftCpx A) := {
    hom := Quot.mk _ Φ
    inv := Quot.mk _ Ψ
    hom_inv := kabHom_eq_iff.mpr ⟨chainHtpySymm hΦΨ⟩
    inv_hom := congrArg (Quot.mk _) hΨΦ
  }
  refine ⟨B, coneCpx u, i, @isoRefl KAbPreCat B, @isoRefl KAbPreCat (coneCpx u), eZ, rfl, ?_, ?_⟩
  · apply congrArg (Quot.mk _)
    exact chainMap_ext (fun _ _ => rfl)
  · have hstep : kabComp (kabMk Ψ) (kabMk (coneOut i)) =
        kabNeg (KAbShiftMap (kabMk u)) := by
      apply congrArg (Quot.mk _)
      exact chainMap_ext (fun _ _ => rfl)
    have h1 := congrArg (kabComp (kabMk Φ)) hstep
    have hez : kabComp (kabMk Φ) (kabMk Ψ) = kabMk (chainMapId (coneCpx i)) := eZ.hom_inv
    rw [← kabComp_assoc, hez, kabId_comp] at h1
    change kabMk (coneOut i) = kabComp (kabMk Φ) (kabNeg (KAbShiftMap (kabMk u)))
    exact h1

private theorem KAb_dist_hom_exact_std {A B W : ChainCpx} (u : ChainMap A B)
    (w : ChainMap (coneCpx u) W) (s : ChainHtpy (chainMapComp (coneIn u) w) (chainMapZero B W)) :
    ∃ v : ChainMap (shiftCpx A) W,
      ChainRel (chainMapComp (coneOut u) v) w := by
  let v : ChainMap (shiftCpx A) W := {
    map k := {
      toFun a := (W.deg k).add ((w.map k).toFun ((B.deg k).zero, a))
        ((W.deg k).neg ((s.h k).toFun ((u.map (k + 1)).toFun a)))
      map_zero := by
        dsimp only [shiftCpx]
        change (W.deg k).add ((w.map k).toFun ((coneCpx u).deg k).zero)
          ((W.deg k).neg ((s.h k).toFun ((u.map (k + 1)).toFun (A.deg (k + 1)).zero))) = (W.deg k).zero
        rw [(w.map k).map_zero, (u.map (k + 1)).map_zero, (s.h k).map_zero,
            ab_neg_zero, (W.deg k).add_zero]
      map_add a₁ a₂ := by
        dsimp only [shiftCpx] at a₁ a₂ ⊢
        let x₁ : ((coneCpx u).deg k).carrier := ((B.deg k).zero, a₁)
        let x₂ : ((coneCpx u).deg k).carrier := ((B.deg k).zero, a₂)
        have hpair : (((B.deg k).zero, (A.deg (k + 1)).add a₁ a₂) : ((coneCpx u).deg k).carrier) =
            ((coneCpx u).deg k).add x₁ x₂ :=
          Prod.ext ((B.deg k).add_zero _).symm rfl
        rw [hpair, (w.map k).map_add x₁ x₂, (u.map (k + 1)).map_add, (s.h k).map_add,
            ab_neg_add, ab_add4]
    }
    comm k a := by
      dsimp only [shiftCpx] at a ⊢
      have hw := w.comm k ((B.deg k).zero, a)
      let y₁ : ((coneCpx u).deg (k + 1)).carrier := ((u.map (k + 1)).toFun a, (A.deg (k + 1 + 1)).zero)
      let y₂ : ((coneCpx u).deg (k + 1)).carrier := ((B.deg (k + 1)).zero, (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a))
      have hpair : (((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((u.map (k + 1)).toFun a),
          (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)) : ((coneCpx u).deg (k + 1)).carrier) =
          ((coneCpx u).deg (k + 1)).add y₁ y₂ := by
        dsimp only [coneCpx, binProdAb, y₁, y₂]
        exact Prod.ext
          (by rw [(B.diff k).map_zero, (B.deg (k + 1)).zero_add, (B.deg (k + 1)).add_zero])
          (by rw [(A.deg (k + 1 + 1)).zero_add])
      show (W.diff k).toFun ((W.deg k).add ((w.map k).toFun ((B.deg k).zero, a))
          ((W.deg k).neg ((s.h k).toFun ((u.map (k + 1)).toFun a)))) =
        (W.deg (k + 1)).add
          ((w.map (k + 1)).toFun y₂)
          ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun
            ((u.map (k + 1 + 1)).toFun ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)))))
      rw [(W.diff k).map_add, abHom_map_neg, hw]
      change (W.deg (k + 1)).add
          ((w.map (k + 1)).toFun
            (((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((u.map (k + 1)).toFun a),
              (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)) : ((coneCpx u).deg (k + 1)).carrier))
          ((W.deg (k + 1)).neg ((W.diff k).toFun ((s.h k).toFun ((u.map (k + 1)).toFun a)))) = _
      rw [hpair, (w.map (k + 1)).map_add y₁ y₂]
      have hs := s.htpy k ((u.map (k + 1)).toFun a)
      change (W.deg (k + 1)).add ((w.map (k + 1)).toFun ((u.map (k + 1)).toFun a, (A.deg (k + 1 + 1)).zero))
          ((W.deg (k + 1)).neg (W.deg (k + 1)).zero) =
        (W.deg (k + 1)).add
          ((W.diff k).toFun ((s.h k).toFun ((u.map (k + 1)).toFun a)))
          ((s.h (k + 1)).toFun ((B.diff (k + 1)).toFun ((u.map (k + 1)).toFun a))) at hs
      rw [ab_neg_zero, (W.deg (k + 1)).add_zero] at hs
      rw [hs, u.comm, abHom_map_neg, abHom_map_neg, ab_neg_neg]
      rw [(W.deg (k + 1)).add_assoc, (W.deg (k + 1)).add_assoc,
          (W.deg (k + 1)).add_comm ((s.h (k + 1)).toFun _) _,
          (W.deg (k + 1)).add_comm ((w.map (k + 1)).toFun y₂),
          ← (W.deg (k + 1)).add_assoc ((W.diff k).toFun _),
          ← (W.deg (k + 1)).add_assoc ((W.diff k).toFun _),
          ab_add_right_neg, (W.deg (k + 1)).zero_add]
  }
  refine ⟨v, ⟨{
    h k := {
      toFun p := (W.deg k).neg ((s.h k).toFun p.1)
      map_zero := by
        dsimp only [coneCpx, binProdAb]
        rw [(s.h k).map_zero, ab_neg_zero]
      map_add p q := by
        dsimp only [coneCpx, binProdAb] at p q ⊢
        rw [(s.h k).map_add, ab_neg_add]
    }
    htpy k p := by
      dsimp only [coneCpx, binProdAb] at p ⊢
      let p₁ : ((coneCpx u).deg (k + 1)).carrier := (p.1, (A.deg (k + 1 + 1)).zero)
      let p₂ : ((coneCpx u).deg (k + 1)).carrier := ((B.deg (k + 1)).zero, p.2)
      have hp : (p : ((coneCpx u).deg (k + 1)).carrier) =
          ((coneCpx u).deg (k + 1)).add p₁ p₂ :=
        Prod.ext ((B.deg (k + 1)).add_zero _).symm ((A.deg (k + 1 + 1)).zero_add _).symm
      have hw : (w.map (k + 1)).toFun p =
          (W.deg (k + 1)).add ((w.map (k + 1)).toFun p₁) ((w.map (k + 1)).toFun p₂) := by
        have h1 := congrArg (w.map (k + 1)).toFun hp
        rw [(w.map (k + 1)).map_add p₁ p₂] at h1
        exact h1
      have hs := s.htpy k p.1
      change (W.deg (k + 1)).add ((w.map (k + 1)).toFun (p.1, (A.deg (k + 1 + 1)).zero))
          ((W.deg (k + 1)).neg (W.deg (k + 1)).zero) =
        (W.deg (k + 1)).add ((W.diff k).toFun ((s.h k).toFun p.1))
          ((s.h (k + 1)).toFun ((B.diff (k + 1)).toFun p.1)) at hs
      rw [ab_neg_zero, (W.deg (k + 1)).add_zero] at hs
      show (W.deg (k + 1)).add
          ((W.deg (k + 1)).add ((w.map (k + 1)).toFun ((B.deg (k + 1)).zero, p.2))
            ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun ((u.map (k + 1 + 1)).toFun p.2))))
          ((W.deg (k + 1)).neg ((w.map (k + 1)).toFun p)) =
        (W.deg (k + 1)).add
          ((W.diff k).toFun ((W.deg k).neg ((s.h k).toFun p.1)))
          ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun
            ((B.deg (k + 1 + 1)).add ((B.diff (k + 1)).toFun p.1)
              ((u.map (k + 1 + 1)).toFun p.2))))
      rw [hw, hs, ab_neg_add, ab_neg_add, abHom_map_neg, (s.h (k + 1)).map_add, ab_neg_add]
      change (W.deg (k + 1)).add
          ((W.deg (k + 1)).add ((w.map (k + 1)).toFun p₂)
            ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun ((u.map (k + 1 + 1)).toFun p.2))))
          ((W.deg (k + 1)).add
            ((W.deg (k + 1)).add ((W.deg (k + 1)).neg ((W.diff k).toFun ((s.h k).toFun p.1)))
              ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun ((B.diff (k + 1)).toFun p.1))))
            ((W.deg (k + 1)).neg ((w.map (k + 1)).toFun p₂))) = _
      rw [ab_cancel_outer, (W.deg (k + 1)).add_comm, (W.deg (k + 1)).add_assoc]
  }⟩⟩

private def KAb : TriCat.{1} where
  Obj := ChainCpx
  Hom := KAbHom
  id X := Quot.mk _ (chainMapId X)
  comp := kabComp
  id_comp f := by induction f using Quot.ind with | _ _ => rfl
  comp_id f := by induction f using Quot.ind with | _ _ => rfl
  comp_assoc f g h := KAbPreCat.comp_assoc f g h
  zero := zeroCpx
  toZero X := Quot.mk _ (chainMapZero X zeroCpx)
  fromZero X := Quot.mk _ (chainMapZero zeroCpx X)
  toZero_unique f := by
    induction f using Quot.ind with
    | _ _ => exact congrArg (Quot.mk _) (chainMap_ext (fun _ _ => rfl))
  fromZero_unique f := by
    induction f using Quot.ind with
    | _ g =>
      exact congrArg (Quot.mk _) (chainMap_ext (fun k x => by
        have hx : x = () := rfl
        rw [hx]; exact (g.map k).map_zero))
  shift := shiftCpx
  shiftMap := KAbShiftMap
  shiftMap_id _ := rfl
  shiftMap_comp f g :=
    @Quot.ind _ _ (fun f => KAbShiftMap (kabComp f g) = kabComp (KAbShiftMap f) (KAbShiftMap g))
      (fun f' => @Quot.ind _ _ (fun g => KAbShiftMap (kabComp (Quot.mk _ f') g) =
          kabComp (KAbShiftMap (Quot.mk _ f')) (KAbShiftMap g))
        (fun _ => rfl) g) f
  unshift := unshiftCpx
  unshiftMap := KAbUnshiftMap
  unshiftMap_id _ := rfl
  unshiftMap_comp f g :=
    @Quot.ind _ _ (fun f => KAbUnshiftMap (kabComp f g) = kabComp (KAbUnshiftMap f) (KAbUnshiftMap g))
      (fun f' => @Quot.ind _ _ (fun g => KAbUnshiftMap (kabComp (Quot.mk _ f') g) =
          kabComp (KAbUnshiftMap (Quot.mk _ f')) (KAbUnshiftMap g))
        (fun _ => rfl) g) f
  shiftUnshiftHom X := Quot.mk _ (shiftUnshiftHomCpx X)
  shiftUnshiftInv X := Quot.mk _ (shiftUnshiftInvCpx X)
  shiftUnshift_hom_inv X := by
    apply congrArg (Quot.mk _)
    apply chainMap_ext
    intro k x
    dsimp only [shiftCpx, unshiftCpx] at x ⊢
    show (abCast (congrArg X.deg (by omega))).toFun
      ((abCast (congrArg X.deg (by omega))).toFun x) = x
    have h1 : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab.symm)).toFun ((abCast (congrArg X.deg hab)).toFun z) = z := by
      intro a b hab z; subst hab; rfl
    exact h1 (k + 1 - 1) k (by omega) x
  shiftUnshift_inv_hom X := by
    apply congrArg (Quot.mk _)
    apply chainMap_ext
    intro k x
    show (abCast (congrArg X.deg (by omega))).toFun
      ((abCast (congrArg X.deg (by omega))).toFun x) = x
    have h1 : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab.symm)).toFun ((abCast (congrArg X.deg hab)).toFun z) = z := by
      intro a b hab z; subst hab; rfl
    exact h1 k (k + 1 - 1) (by omega) x
  shiftUnshift_nat f := by
    induction f using Quot.ind with
    | _ g =>
      apply congrArg (Quot.mk _)
      apply chainMap_ext
      intro k x
      show (abCast (congrArg _ (by omega))).toFun ((g.map (k + 1 - 1)).toFun x) =
        (g.map k).toFun ((abCast (congrArg _ (by omega))).toFun x)
      have h1 : ∀ (a b : Int) (hab : a = b) (z : (AbGrp.carrier _)),
          (abCast (congrArg _ hab)).toFun ((g.map a).toFun z) =
            (g.map b).toFun ((abCast (congrArg _ hab)).toFun z) := by
        intro a b hab z; subst hab; rfl
      exact h1 (k + 1 - 1) k (by omega) x
  unshiftShiftHom X := Quot.mk _ (unshiftShiftHomCpx X)
  unshiftShiftInv X := Quot.mk _ (unshiftShiftInvCpx X)
  unshiftShift_hom_inv X := by
    apply congrArg (Quot.mk _)
    apply chainMap_ext
    intro k x
    dsimp only [shiftCpx, unshiftCpx] at x ⊢
    show (abCast (congrArg X.deg (by omega))).toFun
      ((abCast (congrArg X.deg (by omega))).toFun x) = x
    have h1 : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab.symm)).toFun ((abCast (congrArg X.deg hab)).toFun z) = z := by
      intro a b hab z; subst hab; rfl
    exact h1 (k - 1 + 1) k (by omega) x
  unshiftShift_inv_hom X := by
    apply congrArg (Quot.mk _)
    apply chainMap_ext
    intro k x
    show (abCast (congrArg X.deg (by omega))).toFun
      ((abCast (congrArg X.deg (by omega))).toFun x) = x
    have h1 : ∀ (a b : Int) (hab : a = b) (z : (X.deg a).carrier),
        (abCast (congrArg X.deg hab.symm)).toFun ((abCast (congrArg X.deg hab)).toFun z) = z := by
      intro a b hab z; subst hab; rfl
    exact h1 k (k - 1 + 1) (by omega) x
  unshiftShift_nat f := by
    induction f using Quot.ind with
    | _ g =>
      apply congrArg (Quot.mk _)
      apply chainMap_ext
      intro k x
      show (abCast (congrArg _ (by omega))).toFun ((g.map (k - 1 + 1)).toFun x) =
        (g.map k).toFun ((abCast (congrArg _ (by omega))).toFun x)
      have h1 : ∀ (a b : Int) (hab : a = b) (z : (AbGrp.carrier _)),
          (abCast (congrArg _ hab)).toFun ((g.map a).toFun z) =
            (g.map b).toFun ((abCast (congrArg _ hab)).toFun z) := by
        intro a b hab z; subst hab; rfl
      exact h1 (k - 1 + 1) k (by omega) x
  neg := kabNeg
  neg_comp f g :=
    @Quot.ind _ _ (fun f => kabComp (kabNeg f) g = kabNeg (kabComp f g))
      (fun f' => @Quot.ind _ _ (fun g => kabComp (kabNeg (Quot.mk _ f')) g =
          kabNeg (kabComp (Quot.mk _ f') g))
        (fun g' => congrArg (Quot.mk _) (chainMap_ext (fun k x =>
          abHom_map_neg (g'.map k) ((f'.map k).toFun x)))) g) f
  comp_neg f g :=
    @Quot.ind _ _ (fun f => kabComp f (kabNeg g) = kabNeg (kabComp f g))
      (fun f' => @Quot.ind _ _ (fun g => kabComp (Quot.mk _ f') (kabNeg g) =
          kabNeg (kabComp (Quot.mk _ f') g))
        (fun _ => rfl) g) f
  isDist := KAbIsDist
  dist_id X := by
    let eZ : Iso KAbPreCat (coneCpx (chainMapId X)) zeroCpx := {
      hom := Quot.mk _ (chainMapZero _ zeroCpx)
      inv := Quot.mk _ (chainMapZero zeroCpx _)
      hom_inv := kabHom_eq_iff.mpr ⟨{
        h k := {
          toFun p := ((X.deg k).zero, (X.deg (k + 1)).neg p.1)
          map_zero := by
            dsimp only [coneCpx, binProdAb]
            exact Prod.ext rfl (ab_neg_zero _)
          map_add p q := by
            dsimp only [coneCpx, binProdAb] at p q ⊢
            exact Prod.ext ((X.deg k).add_zero _).symm (ab_neg_add _ _ _)
        }
        htpy k p := by
          dsimp only [coneCpx, binProdAb] at p ⊢
          exact Prod.ext
            (by
              show (X.deg (k + 1)).add (X.deg (k + 1)).zero ((X.deg (k + 1)).neg p.1) =
                (X.deg (k + 1)).add
                  ((X.deg (k + 1)).add ((X.diff k).toFun (X.deg k).zero) ((X.deg (k + 1)).neg p.1))
                  (X.deg (k + 1)).zero
              rw [(X.diff k).map_zero, (X.deg (k + 1)).zero_add,
                  (X.deg (k + 1)).add_zero])
            (by
              show (X.deg (k + 1 + 1)).add (X.deg (k + 1 + 1)).zero ((X.deg (k + 1 + 1)).neg p.2) =
                (X.deg (k + 1 + 1)).add
                  ((X.deg (k + 1 + 1)).neg ((X.diff (k + 1)).toFun ((X.deg (k + 1)).neg p.1)))
                  ((X.deg (k + 1 + 1)).neg ((X.deg (k + 1 + 1)).add ((X.diff (k + 1)).toFun p.1) p.2))
              rw [abHom_map_neg, ab_neg_neg, ab_neg_add,
                  ← (X.deg (k + 1 + 1)).add_assoc, ab_add_right_neg,
                  (X.deg (k + 1 + 1)).zero_add])
      }⟩
      inv_hom := congrArg (Quot.mk _) (chainMap_ext (fun _ _ => rfl))
    }
    refine ⟨X, X, chainMapId X, @isoRefl KAbPreCat X, @isoRefl KAbPreCat X, eZ, rfl, ?_, ?_⟩
    · apply congrArg (Quot.mk _)
      exact chainMap_ext (fun _ _ => rfl)
    · have h0 : kabComp (kabMk (coneOut (chainMapId X))) (KAbShiftMap (kabMk (chainMapId X))) =
          kabComp (kabMk (chainMapZero (coneCpx (chainMapId X)) zeroCpx))
            (kabMk (chainMapZero zeroCpx (shiftCpx X))) := by
        have hcomp : kabComp eZ.hom eZ.inv = kabMk (chainMapId (coneCpx (chainMapId X))) := eZ.hom_inv
        have h1 := congrArg (fun k => kabComp k (kabMk (coneOut (chainMapId X)))) hcomp
        rw [kabId_comp, kabComp_assoc] at h1
        change kabComp (kabMk (coneOut (chainMapId X))) (kabMk (chainMapId (shiftCpx X))) = _
        change kabMk (coneOut (chainMapId X)) = _
        rw [← h1]
        show kabComp (kabMk (chainMapZero _ zeroCpx))
            (kabComp (kabMk (chainMapZero zeroCpx _)) (kabMk (coneOut (chainMapId X)))) = _
        apply congrArg (Quot.mk _)
        exact chainMap_ext (fun _ _ => rfl)
      exact h0
  dist_cone f := by
    induction f using Quot.ind with
    | _ u =>
      exact ⟨coneCpx u, Quot.mk _ (coneIn u), Quot.mk _ (coneOut u),
        ⟨_, _, u, isoRefl _, isoRefl _, isoRefl _, rfl, rfl, rfl⟩⟩
  dist_iso := KAb_dist_iso
  dist_rotate hD := by
    rcases hD with ⟨A, B, u, eX, eY, eZ, hf, hg, hh⟩
    have hrot := KAb_dist_rotate_std u
    let sX : Iso KAbPreCat (shiftCpx A) (shiftCpx _) := {
      hom := KAbShiftMap eX.hom
      inv := KAbShiftMap eX.inv
      hom_inv := by
        have h1 : kabComp (KAbShiftMap eX.hom) (KAbShiftMap eX.inv) =
            KAbShiftMap (kabComp eX.hom eX.inv) :=
          @Quot.ind _ _ (fun a => kabComp (KAbShiftMap a) (KAbShiftMap eX.inv) =
              KAbShiftMap (kabComp a eX.inv))
            (fun a' => @Quot.ind _ _ (fun b => kabComp (KAbShiftMap (Quot.mk _ a')) (KAbShiftMap b) =
                KAbShiftMap (kabComp (Quot.mk _ a') b))
              (fun _ => rfl) eX.inv) eX.hom
        show kabComp (KAbShiftMap eX.hom) (KAbShiftMap eX.inv) = _; rw [h1]; exact congrArg KAbShiftMap eX.hom_inv
      inv_hom := by
        have h1 : kabComp (KAbShiftMap eX.inv) (KAbShiftMap eX.hom) =
            KAbShiftMap (kabComp eX.inv eX.hom) :=
          @Quot.ind _ _ (fun a => kabComp (KAbShiftMap a) (KAbShiftMap eX.hom) =
              KAbShiftMap (kabComp a eX.hom))
            (fun a' => @Quot.ind _ _ (fun b => kabComp (KAbShiftMap (Quot.mk _ a')) (KAbShiftMap b) =
                KAbShiftMap (kabComp (Quot.mk _ a') b))
              (fun _ => rfl) eX.hom) eX.inv
        show kabComp (KAbShiftMap eX.inv) (KAbShiftMap eX.hom) = _; rw [h1]; exact congrArg KAbShiftMap eX.inv_hom
    }
    apply KAb_dist_iso eY eZ sX hrot hg hh
    have hsm1 : kabComp (KAbShiftMap (kabMk u)) (KAbShiftMap eY.hom) =
        KAbShiftMap (kabComp (kabMk u) eY.hom) :=
      @Quot.ind _ _ (fun b => kabComp (KAbShiftMap (kabMk u)) (KAbShiftMap b) =
          KAbShiftMap (kabComp (kabMk u) b))
        (fun _ => rfl) eY.hom
    have hsm2 : ∀ {P Q R : ChainCpx} (a : KAbHom P Q) (b : KAbHom Q R),
        kabComp (KAbShiftMap a) (KAbShiftMap b) = KAbShiftMap (kabComp a b) := fun a b =>
      @Quot.ind _ _ (fun a => kabComp (KAbShiftMap a) (KAbShiftMap b) = KAbShiftMap (kabComp a b))
        (fun a' => @Quot.ind _ _ (fun b => kabComp (KAbShiftMap (Quot.mk _ a')) (KAbShiftMap b) =
            KAbShiftMap (kabComp (Quot.mk _ a') b))
          (fun _ => rfl) b) a
    have hnc : ∀ {P Q R : ChainCpx} (a : KAbHom P Q) (b : KAbHom Q R),
        kabComp (kabNeg a) b = kabNeg (kabComp a b) := fun a b =>
      @Quot.ind _ _ (fun a => kabComp (kabNeg a) b = kabNeg (kabComp a b))
        (fun a' => @Quot.ind _ _ (fun b => kabComp (kabNeg (Quot.mk _ a')) b =
            kabNeg (kabComp (Quot.mk _ a') b))
          (fun b' => congrArg (Quot.mk _) (chainMap_ext (fun k x =>
            abHom_map_neg (b'.map k) ((a'.map k).toFun x)))) b) a
    have hcn : ∀ {P Q R : ChainCpx} (a : KAbHom P Q) (b : KAbHom Q R),
        kabComp a (kabNeg b) = kabNeg (kabComp a b) := fun a b =>
      @Quot.ind _ _ (fun a => kabComp a (kabNeg b) = kabNeg (kabComp a b))
        (fun a' => @Quot.ind _ _ (fun b => kabComp (Quot.mk _ a') (kabNeg b) =
            kabNeg (kabComp (Quot.mk _ a') b))
          (fun _ => rfl) b) a
    rw [hnc, hcn, hsm1, hf, ← hsm2]
  dist_hom_exact_contra := by
    intro X Y Z W f g h hD u hgu
    rcases hD with ⟨A, B, f₀, eX, eY, eZ, _, hg, hh⟩
    let w : KAbHom (coneCpx f₀) W := kabComp eZ.hom u
    have hwi : kabComp (kabMk (coneIn f₀)) w = kabMk (chainMapZero B W) := by
      change kabComp (kabMk (coneIn f₀)) (kabComp eZ.hom u) = _
      rw [← kabComp_assoc, hg, kabComp_assoc, hgu]
      induction eY.hom using Quot.ind with
      | _ _ => exact congrArg (Quot.mk _) (chainMap_ext (fun _ _ => rfl))
    rcases Quot.exists_rep w with ⟨w₀, hw₀⟩
    rw [← hw₀] at hwi
    have hrel : ChainRel (chainMapComp (coneIn f₀) w₀) (chainMapZero B W) :=
      kabHom_eq_iff.mp hwi
    rcases hrel with ⟨s⟩
    rcases KAb_dist_hom_exact_std f₀ w₀ s with ⟨v₀, hv₀⟩
    refine ⟨kabComp (KAbShiftMap eX.inv) (kabMk v₀), ?_⟩
    have h1 : kabComp eZ.hom (kabComp h (kabComp (KAbShiftMap eX.inv) (kabMk v₀))) =
        kabComp eZ.hom u := by
      rw [← kabComp_assoc, ← hh, kabComp_assoc,
          ← kabComp_assoc (KAbShiftMap eX.hom)]
      have hsm : kabComp (KAbShiftMap eX.hom) (KAbShiftMap eX.inv) = kabMk (chainMapId (shiftCpx A)) := by
        have h' : kabComp (KAbShiftMap eX.hom) (KAbShiftMap eX.inv) =
            KAbShiftMap (kabComp eX.hom eX.inv) :=
          @Quot.ind _ _ (fun a => kabComp (KAbShiftMap a) (KAbShiftMap eX.inv) =
              KAbShiftMap (kabComp a eX.inv))
            (fun a' => @Quot.ind _ _ (fun b => kabComp (KAbShiftMap (Quot.mk _ a')) (KAbShiftMap b) =
                KAbShiftMap (kabComp (Quot.mk _ a') b))
              (fun _ => rfl) eX.inv) eX.hom
        rw [h']; exact congrArg KAbShiftMap eX.hom_inv
      rw [hsm, kabId_comp]
      change kabComp (kabMk (coneOut f₀)) (kabMk v₀) = w
      rw [← hw₀]
      exact kabHom_eq_iff.mpr hv₀
    have h2 := congrArg (kabComp eZ.inv) h1
    have hinv : kabComp eZ.inv eZ.hom = kabMk (chainMapId _) := eZ.inv_hom
    rw [← kabComp_assoc eZ.inv, hinv, kabId_comp, ← kabComp_assoc eZ.inv, hinv, kabId_comp] at h2
    exact h2

/-! ## Section 4: Coproducts, Products, and Counterexample 1 (`K(Ab)`, `D_nonneg`) -/

private theorem abCast_inv {A B : AbGrp} (h₁ : A = B) (h₂ : B = A) (x : B.carrier) :
    (abCast h₁).toFun ((abCast h₂).toFun x) = x := by
  cases h₁; rfl

private def coprodCpx (F : Nat → ChainCpx) : ChainCpx where
  deg k := coprodAb (fun n => (F n).deg k)
  diff k := {
    toFun a := ⟨fun n => ((F n).diff k).toFun (a.1 n), by
      rcases a.2 with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      dsimp only
      rw [hN n hn, ((F n).diff k).map_zero]⟩
    map_zero := Subtype.ext (funext (fun n => ((F n).diff k).map_zero))
    map_add a b := Subtype.ext (funext (fun n => ((F n).diff k).map_add (a.1 n) (b.1 n)))
  }
  diff_sq k a := Subtype.ext (funext (fun n => (F n).diff_sq k (a.1 n)))

private def coprodCpxInj (F : Nat → ChainCpx) (i : Nat) : ChainMap (F i) (coprodCpx F) where
  map k := coprodAbInj (fun n => (F n).deg k) i
  comm k x := by
    apply Subtype.ext
    funext n
    dsimp only [coprodCpx, coprodAbInj]
    by_cases h : n = i
    · subst h; simp
    · simp [h, ((F n).diff k).map_zero]

private noncomputable def coprodCpxDesc {F : Nat → ChainCpx} {W : ChainCpx}
    (g : (n : Nat) → ChainMap (F n) W) : ChainMap (coprodCpx F) W where
  map k := coprodAbDesc (fun n => (g n).map k)
  comm k a := by
    rcases a.2 with ⟨N, hN⟩
    have hNd : ∀ n : Nat, N ≤ n → (((coprodCpx F).diff k).toFun a).1 n = ((F n).deg (k + 1)).zero := by
      intro n hn
      dsimp only [coprodCpx]
      rw [hN n hn, ((F n).diff k).map_zero]
    rw [coprodAbDesc_eval _ _ hNd, coprodAbDesc_eval _ _ hN, finSum_map]
    congr 1
    funext n
    exact (g n).comm k (a.1 n)

private theorem coprodCpxDesc_inj {F : Nat → ChainCpx} {W : ChainCpx}
    (g : (n : Nat) → ChainMap (F n) W) (i : Nat) :
    chainMapComp (coprodCpxInj F i) (coprodCpxDesc g) = g i := by
  apply chainMap_ext
  intro k x
  exact coprodAbDesc_inj (fun n => (g n).map k) i x

private noncomputable def coprodCpxHtpy {F : Nat → ChainCpx} {W : ChainCpx}
    {u v : ChainMap (coprodCpx F) W}
    (s : (n : Nat) → ChainHtpy (chainMapComp (coprodCpxInj F n) u)
      (chainMapComp (coprodCpxInj F n) v)) : ChainHtpy u v where
  h k := coprodAbDesc (fun n => (s n).h k)
  htpy k a := by
    rcases a.2 with ⟨N, hN⟩
    have hNd : ∀ n : Nat, N ≤ n →
        (((coprodCpx F).diff (k + 1)).toFun a).1 n = ((F n).deg (k + 1 + 1)).zero := by
      intro n hn
      dsimp only [coprodCpx]
      rw [hN n hn, ((F n).diff (k + 1)).map_zero]
    have hu : (u.map (k + 1)).toFun a =
        finSum (W.deg (k + 1)) (fun n => ((chainMapComp (coprodCpxInj F n) u).map (k + 1)).toFun (a.1 n)) N :=
      coprodAb_hom_eval (u.map (k + 1)) a hN
    have hv : (v.map (k + 1)).toFun a =
        finSum (W.deg (k + 1)) (fun n => ((chainMapComp (coprodCpxInj F n) v).map (k + 1)).toFun (a.1 n)) N :=
      coprodAb_hom_eval (v.map (k + 1)) a hN
    have hs1 : (coprodAbDesc (fun n => (s n).h k)).toFun a =
        finSum (W.deg k) (fun n => ((s n).h k).toFun (a.1 n)) N :=
      coprodAbDesc_eval (fun n => (s n).h k) a hN
    have hs2 : (coprodAbDesc (fun n => (s n).h (k + 1))).toFun (((coprodCpx F).diff (k + 1)).toFun a) =
        finSum (W.deg (k + 1)) (fun n => ((s n).h (k + 1)).toFun (((F n).diff (k + 1)).toFun (a.1 n))) N :=
      coprodAbDesc_eval (fun n => (s n).h (k + 1)) (((coprodCpx F).diff (k + 1)).toFun a) hNd
    rw [hu, hv, ← finSum_neg, ← finSum_add, hs1, hs2, finSum_map, ← finSum_add]
    congr 1
    funext n
    exact (s n).htpy k (a.1 n)

private theorem KAb_hasCoprods : HasCoprods KAb.toPreCat Nat := by
  intro F
  refine ⟨{
    obj := coprodCpx F
    inj := fun i => kabMk (coprodCpxInj F i)
    desc := fun g =>
      kabMk (coprodCpxDesc (fun n => Classical.choose (Quot.exists_rep (g n))))
    fac := fun g i => by
      have h1 : chainMapComp (coprodCpxInj F i)
          (coprodCpxDesc (fun n => Classical.choose (Quot.exists_rep (g n)))) =
          Classical.choose (Quot.exists_rep (g i)) := coprodCpxDesc_inj _ i
      show kabMk (chainMapComp (coprodCpxInj F i)
          (coprodCpxDesc (fun n => Classical.choose (Quot.exists_rep (g n))))) = g i
      exact (congrArg kabMk h1).trans (Classical.choose_spec (Quot.exists_rep (g i)))
    uniq := fun u₁ u₂ h => by
      rcases Quot.exists_rep u₁ with ⟨u₁', hu₁'⟩
      rcases Quot.exists_rep u₂ with ⟨u₂', hu₂'⟩
      rw [← hu₁', ← hu₂']
      rw [← hu₁', ← hu₂'] at h
      apply kabHom_eq_iff.mpr
      have hs : ∀ n : Nat, Nonempty (ChainHtpy (chainMapComp (coprodCpxInj F n) u₁')
          (chainMapComp (coprodCpxInj F n) u₂')) := fun n => kabHom_eq_iff.mp (h n)
      exact ⟨coprodCpxHtpy (fun n => Classical.choice (hs n))⟩
  }⟩

private def prodCpx (F : Nat → ChainCpx) : ChainCpx where
  deg k := prodAb (fun n => (F n).deg k)
  diff k := {
    toFun a n := ((F n).diff k).toFun (a n)
    map_zero := funext (fun n => ((F n).diff k).map_zero)
    map_add a b := funext (fun n => ((F n).diff k).map_add (a n) (b n))
  }
  diff_sq k a := funext (fun n => (F n).diff_sq k (a n))

private def prodCpxProj (F : Nat → ChainCpx) (i : Nat) : ChainMap (prodCpx F) (F i) where
  map _ := {
    toFun a := a i
    map_zero := rfl
    map_add _ _ := rfl
  }
  comm _ _ := rfl

private def prodCpxLift {F : Nat → ChainCpx} {W : ChainCpx}
    (g : (n : Nat) → ChainMap W (F n)) : ChainMap W (prodCpx F) where
  map k := {
    toFun x n := ((g n).map k).toFun x
    map_zero := funext (fun n => ((g n).map k).map_zero)
    map_add a b := funext (fun n => ((g n).map k).map_add a b)
  }
  comm k x := funext (fun n => (g n).comm k x)

private def prodCpxHtpy {F : Nat → ChainCpx} {W : ChainCpx}
    {u v : ChainMap W (prodCpx F)}
    (s : (n : Nat) → ChainHtpy (chainMapComp u (prodCpxProj F n))
      (chainMapComp v (prodCpxProj F n))) : ChainHtpy u v where
  h k := {
    toFun x n := ((s n).h k).toFun x
    map_zero := funext (fun n => ((s n).h k).map_zero)
    map_add a b := funext (fun n => ((s n).h k).map_add a b)
  }
  htpy k x := funext (fun n => (s n).htpy k x)

private theorem KAb_hasProds : HasProds KAb.toPreCat Nat := by
  intro F
  refine ⟨{
    obj := prodCpx F
    proj := fun i => kabMk (prodCpxProj F i)
    lift := fun g =>
      kabMk (prodCpxLift (fun n => Classical.choose (Quot.exists_rep (g n))))
    fac := fun g i => by
      show kabMk (chainMapComp (prodCpxLift (fun n => Classical.choose (Quot.exists_rep (g n))))
          (prodCpxProj F i)) = g i
      have heq : chainMapComp (prodCpxLift (fun n => Classical.choose (Quot.exists_rep (g n))))
          (prodCpxProj F i) = Classical.choose (Quot.exists_rep (g i)) :=
        chainMap_ext (fun _ _ => rfl)
      rw [heq]
      exact Classical.choose_spec (Quot.exists_rep (g i))
    uniq := fun u₁ u₂ h => by
      rcases Quot.exists_rep u₁ with ⟨u₁', hu₁'⟩
      rcases Quot.exists_rep u₂ with ⟨u₂', hu₂'⟩
      rw [← hu₁', ← hu₂']
      rw [← hu₁', ← hu₂'] at h
      apply kabHom_eq_iff.mpr
      have hs : ∀ n : Nat, Nonempty (ChainHtpy (chainMapComp u₁' (prodCpxProj F n))
          (chainMapComp u₂' (prodCpxProj F n))) := fun n => kabHom_eq_iff.mp (h n)
      exact ⟨prodCpxHtpy (fun n => Classical.choice (hs n))⟩
  }⟩

/-- A chain complex is strictly nonnegatively graded if all negative-degree groups are trivial. -/
private def IsNonneg (X : ChainCpx) : Prop :=
  ∀ k : Int, k < 0 → ∀ x : (X.deg k).carrier, x = (X.deg k).zero

private def D_nonneg : FullRepleteSubcat KAb where
  mem X := ∃ Y : ChainCpx, IsNonneg Y ∧ Nonempty (Iso KAb.toPreCat X Y)
  replete e hX := by
    rcases hX with ⟨Z, hZ, ⟨eZ⟩⟩
    exact ⟨Z, hZ, ⟨isoTrans (isoSymm e) eZ⟩⟩

private def diffNegOne (X : ChainCpx) : AbHom (X.deg (-1)) (X.deg 0) :=
  abHomComp (X.diff (-1)) (abCast (congrArg X.deg (by omega : (-1 : Int) + 1 = 0)))

private theorem diff0_diffNegOne (X : ChainCpx) (a : (X.deg (-1)).carrier) :
    (X.diff 0).toFun ((diffNegOne X).toFun a) = (X.deg 1).zero := by
  have hsq := X.diff_sq (-1) a
  have h1 : (-1 : Int) + 1 = 0 := by omega
  have h2 : (-1 : Int) + 1 + 1 = 1 := by omega
  have hgen : ∀ (m : Int) (hm : m = 0) (y : (X.deg m).carrier),
      (X.diff 0).toFun ((abCast (congrArg X.deg hm)).toFun y) =
      (abCast (congrArg X.deg (by omega : m + 1 = 1))).toFun ((X.diff m).toFun y) := by
    intro m hm y; subst hm; rfl
  rw [show (diffNegOne X).toFun a = (abCast (congrArg X.deg h1)).toFun ((X.diff (-1)).toFun a) from rfl,
      hgen (-1 + 1) h1 ((X.diff (-1)).toFun a), hsq]
  exact (abCast _).map_zero

private def truncDeg (X : ChainCpx) (k : Int) : AbGrp :=
  if k < 0 then zeroAb else if k = 0 then cokerAb (diffNegOne X) else X.deg k

private def truncDiff (X : ChainCpx) (k : Int) : AbHom (truncDeg X k) (truncDeg X (k + 1)) :=
  if hk : k < 0 then
    abHomZero (truncDeg X k) (truncDeg X (k + 1))
  else if hk0 : k = 0 then
    have h1 : truncDeg X k = cokerAb (diffNegOne X) := by simp [truncDeg, hk0]
    have h2 : truncDeg X (k + 1) = X.deg 1 := by subst hk0; simp [truncDeg]
    abHomComp (abCast h1)
      (abHomComp (cokerDesc (diffNegOne X) (X.diff 0) (diff0_diffNegOne X)) (abCast h2.symm))
  else
    have h1 : truncDeg X k = X.deg k := by simp [truncDeg, hk, hk0]
    have h2 : truncDeg X (k + 1) = X.deg (k + 1) := by
      have hpos : ¬ (k + 1 < 0) := by omega
      have hne : ¬ (k + 1 = 0) := by omega
      simp [truncDeg, hpos, hne]
    abHomComp (abCast h1) (abHomComp (X.diff k) (abCast h2.symm))

private def truncObj (X : ChainCpx) : ChainCpx where
  deg := truncDeg X
  diff := truncDiff X
  diff_sq k x := by
    by_cases hk : k < 0
    · simp only [truncDiff, dif_pos hk, abHomZero]
      exact (truncDiff X (k + 1)).map_zero
    · by_cases hk0 : k = 0
      · subst hk0
        have h1 : ¬ ((0 : Int) + 1 < 0) := by omega
        have h2 : ¬ ((0 : Int) + 1 = 0) := by omega
        simp only [truncDiff, dif_neg hk, dif_pos rfl, dif_neg h1, dif_neg h2, abHomComp]
        rw [abCast_inv]
        have hq : ∀ q : (cokerAb (diffNegOne X)).carrier,
            (X.diff (0 + 1)).toFun ((cokerDesc (diffNegOne X) (X.diff 0) (diff0_diffNegOne X)).toFun q) =
              (X.deg (0 + 1 + 1)).zero :=
          fun q => @Quot.ind _ _ (fun q =>
            (X.diff (0 + 1)).toFun ((cokerDesc (diffNegOne X) (X.diff 0) (diff0_diffNegOne X)).toFun q) =
              (X.deg (0 + 1 + 1)).zero)
            (fun a => X.diff_sq 0 a) q
        rw [hq]
        exact (abCast _).map_zero
      · have h1 : ¬ (k + 1 < 0) := by omega
        have h2 : ¬ (k + 1 = 0) := by omega
        simp only [truncDiff, dif_neg hk, dif_neg hk0, dif_neg h1, dif_neg h2, abHomComp]
        rw [abCast_inv, X.diff_sq k]
        exact (abCast _).map_zero

private theorem truncObj_isNonneg (X : ChainCpx) : IsNonneg (truncObj X) := by
  intro k hk x
  have heq : (truncObj X).deg k = zeroAb := by simp [truncObj, truncDeg, hk]
  have h0 : ∀ (G : AbGrp) (h : G = zeroAb) (y : G.carrier), y = G.zero := by
    intro G h y; subst h; rfl
  exact h0 _ heq x

private def truncUnitMap (X : ChainCpx) (k : Int) : AbHom (X.deg k) (truncDeg X k) :=
  if hk : k < 0 then
    abHomZero (X.deg k) (truncDeg X k)
  else if hk0 : k = 0 then
    have h1 : cokerAb (diffNegOne X) = truncDeg X k := by simp [truncDeg, hk0]
    abHomComp (abCast (congrArg X.deg hk0)) (abHomComp (cokerProj (diffNegOne X)) (abCast h1))
  else
    have h1 : X.deg k = truncDeg X k := by simp [truncDeg, hk, hk0]
    abCast h1

private def truncUnit (X : ChainCpx) : ChainMap X (truncObj X) where
  map := truncUnitMap X
  comm k x := by
    by_cases hk : k < 0
    · by_cases hk1 : k + 1 < 0
      · simp only [truncUnitMap, truncObj, truncDiff, dif_pos hk, dif_pos hk1, abHomZero]
      · have hk10 : k + 1 = 0 := by omega
        have hkm1 : k = -1 := by omega
        subst hkm1
        simp only [truncUnitMap, truncObj, truncDiff, dif_pos hk, dif_neg hk1, dif_pos hk10,
          abHomZero, abHomComp]
        have h0 : (cokerProj (diffNegOne X)).toFun
            ((abCast (congrArg X.deg hk10)).toFun ((X.diff (-1)).toFun x)) =
            (cokerAb (diffNegOne X)).zero := by
          apply Quot.sound
          exact ⟨x, by rw [ab_neg_zero, (X.deg 0).add_zero]; rfl⟩
        rw [h0]
        exact ((abCast _).map_zero).symm
    · by_cases hk0 : k = 0
      · subst hk0
        have h1 : ¬ ((0 : Int) + 1 < 0) := by omega
        have h2 : ¬ ((0 : Int) + 1 = 0) := by omega
        simp only [truncUnitMap, truncObj, truncDiff, dif_neg hk, dif_pos rfl,
          dif_neg h1, dif_neg h2, abHomComp]
        rw [abCast_inv]
        rfl
      · have h1 : ¬ (k + 1 < 0) := by omega
        have h2 : ¬ (k + 1 = 0) := by omega
        simp only [truncUnitMap, truncObj, truncDiff, dif_neg hk, dif_neg hk0,
          dif_neg h1, dif_neg h2, abHomComp]
        rw [abCast_inv]

private theorem truncLift_kill {X Y : ChainCpx} (hY : IsNonneg Y) (f : ChainMap X Y)
    (a : (X.deg (-1)).carrier) : (f.map 0).toFun ((diffNegOne X).toFun a) = (Y.deg 0).zero := by
  have hc := f.comm (-1) a
  have hneg : (f.map (-1)).toFun a = (Y.deg (-1)).zero := hY (-1) (by omega) _
  rw [hneg, (Y.diff (-1)).map_zero] at hc
  have hgen : ∀ (m : Int) (hm : m = 0) (y : (X.deg m).carrier),
      (f.map 0).toFun ((abCast (congrArg X.deg hm)).toFun y) =
      (abCast (congrArg Y.deg hm)).toFun ((f.map m).toFun y) := by
    intro m hm y; subst hm; rfl
  show (f.map 0).toFun ((abCast (congrArg X.deg (by omega : (-1 : Int) + 1 = 0))).toFun
    ((X.diff (-1)).toFun a)) = (Y.deg 0).zero
  rw [hgen (-1 + 1) (by omega) ((X.diff (-1)).toFun a), ← hc]
  exact (abCast _).map_zero

private def truncLiftMap {X Y : ChainCpx} (hY : IsNonneg Y) (f : ChainMap X Y) (k : Int) :
    AbHom (truncDeg X k) (Y.deg k) :=
  if hk : k < 0 then
    abHomZero (truncDeg X k) (Y.deg k)
  else if hk0 : k = 0 then
    have h1 : truncDeg X k = cokerAb (diffNegOne X) := by simp [truncDeg, hk0]
    abHomComp (abCast h1)
      (abHomComp (cokerDesc (diffNegOne X) (f.map 0) (truncLift_kill hY f)) (abCast (congrArg Y.deg hk0.symm)))
  else
    have h1 : truncDeg X k = X.deg k := by simp [truncDeg, hk, hk0]
    abHomComp (abCast h1) (f.map k)

private def truncLift {X Y : ChainCpx} (hY : IsNonneg Y) (f : ChainMap X Y) :
    ChainMap (truncObj X) Y where
  map := truncLiftMap hY f
  comm k x := by
    by_cases hk : k < 0
    · by_cases hk1 : k + 1 < 0
      · simp only [truncLiftMap, truncObj, truncDiff, dif_pos hk, dif_pos hk1, abHomZero]
        exact (Y.diff k).map_zero
      · change (Y.diff k).toFun ((truncLiftMap hY f k).toFun x) =
            (truncLiftMap hY f (k + 1)).toFun ((truncDiff X k).toFun x)
        simp only [truncLiftMap, truncDiff, dif_pos hk, abHomZero]
        exact ((Y.diff k).map_zero).trans ((truncLiftMap hY f (k + 1)).map_zero).symm
    · by_cases hk0 : k = 0
      · subst hk0
        have h1 : ¬ ((0 : Int) + 1 < 0) := by omega
        have h2 : ¬ ((0 : Int) + 1 = 0) := by omega
        simp only [truncLiftMap, truncObj, truncDiff, dif_neg hk, dif_pos rfl,
          dif_neg h1, dif_neg h2, abHomComp]
        rw [abCast_inv]
        have hq : ∀ q : (cokerAb (diffNegOne X)).carrier,
            (Y.diff 0).toFun ((cokerDesc (diffNegOne X) (f.map 0) (truncLift_kill hY f)).toFun q) =
            (f.map (0 + 1)).toFun ((cokerDesc (diffNegOne X) (X.diff 0) (diff0_diffNegOne X)).toFun q) :=
          fun q => @Quot.ind _ _ (fun q =>
            (Y.diff 0).toFun ((cokerDesc (diffNegOne X) (f.map 0) (truncLift_kill hY f)).toFun q) =
            (f.map (0 + 1)).toFun ((cokerDesc (diffNegOne X) (X.diff 0) (diff0_diffNegOne X)).toFun q))
            (fun a => f.comm 0 a) q
        exact hq _
      · have h1 : ¬ (k + 1 < 0) := by omega
        have h2 : ¬ (k + 1 = 0) := by omega
        simp only [truncLiftMap, truncObj, truncDiff, dif_neg hk, dif_neg hk0,
          dif_neg h1, dif_neg h2, abHomComp]
        rw [abCast_inv]
        exact f.comm k _

private theorem truncUnit_truncLift {X Y : ChainCpx} (hY : IsNonneg Y) (f : ChainMap X Y) :
    chainMapComp (truncUnit X) (truncLift hY f) = f := by
  apply chainMap_ext
  intro k x
  by_cases hk : k < 0
  · exact (hY k hk _).trans (hY k hk _).symm
  · by_cases hk0 : k = 0
    · subst hk0
      dsimp only [chainMapComp, truncUnit, truncLift, truncUnitMap, truncLiftMap]
      rw [dif_neg hk, dif_pos rfl, dif_neg hk, dif_pos rfl]
      dsimp only [abHomComp]
      rw [abCast_inv]
      rfl
    · simp only [chainMapComp, truncUnit, truncLift, truncUnitMap, truncLiftMap,
        dif_neg hk, dif_neg hk0, abHomComp]
      rw [abCast_inv]

private def truncHtpy {X Y : ChainCpx} (hY : IsNonneg Y)
    {g₁ g₂ : ChainMap (truncObj X) Y}
    (s : ChainHtpy (chainMapComp (truncUnit X) g₁) (chainMapComp (truncUnit X) g₂)) :
    ChainHtpy g₁ g₂ where
  h k :=
    if hk : k < 0 then
      abHomZero (truncDeg X (k + 1)) (Y.deg k)
    else
      have h1 : truncDeg X (k + 1) = X.deg (k + 1) := by
        have hpos : ¬ (k + 1 < 0) := by omega
        have hne : ¬ (k + 1 = 0) := by omega
        simp [truncDeg, hpos, hne]
      abHomComp (abCast h1) (s.h k)
  htpy k x := by
    by_cases hk1 : k + 1 < 0
    · exact (hY (k + 1) hk1 _).trans (hY (k + 1) hk1 _).symm
    · by_cases hk10 : k + 1 = 0
      · have hkm1 : k = -1 := by omega
        subst hkm1
        have h1 : truncDeg X (-1 + 1) = cokerAb (diffNegOne X) := by
          simp [truncDeg, hk10]
        have hsurj : ∀ y : (truncDeg X (-1 + 1)).carrier, ∃ a : (X.deg (-1 + 1)).carrier,
            (truncUnitMap X (-1 + 1)).toFun a = y := by
          intro y
          have hy : ∀ q : (cokerAb (diffNegOne X)).carrier, ∃ a : (X.deg 0).carrier,
              (cokerProj (diffNegOne X)).toFun a = q :=
            fun q => @Quot.ind _ _ (fun q => ∃ a, (cokerProj (diffNegOne X)).toFun a = q)
              (fun a => ⟨a, rfl⟩) q
          rcases hy ((abCast h1).toFun y) with ⟨a₀, ha₀⟩
          refine ⟨(abCast (congrArg X.deg hk10.symm)).toFun a₀, ?_⟩
          simp only [truncUnitMap, dif_neg hk1, dif_pos hk10, abHomComp]
          rw [abCast_inv, ha₀, abCast_inv]
        rcases hsurj x with ⟨a, rfl⟩
        have hs := s.htpy (-1) a
        have hsn : (s.h (-1)).toFun a = (Y.deg (-1)).zero := hY (-1) (by omega) _
        rw [hsn] at hs
        have hdiff0 : ((truncObj X).diff (-1 + 1)).toFun ((truncUnitMap X (-1 + 1)).toFun a) =
            (truncUnitMap X (-1 + 1 + 1)).toFun ((X.diff (-1 + 1)).toFun a) :=
          ((truncUnit X).comm (-1 + 1) a).symm
        have hnegk : (-1 : Int) < 0 := by omega
        have hpos0 : ¬ ((-1 : Int) + 1 < 0) := by omega
        change (Y.deg (-1 + 1)).add ((g₁.map (-1 + 1)).toFun ((truncUnitMap X (-1 + 1)).toFun a))
            ((Y.deg (-1 + 1)).neg ((g₂.map (-1 + 1)).toFun ((truncUnitMap X (-1 + 1)).toFun a))) =
          (Y.deg (-1 + 1)).add
            ((Y.diff (-1)).toFun ((if h : (-1 : Int) < 0 then abHomZero _ _ else _).toFun _))
            ((if h : (-1 : Int) + 1 < 0 then abHomZero _ _ else _).toFun
              (((truncObj X).diff (-1 + 1)).toFun ((truncUnitMap X (-1 + 1)).toFun a)))
        rw [dif_pos hnegk, dif_neg hpos0, hdiff0]
        have hmid : (abCast (by
              simp [truncDeg] : truncDeg X (-1 + 1 + 1) = X.deg (-1 + 1 + 1))).toFun
            ((truncUnitMap X (-1 + 1 + 1)).toFun ((X.diff (-1 + 1)).toFun a)) =
            (X.diff (-1 + 1)).toFun a := by
          simp only [truncUnitMap,
            dif_neg (by omega : ¬ ((-1 : Int) + 1 + 1 < 0)),
            dif_neg (by omega : ¬ ((-1 : Int) + 1 + 1 = 0))]
          exact abCast_inv _ _ _
        exact hs.trans (congrArg ((Y.deg (-1 + 1)).add ((Y.diff (-1)).toFun (Y.deg (-1)).zero))
          (congrArg (s.h (-1 + 1)).toFun hmid.symm))
      · have hk0 : ¬ (k < 0) := by omega
        have hk1p : ¬ (k + 1 < 0) := by omega
        have hdeg : truncDeg X (k + 1) = X.deg (k + 1) := by simp [truncDeg, hk1, hk10]
        have hx : (truncUnitMap X (k + 1)).toFun ((abCast hdeg).toFun x) = x := by
          simp only [truncUnitMap, dif_neg hk1, dif_neg hk10]
          exact abCast_inv hdeg.symm hdeg x
        have hs := s.htpy k ((abCast hdeg).toFun x)
        have hdiff : ((truncObj X).diff (k + 1)).toFun x =
            (truncUnitMap X (k + 1 + 1)).toFun ((X.diff (k + 1)).toFun ((abCast hdeg).toFun x)) := by
          have hc := (truncUnit X).comm (k + 1) ((abCast hdeg).toFun x)
          change ((truncObj X).diff (k + 1)).toFun ((truncUnitMap X (k + 1)).toFun ((abCast hdeg).toFun x)) =
            (truncUnitMap X (k + 1 + 1)).toFun ((X.diff (k + 1)).toFun ((abCast hdeg).toFun x)) at hc
          rw [hx] at hc
          exact hc
        change (Y.deg (k + 1)).add ((g₁.map (k + 1)).toFun x)
            ((Y.deg (k + 1)).neg ((g₂.map (k + 1)).toFun x)) =
          (Y.deg (k + 1)).add
            ((Y.diff k).toFun ((if h : k < 0 then abHomZero _ _ else _).toFun x))
            ((if h : k + 1 < 0 then abHomZero _ _ else _).toFun (((truncObj X).diff (k + 1)).toFun x))
        rw [dif_neg hk0, dif_neg hk1p, hdiff]
        have hmid : (abCast (by
              have hpos : ¬ (k + 1 + 1 < 0) := by omega
              have hne : ¬ (k + 1 + 1 = 0) := by omega
              simp [truncDeg, hpos, hne] : truncDeg X (k + 1 + 1) = X.deg (k + 1 + 1))).toFun
            ((truncUnitMap X (k + 1 + 1)).toFun ((X.diff (k + 1)).toFun ((abCast hdeg).toFun x))) =
            (X.diff (k + 1)).toFun ((abCast hdeg).toFun x) := by
          simp only [truncUnitMap,
            dif_neg (by omega : ¬ (k + 1 + 1 < 0)),
            dif_neg (by omega : ¬ (k + 1 + 1 = 0))]
          exact abCast_inv _ _ _
        have hs' : (Y.deg (k + 1)).add ((g₁.map (k + 1)).toFun x)
            ((Y.deg (k + 1)).neg ((g₂.map (k + 1)).toFun x)) =
          (Y.deg (k + 1)).add ((Y.diff k).toFun ((s.h k).toFun ((abCast hdeg).toFun x)))
            ((s.h (k + 1)).toFun ((X.diff (k + 1)).toFun ((abCast hdeg).toFun x))) := by
          simpa only [chainMapComp, truncUnit, abHomComp, hx] using hs
        exact hs'.trans (congrArg ((Y.deg (k + 1)).add ((Y.diff k).toFun ((s.h k).toFun ((abCast hdeg).toFun x))))
          (congrArg (s.h (k + 1)).toFun hmid.symm))

private noncomputable def truncReflection : Reflection KAb D_nonneg where
  obj := truncObj
  mem_obj X := ⟨truncObj X, truncObj_isNonneg X, ⟨@isoRefl KAb.toPreCat (truncObj X)⟩⟩
  unit X := kabMk (truncUnit X)
  extend hY f :=
    let Z := Classical.choose hY
    let hZ : IsNonneg Z := (Classical.choose_spec hY).1
    let e : Iso KAb.toPreCat _ Z := Classical.choice (Classical.choose_spec hY).2
    let f₀ := Classical.choose (Quot.exists_rep (kabComp f e.hom))
    kabComp (kabMk (truncLift hZ f₀)) e.inv
  extend_fac := by
    intro X Y hY f
    dsimp only
    let Z := Classical.choose hY
    let hZ : IsNonneg Z := (Classical.choose_spec hY).1
    let e : Iso KAb.toPreCat Y Z := Classical.choice (Classical.choose_spec hY).2
    let f₀ := Classical.choose (Quot.exists_rep (KAb.comp f e.hom))
    have hf₀ : kabMk f₀ = KAb.comp f e.hom := Classical.choose_spec (Quot.exists_rep (KAb.comp f e.hom))
    have hcomp : KAb.comp (kabMk (truncUnit X)) (kabMk (truncLift hZ f₀)) = kabMk f₀ :=
      congrArg (Quot.mk _) (truncUnit_truncLift hZ f₀)
    calc KAb.comp (kabMk (truncUnit X)) (KAb.comp (kabMk (truncLift hZ f₀)) e.inv)
        = KAb.comp (KAb.comp (kabMk (truncUnit X)) (kabMk (truncLift hZ f₀))) e.inv :=
          (KAb.comp_assoc _ _ _).symm
      _ = KAb.comp (kabMk f₀) e.inv := congrArg (fun k => KAb.comp k e.inv) hcomp
      _ = KAb.comp (KAb.comp f e.hom) e.inv := congrArg (fun k => KAb.comp k e.inv) hf₀
      _ = KAb.comp f (KAb.comp e.hom e.inv) := KAb.comp_assoc _ _ _
      _ = KAb.comp f (KAb.id Y) := congrArg (KAb.comp f) e.hom_inv
      _ = f := KAb.comp_id f
  extend_uniq := by
    intro X Y hY g₁ g₂ h
    rcases hY with ⟨Z, hZ, ⟨e⟩⟩
    let ge₁ : KAb.Hom (truncObj X) Z := KAb.comp g₁ e.hom
    let ge₂ : KAb.Hom (truncObj X) Z := KAb.comp g₂ e.hom
    rcases Quot.exists_rep ge₁ with ⟨u₁, hu₁⟩
    rcases Quot.exists_rep ge₂ with ⟨u₂, hu₂⟩
    have heqZ : KAb.comp (kabMk (truncUnit X)) (kabMk u₁) =
        KAb.comp (kabMk (truncUnit X)) (kabMk u₂) := by
      calc KAb.comp (kabMk (truncUnit X)) (kabMk u₁)
          = KAb.comp (kabMk (truncUnit X)) (KAb.comp g₁ e.hom) :=
            congrArg (KAb.comp (kabMk (truncUnit X))) hu₁
        _ = KAb.comp (KAb.comp (kabMk (truncUnit X)) g₁) e.hom :=
            (KAb.comp_assoc _ _ _).symm
        _ = KAb.comp (KAb.comp (kabMk (truncUnit X)) g₂) e.hom :=
            congrArg (fun k => KAb.comp k e.hom) h
        _ = KAb.comp (kabMk (truncUnit X)) (KAb.comp g₂ e.hom) :=
            KAb.comp_assoc _ _ _
        _ = KAb.comp (kabMk (truncUnit X)) (kabMk u₂) :=
            congrArg (KAb.comp (kabMk (truncUnit X))) hu₂.symm
    rcases kabHom_eq_iff.mp heqZ with ⟨s⟩
    have hu : ge₁ = ge₂ := hu₁.symm.trans ((kabHom_eq_iff.mpr ⟨truncHtpy hZ s⟩).trans hu₂)
    calc g₁ = KAb.comp g₁ (KAb.id Y) := (KAb.comp_id g₁).symm
      _ = KAb.comp g₁ (KAb.comp e.hom e.inv) := congrArg (KAb.comp g₁) e.hom_inv.symm
      _ = KAb.comp (KAb.comp g₁ e.hom) e.inv := (KAb.comp_assoc _ _ _).symm
      _ = KAb.comp (KAb.comp g₂ e.hom) e.inv := congrArg (fun k => KAb.comp k e.inv) hu
      _ = KAb.comp g₂ (KAb.comp e.hom e.inv) := KAb.comp_assoc _ _ _
      _ = KAb.comp g₂ (KAb.id Y) := congrArg (KAb.comp g₂) e.hom_inv
      _ = g₂ := KAb.comp_id g₂

private theorem D_nonneg_closedUnderCoprods : ClosedUnderCoprods KAb D_nonneg Nat := by
  intro F P hF
  let Y : Nat → ChainCpx := fun n => Classical.choose (hF n)
  have hY : ∀ n, IsNonneg (Y n) := fun n => (Classical.choose_spec (hF n)).1
  have he : ∀ n, Iso KAb.toPreCat (F n) (Y n) := fun n =>
    Classical.choice (Classical.choose_spec (hF n)).2
  have hCY : IsNonneg (coprodCpx Y) := by
    intro k hk a
    apply Subtype.ext
    funext n
    exact hY n k hk (a.1 n)
  let φ : KAb.Hom P.obj (coprodCpx Y) :=
    P.desc (fun n => KAb.comp (he n).hom (kabMk (coprodCpxInj Y n)))
  let invMap : (n : Nat) → ChainMap (Y n) P.obj := fun n =>
    Classical.choose (Quot.exists_rep (KAb.comp (he n).inv (P.inj n)))
  have hinvMap : ∀ n, kabMk (invMap n) = KAb.comp (he n).inv (P.inj n) := fun n =>
    Classical.choose_spec (Quot.exists_rep (KAb.comp (he n).inv (P.inj n)))
  let ψ : KAb.Hom (coprodCpx Y) P.obj := kabMk (coprodCpxDesc invMap)
  have hφψ : KAb.comp φ ψ = KAb.id P.obj := by
    apply P.uniq (KAb.comp φ ψ) (KAb.id P.obj)
    intro n
    have hfac : KAb.comp (P.inj n) φ = KAb.comp (he n).hom (kabMk (coprodCpxInj Y n)) :=
      P.fac (fun m => KAb.comp (he m).hom (kabMk (coprodCpxInj Y m))) n
    have hstep : KAb.comp (kabMk (coprodCpxInj Y n)) ψ = kabMk (invMap n) :=
      congrArg (Quot.mk _) (coprodCpxDesc_inj invMap n)
    calc KAb.comp (P.inj n) (KAb.comp φ ψ)
        = KAb.comp (KAb.comp (P.inj n) φ) ψ := (KAb.comp_assoc _ _ _).symm
      _ = KAb.comp (KAb.comp (he n).hom (kabMk (coprodCpxInj Y n))) ψ :=
          congrArg (fun k => KAb.comp k ψ) hfac
      _ = KAb.comp (he n).hom (KAb.comp (kabMk (coprodCpxInj Y n)) ψ) := KAb.comp_assoc _ _ _
      _ = KAb.comp (he n).hom (kabMk (invMap n)) := congrArg (KAb.comp (he n).hom) hstep
      _ = KAb.comp (he n).hom (KAb.comp (he n).inv (P.inj n)) :=
          congrArg (KAb.comp (he n).hom) (hinvMap n)
      _ = KAb.comp (KAb.comp (he n).hom (he n).inv) (P.inj n) := (KAb.comp_assoc _ _ _).symm
      _ = KAb.comp (KAb.id (F n)) (P.inj n) := congrArg (fun k => KAb.comp k (P.inj n)) (he n).hom_inv
      _ = P.inj n := KAb.id_comp (P.inj n)
      _ = KAb.comp (P.inj n) (KAb.id P.obj) := (KAb.comp_id (P.inj n)).symm
  have hψφ : KAb.comp ψ φ = KAb.id (coprodCpx Y) := by
    have hcomp : ∀ n, KAb.comp (kabMk (coprodCpxInj Y n)) (KAb.comp ψ φ) =
        kabMk (coprodCpxInj Y n) := fun n => by
      have hstep : KAb.comp (kabMk (coprodCpxInj Y n)) ψ = kabMk (invMap n) :=
        congrArg (Quot.mk _) (coprodCpxDesc_inj invMap n)
      have hfac : KAb.comp (P.inj n) φ = KAb.comp (he n).hom (kabMk (coprodCpxInj Y n)) :=
        P.fac (fun m => KAb.comp (he m).hom (kabMk (coprodCpxInj Y m))) n
      exact (KAb.comp_assoc (kabMk (coprodCpxInj Y n)) ψ φ).symm.trans
        ((congrArg (fun k => KAb.comp k φ) (hstep.trans (hinvMap n))).trans
          ((KAb.comp_assoc (he n).inv (P.inj n) φ).trans
            ((congrArg (KAb.comp (he n).inv) hfac).trans
              ((KAb.comp_assoc (he n).inv (he n).hom (kabMk (coprodCpxInj Y n))).symm.trans
                ((congrArg (fun k => KAb.comp k (kabMk (coprodCpxInj Y n))) (he n).inv_hom).trans
                  (KAb.id_comp (kabMk (coprodCpxInj Y n))))))))
    rcases Quot.exists_rep (KAb.comp ψ φ) with ⟨u, hu⟩
    rw [← hu]
    apply kabHom_eq_iff.mpr
    have hs : ∀ n, Nonempty (ChainHtpy (chainMapComp (coprodCpxInj Y n) u)
        (chainMapComp (coprodCpxInj Y n) (chainMapId (coprodCpx Y)))) := fun n => by
      have heq : kabMk (chainMapComp (coprodCpxInj Y n) u) =
          kabMk (chainMapComp (coprodCpxInj Y n) (chainMapId (coprodCpx Y))) := by
        change KAb.comp (kabMk (coprodCpxInj Y n)) (Quot.mk _ u) = _
        rw [hu]
        exact hcomp n
      exact kabHom_eq_iff.mp heq
    exact ⟨coprodCpxHtpy (fun n => Classical.choice (hs n))⟩
  exact ⟨coprodCpx Y, hCY, ⟨⟨φ, ψ, hφψ, hψφ⟩⟩⟩

private def Z0Cpx : ChainCpx where
  deg k := if k = 0 then intAb else zeroAb
  diff _ := abHomZero _ _
  diff_sq _ _ := rfl

private theorem Z0Cpx_isNonneg : IsNonneg Z0Cpx := by
  intro k hk x
  have hne : ¬ (k = 0) := by omega
  have heq : Z0Cpx.deg k = zeroAb := by simp [Z0Cpx, hne]
  have h0 : ∀ (G : AbGrp) (h : G = zeroAb) (y : G.carrier), y = G.zero := by
    intro G h y; subst h; rfl
  exact h0 _ heq x

private theorem D_nonneg_not_triSubcat : ¬ IsTriSubcat KAb D_nonneg := by
  intro hTri
  have hZ0 : D_nonneg.mem Z0Cpx := ⟨Z0Cpx, Z0Cpx_isNonneg, ⟨@isoRefl KAb.toPreCat Z0Cpx⟩⟩
  have hSh : D_nonneg.mem (shiftCpx Z0Cpx) := hTri.2.1 Z0Cpx hZ0
  rcases hSh with ⟨Y, hY, ⟨e⟩⟩
  rcases Quot.exists_rep e.hom with ⟨f, hf⟩
  rcases Quot.exists_rep e.inv with ⟨g, hg⟩
  have hcomp : kabMk (chainMapComp f g) = kabMk (chainMapId (shiftCpx Z0Cpx)) := by
    change kabComp (Quot.mk _ f) (Quot.mk _ g) = _
    rw [hf, hg]
    exact e.hom_inv
  rcases kabHom_eq_iff.mp hcomp with ⟨s⟩
  have hdegm1 : (shiftCpx Z0Cpx).deg (-2 + 1) = intAb := by simp [shiftCpx, Z0Cpx]
  let one : ((shiftCpx Z0Cpx).deg (-2 + 1)).carrier := (abCast hdegm1.symm).toFun (1 : Int)
  have hs := s.htpy (-2) one
  have hf0 : (f.map (-2 + 1)).toFun one = (Y.deg (-2 + 1)).zero := hY (-2 + 1) (by omega) _
  have hfg : ((chainMapComp f g).map (-2 + 1)).toFun one = ((shiftCpx Z0Cpx).deg (-2 + 1)).zero := by
    change (g.map (-2 + 1)).toFun ((f.map (-2 + 1)).toFun one) = _
    rw [hf0]
    exact (g.map (-2 + 1)).map_zero
  have hd1 : ((shiftCpx Z0Cpx).diff (-2)).toFun ((s.h (-2)).toFun one) =
      ((shiftCpx Z0Cpx).deg (-2 + 1)).zero := by
    have hdegm2 : (shiftCpx Z0Cpx).deg (-2) = zeroAb := by simp [shiftCpx, Z0Cpx]
    have h0 : ∀ (G : AbGrp) (h : G = zeroAb) (y : G.carrier), y = G.zero := by
      intro G h y; subst h; rfl
    rw [h0 _ hdegm2 ((s.h (-2)).toFun one)]
    exact ((shiftCpx Z0Cpx).diff (-2)).map_zero
  have hd2 : ((shiftCpx Z0Cpx).diff (-2 + 1)).toFun one =
      ((shiftCpx Z0Cpx).deg (-2 + 1 + 1)).zero := by
    have hdeg0 : (shiftCpx Z0Cpx).deg (-2 + 1 + 1) = zeroAb := by simp [shiftCpx, Z0Cpx]
    have h0 : ∀ (G : AbGrp) (h : G = zeroAb) (y : G.carrier), y = G.zero := by
      intro G h y; subst h; rfl
    exact h0 _ hdeg0 _
  have hs2 : (s.h (-2 + 1)).toFun (((shiftCpx Z0Cpx).diff (-2 + 1)).toFun one) =
      ((shiftCpx Z0Cpx).deg (-2 + 1)).zero := by
    rw [hd2]
    exact (s.h (-2 + 1)).map_zero
  rw [hfg, hd1, hs2, ((shiftCpx Z0Cpx).deg (-2 + 1)).zero_add,
      ((shiftCpx Z0Cpx).deg (-2 + 1)).zero_add] at hs
  have hcast := congrArg (abCast hdegm1).toFun hs
  rw [abHom_map_neg, (abCast hdegm1).map_zero] at hcast
  have h1 : (abCast hdegm1).toFun one = ((1 : Int) : intAb.carrier) :=
    abCast_inv hdegm1 hdegm1.symm ((1 : Int) : intAb.carrier)
  have h2 : intAb.neg ((abCast hdegm1).toFun one) = intAb.zero := hcast
  rw [h1] at h2
  change -(1 : Int) = (0 : Int) at h2
  omega

private theorem part2 :
    ∃ (C₁ : TriCat.{1}) (D₁ : FullRepleteSubcat C₁),
      (∃ h : C₁.Obj = ChainCpx, ∀ X Y : ChainCpx,
        C₁.Hom (h.symm ▸ X) (h.symm ▸ Y) = KAbHom X Y) ∧
      HasCoprods C₁.toPreCat Nat ∧
      HasProds C₁.toPreCat Nat ∧
      IsReflective C₁ D₁ ∧
      ClosedUnderCoprods C₁ D₁ Nat ∧
      ¬ IsTriSubcat C₁ D₁ ∧
      ¬ IsLocalizing C₁ D₁ Nat := by
  refine ⟨KAb, D_nonneg, ⟨rfl, fun _ _ => rfl⟩, KAb_hasCoprods, KAb_hasProds,
    ⟨truncReflection⟩, D_nonneg_closedUnderCoprods, D_nonneg_not_triSubcat, ?_⟩
  intro hLoc
  exact D_nonneg_not_triSubcat hLoc.1

/-! ## Section 5: Homotopy Category `K(Star(Ab))` as a Triangulated Category with Coproducts and Products -/

private def starMapId (X : StarCpx) : StarMap X X where
  apexMap := chainMapId X.apex
  leafMap m := chainMapId (X.leaf m)
  comm _ _ _ := rfl

private def starMapComp {X Y Z : StarCpx} (f : StarMap X Y) (g : StarMap Y Z) : StarMap X Z where
  apexMap := chainMapComp f.apexMap g.apexMap
  leafMap m := chainMapComp (f.leafMap m) (g.leafMap m)
  comm m k x := by
    change ((g.leafMap m).map k).toFun (((f.leafMap m).map k).toFun (((X.proj m).map k).toFun x)) =
      ((Z.proj m).map k).toFun ((g.apexMap.map k).toFun ((f.apexMap.map k).toFun x))
    rw [f.comm m k x, g.comm m k ((f.apexMap.map k).toFun x)]

private def starMapZero (X Y : StarCpx) : StarMap X Y where
  apexMap := chainMapZero X.apex Y.apex
  leafMap m := chainMapZero (X.leaf m) (Y.leaf m)
  comm m k _ := ((Y.proj m).map k).map_zero.symm

private def starMapNeg {X Y : StarCpx} (f : StarMap X Y) : StarMap X Y where
  apexMap := chainMapNeg f.apexMap
  leafMap m := chainMapNeg (f.leafMap m)
  comm m k x := by
    change ((Y.leaf m).deg k).neg (((f.leafMap m).map k).toFun (((X.proj m).map k).toFun x)) =
      ((Y.proj m).map k).toFun ((Y.apex.deg k).neg ((f.apexMap.map k).toFun x))
    rw [f.comm m k x, abHom_map_neg]

private theorem starMap_ext {X Y : StarCpx} {f g : StarMap X Y}
    (ha : f.apexMap = g.apexMap) (hl : ∀ m, f.leafMap m = g.leafMap m) : f = g := by
  cases f; cases g; dsimp only at ha hl
  subst ha
  have hlf : _ = _ := funext hl
  subst hlf; rfl

private def starHtpyRefl {X Y : StarCpx} (f : StarMap X Y) : StarHtpy f f where
  apexH := chainHtpyRefl f.apexMap
  leafH m := chainHtpyRefl (f.leafMap m)
  commH m k _ := ((Y.proj m).map k).map_zero.symm

private def starHtpySymm {X Y : StarCpx} {f g : StarMap X Y} (s : StarHtpy f g) : StarHtpy g f where
  apexH := chainHtpySymm s.apexH
  leafH m := chainHtpySymm (s.leafH m)
  commH m k x := by
    change ((Y.leaf m).deg k).neg (((s.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Y.proj m).map k).toFun ((Y.apex.deg k).neg ((s.apexH.h k).toFun x))
    rw [s.commH m k x, abHom_map_neg]

private def starHtpyTrans {X Y : StarCpx} {f g k : StarMap X Y}
    (s₁ : StarHtpy f g) (s₂ : StarHtpy g k) : StarHtpy f k where
  apexH := chainHtpyTrans s₁.apexH s₂.apexH
  leafH m := chainHtpyTrans (s₁.leafH m) (s₂.leafH m)
  commH m j x := by
    change ((Y.leaf m).deg j).add
        (((s₁.leafH m).h j).toFun (((X.proj m).map (j + 1)).toFun x))
        (((s₂.leafH m).h j).toFun (((X.proj m).map (j + 1)).toFun x)) =
      ((Y.proj m).map j).toFun ((Y.apex.deg j).add ((s₁.apexH.h j).toFun x) ((s₂.apexH.h j).toFun x))
    rw [s₁.commH m j x, s₂.commH m j x, ((Y.proj m).map j).map_add]

private def starHtpyCompLeft {X Y Z : StarCpx} {f₁ f₂ : StarMap X Y}
    (s : StarHtpy f₁ f₂) (g : StarMap Y Z) : StarHtpy (starMapComp f₁ g) (starMapComp f₂ g) where
  apexH := chainHtpyCompLeft s.apexH g.apexMap
  leafH m := chainHtpyCompLeft (s.leafH m) (g.leafMap m)
  commH m k x := by
    change ((g.leafMap m).map k).toFun (((s.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Z.proj m).map k).toFun ((g.apexMap.map k).toFun ((s.apexH.h k).toFun x))
    rw [s.commH m k x, g.comm m k ((s.apexH.h k).toFun x)]

private def starHtpyCompRight {X Y Z : StarCpx} (f : StarMap X Y) {g₁ g₂ : StarMap Y Z}
    (s : StarHtpy g₁ g₂) : StarHtpy (starMapComp f g₁) (starMapComp f g₂) where
  apexH := chainHtpyCompRight f.apexMap s.apexH
  leafH m := chainHtpyCompRight (f.leafMap m) (s.leafH m)
  commH m k x := by
    change ((s.leafH m).h k).toFun (((f.leafMap m).map (k + 1)).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Z.proj m).map k).toFun ((s.apexH.h k).toFun ((f.apexMap.map (k + 1)).toFun x))
    rw [f.comm m (k + 1) x, s.commH m k ((f.apexMap.map (k + 1)).toFun x)]

private def starHtpyNeg {X Y : StarCpx} {f g : StarMap X Y} (s : StarHtpy f g) :
    StarHtpy (starMapNeg f) (starMapNeg g) where
  apexH := chainHtpyNeg s.apexH
  leafH m := chainHtpyNeg (s.leafH m)
  commH m k x := by
    change ((Y.leaf m).deg k).neg (((s.leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x)) =
      ((Y.proj m).map k).toFun ((Y.apex.deg k).neg ((s.apexH.h k).toFun x))
    rw [s.commH m k x, abHom_map_neg]

private theorem starRel_equiv {X Y : StarCpx} : Equivalence (@StarRel X Y) where
  refl f := ⟨starHtpyRefl f⟩
  symm h := by rcases h with ⟨s⟩; exact ⟨starHtpySymm s⟩
  trans h₁ h₂ := by rcases h₁ with ⟨s₁⟩; rcases h₂ with ⟨s₂⟩; exact ⟨starHtpyTrans s₁ s₂⟩

private def ksMk {X Y : StarCpx} (f : StarMap X Y) : KStarHom X Y := Quot.mk _ f

private theorem ksHom_eq_iff {X Y : StarCpx} {f g : StarMap X Y} :
    ksMk f = ksMk g ↔ StarRel f g :=
  ⟨quot_exact_of_equiv starRel_equiv, Quot.sound⟩

private def ksComp {X Y Z : StarCpx} : KStarHom X Y → KStarHom Y Z → KStarHom X Z :=
  Quot.lift
    (fun f => Quot.lift (fun g => Quot.mk _ (starMapComp f g))
      (fun _ _ ⟨s⟩ => Quot.sound ⟨starHtpyCompRight f s⟩))
    (fun f₁ f₂ ⟨s⟩ => funext (fun q =>
      @Quot.ind _ _ (fun q =>
          Quot.lift (fun g => Quot.mk _ (starMapComp f₁ g)) _ q =
          Quot.lift (fun g => Quot.mk _ (starMapComp f₂ g)) _ q)
        (fun g => Quot.sound ⟨starHtpyCompLeft s g⟩) q))

private theorem ksComp_assoc {W X Y Z : StarCpx}
    (f : KStarHom W X) (g : KStarHom X Y) (h : KStarHom Y Z) :
    ksComp (ksComp f g) h = ksComp f (ksComp g h) := by
  induction f using Quot.ind with
  | _ f' =>
    induction g using Quot.ind with
    | _ g' =>
      induction h using Quot.ind with
      | _ h' => rfl

private theorem ksId_comp {X Y : StarCpx} (f : KStarHom X Y) :
    ksComp (ksMk (starMapId X)) f = f := by
  induction f using Quot.ind with
  | _ _ => rfl

private theorem ksComp_id {X Y : StarCpx} (f : KStarHom X Y) :
    ksComp f (ksMk (starMapId Y)) = f := by
  induction f using Quot.ind with
  | _ _ => rfl

private def ksNeg {X Y : StarCpx} : KStarHom X Y → KStarHom X Y :=
  Quot.lift (fun f => Quot.mk _ (starMapNeg f)) (fun _ _ ⟨s⟩ => Quot.sound ⟨starHtpyNeg s⟩)

private def zeroStar : StarCpx where
  apex := zeroCpx
  leaf _ := zeroCpx
  proj _ := chainMapZero zeroCpx zeroCpx

private def shiftStar (X : StarCpx) : StarCpx where
  apex := shiftCpx X.apex
  leaf m := shiftCpx (X.leaf m)
  proj m := shiftChainMap (X.proj m)

private def shiftStarMap {X Y : StarCpx} (f : StarMap X Y) :
    StarMap (shiftStar X) (shiftStar Y) where
  apexMap := shiftChainMap f.apexMap
  leafMap m := shiftChainMap (f.leafMap m)
  comm m k x := f.comm m (k + 1) x

private def shiftStarHtpy {X Y : StarCpx} {f g : StarMap X Y} (s : StarHtpy f g) :
    StarHtpy (shiftStarMap f) (shiftStarMap g) where
  apexH := shiftChainHtpy s.apexH
  leafH m := shiftChainHtpy (s.leafH m)
  commH m k x := by
    change ((Y.leaf m).deg (k + 1)).neg (((s.leafH m).h (k + 1)).toFun (((X.proj m).map (k + 1 + 1)).toFun x)) =
      ((Y.proj m).map (k + 1)).toFun ((Y.apex.deg (k + 1)).neg ((s.apexH.h (k + 1)).toFun x))
    rw [s.commH m (k + 1) x, abHom_map_neg]

private def unshiftStar (X : StarCpx) : StarCpx where
  apex := unshiftCpx X.apex
  leaf m := unshiftCpx (X.leaf m)
  proj m := unshiftChainMap (X.proj m)

private def unshiftStarMap {X Y : StarCpx} (f : StarMap X Y) :
    StarMap (unshiftStar X) (unshiftStar Y) where
  apexMap := unshiftChainMap f.apexMap
  leafMap m := unshiftChainMap (f.leafMap m)
  comm m k x := f.comm m (k - 1) x

private def unshiftStarHtpy {X Y : StarCpx} {f g : StarMap X Y} (s : StarHtpy f g) :
    StarHtpy (unshiftStarMap f) (unshiftStarMap g) where
  apexH := unshiftChainHtpy s.apexH
  leafH m := unshiftChainHtpy (s.leafH m)
  commH m k x := by
    have hcast : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (X.apex.deg m₁).carrier),
        ((X.proj m).map m₂).toFun ((abCast (congrArg X.apex.deg h)).toFun y) =
        (abCast (congrArg (X.leaf m).deg h)).toFun (((X.proj m).map m₁).toFun y) := by
      intro m₁ m₂ h y; subst h; rfl
    change ((Y.leaf m).deg (k - 1)).neg (((s.leafH m).h (k - 1)).toFun
        ((abCast (congrArg (X.leaf m).deg (by omega : k + 1 - 1 = k - 1 + 1))).toFun
          (((X.proj m).map (k + 1 - 1)).toFun x))) =
      ((Y.proj m).map (k - 1)).toFun ((Y.apex.deg (k - 1)).neg (((s.apexH.h (k - 1)).toFun
        ((abCast (congrArg X.apex.deg (by omega : k + 1 - 1 = k - 1 + 1))).toFun x))))
    rw [← hcast (k + 1 - 1) (k - 1 + 1) (by omega) x, s.commH m (k - 1), abHom_map_neg]

private def shiftUnshiftHomStar (X : StarCpx) : StarMap (shiftStar (unshiftStar X)) X where
  apexMap := shiftUnshiftHomCpx X.apex
  leafMap m := shiftUnshiftHomCpx (X.leaf m)
  comm m k x := by
    have hgen : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (X.apex.deg m₁).carrier),
        (abCast (congrArg (X.leaf m).deg h)).toFun (((X.proj m).map m₁).toFun y) =
        ((X.proj m).map m₂).toFun ((abCast (congrArg X.apex.deg h)).toFun y) := by
      intro m₁ m₂ h y; subst h; rfl
    exact hgen (k + 1 - 1) k (by omega) x

private def shiftUnshiftInvStar (X : StarCpx) : StarMap X (shiftStar (unshiftStar X)) where
  apexMap := shiftUnshiftInvCpx X.apex
  leafMap m := shiftUnshiftInvCpx (X.leaf m)
  comm m k x := by
    have hgen : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (X.apex.deg m₁).carrier),
        (abCast (congrArg (X.leaf m).deg h)).toFun (((X.proj m).map m₁).toFun y) =
        ((X.proj m).map m₂).toFun ((abCast (congrArg X.apex.deg h)).toFun y) := by
      intro m₁ m₂ h y; subst h; rfl
    exact hgen k (k + 1 - 1) (by omega) x

private def unshiftShiftHomStar (X : StarCpx) : StarMap (unshiftStar (shiftStar X)) X where
  apexMap := unshiftShiftHomCpx X.apex
  leafMap m := unshiftShiftHomCpx (X.leaf m)
  comm m k x := by
    have hgen : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (X.apex.deg m₁).carrier),
        (abCast (congrArg (X.leaf m).deg h)).toFun (((X.proj m).map m₁).toFun y) =
        ((X.proj m).map m₂).toFun ((abCast (congrArg X.apex.deg h)).toFun y) := by
      intro m₁ m₂ h y; subst h; rfl
    exact hgen (k - 1 + 1) k (by omega) x

private def unshiftShiftInvStar (X : StarCpx) : StarMap X (unshiftStar (shiftStar X)) where
  apexMap := unshiftShiftInvCpx X.apex
  leafMap m := unshiftShiftInvCpx (X.leaf m)
  comm m k x := by
    have hgen : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (X.apex.deg m₁).carrier),
        (abCast (congrArg (X.leaf m).deg h)).toFun (((X.proj m).map m₁).toFun y) =
        ((X.proj m).map m₂).toFun ((abCast (congrArg X.apex.deg h)).toFun y) := by
      intro m₁ m₂ h y; subst h; rfl
    exact hgen k (k - 1 + 1) (by omega) x

private def coneMapCpx {A B A' B' : ChainCpx} (u : ChainMap A B) (v : ChainMap A' B')
    (α : ChainMap A A') (β : ChainMap B B')
    (hcomm : ∀ k x, (β.map k).toFun ((u.map k).toFun x) = (v.map k).toFun ((α.map k).toFun x)) :
    ChainMap (coneCpx u) (coneCpx v) where
  map k := {
    toFun p := ((β.map k).toFun p.1, (α.map (k + 1)).toFun p.2)
    map_zero := Prod.ext (β.map k).map_zero (α.map (k + 1)).map_zero
    map_add p q := Prod.ext ((β.map k).map_add p.1 q.1) ((α.map (k + 1)).map_add p.2 q.2)
  }
  comm k p := by
    dsimp only [coneCpx, binProdAb] at p ⊢
    refine Prod.ext ?_ ?_
    · rw [(β.map (k + 1)).map_add, β.comm k p.1, hcomm (k + 1) p.2]
    · rw [abHom_map_neg, α.comm (k + 1) p.2]

private def coneStar {A B : StarCpx} (u : StarMap A B) : StarCpx where
  apex := coneCpx u.apexMap
  leaf m := coneCpx (u.leafMap m)
  proj m := coneMapCpx u.apexMap (u.leafMap m) (A.proj m) (B.proj m)
    (fun k x => (u.comm m k x).symm)

private def coneStarIn {A B : StarCpx} (u : StarMap A B) : StarMap B (coneStar u) where
  apexMap := coneIn u.apexMap
  leafMap m := coneIn (u.leafMap m)
  comm m k _ := Prod.ext rfl ((A.proj m).map (k + 1)).map_zero.symm

private def coneStarOut {A B : StarCpx} (u : StarMap A B) : StarMap (coneStar u) (shiftStar A) where
  apexMap := coneOut u.apexMap
  leafMap m := coneOut (u.leafMap m)
  comm _ _ _ := rfl

private abbrev KStarPreCat : PreCat.{1} where
  Obj := StarCpx
  Hom := KStarHom
  id X := ksMk (starMapId X)
  comp := ksComp
  id_comp := ksId_comp
  comp_id := ksComp_id
  comp_assoc := ksComp_assoc

private def KStarShiftMap {X Y : StarCpx} : KStarHom X Y → KStarHom (shiftStar X) (shiftStar Y) :=
  Quot.lift (fun f => Quot.mk _ (shiftStarMap f)) (fun _ _ ⟨s⟩ => Quot.sound ⟨shiftStarHtpy s⟩)

private def KStarUnshiftMap {X Y : StarCpx} : KStarHom X Y → KStarHom (unshiftStar X) (unshiftStar Y) :=
  Quot.lift (fun f => Quot.mk _ (unshiftStarMap f)) (fun _ _ ⟨s⟩ => Quot.sound ⟨unshiftStarHtpy s⟩)

private def KStarIsDist {X Y Z : StarCpx}
    (f : KStarHom X Y) (g : KStarHom Y Z) (h : KStarHom Z (shiftStar X)) : Prop :=
  ∃ (A B : StarCpx) (u : StarMap A B)
    (eX : Iso KStarPreCat A X) (eY : Iso KStarPreCat B Y) (eZ : Iso KStarPreCat (coneStar u) Z),
    ksComp (ksMk u) eY.hom = ksComp eX.hom f ∧
    ksComp (ksMk (coneStarIn u)) eZ.hom = ksComp eY.hom g ∧
    ksComp (ksMk (coneStarOut u)) (KStarShiftMap eX.hom) = ksComp eZ.hom h

private theorem KStar_dist_iso {X Y Z X' Y' Z' : StarCpx}
    {f : KStarHom X Y} {g : KStarHom Y Z} {h : KStarHom Z (shiftStar X)}
    {f' : KStarHom X' Y'} {g' : KStarHom Y' Z'} {h' : KStarHom Z' (shiftStar X')}
    (u : Iso KStarPreCat X X') (v : Iso KStarPreCat Y Y') (w : Iso KStarPreCat Z Z')
    (hD : KStarIsDist f g h)
    (hf : ksComp f v.hom = ksComp u.hom f')
    (hg : ksComp g w.hom = ksComp v.hom g')
    (hh : ksComp h (KStarShiftMap u.hom) = ksComp w.hom h') :
    KStarIsDist f' g' h' := by
  rcases hD with ⟨A, B, u₀, eX, eY, eZ, hf₀, hg₀, hh₀⟩
  refine ⟨A, B, u₀, isoTrans eX u, isoTrans eY v, isoTrans eZ w, ?_, ?_, ?_⟩
  · change ksComp (ksMk u₀) (ksComp eY.hom v.hom) = ksComp (ksComp eX.hom u.hom) f'
    rw [← ksComp_assoc, hf₀, ksComp_assoc, hf, ← ksComp_assoc]
  · change ksComp (ksMk (coneStarIn u₀)) (ksComp eZ.hom w.hom) = ksComp (ksComp eY.hom v.hom) g'
    rw [← ksComp_assoc, hg₀, ksComp_assoc, hg, ← ksComp_assoc]
  · change ksComp (ksMk (coneStarOut u₀)) (KStarShiftMap (ksComp eX.hom u.hom)) =
      ksComp (ksComp eZ.hom w.hom) h'
    have hsm : KStarShiftMap (ksComp eX.hom u.hom) =
        ksComp (KStarShiftMap eX.hom) (KStarShiftMap u.hom) :=
      @Quot.ind _ _ (fun a => KStarShiftMap (ksComp a u.hom) =
          ksComp (KStarShiftMap a) (KStarShiftMap u.hom))
        (fun a' => @Quot.ind _ _ (fun b => KStarShiftMap (ksComp (Quot.mk _ a') b) =
            ksComp (KStarShiftMap (Quot.mk _ a')) (KStarShiftMap b))
          (fun _ => rfl) u.hom) eX.hom
    rw [hsm, ← ksComp_assoc, hh₀, ksComp_assoc, hh, ← ksComp_assoc]

/-! Chain-level natural witnesses for cone contraction, rotation, and hom-exactness. -/

private def coneIdHtpyCpx (X : ChainCpx) :
    ChainHtpy (chainMapId (coneCpx (chainMapId X)))
      (chainMapZero (coneCpx (chainMapId X)) (coneCpx (chainMapId X))) where
  h k := {
    toFun p := ((X.deg k).zero, p.1)
    map_zero := rfl
    map_add _ _ := Prod.ext ((X.deg k).add_zero _).symm rfl
  }
  htpy k p := by
    dsimp only [coneCpx, binProdAb] at p ⊢
    refine Prod.ext ?_ ?_
    · show (X.deg (k + 1)).add p.1 ((X.deg (k + 1)).neg (X.deg (k + 1)).zero) =
        (X.deg (k + 1)).add
          ((X.deg (k + 1)).add ((X.diff k).toFun (X.deg k).zero) p.1)
          (X.deg (k + 1)).zero
      rw [ab_neg_zero, (X.deg (k + 1)).add_zero, (X.diff k).map_zero,
          (X.deg (k + 1)).zero_add, (X.deg (k + 1)).add_zero]
    · show (X.deg (k + 1 + 1)).add p.2 ((X.deg (k + 1 + 1)).neg (X.deg (k + 1 + 1)).zero) =
        (X.deg (k + 1 + 1)).add
          ((X.deg (k + 1 + 1)).neg ((X.diff (k + 1)).toFun p.1))
          ((X.deg (k + 1 + 1)).add ((X.diff (k + 1)).toFun p.1) p.2)
      rw [ab_neg_zero, (X.deg (k + 1 + 1)).add_zero,
          ← (X.deg (k + 1 + 1)).add_assoc, (X.deg (k + 1 + 1)).add_left_neg,
          (X.deg (k + 1 + 1)).zero_add]

private def rotPhiCpx {A B : ChainCpx} (u : ChainMap A B) :
    ChainMap (coneCpx (coneIn u)) (shiftCpx A) where
  map _ := {
    toFun p := p.1.2
    map_zero := rfl
    map_add _ _ := rfl
  }
  comm k p := by
    show (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.1.2) =
      (A.deg (k + 1 + 1)).add ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun p.1.2))
        (A.deg (k + 1 + 1)).zero
    exact ((A.deg (k + 1 + 1)).add_zero _).symm

private def rotPsiCpx {A B : ChainCpx} (u : ChainMap A B) :
    ChainMap (shiftCpx A) (coneCpx (coneIn u)) where
  map k := {
    toFun a := (((B.deg k).zero, a), (B.deg (k + 1)).neg ((u.map (k + 1)).toFun a))
    map_zero := by
      dsimp only [shiftCpx, coneCpx, binProdAb]
      exact Prod.ext (Prod.ext rfl rfl) (by rw [(u.map (k + 1)).map_zero, ab_neg_zero])
    map_add a₁ a₂ := by
      dsimp only [shiftCpx, coneCpx, binProdAb] at a₁ a₂ ⊢
      exact Prod.ext (Prod.ext ((B.deg k).add_zero _).symm rfl)
        (by rw [(u.map (k + 1)).map_add, ab_neg_add])
  }
  comm k a := by
    dsimp only [shiftCpx, coneCpx, binProdAb] at a ⊢
    exact Prod.ext
      (Prod.ext
        (by
          show (B.deg (k + 1)).add
              ((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((u.map (k + 1)).toFun a))
              ((B.deg (k + 1)).neg ((u.map (k + 1)).toFun a)) = (B.deg (k + 1)).zero
          rw [(B.diff k).map_zero, (B.deg (k + 1)).zero_add, ab_add_right_neg])
        (by
          show (A.deg (k + 1 + 1)).add ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a))
              (A.deg (k + 1 + 1)).zero = (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)
          rw [(A.deg (k + 1 + 1)).add_zero]))
      (by
        show (B.deg (k + 1 + 1)).neg ((B.diff (k + 1)).toFun ((B.deg (k + 1)).neg ((u.map (k + 1)).toFun a))) =
          (B.deg (k + 1 + 1)).neg ((u.map (k + 1 + 1)).toFun ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)))
        rw [abHom_map_neg, abHom_map_neg, u.comm])

private def rotHtpyCpx {A B : ChainCpx} (u : ChainMap A B) :
    ChainHtpy (chainMapId (coneCpx (coneIn u))) (chainMapComp (rotPhiCpx u) (rotPsiCpx u)) where
  h k := {
    toFun p := (((B.deg k).zero, (A.deg (k + 1)).zero), p.1.1)
    map_zero := rfl
    map_add _ _ := Prod.ext (Prod.ext ((B.deg k).add_zero _).symm ((A.deg (k + 1)).add_zero _).symm) rfl
  }
  htpy k p := by
    dsimp only [coneCpx, binProdAb] at p ⊢
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show (B.deg (k + 1)).add p.1.1 ((B.deg (k + 1)).neg (B.deg (k + 1)).zero) =
          (B.deg (k + 1)).add
            ((B.deg (k + 1)).add
              ((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero)
                ((u.map (k + 1)).toFun (A.deg (k + 1)).zero)) p.1.1)
            (B.deg (k + 1)).zero
      rw [ab_neg_zero, (B.deg (k + 1)).add_zero, (B.diff k).map_zero,
          (u.map (k + 1)).map_zero, (B.deg (k + 1)).add_zero,
          (B.deg (k + 1)).zero_add, (B.deg (k + 1)).zero_add]
    · show (A.deg (k + 1 + 1)).add p.1.2 ((A.deg (k + 1 + 1)).neg p.1.2) =
          (A.deg (k + 1 + 1)).add
            ((A.deg (k + 1 + 1)).add
              ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun (A.deg (k + 1)).zero))
              (A.deg (k + 1 + 1)).zero)
            (A.deg (k + 1 + 1)).zero
      rw [ab_add_right_neg, (A.diff (k + 1)).map_zero, ab_neg_zero,
          (A.deg (k + 1 + 1)).add_zero, (A.deg (k + 1 + 1)).add_zero]
    · show (B.deg (k + 1 + 1)).add p.2
          ((B.deg (k + 1 + 1)).neg ((B.deg (k + 1 + 1)).neg ((u.map (k + 1 + 1)).toFun p.1.2))) =
        (B.deg (k + 1 + 1)).add
          ((B.deg (k + 1 + 1)).neg ((B.diff (k + 1)).toFun p.1.1))
          ((B.deg (k + 1 + 1)).add
            ((B.deg (k + 1 + 1)).add ((B.diff (k + 1)).toFun p.1.1)
              ((u.map (k + 1 + 1)).toFun p.1.2))
            p.2)
      rw [ab_neg_neg, ← (B.deg (k + 1 + 1)).add_assoc, ← (B.deg (k + 1 + 1)).add_assoc,
          (B.deg (k + 1 + 1)).add_left_neg, (B.deg (k + 1 + 1)).zero_add,
          (B.deg (k + 1 + 1)).add_comm]

private def exactVCpx {A B W : ChainCpx} (u : ChainMap A B)
    (w : ChainMap (coneCpx u) W) (s : ChainHtpy (chainMapComp (coneIn u) w) (chainMapZero B W)) :
    ChainMap (shiftCpx A) W where
  map k := {
    toFun a := (W.deg k).add ((w.map k).toFun ((B.deg k).zero, a))
      ((W.deg k).neg ((s.h k).toFun ((u.map (k + 1)).toFun a)))
    map_zero := by
      dsimp only [shiftCpx]
      change (W.deg k).add ((w.map k).toFun ((coneCpx u).deg k).zero)
        ((W.deg k).neg ((s.h k).toFun ((u.map (k + 1)).toFun (A.deg (k + 1)).zero))) = (W.deg k).zero
      rw [(w.map k).map_zero, (u.map (k + 1)).map_zero, (s.h k).map_zero,
          ab_neg_zero, (W.deg k).add_zero]
    map_add a₁ a₂ := by
      dsimp only [shiftCpx] at a₁ a₂ ⊢
      let x₁ : ((coneCpx u).deg k).carrier := ((B.deg k).zero, a₁)
      let x₂ : ((coneCpx u).deg k).carrier := ((B.deg k).zero, a₂)
      have hpair : (((B.deg k).zero, (A.deg (k + 1)).add a₁ a₂) : ((coneCpx u).deg k).carrier) =
          ((coneCpx u).deg k).add x₁ x₂ := Prod.ext ((B.deg k).add_zero _).symm rfl
      rw [hpair, (w.map k).map_add x₁ x₂, (u.map (k + 1)).map_add, (s.h k).map_add,
          ab_neg_add, ab_add4]
  }
  comm k a := by
    dsimp only [shiftCpx] at a ⊢
    have hw := w.comm k ((B.deg k).zero, a)
    let y₁ : ((coneCpx u).deg (k + 1)).carrier := ((u.map (k + 1)).toFun a, (A.deg (k + 1 + 1)).zero)
    let y₂ : ((coneCpx u).deg (k + 1)).carrier := ((B.deg (k + 1)).zero, (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a))
    have hpair : (((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((u.map (k + 1)).toFun a),
        (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)) : ((coneCpx u).deg (k + 1)).carrier) =
        ((coneCpx u).deg (k + 1)).add y₁ y₂ := by
      dsimp only [coneCpx, binProdAb, y₁, y₂]
      exact Prod.ext
        (by rw [(B.diff k).map_zero, (B.deg (k + 1)).zero_add, (B.deg (k + 1)).add_zero])
        (by rw [(A.deg (k + 1 + 1)).zero_add])
    show (W.diff k).toFun ((W.deg k).add ((w.map k).toFun ((B.deg k).zero, a))
        ((W.deg k).neg ((s.h k).toFun ((u.map (k + 1)).toFun a)))) =
      (W.deg (k + 1)).add ((w.map (k + 1)).toFun y₂)
        ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun
          ((u.map (k + 1 + 1)).toFun ((A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)))))
    rw [(W.diff k).map_add, abHom_map_neg, hw]
    change (W.deg (k + 1)).add
        ((w.map (k + 1)).toFun
          (((B.deg (k + 1)).add ((B.diff k).toFun (B.deg k).zero) ((u.map (k + 1)).toFun a),
            (A.deg (k + 1 + 1)).neg ((A.diff (k + 1)).toFun a)) : ((coneCpx u).deg (k + 1)).carrier))
        ((W.deg (k + 1)).neg ((W.diff k).toFun ((s.h k).toFun ((u.map (k + 1)).toFun a)))) = _
    rw [hpair, (w.map (k + 1)).map_add y₁ y₂]
    have hs := s.htpy k ((u.map (k + 1)).toFun a)
    change (W.deg (k + 1)).add ((w.map (k + 1)).toFun ((u.map (k + 1)).toFun a, (A.deg (k + 1 + 1)).zero))
        ((W.deg (k + 1)).neg (W.deg (k + 1)).zero) =
      (W.deg (k + 1)).add ((W.diff k).toFun ((s.h k).toFun ((u.map (k + 1)).toFun a)))
        ((s.h (k + 1)).toFun ((B.diff (k + 1)).toFun ((u.map (k + 1)).toFun a))) at hs
    rw [ab_neg_zero, (W.deg (k + 1)).add_zero] at hs
    rw [hs, u.comm, abHom_map_neg, abHom_map_neg, ab_neg_neg]
    rw [(W.deg (k + 1)).add_assoc, (W.deg (k + 1)).add_assoc,
        (W.deg (k + 1)).add_comm ((s.h (k + 1)).toFun _) _,
        (W.deg (k + 1)).add_comm ((w.map (k + 1)).toFun y₂),
        ← (W.deg (k + 1)).add_assoc ((W.diff k).toFun _),
        ← (W.deg (k + 1)).add_assoc ((W.diff k).toFun _),
        ab_add_right_neg, (W.deg (k + 1)).zero_add]

private def exactHtpyCpx {A B W : ChainCpx} (u : ChainMap A B)
    (w : ChainMap (coneCpx u) W) (s : ChainHtpy (chainMapComp (coneIn u) w) (chainMapZero B W)) :
    ChainHtpy (chainMapComp (coneOut u) (exactVCpx u w s)) w where
  h k := {
    toFun p := (W.deg k).neg ((s.h k).toFun p.1)
    map_zero := by dsimp only [coneCpx, binProdAb]; rw [(s.h k).map_zero, ab_neg_zero]
    map_add p q := by dsimp only [coneCpx, binProdAb] at p q ⊢; rw [(s.h k).map_add, ab_neg_add]
  }
  htpy k p := by
    dsimp only [coneCpx, binProdAb] at p ⊢
    let p₁ : ((coneCpx u).deg (k + 1)).carrier := (p.1, (A.deg (k + 1 + 1)).zero)
    let p₂ : ((coneCpx u).deg (k + 1)).carrier := ((B.deg (k + 1)).zero, p.2)
    have hp : (p : ((coneCpx u).deg (k + 1)).carrier) = ((coneCpx u).deg (k + 1)).add p₁ p₂ :=
      Prod.ext ((B.deg (k + 1)).add_zero _).symm ((A.deg (k + 1 + 1)).zero_add _).symm
    have hwp : (w.map (k + 1)).toFun p =
        (W.deg (k + 1)).add ((w.map (k + 1)).toFun p₁) ((w.map (k + 1)).toFun p₂) :=
      (congrArg (w.map (k + 1)).toFun hp).trans ((w.map (k + 1)).map_add p₁ p₂)
    have hs := s.htpy k p.1
    change (W.deg (k + 1)).add ((w.map (k + 1)).toFun p₁) ((W.deg (k + 1)).neg (W.deg (k + 1)).zero) =
      (W.deg (k + 1)).add ((W.diff k).toFun ((s.h k).toFun p.1))
        ((s.h (k + 1)).toFun ((B.diff (k + 1)).toFun p.1)) at hs
    rw [ab_neg_zero, (W.deg (k + 1)).add_zero] at hs
    show (W.deg (k + 1)).add
        ((W.deg (k + 1)).add ((w.map (k + 1)).toFun p₂)
          ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun ((u.map (k + 1 + 1)).toFun p.2))))
        ((W.deg (k + 1)).neg ((w.map (k + 1)).toFun p)) =
      (W.deg (k + 1)).add
        ((W.diff k).toFun ((W.deg k).neg ((s.h k).toFun p.1)))
        ((W.deg (k + 1)).neg ((s.h (k + 1)).toFun
          ((B.deg (k + 1 + 1)).add ((B.diff (k + 1)).toFun p.1) ((u.map (k + 1 + 1)).toFun p.2))))
    rw [hwp, ab_neg_add, abHom_map_neg, (s.h (k + 1)).map_add, ab_neg_add, hs, ab_neg_add]
    rw [(W.deg (k + 1)).add_comm ((W.deg (k + 1)).add _ _) ((W.deg (k + 1)).neg ((w.map (k + 1)).toFun p₂)),
        ab_add4, ab_add_right_neg, (W.deg (k + 1)).zero_add,
        (W.deg (k + 1)).add_comm, (W.deg (k + 1)).add_assoc]

private theorem KStar_dist_rotate_std {A B : StarCpx} (u : StarMap A B) :
    KStarIsDist (ksMk (coneStarIn u)) (ksMk (coneStarOut u))
      (ksNeg (KStarShiftMap (ksMk u))) := by
  let i := coneStarIn u
  let Φ : StarMap (coneStar i) (shiftStar A) := {
    apexMap := rotPhiCpx u.apexMap
    leafMap m := rotPhiCpx (u.leafMap m)
    comm _ _ _ := rfl
  }
  let Ψ : StarMap (shiftStar A) (coneStar i) := {
    apexMap := rotPsiCpx u.apexMap
    leafMap m := rotPsiCpx (u.leafMap m)
    comm m k a := by
      dsimp only [coneStar, coneMapCpx, rotPsiCpx, shiftStar, shiftCpx, shiftChainMap]
      refine Prod.ext (Prod.ext ((B.proj m).map k).map_zero.symm rfl) ?_
      rw [abHom_map_neg, u.comm m (k + 1) a]
  }
  have hΨΦ : starMapComp Ψ Φ = starMapId (shiftStar A) :=
    starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl))
  have hΦΨ : StarHtpy (starMapId (coneStar i)) (starMapComp Φ Ψ) := {
    apexH := rotHtpyCpx u.apexMap
    leafH m := rotHtpyCpx (u.leafMap m)
    commH m k p := by
      dsimp only [coneStar, coneMapCpx, rotHtpyCpx]
      exact Prod.ext (Prod.ext ((B.proj m).map k).map_zero.symm ((A.proj m).map (k + 1)).map_zero.symm) rfl
  }
  let eZ : Iso KStarPreCat (coneStar i) (shiftStar A) := {
    hom := ksMk Φ
    inv := ksMk Ψ
    hom_inv := ksHom_eq_iff.mpr ⟨starHtpySymm hΦΨ⟩
    inv_hom := congrArg (Quot.mk _) hΨΦ
  }
  refine ⟨B, coneStar u, i, @isoRefl KStarPreCat B, @isoRefl KStarPreCat (coneStar u), eZ, rfl, ?_, ?_⟩
  · apply congrArg (Quot.mk _)
    exact starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl))
  · have hstep : ksComp (ksMk Ψ) (ksMk (coneStarOut i)) =
        ksNeg (KStarShiftMap (ksMk u)) := by
      apply congrArg (Quot.mk _)
      exact starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl))
    have h1 := congrArg (ksComp (ksMk Φ)) hstep
    have hez : ksComp (ksMk Φ) (ksMk Ψ) = ksMk (starMapId (coneStar i)) := eZ.hom_inv
    rw [← ksComp_assoc, hez, ksId_comp] at h1
    change ksMk (coneStarOut i) = ksComp (ksMk Φ) (ksNeg (KStarShiftMap (ksMk u)))
    exact h1

private theorem KStar_dist_hom_exact_std {A B W : StarCpx} (u : StarMap A B)
    (w : StarMap (coneStar u) W) (s : StarHtpy (starMapComp (coneStarIn u) w) (starMapZero B W)) :
    ∃ v : StarMap (shiftStar A) W, StarRel (starMapComp (coneStarOut u) v) w := by
  let v : StarMap (shiftStar A) W := {
    apexMap := exactVCpx u.apexMap w.apexMap s.apexH
    leafMap m := exactVCpx (u.leafMap m) (w.leafMap m) (s.leafH m)
    comm m k a := by
      dsimp only [exactVCpx, shiftStar, shiftCpx, shiftChainMap]
      have hw := w.comm m k ((B.apex.deg k).zero, a)
      dsimp only [coneStar, coneMapCpx] at hw
      rw [(B.proj m).map k |>.map_zero] at hw
      rw [hw, u.comm m (k + 1) a, s.commH m k ((u.apexMap.map (k + 1)).toFun a),
          ← abHom_map_neg, ← ((W.proj m).map k).map_add]
  }
  refine ⟨v, ⟨{
    apexH := exactHtpyCpx u.apexMap w.apexMap s.apexH
    leafH m := exactHtpyCpx (u.leafMap m) (w.leafMap m) (s.leafH m)
    commH m k p := by
      dsimp only [coneStar, coneMapCpx, exactHtpyCpx]
      rw [s.commH m k p.1, abHom_map_neg]
  }⟩⟩

private def KStar : TriCat.{1} where
  Obj := StarCpx
  Hom := KStarHom
  id X := ksMk (starMapId X)
  comp := ksComp
  id_comp := ksId_comp
  comp_id := ksComp_id
  comp_assoc := ksComp_assoc
  zero := zeroStar
  toZero X := ksMk (starMapZero X zeroStar)
  fromZero X := ksMk (starMapZero zeroStar X)
  toZero_unique f := by
    induction f using Quot.ind with
    | _ f' =>
      exact congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
  fromZero_unique f := by
    induction f using Quot.ind with
    | _ f' =>
      exact congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun k _ => (f'.apexMap.map k).map_zero))
          (fun m => chainMap_ext (fun k _ => ((f'.leafMap m).map k).map_zero)))
  shift := shiftStar
  shiftMap := KStarShiftMap
  shiftMap_id _ := rfl
  shiftMap_comp f g :=
    @Quot.ind _ _ (fun a => KStarShiftMap (ksComp a g) = ksComp (KStarShiftMap a) (KStarShiftMap g))
      (fun a' => @Quot.ind _ _ (fun b => KStarShiftMap (ksComp (Quot.mk _ a') b) =
          ksComp (KStarShiftMap (Quot.mk _ a')) (KStarShiftMap b))
        (fun _ => rfl) g) f
  unshift := unshiftStar
  unshiftMap := KStarUnshiftMap
  unshiftMap_id _ := rfl
  unshiftMap_comp f g :=
    @Quot.ind _ _ (fun a => KStarUnshiftMap (ksComp a g) = ksComp (KStarUnshiftMap a) (KStarUnshiftMap g))
      (fun a' => @Quot.ind _ _ (fun b => KStarUnshiftMap (ksComp (Quot.mk _ a') b) =
          ksComp (KStarUnshiftMap (Quot.mk _ a')) (KStarUnshiftMap b))
        (fun _ => rfl) g) f
  shiftUnshiftHom X := ksMk (shiftUnshiftHomStar X)
  shiftUnshiftInv X := ksMk (shiftUnshiftInvStar X)
  shiftUnshift_hom_inv X := congrArg (Quot.mk _)
    (starMap_ext
      (chainMap_ext (fun k x => by
        change (abCast (congrArg X.apex.deg (by omega : k + 1 - 1 = k)).symm).toFun
            ((abCast (congrArg X.apex.deg (by omega : k + 1 - 1 = k))).toFun x) = x
        exact abCast_inv _ _ x))
      (fun m => chainMap_ext (fun k x => by
        change (abCast (congrArg (X.leaf m).deg (by omega : k + 1 - 1 = k)).symm).toFun
            ((abCast (congrArg (X.leaf m).deg (by omega : k + 1 - 1 = k))).toFun x) = x
        exact abCast_inv _ _ x)))
  shiftUnshift_inv_hom X := congrArg (Quot.mk _)
    (starMap_ext
      (chainMap_ext (fun k x => by
        change (abCast (congrArg X.apex.deg (by omega : k + 1 - 1 = k))).toFun
            ((abCast (congrArg X.apex.deg (by omega : k + 1 - 1 = k)).symm).toFun x) = x
        exact abCast_inv _ _ x))
      (fun m => chainMap_ext (fun k x => by
        change (abCast (congrArg (X.leaf m).deg (by omega : k + 1 - 1 = k))).toFun
            ((abCast (congrArg (X.leaf m).deg (by omega : k + 1 - 1 = k)).symm).toFun x) = x
        exact abCast_inv _ _ x)))
  shiftUnshift_nat f := by
    induction f using Quot.ind with
    | _ f' =>
      apply congrArg (Quot.mk _)
      have hnat : ∀ {P Q : ChainCpx} (g : ChainMap P Q) (k : Int) (x : (P.deg (k + 1 - 1)).carrier),
          (abCast (congrArg Q.deg (by omega : k + 1 - 1 = k))).toFun ((g.map (k + 1 - 1)).toFun x) =
          (g.map k).toFun ((abCast (congrArg P.deg (by omega : k + 1 - 1 = k))).toFun x) := by
        intro P Q g k x
        have hgen : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (P.deg m₁).carrier),
            (abCast (congrArg Q.deg h)).toFun ((g.map m₁).toFun y) =
            (g.map m₂).toFun ((abCast (congrArg P.deg h)).toFun y) := by
          intro m₁ m₂ h y; subst h; rfl
        exact hgen (k + 1 - 1) k (by omega) x
      exact starMap_ext (chainMap_ext (hnat f'.apexMap))
        (fun m => chainMap_ext (hnat (f'.leafMap m)))
  unshiftShiftHom X := ksMk (unshiftShiftHomStar X)
  unshiftShiftInv X := ksMk (unshiftShiftInvStar X)
  unshiftShift_hom_inv X := congrArg (Quot.mk _)
    (starMap_ext
      (chainMap_ext (fun k x => by
        change (abCast (congrArg X.apex.deg (by omega : k - 1 + 1 = k)).symm).toFun
            ((abCast (congrArg X.apex.deg (by omega : k - 1 + 1 = k))).toFun x) = x
        exact abCast_inv _ _ x))
      (fun m => chainMap_ext (fun k x => by
        change (abCast (congrArg (X.leaf m).deg (by omega : k - 1 + 1 = k)).symm).toFun
            ((abCast (congrArg (X.leaf m).deg (by omega : k - 1 + 1 = k))).toFun x) = x
        exact abCast_inv _ _ x)))
  unshiftShift_inv_hom X := congrArg (Quot.mk _)
    (starMap_ext
      (chainMap_ext (fun k x => by
        change (abCast (congrArg X.apex.deg (by omega : k - 1 + 1 = k))).toFun
            ((abCast (congrArg X.apex.deg (by omega : k - 1 + 1 = k)).symm).toFun x) = x
        exact abCast_inv _ _ x))
      (fun m => chainMap_ext (fun k x => by
        change (abCast (congrArg (X.leaf m).deg (by omega : k - 1 + 1 = k))).toFun
            ((abCast (congrArg (X.leaf m).deg (by omega : k - 1 + 1 = k)).symm).toFun x) = x
        exact abCast_inv _ _ x)))
  unshiftShift_nat f := by
    induction f using Quot.ind with
    | _ f' =>
      apply congrArg (Quot.mk _)
      have hnat : ∀ {P Q : ChainCpx} (g : ChainMap P Q) (k : Int) (x : (P.deg (k - 1 + 1)).carrier),
          (abCast (congrArg Q.deg (by omega : k - 1 + 1 = k))).toFun ((g.map (k - 1 + 1)).toFun x) =
          (g.map k).toFun ((abCast (congrArg P.deg (by omega : k - 1 + 1 = k))).toFun x) := by
        intro P Q g k x
        have hgen : ∀ (m₁ m₂ : Int) (h : m₁ = m₂) (y : (P.deg m₁).carrier),
            (abCast (congrArg Q.deg h)).toFun ((g.map m₁).toFun y) =
            (g.map m₂).toFun ((abCast (congrArg P.deg h)).toFun y) := by
          intro m₁ m₂ h y; subst h; rfl
        exact hgen (k - 1 + 1) k (by omega) x
      exact starMap_ext (chainMap_ext (hnat f'.apexMap))
        (fun m => chainMap_ext (hnat (f'.leafMap m)))
  neg := ksNeg
  neg_comp f g :=
    @Quot.ind _ _ (fun a => ksComp (ksNeg a) g = ksNeg (ksComp a g))
      (fun a' => @Quot.ind _ _ (fun b => ksComp (ksNeg (Quot.mk _ a')) b = ksNeg (ksComp (Quot.mk _ a') b))
        (fun b' => congrArg (Quot.mk _)
          (starMap_ext
            (chainMap_ext (fun k x => abHom_map_neg (b'.apexMap.map k) ((a'.apexMap.map k).toFun x)))
            (fun m => chainMap_ext (fun k x =>
              abHom_map_neg ((b'.leafMap m).map k) (((a'.leafMap m).map k).toFun x))))) g) f
  comp_neg f g :=
    @Quot.ind _ _ (fun a => ksComp a (ksNeg g) = ksNeg (ksComp a g))
      (fun a' => @Quot.ind _ _ (fun b => ksComp (Quot.mk _ a') (ksNeg b) = ksNeg (ksComp (Quot.mk _ a') b))
        (fun _ => rfl) g) f
  isDist := KStarIsDist
  dist_id X := by
    let eZ : Iso KStarPreCat (coneStar (starMapId X)) zeroStar := {
      hom := ksMk (starMapZero (coneStar (starMapId X)) zeroStar)
      inv := ksMk (starMapZero zeroStar (coneStar (starMapId X)))
      hom_inv := ksHom_eq_iff.mpr ⟨starHtpySymm {
        apexH := coneIdHtpyCpx X.apex
        leafH m := coneIdHtpyCpx (X.leaf m)
        commH m k p := by
          dsimp only [coneStar, coneMapCpx, coneIdHtpyCpx]
          exact Prod.ext ((X.proj m).map k).map_zero.symm rfl
      }⟩
      inv_hom := congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
    }
    refine ⟨X, X, starMapId X, @isoRefl KStarPreCat X, @isoRefl KStarPreCat X, eZ, rfl, ?_, ?_⟩
    · exact congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
    · have hcomp : ksComp eZ.hom eZ.inv = ksMk (starMapId (coneStar (starMapId X))) := eZ.hom_inv
      have h1 := congrArg (fun k => ksComp k (ksMk (coneStarOut (starMapId X)))) hcomp
      rw [ksId_comp, ksComp_assoc] at h1
      change ksMk (coneStarOut (starMapId X)) =
        ksComp (ksMk (starMapZero _ zeroStar)) (ksMk (starMapZero zeroStar _))
      rw [← h1]
      show ksComp (ksMk (starMapZero _ zeroStar))
          (ksComp (ksMk (starMapZero zeroStar _)) (ksMk (coneStarOut (starMapId X)))) = _
      exact congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
  dist_cone f := by
    induction f using Quot.ind with
    | _ u =>
      exact ⟨coneStar u, ksMk (coneStarIn u), ksMk (coneStarOut u),
        ⟨_, _, u, @isoRefl KStarPreCat _, @isoRefl KStarPreCat _, @isoRefl KStarPreCat _, rfl, rfl, rfl⟩⟩
  dist_iso := KStar_dist_iso
  dist_rotate hD := by
    rcases hD with ⟨A, B, u, eX, eY, eZ, hf, hg, hh⟩
    have hrot := KStar_dist_rotate_std u
    have hsm : ∀ {P Q R : StarCpx} (a : KStarHom P Q) (b : KStarHom Q R),
        ksComp (KStarShiftMap a) (KStarShiftMap b) = KStarShiftMap (ksComp a b) := fun a b =>
      @Quot.ind _ _ (fun a => ksComp (KStarShiftMap a) (KStarShiftMap b) = KStarShiftMap (ksComp a b))
        (fun a' => @Quot.ind _ _ (fun b => ksComp (KStarShiftMap (Quot.mk _ a')) (KStarShiftMap b) =
            KStarShiftMap (ksComp (Quot.mk _ a') b))
          (fun _ => rfl) b) a
    let sX : Iso KStarPreCat (shiftStar A) (shiftStar _) := {
      hom := KStarShiftMap eX.hom
      inv := KStarShiftMap eX.inv
      hom_inv := by show ksComp _ _ = _; rw [hsm]; exact congrArg KStarShiftMap eX.hom_inv
      inv_hom := by show ksComp _ _ = _; rw [hsm]; exact congrArg KStarShiftMap eX.inv_hom
    }
    apply KStar_dist_iso eY eZ sX hrot hg hh
    have hnc : ∀ {P Q R : StarCpx} (a : KStarHom P Q) (b : KStarHom Q R),
        ksComp (ksNeg a) b = ksNeg (ksComp a b) := fun a b =>
      @Quot.ind _ _ (fun a => ksComp (ksNeg a) b = ksNeg (ksComp a b))
        (fun a' => @Quot.ind _ _ (fun b => ksComp (ksNeg (Quot.mk _ a')) b = ksNeg (ksComp (Quot.mk _ a') b))
          (fun b' => congrArg (Quot.mk _)
            (starMap_ext
              (chainMap_ext (fun k x => abHom_map_neg (b'.apexMap.map k) ((a'.apexMap.map k).toFun x)))
              (fun m => chainMap_ext (fun k x =>
                abHom_map_neg ((b'.leafMap m).map k) (((a'.leafMap m).map k).toFun x))))) b) a
    have hcn : ∀ {P Q R : StarCpx} (a : KStarHom P Q) (b : KStarHom Q R),
        ksComp a (ksNeg b) = ksNeg (ksComp a b) := fun a b =>
      @Quot.ind _ _ (fun a => ksComp a (ksNeg b) = ksNeg (ksComp a b))
        (fun a' => @Quot.ind _ _ (fun b => ksComp (Quot.mk _ a') (ksNeg b) = ksNeg (ksComp (Quot.mk _ a') b))
          (fun _ => rfl) b) a
    rw [hnc, hcn, hsm, hf, ← hsm]
  dist_hom_exact_contra := by
    intro X Y Z W f g h hD u hgu
    rcases hD with ⟨A, B, f₀, eX, eY, eZ, _, hg, hh⟩
    let w : KStarHom (coneStar f₀) W := ksComp eZ.hom u
    have hwi : ksComp (ksMk (coneStarIn f₀)) w = ksMk (starMapZero B W) := by
      change ksComp (ksMk (coneStarIn f₀)) (ksComp eZ.hom u) = _
      rw [← ksComp_assoc, hg, ksComp_assoc, hgu]
      induction eY.hom using Quot.ind with
      | _ _ =>
        exact congrArg (Quot.mk _)
          (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
    rcases Quot.exists_rep w with ⟨w₀, hw₀⟩
    rw [← hw₀] at hwi
    rcases ksHom_eq_iff.mp hwi with ⟨s⟩
    rcases KStar_dist_hom_exact_std f₀ w₀ s with ⟨v₀, hv₀⟩
    refine ⟨ksComp (KStarShiftMap eX.inv) (ksMk v₀), ?_⟩
    have h1 : ksComp eZ.hom (ksComp h (ksComp (KStarShiftMap eX.inv) (ksMk v₀))) =
        ksComp eZ.hom u := by
      rw [← ksComp_assoc, ← hh, ksComp_assoc, ← ksComp_assoc (KStarShiftMap eX.hom)]
      have hsm : ksComp (KStarShiftMap eX.hom) (KStarShiftMap eX.inv) =
          ksMk (starMapId (shiftStar A)) := by
        have h' : ksComp (KStarShiftMap eX.hom) (KStarShiftMap eX.inv) =
            KStarShiftMap (ksComp eX.hom eX.inv) :=
          @Quot.ind _ _ (fun a => ksComp (KStarShiftMap a) (KStarShiftMap eX.inv) =
              KStarShiftMap (ksComp a eX.inv))
            (fun a' => @Quot.ind _ _ (fun b => ksComp (KStarShiftMap (Quot.mk _ a')) (KStarShiftMap b) =
                KStarShiftMap (ksComp (Quot.mk _ a') b))
              (fun _ => rfl) eX.inv) eX.hom
        rw [h']; exact congrArg KStarShiftMap eX.hom_inv
      rw [hsm, ksId_comp]
      change ksComp (ksMk (coneStarOut f₀)) (ksMk v₀) = w
      rw [← hw₀]
      exact ksHom_eq_iff.mpr hv₀
    have h2 := congrArg (ksComp eZ.inv) h1
    have hinv : ksComp eZ.inv eZ.hom = ksMk (starMapId Z) := eZ.inv_hom
    rw [← ksComp_assoc eZ.inv, hinv, ksId_comp, ← ksComp_assoc eZ.inv, hinv, ksId_comp] at h2
    exact h2

/-! Countable coproducts and products in `K(Star(Ab))`. -/

private def coprodStar (F : Nat → StarCpx) : StarCpx where
  apex := coprodCpx (fun n => (F n).apex)
  leaf m := coprodCpx (fun n => (F n).leaf m)
  proj m := {
    map k := {
      toFun a := ⟨fun n => (((F n).proj m).map k).toFun (a.1 n), by
        rcases a.2 with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        dsimp only
        rw [hN n hn, (((F n).proj m).map k).map_zero]⟩
      map_zero := Subtype.ext (funext (fun n => (((F n).proj m).map k).map_zero))
      map_add a b := Subtype.ext (funext (fun n => (((F n).proj m).map k).map_add (a.1 n) (b.1 n)))
    }
    comm k a := Subtype.ext (funext (fun n => ((F n).proj m).comm k (a.1 n)))
  }

private def coprodStarInj (F : Nat → StarCpx) (i : Nat) : StarMap (F i) (coprodStar F) where
  apexMap := coprodCpxInj (fun n => (F n).apex) i
  leafMap m := coprodCpxInj (fun n => (F n).leaf m) i
  comm m k x := by
    apply Subtype.ext
    funext n
    dsimp only [coprodStar, coprodCpxInj, coprodAbInj]
    by_cases h : n = i
    · subst h; simp
    · simp [h, (((F n).proj m).map k).map_zero]

private noncomputable def coprodStarDesc {F : Nat → StarCpx} {W : StarCpx}
    (g : (n : Nat) → StarMap (F n) W) : StarMap (coprodStar F) W where
  apexMap := coprodCpxDesc (fun n => (g n).apexMap)
  leafMap m := coprodCpxDesc (fun n => (g n).leafMap m)
  comm m k a := by
    rcases a.2 with ⟨N, hN⟩
    have hNp : ∀ n : Nat, N ≤ n →
        ((((coprodStar F).proj m).map k).toFun a).1 n = (((F n).leaf m).deg k).zero := by
      intro n hn
      dsimp only [coprodStar]
      rw [hN n hn, (((F n).proj m).map k).map_zero]
    change (coprodAbDesc (fun n => ((g n).leafMap m).map k)).toFun
        ((((coprodStar F).proj m).map k).toFun a) =
      ((W.proj m).map k).toFun ((coprodAbDesc (fun n => (g n).apexMap.map k)).toFun a)
    rw [coprodAbDesc_eval _ _ hNp, coprodAbDesc_eval _ _ hN, finSum_map]
    congr 1
    funext n
    exact (g n).comm m k (a.1 n)

private theorem coprodStarDesc_inj {F : Nat → StarCpx} {W : StarCpx}
    (g : (n : Nat) → StarMap (F n) W) (i : Nat) :
    starMapComp (coprodStarInj F i) (coprodStarDesc g) = g i :=
  starMap_ext (coprodCpxDesc_inj (fun n => (g n).apexMap) i)
    (fun m => coprodCpxDesc_inj (fun n => (g n).leafMap m) i)

private noncomputable def coprodStarHtpy {F : Nat → StarCpx} {W : StarCpx}
    {u v : StarMap (coprodStar F) W}
    (s : (n : Nat) → StarHtpy (starMapComp (coprodStarInj F n) u)
      (starMapComp (coprodStarInj F n) v)) : StarHtpy u v where
  apexH := coprodCpxHtpy (fun n => (s n).apexH)
  leafH m := coprodCpxHtpy (fun n => (s n).leafH m)
  commH m k a := by
    rcases a.2 with ⟨N, hN⟩
    have hNp : ∀ n : Nat, N ≤ n →
        ((((coprodStar F).proj m).map (k + 1)).toFun a).1 n = (((F n).leaf m).deg (k + 1)).zero := by
      intro n hn
      dsimp only [coprodStar]
      rw [hN n hn, (((F n).proj m).map (k + 1)).map_zero]
    change (coprodAbDesc (fun n => ((s n).leafH m).h k)).toFun
        ((((coprodStar F).proj m).map (k + 1)).toFun a) =
      ((W.proj m).map k).toFun ((coprodAbDesc (fun n => (s n).apexH.h k)).toFun a)
    rw [coprodAbDesc_eval _ _ hNp, coprodAbDesc_eval _ _ hN, finSum_map]
    congr 1
    funext n
    exact (s n).commH m k (a.1 n)

private theorem KStar_hasCoprods : HasCoprods KStar.toPreCat Nat := by
  intro F
  refine ⟨{
    obj := coprodStar F
    inj := fun i => ksMk (coprodStarInj F i)
    desc := fun g =>
      ksMk (coprodStarDesc (fun n => Classical.choose (Quot.exists_rep (g n))))
    fac := fun g i => by
      have h1 : starMapComp (coprodStarInj F i)
          (coprodStarDesc (fun n => Classical.choose (Quot.exists_rep (g n)))) =
          Classical.choose (Quot.exists_rep (g i)) := coprodStarDesc_inj _ i
      show ksMk (starMapComp (coprodStarInj F i)
          (coprodStarDesc (fun n => Classical.choose (Quot.exists_rep (g n))))) = g i
      exact (congrArg ksMk h1).trans (Classical.choose_spec (Quot.exists_rep (g i)))
    uniq := fun u₁ u₂ h => by
      rcases Quot.exists_rep u₁ with ⟨u₁', hu₁'⟩
      rcases Quot.exists_rep u₂ with ⟨u₂', hu₂'⟩
      rw [← hu₁', ← hu₂']
      rw [← hu₁', ← hu₂'] at h
      apply ksHom_eq_iff.mpr
      have hs : ∀ n : Nat, Nonempty (StarHtpy (starMapComp (coprodStarInj F n) u₁')
          (starMapComp (coprodStarInj F n) u₂')) := fun n => ksHom_eq_iff.mp (h n)
      exact ⟨coprodStarHtpy (fun n => Classical.choice (hs n))⟩
  }⟩

private def prodStar (F : Nat → StarCpx) : StarCpx where
  apex := prodCpx (fun n => (F n).apex)
  leaf m := prodCpx (fun n => (F n).leaf m)
  proj m := {
    map k := {
      toFun a n := (((F n).proj m).map k).toFun (a n)
      map_zero := funext (fun n => (((F n).proj m).map k).map_zero)
      map_add a b := funext (fun n => (((F n).proj m).map k).map_add (a n) (b n))
    }
    comm k a := funext (fun n => ((F n).proj m).comm k (a n))
  }

private def prodStarProj (F : Nat → StarCpx) (i : Nat) : StarMap (prodStar F) (F i) where
  apexMap := prodCpxProj (fun n => (F n).apex) i
  leafMap m := prodCpxProj (fun n => (F n).leaf m) i
  comm _ _ _ := rfl

private def prodStarLift {F : Nat → StarCpx} {W : StarCpx}
    (g : (n : Nat) → StarMap W (F n)) : StarMap W (prodStar F) where
  apexMap := prodCpxLift (fun n => (g n).apexMap)
  leafMap m := prodCpxLift (fun n => (g n).leafMap m)
  comm m k x := funext (fun n => (g n).comm m k x)

private def prodStarHtpy {F : Nat → StarCpx} {W : StarCpx}
    {u v : StarMap W (prodStar F)}
    (s : (n : Nat) → StarHtpy (starMapComp u (prodStarProj F n))
      (starMapComp v (prodStarProj F n))) : StarHtpy u v where
  apexH := prodCpxHtpy (fun n => (s n).apexH)
  leafH m := prodCpxHtpy (fun n => (s n).leafH m)
  commH m k x := funext (fun n => (s n).commH m k x)

private theorem KStar_hasProds : HasProds KStar.toPreCat Nat := by
  intro F
  refine ⟨{
    obj := prodStar F
    proj := fun i => ksMk (prodStarProj F i)
    lift := fun g =>
      ksMk (prodStarLift (fun n => Classical.choose (Quot.exists_rep (g n))))
    fac := fun g i => by
      have h1 : starMapComp (prodStarLift (fun n => Classical.choose (Quot.exists_rep (g n))))
          (prodStarProj F i) = Classical.choose (Quot.exists_rep (g i)) :=
        starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl))
      show ksMk (starMapComp (prodStarLift (fun n => Classical.choose (Quot.exists_rep (g n))))
          (prodStarProj F i)) = g i
      exact (congrArg ksMk h1).trans (Classical.choose_spec (Quot.exists_rep (g i)))
    uniq := fun u₁ u₂ h => by
      rcases Quot.exists_rep u₁ with ⟨u₁', hu₁'⟩
      rcases Quot.exists_rep u₂ with ⟨u₂', hu₂'⟩
      rw [← hu₁', ← hu₂']
      rw [← hu₁', ← hu₂'] at h
      apply ksHom_eq_iff.mpr
      have hs : ∀ n : Nat, Nonempty (StarHtpy (starMapComp u₁' (prodStarProj F n))
          (starMapComp u₂' (prodStarProj F n))) := fun n => ksHom_eq_iff.mp (h n)
      exact ⟨prodStarHtpy (fun n => Classical.choice (hs n))⟩
  }⟩

/-! ## Section 6: Constructive Cone-5-Lemma and Counterexample 2 (`K(Star(Ab))`, `D_prod`) -/

private def coneFromHtpyCpx {A B A' B' : ChainCpx}
    (u : ChainMap A B) (v : ChainMap A' B')
    (α' : ChainMap A' A) (β' : ChainMap B' B)
    (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u)) :
    ChainMap (coneCpx v) (coneCpx u) where
  map j := {
    toFun p := ((B.deg j).add ((β'.map j).toFun p.1) ((k.h j).toFun p.2), (α'.map (j + 1)).toFun p.2)
    map_zero := by
      dsimp only [coneCpx, binProdAb]
      exact Prod.ext (by rw [(β'.map j).map_zero, (k.h j).map_zero, (B.deg j).add_zero])
        (α'.map (j + 1)).map_zero
    map_add p q := by
      dsimp only [coneCpx, binProdAb] at p q ⊢
      exact Prod.ext (by rw [(β'.map j).map_add, (k.h j).map_add, ab_add4])
        ((α'.map (j + 1)).map_add p.2 q.2)
  }
  comm j p := by
    dsimp only [coneCpx, binProdAb] at p ⊢
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [(B.diff j).map_add, (β'.map (j + 1)).map_add, abHom_map_neg, β'.comm j p.1]
      have hk := k.htpy j p.2
      change (B.deg (j + 1)).add ((β'.map (j + 1)).toFun ((v.map (j + 1)).toFun p.2))
          ((B.deg (j + 1)).neg ((u.map (j + 1)).toFun ((α'.map (j + 1)).toFun p.2))) =
        (B.deg (j + 1)).add ((B.diff j).toFun ((k.h j).toFun p.2))
          ((k.h (j + 1)).toFun ((A'.diff (j + 1)).toFun p.2)) at hk
      have hbal : (B.deg (j + 1)).add ((B.diff j).toFun ((k.h j).toFun p.2))
            ((u.map (j + 1)).toFun ((α'.map (j + 1)).toFun p.2)) =
          (B.deg (j + 1)).add ((β'.map (j + 1)).toFun ((v.map (j + 1)).toFun p.2))
            ((B.deg (j + 1)).neg ((k.h (j + 1)).toFun ((A'.diff (j + 1)).toFun p.2))) := by
        apply (ab_sub_eq_zero_iff (B.deg (j + 1))).mp
        rw [ab_neg_add, ab_neg_neg,
            (B.deg (j + 1)).add_comm ((B.deg (j + 1)).neg ((β'.map (j + 1)).toFun _)),
            ab_add4, ← hk,
            (B.deg (j + 1)).add_comm ((u.map (j + 1)).toFun _) _,
            ab_add4, ab_add_right_neg, (B.deg (j + 1)).add_left_neg, (B.deg (j + 1)).add_zero]
      rw [(B.deg (j + 1)).add_assoc, (B.deg (j + 1)).add_assoc, hbal]
    · dsimp only
      rw [abHom_map_neg, α'.comm (j + 1) p.2]

private def coneTriangCpx {A B : ChainCpx} (u : ChainMap A B)
    (θ : (j : Int) → AbHom (A.deg (j + 1)) (B.deg j))
    (hθ : ∀ (j : Int) (a : (A.deg (j + 1)).carrier),
      (B.deg (j + 1)).add ((B.diff j).toFun ((θ j).toFun a))
        ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun a)) = (B.deg (j + 1)).zero) :
    ChainMap (coneCpx u) (coneCpx u) where
  map j := {
    toFun p := ((B.deg j).add p.1 ((θ j).toFun p.2), p.2)
    map_zero := by
      dsimp only [coneCpx, binProdAb]
      exact Prod.ext (by rw [(θ j).map_zero, (B.deg j).add_zero]) rfl
    map_add p q := by
      dsimp only [coneCpx, binProdAb] at p q ⊢
      exact Prod.ext (by rw [(θ j).map_add, ab_add4]) rfl
  }
  comm j p := by
    dsimp only [coneCpx, binProdAb] at p ⊢
    refine Prod.ext ?_ rfl
    rw [(B.diff j).map_add, abHom_map_neg]
    have hbal : (B.diff j).toFun ((θ j).toFun p.2) =
        (B.deg (j + 1)).neg ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun p.2)) := by
      have h1 := congrArg (fun z => (B.deg (j + 1)).add z
          ((B.deg (j + 1)).neg ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun p.2)))) (hθ j p.2)
      rw [(B.deg (j + 1)).add_assoc, ab_add_right_neg, (B.deg (j + 1)).add_zero,
          (B.deg (j + 1)).zero_add] at h1
      exact h1
    rw [hbal, (B.deg (j + 1)).add_assoc,
        (B.deg (j + 1)).add_comm ((B.deg (j + 1)).neg _) ((u.map (j + 1)).toFun p.2),
        ← (B.deg (j + 1)).add_assoc]

private def coneTriangInvCpx {A B : ChainCpx} (u : ChainMap A B)
    (θ : (j : Int) → AbHom (A.deg (j + 1)) (B.deg j))
    (hθ : ∀ (j : Int) (a : (A.deg (j + 1)).carrier),
      (B.deg (j + 1)).add ((B.diff j).toFun ((θ j).toFun a))
        ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun a)) = (B.deg (j + 1)).zero) :
    ChainMap (coneCpx u) (coneCpx u) :=
  coneTriangCpx u (fun j => abHomNeg (θ j)) (fun j a => by
    show (B.deg (j + 1)).add ((B.diff j).toFun ((B.deg j).neg ((θ j).toFun a)))
      ((B.deg (j + 1)).neg ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun a))) = (B.deg (j + 1)).zero
    rw [abHom_map_neg, ← ab_neg_add, hθ j a, ab_neg_zero])

private theorem coneTriang_comp_inv {A B : ChainCpx} (u : ChainMap A B)
    (θ : (j : Int) → AbHom (A.deg (j + 1)) (B.deg j))
    (hθ : ∀ (j : Int) (a : (A.deg (j + 1)).carrier),
      (B.deg (j + 1)).add ((B.diff j).toFun ((θ j).toFun a))
        ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun a)) = (B.deg (j + 1)).zero) :
    chainMapComp (coneTriangCpx u θ hθ) (coneTriangInvCpx u θ hθ) = chainMapId (coneCpx u) := by
  apply chainMap_ext
  intro j p
  refine Prod.ext ?_ rfl
  change (B.deg j).add ((B.deg j).add p.1 ((θ j).toFun p.2)) ((B.deg j).neg ((θ j).toFun p.2)) = p.1
  rw [(B.deg j).add_assoc, ab_add_right_neg, (B.deg j).add_zero]

private theorem coneTriang_inv_comp {A B : ChainCpx} (u : ChainMap A B)
    (θ : (j : Int) → AbHom (A.deg (j + 1)) (B.deg j))
    (hθ : ∀ (j : Int) (a : (A.deg (j + 1)).carrier),
      (B.deg (j + 1)).add ((B.diff j).toFun ((θ j).toFun a))
        ((θ (j + 1)).toFun ((A.diff (j + 1)).toFun a)) = (B.deg (j + 1)).zero) :
    chainMapComp (coneTriangInvCpx u θ hθ) (coneTriangCpx u θ hθ) = chainMapId (coneCpx u) := by
  apply chainMap_ext
  intro j p
  refine Prod.ext ?_ rfl
  change (B.deg j).add ((B.deg j).add p.1 ((B.deg j).neg ((θ j).toFun p.2))) ((θ j).toFun p.2) = p.1
  rw [(B.deg j).add_assoc, (B.deg j).add_left_neg, (B.deg j).add_zero]

private def coneRightThetaCpx {A B A' B' : ChainCpx}
    {v : ChainMap A' B'} {β : ChainMap B B'} {α' : ChainMap A' A} {β' : ChainMap B' B}
    (u : ChainMap A B) (α : ChainMap A A') (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u))
    (sA : ChainHtpy (chainMapComp α α') (chainMapId A))
    (sB : ChainHtpy (chainMapComp β β') (chainMapId B)) (j : Int) :
    AbHom (A.deg (j + 1)) (B.deg j) :=
  abHomAdd (abHomComp (α.map (j + 1)) (k.h j))
    (abHomAdd (abHomComp (sA.h j) (u.map j)) (abHomNeg (abHomComp (u.map (j + 1)) (sB.h j))))

private theorem coneRightTheta_cocycle {A B A' B' : ChainCpx}
    (u : ChainMap A B) (v : ChainMap A' B')
    (α : ChainMap A A') (β : ChainMap B B')
    (α' : ChainMap A' A) (β' : ChainMap B' B)
    (hcomm : ∀ j a, (β.map j).toFun ((u.map j).toFun a) = (v.map j).toFun ((α.map j).toFun a))
    (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u))
    (sA : ChainHtpy (chainMapComp α α') (chainMapId A))
    (sB : ChainHtpy (chainMapComp β β') (chainMapId B))
    (j : Int) (a : (A.deg (j + 1)).carrier) :
    (B.deg (j + 1)).add ((B.diff j).toFun ((coneRightThetaCpx u α k sA sB j).toFun a))
      ((coneRightThetaCpx u α k sA sB (j + 1)).toFun ((A.diff (j + 1)).toFun a)) =
      (B.deg (j + 1)).zero := by
  dsimp only [coneRightThetaCpx, abHomAdd, abHomComp, abHomNeg]
  rw [(B.diff j).map_add, (B.diff j).map_add, abHom_map_neg]
  have hk := k.htpy j ((α.map (j + 1)).toFun a)
  have hsA := sA.htpy j a
  have hsB := sB.htpy j ((u.map (j + 1)).toFun a)
  have huA := congrArg (u.map (j + 1)).toFun hsA
  rw [(u.map (j + 1)).map_add, abHom_map_neg, (u.map (j + 1)).map_add, ← u.comm j] at huA
  have hterm1 : (B.deg (j + 1)).add ((B.diff j).toFun ((k.h j).toFun ((α.map (j + 1)).toFun a)))
      ((k.h (j + 1)).toFun ((α.map (j + 1 + 1)).toFun ((A.diff (j + 1)).toFun a))) =
      (B.deg (j + 1)).add ((β'.map (j + 1)).toFun ((β.map (j + 1)).toFun ((u.map (j + 1)).toFun a)))
        ((B.deg (j + 1)).neg ((u.map (j + 1)).toFun ((α'.map (j + 1)).toFun ((α.map (j + 1)).toFun a)))) := by
    rw [← α.comm (j + 1) a, ← hk, hcomm (j + 1) a]
    rfl
  have hterm2 : (B.deg (j + 1)).add ((B.diff j).toFun ((u.map j).toFun ((sA.h j).toFun a)))
      ((u.map (j + 1)).toFun ((sA.h (j + 1)).toFun ((A.diff (j + 1)).toFun a))) =
      (B.deg (j + 1)).add ((u.map (j + 1)).toFun ((α'.map (j + 1)).toFun ((α.map (j + 1)).toFun a)))
        ((B.deg (j + 1)).neg ((u.map (j + 1)).toFun a)) := huA.symm
  have hterm3 : (B.deg (j + 1)).add
      ((B.deg (j + 1)).neg ((B.diff j).toFun ((sB.h j).toFun ((u.map (j + 1)).toFun a))))
      ((B.deg (j + 1)).neg ((sB.h (j + 1)).toFun ((u.map (j + 1 + 1)).toFun ((A.diff (j + 1)).toFun a)))) =
      (B.deg (j + 1)).neg ((B.deg (j + 1)).add
        ((β'.map (j + 1)).toFun ((β.map (j + 1)).toFun ((u.map (j + 1)).toFun a)))
        ((B.deg (j + 1)).neg ((u.map (j + 1)).toFun a))) := by
    rw [← ab_neg_add, ← u.comm (j + 1) a, ← hsB]
    rfl
  have h23 : (B.deg (j + 1)).add
      ((B.deg (j + 1)).add ((B.diff j).toFun ((u.map j).toFun ((sA.h j).toFun a)))
        ((B.deg (j + 1)).neg ((B.diff j).toFun ((sB.h j).toFun ((u.map (j + 1)).toFun a)))))
      ((B.deg (j + 1)).add ((u.map (j + 1)).toFun ((sA.h (j + 1)).toFun ((A.diff (j + 1)).toFun a)))
        ((B.deg (j + 1)).neg ((sB.h (j + 1)).toFun ((u.map (j + 1 + 1)).toFun ((A.diff (j + 1)).toFun a))))) =
      (B.deg (j + 1)).add
        ((B.deg (j + 1)).add ((u.map (j + 1)).toFun ((α'.map (j + 1)).toFun ((α.map (j + 1)).toFun a)))
          ((B.deg (j + 1)).neg ((u.map (j + 1)).toFun a)))
        ((B.deg (j + 1)).neg ((B.deg (j + 1)).add
          ((β'.map (j + 1)).toFun ((β.map (j + 1)).toFun ((u.map (j + 1)).toFun a)))
          ((B.deg (j + 1)).neg ((u.map (j + 1)).toFun a)))) := by
    rw [ab_add4, hterm2, hterm3]
  rw [ab_add4, hterm1, h23, ab_neg_add, ab_neg_neg, ab_add4]
  have hcancel : ∀ (x y z : (B.deg (j + 1)).carrier),
      (B.deg (j + 1)).add
        ((B.deg (j + 1)).add x ((B.deg (j + 1)).add y ((B.deg (j + 1)).neg z)))
        ((B.deg (j + 1)).add ((B.deg (j + 1)).neg y) ((B.deg (j + 1)).add ((B.deg (j + 1)).neg x) z)) =
      (B.deg (j + 1)).zero := fun x y z => by
    rw [← (B.deg (j + 1)).add_assoc ((B.deg (j + 1)).neg y), ab_add4,
        (B.deg (j + 1)).add_comm ((B.deg (j + 1)).neg y) ((B.deg (j + 1)).neg x),
        ← (B.deg (j + 1)).add_assoc x, ab_add_right_neg, (B.deg (j + 1)).zero_add,
        (B.deg (j + 1)).add_assoc y, (B.deg (j + 1)).add_left_neg, (B.deg (j + 1)).add_zero,
        (B.deg (j + 1)).add_left_neg]
  exact hcancel _ _ _

private def coneRightHtpyCpx {A B A' B' : ChainCpx}
    (u : ChainMap A B) (v : ChainMap A' B')
    (α : ChainMap A A') (β : ChainMap B B')
    (α' : ChainMap A' A) (β' : ChainMap B' B)
    (hcomm : ∀ j a, (β.map j).toFun ((u.map j).toFun a) = (v.map j).toFun ((α.map j).toFun a))
    (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u))
    (sA : ChainHtpy (chainMapComp α α') (chainMapId A))
    (sB : ChainHtpy (chainMapComp β β') (chainMapId B)) :
    ChainHtpy (chainMapComp (coneMapCpx u v α β hcomm) (coneFromHtpyCpx u v α' β' k))
      (coneTriangCpx u (coneRightThetaCpx u α k sA sB)
        (coneRightTheta_cocycle u v α β α' β' hcomm k sA sB)) where
  h j := {
    toFun p := ((sB.h j).toFun p.1, (A.deg (j + 1)).neg ((sA.h (j + 1)).toFun p.2))
    map_zero := by
      dsimp only [coneCpx, binProdAb]
      exact Prod.ext (sB.h j).map_zero (by rw [(sA.h (j + 1)).map_zero, ab_neg_zero])
    map_add p q := by
      dsimp only [coneCpx, binProdAb] at p q ⊢
      exact Prod.ext ((sB.h j).map_add p.1 q.1) (by rw [(sA.h (j + 1)).map_add, ab_neg_add])
  }
  htpy j p := by
    dsimp only [chainMapComp, coneMapCpx, coneFromHtpyCpx, coneTriangCpx, coneRightThetaCpx,
      abHomAdd, abHomComp, abHomNeg, coneCpx, binProdAb] at p ⊢
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [(sB.h (j + 1)).map_add, abHom_map_neg]
      have hsB := sB.htpy j p.1
      change (B.deg (j + 1)).add ((β'.map (j + 1)).toFun ((β.map (j + 1)).toFun p.1))
          ((B.deg (j + 1)).neg p.1) =
        (B.deg (j + 1)).add ((B.diff j).toFun ((sB.h j).toFun p.1))
          ((sB.h (j + 1)).toFun ((B.diff (j + 1)).toFun p.1)) at hsB
      rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg,
          ab_add4, ← (B.deg (j + 1)).add_assoc ((k.h (j + 1)).toFun _),
          ab_add_right_neg, (B.deg (j + 1)).zero_add,
          hsB, ab_add4]
    · dsimp only
      rw [abHom_map_neg, abHom_map_neg, ab_neg_neg, ab_neg_neg]
      exact sA.htpy (j + 1) p.2

private def coneLeftThetaCpx {A B A' B' : ChainCpx}
    {u : ChainMap A B} {α : ChainMap A A'} {α' : ChainMap A' A} {β' : ChainMap B' B}
    (v : ChainMap A' B') (β : ChainMap B B')
    (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u))
    (tA : ChainHtpy (chainMapComp α' α) (chainMapId A'))
    (tB : ChainHtpy (chainMapComp β' β) (chainMapId B')) (j : Int) :
    AbHom (A'.deg (j + 1)) (B'.deg j) :=
  abHomAdd (abHomComp (k.h j) (β.map j))
    (abHomAdd (abHomComp (tA.h j) (v.map j)) (abHomNeg (abHomComp (v.map (j + 1)) (tB.h j))))

private theorem coneLeftTheta_cocycle {A B A' B' : ChainCpx}
    (u : ChainMap A B) (v : ChainMap A' B')
    (α : ChainMap A A') (β : ChainMap B B')
    (α' : ChainMap A' A) (β' : ChainMap B' B)
    (hcomm : ∀ j a, (β.map j).toFun ((u.map j).toFun a) = (v.map j).toFun ((α.map j).toFun a))
    (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u))
    (tA : ChainHtpy (chainMapComp α' α) (chainMapId A'))
    (tB : ChainHtpy (chainMapComp β' β) (chainMapId B'))
    (j : Int) (a' : (A'.deg (j + 1)).carrier) :
    (B'.deg (j + 1)).add ((B'.diff j).toFun ((coneLeftThetaCpx v β k tA tB j).toFun a'))
      ((coneLeftThetaCpx v β k tA tB (j + 1)).toFun ((A'.diff (j + 1)).toFun a')) =
      (B'.deg (j + 1)).zero := by
  dsimp only [coneLeftThetaCpx, abHomAdd, abHomComp, abHomNeg]
  rw [(B'.diff j).map_add, (B'.diff j).map_add, abHom_map_neg]
  have hk := congrArg (β.map (j + 1)).toFun (k.htpy j a')
  rw [(β.map (j + 1)).map_add, abHom_map_neg, (β.map (j + 1)).map_add, ← β.comm j] at hk
  have htA := congrArg (v.map (j + 1)).toFun (tA.htpy j a')
  rw [(v.map (j + 1)).map_add, abHom_map_neg, (v.map (j + 1)).map_add, ← v.comm j] at htA
  have htB := tB.htpy j ((v.map (j + 1)).toFun a')
  have hterm1 : (B'.deg (j + 1)).add ((B'.diff j).toFun ((β.map j).toFun ((k.h j).toFun a')))
      ((β.map (j + 1)).toFun ((k.h (j + 1)).toFun ((A'.diff (j + 1)).toFun a'))) =
      (B'.deg (j + 1)).add ((β.map (j + 1)).toFun ((β'.map (j + 1)).toFun ((v.map (j + 1)).toFun a')))
        ((B'.deg (j + 1)).neg ((v.map (j + 1)).toFun ((α.map (j + 1)).toFun ((α'.map (j + 1)).toFun a')))) := by
    rw [← hk]
    dsimp only [chainMapComp, abHomComp]
    rw [hcomm (j + 1)]
  have hterm2 : (B'.deg (j + 1)).add ((B'.diff j).toFun ((v.map j).toFun ((tA.h j).toFun a')))
      ((v.map (j + 1)).toFun ((tA.h (j + 1)).toFun ((A'.diff (j + 1)).toFun a'))) =
      (B'.deg (j + 1)).add ((v.map (j + 1)).toFun ((α.map (j + 1)).toFun ((α'.map (j + 1)).toFun a')))
        ((B'.deg (j + 1)).neg ((v.map (j + 1)).toFun a')) := htA.symm
  have hterm3 : (B'.deg (j + 1)).add
      ((B'.deg (j + 1)).neg ((B'.diff j).toFun ((tB.h j).toFun ((v.map (j + 1)).toFun a'))))
      ((B'.deg (j + 1)).neg ((tB.h (j + 1)).toFun ((v.map (j + 1 + 1)).toFun ((A'.diff (j + 1)).toFun a')))) =
      (B'.deg (j + 1)).neg ((B'.deg (j + 1)).add
        ((β.map (j + 1)).toFun ((β'.map (j + 1)).toFun ((v.map (j + 1)).toFun a')))
        ((B'.deg (j + 1)).neg ((v.map (j + 1)).toFun a'))) := by
    rw [← ab_neg_add, ← v.comm (j + 1) a', ← htB]
    rfl
  have h23 : (B'.deg (j + 1)).add
      ((B'.deg (j + 1)).add ((B'.diff j).toFun ((v.map j).toFun ((tA.h j).toFun a')))
        ((B'.deg (j + 1)).neg ((B'.diff j).toFun ((tB.h j).toFun ((v.map (j + 1)).toFun a')))))
      ((B'.deg (j + 1)).add ((v.map (j + 1)).toFun ((tA.h (j + 1)).toFun ((A'.diff (j + 1)).toFun a')))
        ((B'.deg (j + 1)).neg ((tB.h (j + 1)).toFun ((v.map (j + 1 + 1)).toFun ((A'.diff (j + 1)).toFun a'))))) =
      (B'.deg (j + 1)).add
        ((B'.deg (j + 1)).add ((v.map (j + 1)).toFun ((α.map (j + 1)).toFun ((α'.map (j + 1)).toFun a')))
          ((B'.deg (j + 1)).neg ((v.map (j + 1)).toFun a')))
        ((B'.deg (j + 1)).neg ((B'.deg (j + 1)).add
          ((β.map (j + 1)).toFun ((β'.map (j + 1)).toFun ((v.map (j + 1)).toFun a')))
          ((B'.deg (j + 1)).neg ((v.map (j + 1)).toFun a')))) := by
    rw [ab_add4, hterm2, hterm3]
  rw [ab_add4, hterm1, h23, ab_neg_add, ab_neg_neg, ab_add4]
  have hcancel : ∀ (x y z : (B'.deg (j + 1)).carrier),
      (B'.deg (j + 1)).add
        ((B'.deg (j + 1)).add x ((B'.deg (j + 1)).add y ((B'.deg (j + 1)).neg z)))
        ((B'.deg (j + 1)).add ((B'.deg (j + 1)).neg y) ((B'.deg (j + 1)).add ((B'.deg (j + 1)).neg x) z)) =
      (B'.deg (j + 1)).zero := fun x y z => by
    rw [← (B'.deg (j + 1)).add_assoc ((B'.deg (j + 1)).neg y), ab_add4,
        (B'.deg (j + 1)).add_comm ((B'.deg (j + 1)).neg y) ((B'.deg (j + 1)).neg x),
        ← (B'.deg (j + 1)).add_assoc x, ab_add_right_neg, (B'.deg (j + 1)).zero_add,
        (B'.deg (j + 1)).add_assoc y, (B'.deg (j + 1)).add_left_neg, (B'.deg (j + 1)).add_zero,
        (B'.deg (j + 1)).add_left_neg]
  exact hcancel _ _ _

private def coneLeftHtpyCpx {A B A' B' : ChainCpx}
    (u : ChainMap A B) (v : ChainMap A' B')
    (α : ChainMap A A') (β : ChainMap B B')
    (α' : ChainMap A' A) (β' : ChainMap B' B)
    (hcomm : ∀ j a, (β.map j).toFun ((u.map j).toFun a) = (v.map j).toFun ((α.map j).toFun a))
    (k : ChainHtpy (chainMapComp v β') (chainMapComp α' u))
    (tA : ChainHtpy (chainMapComp α' α) (chainMapId A'))
    (tB : ChainHtpy (chainMapComp β' β) (chainMapId B')) :
    ChainHtpy (chainMapComp (coneFromHtpyCpx u v α' β' k) (coneMapCpx u v α β hcomm))
      (coneTriangCpx v (coneLeftThetaCpx v β k tA tB)
        (coneLeftTheta_cocycle u v α β α' β' hcomm k tA tB)) where
  h j := {
    toFun p := ((tB.h j).toFun p.1, (A'.deg (j + 1)).neg ((tA.h (j + 1)).toFun p.2))
    map_zero := by
      dsimp only [coneCpx, binProdAb]
      exact Prod.ext (tB.h j).map_zero (by rw [(tA.h (j + 1)).map_zero, ab_neg_zero])
    map_add p q := by
      dsimp only [coneCpx, binProdAb] at p q ⊢
      exact Prod.ext ((tB.h j).map_add p.1 q.1) (by rw [(tA.h (j + 1)).map_add, ab_neg_add])
  }
  htpy j p := by
    dsimp only [chainMapComp, coneMapCpx, coneFromHtpyCpx, coneTriangCpx, coneLeftThetaCpx,
      abHomAdd, abHomComp, abHomNeg, coneCpx, binProdAb] at p ⊢
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [(β.map (j + 1)).map_add, (tB.h (j + 1)).map_add, abHom_map_neg]
      have htB := tB.htpy j p.1
      change (B'.deg (j + 1)).add ((β.map (j + 1)).toFun ((β'.map (j + 1)).toFun p.1))
          ((B'.deg (j + 1)).neg p.1) =
        (B'.deg (j + 1)).add ((B'.diff j).toFun ((tB.h j).toFun p.1))
          ((tB.h (j + 1)).toFun ((B'.diff (j + 1)).toFun p.1)) at htB
      rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg,
          ab_add4, ← (B'.deg (j + 1)).add_assoc ((β.map (j + 1)).toFun ((k.h (j + 1)).toFun p.2)),
          ab_add_right_neg, (B'.deg (j + 1)).zero_add,
          htB, ab_add4]
    · dsimp only
      rw [abHom_map_neg, abHom_map_neg, ab_neg_neg, ab_neg_neg]
      exact tA.htpy (j + 1) p.2

/-- Constructive Cone-5-Lemma in `K(Star(Ab))`: a strictly commuting square `(α, β)` between
`u : A → B` and `v : A' → B'` whose vertical maps are homotopy equivalences induces a
homotopy equivalence `coneStar u ≅ coneStar v`. -/
private theorem coneStar_iso_of_isos {A B A' B' : StarCpx}
    (u : StarMap A B) (v : StarMap A' B')
    (α : StarMap A A') (β : StarMap B B')
    (hcomm : starMapComp u β = starMapComp α v)
    (hα : ∃ α' : StarMap A' A, StarRel (starMapComp α α') (starMapId A) ∧
      StarRel (starMapComp α' α) (starMapId A'))
    (hβ : ∃ β' : StarMap B' B, StarRel (starMapComp β β') (starMapId B) ∧
      StarRel (starMapComp β' β) (starMapId B')) :
    Nonempty (Iso KStar.toPreCat (coneStar u) (coneStar v)) := by
  rcases hα with ⟨α', ⟨sA⟩, ⟨tA⟩⟩
  rcases hβ with ⟨β', ⟨sB⟩, ⟨tB⟩⟩
  have hcommA : ∀ j a, (β.apexMap.map j).toFun ((u.apexMap.map j).toFun a) =
      (v.apexMap.map j).toFun ((α.apexMap.map j).toFun a) := fun j a => by
    have h := congrArg (fun f : StarMap A B' => (f.apexMap.map j).toFun a) hcomm
    exact h
  have hcommL : ∀ m j a, ((β.leafMap m).map j).toFun (((u.leafMap m).map j).toFun a) =
      ((v.leafMap m).map j).toFun (((α.leafMap m).map j).toFun a) := fun m j a => by
    have h := congrArg (fun f : StarMap A B' => ((f.leafMap m).map j).toFun a) hcomm
    exact h
  let F : StarMap (coneStar u) (coneStar v) := {
    apexMap := coneMapCpx u.apexMap v.apexMap α.apexMap β.apexMap hcommA
    leafMap m := coneMapCpx (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (hcommL m)
    comm m j p := Prod.ext (β.comm m j p.1) (α.comm m (j + 1) p.2)
  }
  -- Build homotopy `k : StarHtpy (v ≫ β') (α' ≫ u)`
  have hmid : starMapComp (starMapComp α' α) (starMapComp v β') =
      starMapComp (starMapComp α' u) (starMapComp β β') := by
    apply starMap_ext
    · apply chainMap_ext; intro j a'
      change (β'.apexMap.map j).toFun ((v.apexMap.map j).toFun ((α.apexMap.map j).toFun ((α'.apexMap.map j).toFun a'))) =
        (β'.apexMap.map j).toFun ((β.apexMap.map j).toFun ((u.apexMap.map j).toFun ((α'.apexMap.map j).toFun a')))
      rw [hcommA]
    · intro m; apply chainMap_ext; intro j a'
      change ((β'.leafMap m).map j).toFun (((v.leafMap m).map j).toFun (((α.leafMap m).map j).toFun (((α'.leafMap m).map j).toFun a'))) =
        ((β'.leafMap m).map j).toFun (((β.leafMap m).map j).toFun (((u.leafMap m).map j).toFun (((α'.leafMap m).map j).toFun a')))
      rw [hcommL]
  let k₁ : StarHtpy (starMapComp v β') (starMapComp (starMapComp α' α) (starMapComp v β')) :=
    starHtpyCompLeft (starHtpySymm tA) (starMapComp v β')
  let k₂ : StarHtpy (starMapComp (starMapComp α' u) (starMapComp β β')) (starMapComp α' u) :=
    starHtpyCompRight (starMapComp α' u) sB
  let k : StarHtpy (starMapComp v β') (starMapComp α' u) :=
    starHtpyTrans k₁ (hmid ▸ k₂)
  let G : StarMap (coneStar v) (coneStar u) := {
    apexMap := coneFromHtpyCpx u.apexMap v.apexMap α'.apexMap β'.apexMap k.apexH
    leafMap m := coneFromHtpyCpx (u.leafMap m) (v.leafMap m) (α'.leafMap m) (β'.leafMap m) (k.leafH m)
    comm m j p := by
      dsimp only [coneStar, coneMapCpx, coneFromHtpyCpx]
      refine Prod.ext ?_ (α'.comm m (j + 1) p.2)
      rw [β'.comm m j p.1, k.commH m j p.2, ((B.proj m).map j).map_add]
  }
  -- Right inverse for `F` via `Φ` and `Φ⁻¹`
  let Φ : StarMap (coneStar u) (coneStar u) := {
    apexMap := coneTriangCpx u.apexMap (coneRightThetaCpx u.apexMap α.apexMap k.apexH sA.apexH sB.apexH)
      (coneRightTheta_cocycle u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH sA.apexH sB.apexH)
    leafMap m := coneTriangCpx (u.leafMap m) (coneRightThetaCpx (u.leafMap m) (α.leafMap m) (k.leafH m) (sA.leafH m) (sB.leafH m))
      (coneRightTheta_cocycle (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (sA.leafH m) (sB.leafH m))
    comm m j p := by
      dsimp only [coneStar, coneMapCpx, coneTriangCpx, coneRightThetaCpx, abHomAdd, abHomComp, abHomNeg]
      refine Prod.ext ?_ rfl
      rw [α.comm m (j + 1) p.2, k.commH m j ((α.apexMap.map (j + 1)).toFun p.2),
          sA.commH m j p.2, u.comm m j ((sA.apexH.h j).toFun p.2),
          u.comm m (j + 1) p.2, sB.commH m j ((u.apexMap.map (j + 1)).toFun p.2),
          ← abHom_map_neg, ← ((B.proj m).map j).map_add, ← ((B.proj m).map j).map_add,
          ← ((B.proj m).map j).map_add]
  }
  let Φinv : StarMap (coneStar u) (coneStar u) := {
    apexMap := coneTriangInvCpx u.apexMap (coneRightThetaCpx u.apexMap α.apexMap k.apexH sA.apexH sB.apexH)
      (coneRightTheta_cocycle u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH sA.apexH sB.apexH)
    leafMap m := coneTriangInvCpx (u.leafMap m) (coneRightThetaCpx (u.leafMap m) (α.leafMap m) (k.leafH m) (sA.leafH m) (sB.leafH m))
      (coneRightTheta_cocycle (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (sA.leafH m) (sB.leafH m))
    comm m j p := by
      dsimp only [coneStar, coneMapCpx, coneTriangInvCpx, coneTriangCpx, coneRightThetaCpx, abHomAdd, abHomComp, abHomNeg]
      refine Prod.ext ?_ rfl
      rw [α.comm m (j + 1) p.2, k.commH m j ((α.apexMap.map (j + 1)).toFun p.2),
          sA.commH m j p.2, u.comm m j ((sA.apexH.h j).toFun p.2),
          u.comm m (j + 1) p.2, sB.commH m j ((u.apexMap.map (j + 1)).toFun p.2),
          ← abHom_map_neg, ← ((B.proj m).map j).map_add, ← ((B.proj m).map j).map_add,
          ← abHom_map_neg, ← ((B.proj m).map j).map_add]
  }
  have hFG : ksComp (ksMk F) (ksMk G) = ksMk Φ := ksHom_eq_iff.mpr ⟨{
    apexH := coneRightHtpyCpx u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH sA.apexH sB.apexH
    leafH m := coneRightHtpyCpx (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (sA.leafH m) (sB.leafH m)
    commH m j p := by
      dsimp only [coneStar, coneMapCpx, coneRightHtpyCpx]
      exact Prod.ext (sB.commH m j p.1) (by rw [sA.commH m (j + 1) p.2, abHom_map_neg])
  }⟩
  have hΦinv : ksComp (ksMk Φ) (ksMk Φinv) = ksMk (starMapId (coneStar u)) :=
    congrArg (Quot.mk _) (starMap_ext
      (coneTriang_comp_inv _ _ (coneRightTheta_cocycle u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH sA.apexH sB.apexH))
      (fun m => coneTriang_comp_inv _ _ (coneRightTheta_cocycle (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (sA.leafH m) (sB.leafH m))))
  -- Left inverse for `F` via `Ψ` and `Ψ⁻¹`
  let Ψ : StarMap (coneStar v) (coneStar v) := {
    apexMap := coneTriangCpx v.apexMap (coneLeftThetaCpx v.apexMap β.apexMap k.apexH tA.apexH tB.apexH)
      (coneLeftTheta_cocycle u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH tA.apexH tB.apexH)
    leafMap m := coneTriangCpx (v.leafMap m) (coneLeftThetaCpx (v.leafMap m) (β.leafMap m) (k.leafH m) (tA.leafH m) (tB.leafH m))
      (coneLeftTheta_cocycle (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (tA.leafH m) (tB.leafH m))
    comm m j p := by
      dsimp only [coneStar, coneMapCpx, coneTriangCpx, coneLeftThetaCpx, abHomAdd, abHomComp, abHomNeg]
      refine Prod.ext ?_ rfl
      rw [k.commH m j p.2, β.comm m j ((k.apexH.h j).toFun p.2),
          tA.commH m j p.2, v.comm m j ((tA.apexH.h j).toFun p.2),
          v.comm m (j + 1) p.2, tB.commH m j ((v.apexMap.map (j + 1)).toFun p.2),
          ← abHom_map_neg, ← ((B'.proj m).map j).map_add, ← ((B'.proj m).map j).map_add,
          ← ((B'.proj m).map j).map_add]
  }
  let Ψinv : StarMap (coneStar v) (coneStar v) := {
    apexMap := coneTriangInvCpx v.apexMap (coneLeftThetaCpx v.apexMap β.apexMap k.apexH tA.apexH tB.apexH)
      (coneLeftTheta_cocycle u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH tA.apexH tB.apexH)
    leafMap m := coneTriangInvCpx (v.leafMap m) (coneLeftThetaCpx (v.leafMap m) (β.leafMap m) (k.leafH m) (tA.leafH m) (tB.leafH m))
      (coneLeftTheta_cocycle (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (tA.leafH m) (tB.leafH m))
    comm m j p := by
      dsimp only [coneStar, coneMapCpx, coneTriangInvCpx, coneTriangCpx, coneLeftThetaCpx, abHomAdd, abHomComp, abHomNeg]
      refine Prod.ext ?_ rfl
      rw [k.commH m j p.2, β.comm m j ((k.apexH.h j).toFun p.2),
          tA.commH m j p.2, v.comm m j ((tA.apexH.h j).toFun p.2),
          v.comm m (j + 1) p.2, tB.commH m j ((v.apexMap.map (j + 1)).toFun p.2),
          ← abHom_map_neg, ← ((B'.proj m).map j).map_add, ← ((B'.proj m).map j).map_add,
          ← abHom_map_neg, ← ((B'.proj m).map j).map_add]
  }
  have hGF : ksComp (ksMk G) (ksMk F) = ksMk Ψ := ksHom_eq_iff.mpr ⟨{
    apexH := coneLeftHtpyCpx u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH tA.apexH tB.apexH
    leafH m := coneLeftHtpyCpx (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (tA.leafH m) (tB.leafH m)
    commH m j p := by
      dsimp only [coneStar, coneMapCpx, coneLeftHtpyCpx]
      exact Prod.ext (tB.commH m j p.1) (by rw [tA.commH m (j + 1) p.2, abHom_map_neg])
  }⟩
  have hΨinv : ksComp (ksMk Ψinv) (ksMk Ψ) = ksMk (starMapId (coneStar v)) :=
    congrArg (Quot.mk _) (starMap_ext
      (coneTriang_inv_comp _ _ (coneLeftTheta_cocycle u.apexMap v.apexMap α.apexMap β.apexMap α'.apexMap β'.apexMap hcommA k.apexH tA.apexH tB.apexH))
      (fun m => coneTriang_inv_comp _ _ (coneLeftTheta_cocycle (u.leafMap m) (v.leafMap m) (α.leafMap m) (β.leafMap m) (α'.leafMap m) (β'.leafMap m) (hcommL m) (k.leafH m) (tA.leafH m) (tB.leafH m))))
  -- Combine left inverse `L = Ψinv ≫ G` and right inverse `R = G ≫ Φinv` into a two-sided inverse
  let R : KStarHom (coneStar v) (coneStar u) := ksComp (ksMk G) (ksMk Φinv)
  let L : KStarHom (coneStar v) (coneStar u) := ksComp (ksMk Ψinv) (ksMk G)
  have hFR : ksComp (ksMk F) R = ksMk (starMapId (coneStar u)) := by
    change ksComp (ksMk F) (ksComp (ksMk G) (ksMk Φinv)) = _
    rw [← ksComp_assoc, hFG, hΦinv]
  have hLF : ksComp L (ksMk F) = ksMk (starMapId (coneStar v)) := by
    change ksComp (ksComp (ksMk Ψinv) (ksMk G)) (ksMk F) = _
    rw [ksComp_assoc, hGF, hΨinv]
  have hLR : L = R := by
    calc L = ksComp L (ksMk (starMapId (coneStar u))) := (ksComp_id L).symm
      _ = ksComp L (ksComp (ksMk F) R) := congrArg (ksComp L) hFR.symm
      _ = ksComp (ksComp L (ksMk F)) R := (ksComp_assoc L (ksMk F) R).symm
      _ = ksComp (ksMk (starMapId (coneStar v))) R := congrArg (fun x => ksComp x R) hLF
      _ = R := ksId_comp R
  exact ⟨{ hom := ksMk F, inv := R, hom_inv := hFR, inv_hom := hLR ▸ hLF }⟩

/-! Reflection `L_prod` and exact reflective non-localizing subcategory `D_prod` in `K(Star(Ab))`. -/

private def L_prodObj (X : StarCpx) : StarCpx where
  apex := prodCpx X.leaf
  leaf := X.leaf
  proj := prodCpxProj X.leaf

private def L_prodMap {X Y : StarCpx} (f : StarMap X Y) : StarMap (L_prodObj X) (L_prodObj Y) where
  apexMap := prodCpxLift (fun m => chainMapComp (prodCpxProj X.leaf m) (f.leafMap m))
  leafMap := f.leafMap
  comm _ _ _ := rfl

private def L_prodHtpy {X Y : StarCpx} {f g : StarMap X Y} (s : StarHtpy f g) :
    StarHtpy (L_prodMap f) (L_prodMap g) where
  apexH := prodCpxHtpy (fun m => chainHtpyCompRight (prodCpxProj X.leaf m) (s.leafH m))
  leafH := s.leafH
  commH _ _ _ := rfl

private def L_prodKMap {X Y : StarCpx} : KStarHom X Y → KStarHom (L_prodObj X) (L_prodObj Y) :=
  Quot.lift (fun f => Quot.mk _ (L_prodMap f)) (fun _ _ ⟨s⟩ => Quot.sound ⟨L_prodHtpy s⟩)

private theorem L_prodKMap_comp {X Y Z : StarCpx} (f : KStarHom X Y) (g : KStarHom Y Z) :
    L_prodKMap (ksComp f g) = ksComp (L_prodKMap f) (L_prodKMap g) :=
  @Quot.ind _ _ (fun a => L_prodKMap (ksComp a g) = ksComp (L_prodKMap a) (L_prodKMap g))
    (fun a' => @Quot.ind _ _ (fun b => L_prodKMap (ksComp (Quot.mk _ a') b) =
        ksComp (L_prodKMap (Quot.mk _ a')) (L_prodKMap b))
      (fun _ => rfl) g) f

private def L_prodUnit (X : StarCpx) : StarMap X (L_prodObj X) where
  apexMap := prodCpxLift X.proj
  leafMap m := chainMapId (X.leaf m)
  comm _ _ _ := rfl

private def D_prod : FullRepleteSubcat KStar where
  mem X := Nonempty (Iso KStar.toPreCat X (L_prodObj X))
  replete := by
    intro X Y e hX
    rcases hX with ⟨eX⟩
    have hLId : ∀ Z : StarCpx, L_prodKMap (ksMk (starMapId Z)) = ksMk (starMapId (L_prodObj Z)) :=
      fun _ => congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
    let eL : Iso KStar.toPreCat (L_prodObj X) (L_prodObj Y) := {
      hom := L_prodKMap e.hom
      inv := L_prodKMap e.inv
      hom_inv := (L_prodKMap_comp e.hom e.inv).symm.trans
        ((congrArg L_prodKMap e.hom_inv).trans (hLId X))
      inv_hom := (L_prodKMap_comp e.inv e.hom).symm.trans
        ((congrArg L_prodKMap e.inv_hom).trans (hLId Y))
    }
    exact ⟨isoTrans (isoSymm e) (isoTrans eX eL)⟩

private def L_prodLift {X Y : StarCpx} (f : StarMap X (L_prodObj Y)) :
    StarMap (L_prodObj X) (L_prodObj Y) where
  apexMap := prodCpxLift (fun m => chainMapComp (prodCpxProj X.leaf m) (f.leafMap m))
  leafMap := f.leafMap
  comm _ _ _ := rfl

private theorem L_prodUnit_lift {X Y : StarCpx} (f : StarMap X (L_prodObj Y)) :
    starMapComp (L_prodUnit X) (L_prodLift f) = f := by
  apply starMap_ext
  · apply chainMap_ext; intro k x; funext m
    exact f.comm m k x
  · intro m; exact chainMap_ext (fun _ _ => rfl)

private def L_prodLiftHtpy {X Y : StarCpx} {g₁ g₂ : StarMap (L_prodObj X) (L_prodObj Y)}
    (s : StarHtpy (starMapComp (L_prodUnit X) g₁) (starMapComp (L_prodUnit X) g₂)) :
    StarHtpy g₁ g₂ where
  apexH := {
    h k := {
      toFun a m := ((s.leafH m).h k).toFun (a m)
      map_zero := funext (fun m => ((s.leafH m).h k).map_zero)
      map_add a b := funext (fun m => ((s.leafH m).h k).map_add (a m) (b m))
    }
    htpy k a := funext (fun m => by
      have h1 := g₁.comm m (k + 1) a
      have h2 := g₂.comm m (k + 1) a
      change ((g₁.leafMap m).map (k + 1)).toFun (a m) = (g₁.apexMap.map (k + 1)).toFun a m at h1
      change ((g₂.leafMap m).map (k + 1)).toFun (a m) = (g₂.apexMap.map (k + 1)).toFun a m at h2
      show ((Y.leaf m).deg (k + 1)).add ((g₁.apexMap.map (k + 1)).toFun a m)
          (((Y.leaf m).deg (k + 1)).neg ((g₂.apexMap.map (k + 1)).toFun a m)) =
        ((Y.leaf m).deg (k + 1)).add
          (((Y.leaf m).diff k).toFun (((s.leafH m).h k).toFun (a m)))
          (((s.leafH m).h (k + 1)).toFun (((X.leaf m).diff (k + 1)).toFun (a m)))
      rw [← h1, ← h2]
      exact (s.leafH m).htpy k (a m))
  }
  leafH := s.leafH
  commH _ _ _ := rfl

private noncomputable def L_prodReflection : Reflection KStar D_prod where
  obj := L_prodObj
  mem_obj X := ⟨@isoRefl KStar.toPreCat (L_prodObj X)⟩
  unit X := ksMk (L_prodUnit X)
  extend hY f :=
    let e : Iso KStar.toPreCat _ (L_prodObj _) := Classical.choice hY
    let f₀ := Classical.choose (Quot.exists_rep (KStar.comp f e.hom))
    KStar.comp (ksMk (L_prodLift f₀)) e.inv
  extend_fac := by
    intro X Y hY f
    dsimp only
    let e : Iso KStar.toPreCat Y (L_prodObj Y) := Classical.choice hY
    let f₀ := Classical.choose (Quot.exists_rep (KStar.comp f e.hom))
    have hf₀ : ksMk f₀ = KStar.comp f e.hom := Classical.choose_spec (Quot.exists_rep (KStar.comp f e.hom))
    have hcomp : KStar.comp (ksMk (L_prodUnit X)) (ksMk (L_prodLift f₀)) = ksMk f₀ :=
      congrArg (Quot.mk _) (L_prodUnit_lift f₀)
    calc KStar.comp (ksMk (L_prodUnit X)) (KStar.comp (ksMk (L_prodLift f₀)) e.inv)
        = KStar.comp (KStar.comp (ksMk (L_prodUnit X)) (ksMk (L_prodLift f₀))) e.inv :=
          (KStar.comp_assoc _ _ _).symm
      _ = KStar.comp (ksMk f₀) e.inv := congrArg (fun k => KStar.comp k e.inv) hcomp
      _ = KStar.comp (KStar.comp f e.hom) e.inv := congrArg (fun k => KStar.comp k e.inv) hf₀
      _ = KStar.comp f (KStar.comp e.hom e.inv) := KStar.comp_assoc _ _ _
      _ = KStar.comp f (KStar.id Y) := congrArg (KStar.comp f) e.hom_inv
      _ = f := KStar.comp_id f
  extend_uniq := by
    intro X Y hY g₁ g₂ h
    rcases hY with ⟨e⟩
    let ge₁ : KStar.Hom (L_prodObj X) (L_prodObj Y) := KStar.comp g₁ e.hom
    let ge₂ : KStar.Hom (L_prodObj X) (L_prodObj Y) := KStar.comp g₂ e.hom
    rcases Quot.exists_rep ge₁ with ⟨u₁, hu₁⟩
    rcases Quot.exists_rep ge₂ with ⟨u₂, hu₂⟩
    have heq : KStar.comp (ksMk (L_prodUnit X)) (ksMk u₁) =
        KStar.comp (ksMk (L_prodUnit X)) (ksMk u₂) := by
      calc KStar.comp (ksMk (L_prodUnit X)) (ksMk u₁)
          = KStar.comp (ksMk (L_prodUnit X)) (KStar.comp g₁ e.hom) :=
            congrArg (KStar.comp (ksMk (L_prodUnit X))) hu₁
        _ = KStar.comp (KStar.comp (ksMk (L_prodUnit X)) g₁) e.hom :=
            (KStar.comp_assoc _ _ _).symm
        _ = KStar.comp (KStar.comp (ksMk (L_prodUnit X)) g₂) e.hom :=
            congrArg (fun k => KStar.comp k e.hom) h
        _ = KStar.comp (ksMk (L_prodUnit X)) (KStar.comp g₂ e.hom) :=
            KStar.comp_assoc _ _ _
        _ = KStar.comp (ksMk (L_prodUnit X)) (ksMk u₂) :=
            congrArg (KStar.comp (ksMk (L_prodUnit X))) hu₂.symm
    rcases ksHom_eq_iff.mp heq with ⟨s⟩
    have hu : ge₁ = ge₂ := hu₁.symm.trans ((ksHom_eq_iff.mpr ⟨L_prodLiftHtpy s⟩).trans hu₂)
    calc g₁ = KStar.comp g₁ (KStar.id Y) := (KStar.comp_id g₁).symm
      _ = KStar.comp g₁ (KStar.comp e.hom e.inv) := congrArg (KStar.comp g₁) e.hom_inv.symm
      _ = KStar.comp (KStar.comp g₁ e.hom) e.inv := (KStar.comp_assoc _ _ _).symm
      _ = KStar.comp (KStar.comp g₂ e.hom) e.inv := congrArg (fun k => KStar.comp k e.inv) hu
      _ = KStar.comp g₂ (KStar.comp e.hom e.inv) := KStar.comp_assoc _ _ _
      _ = KStar.comp g₂ (KStar.id Y) := congrArg (KStar.comp g₂) e.hom_inv
      _ = g₂ := KStar.comp_id g₂

private theorem D_prod_isTriSubcat : IsTriSubcat KStar D_prod := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Contains zero
    let f : StarMap zeroStar (L_prodObj zeroStar) := starMapZero zeroStar (L_prodObj zeroStar)
    let g : StarMap (L_prodObj zeroStar) zeroStar := starMapZero (L_prodObj zeroStar) zeroStar
    exact ⟨{
      hom := ksMk f
      inv := ksMk g
      hom_inv := congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
      inv_hom := congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => funext (fun _ => rfl)))
          (fun _ => chainMap_ext (fun _ _ => rfl)))
    }⟩
  · -- Closed under shift
    intro X hX
    rcases hX with ⟨e⟩
    let eShift : Iso KStar.toPreCat (KStar.shift X) (KStar.shift (L_prodObj X)) := {
      hom := KStar.shiftMap e.hom
      inv := KStar.shiftMap e.inv
      hom_inv := (KStar.shiftMap_comp e.hom e.inv).symm.trans
        ((congrArg KStar.shiftMap e.hom_inv).trans (KStar.shiftMap_id X))
      inv_hom := (KStar.shiftMap_comp e.inv e.hom).symm.trans
        ((congrArg KStar.shiftMap e.inv_hom).trans (KStar.shiftMap_id (L_prodObj X)))
    }
    let eComm : Iso KStar.toPreCat (shiftStar (L_prodObj X)) (L_prodObj (shiftStar X)) := {
      hom := ksMk { apexMap := chainMapId _, leafMap := fun _ => chainMapId _, comm := fun _ _ _ => rfl }
      inv := ksMk { apexMap := chainMapId _, leafMap := fun _ => chainMapId _, comm := fun _ _ _ => rfl }
      hom_inv := rfl
      inv_hom := rfl
    }
    exact ⟨isoTrans eShift eComm⟩
  · -- Closed under unshift
    intro X hX
    rcases hX with ⟨e⟩
    let eUnshift : Iso KStar.toPreCat (KStar.unshift X) (KStar.unshift (L_prodObj X)) := {
      hom := KStar.unshiftMap e.hom
      inv := KStar.unshiftMap e.inv
      hom_inv := (KStar.unshiftMap_comp e.hom e.inv).symm.trans
        ((congrArg KStar.unshiftMap e.hom_inv).trans (KStar.unshiftMap_id X))
      inv_hom := (KStar.unshiftMap_comp e.inv e.hom).symm.trans
        ((congrArg KStar.unshiftMap e.inv_hom).trans (KStar.unshiftMap_id (L_prodObj X)))
    }
    have hcastProd : ∀ (a b : Int) (hab : a = b)
        (x : (prodAb (fun m => (X.leaf m).deg a)).carrier) (m : Nat),
        (abCast (congrArg (fun k => prodAb (fun m => (X.leaf m).deg k)) hab)).toFun x m =
          (abCast (congrArg (fun k => (X.leaf m).deg k) hab)).toFun (x m) := by
      intro a b hab x m; subst hab; rfl
    let uHom : StarMap (unshiftStar (L_prodObj X)) (L_prodObj (unshiftStar X)) := {
      apexMap := {
        map k := { toFun a := a, map_zero := rfl, map_add _ _ := rfl }
        comm k x := funext (fun m => (hcastProd (k - 1 + 1) (k + 1 - 1) (by omega)
          (fun m => ((X.leaf m).deg (k - 1 + 1)).neg (((X.leaf m).diff (k - 1)).toFun (x m))) m).symm)
      }
      leafMap m := chainMapId (unshiftCpx (X.leaf m))
      comm _ _ _ := rfl
    }
    let uInv : StarMap (L_prodObj (unshiftStar X)) (unshiftStar (L_prodObj X)) := {
      apexMap := {
        map k := { toFun a := a, map_zero := rfl, map_add _ _ := rfl }
        comm k x := funext (fun m => hcastProd (k - 1 + 1) (k + 1 - 1) (by omega) _ m)
      }
      leafMap m := chainMapId (unshiftCpx (X.leaf m))
      comm _ _ _ := rfl
    }
    let eComm : Iso KStar.toPreCat (unshiftStar (L_prodObj X)) (L_prodObj (unshiftStar X)) := {
      hom := ksMk uHom
      inv := ksMk uInv
      hom_inv := congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
      inv_hom := congrArg (Quot.mk _)
        (starMap_ext (chainMap_ext (fun _ _ => rfl)) (fun _ => chainMap_ext (fun _ _ => rfl)))
    }
    exact ⟨isoTrans eUnshift eComm⟩
  · -- Closed under cones
    intro X Y Z f g h hD hX hY
    rcases hD with ⟨A, B, u, eX, eY, eZ, _, _, _⟩
    have hA : D_prod.mem A := D_prod.replete (isoSymm eX) hX
    have hB : D_prod.mem B := D_prod.replete (isoSymm eY) hY
    let eA : Iso KStar.toPreCat A (L_prodObj A) := reflectionUnitIso L_prodReflection hA
    let eB : Iso KStar.toPreCat B (L_prodObj B) := reflectionUnitIso L_prodReflection hB
    rcases Quot.exists_rep eA.inv with ⟨α', hα'⟩
    rcases Quot.exists_rep eB.inv with ⟨β', hβ'⟩
    have hα_iso : ∃ α' : StarMap (L_prodObj A) A,
        StarRel (starMapComp (L_prodUnit A) α') (starMapId A) ∧
        StarRel (starMapComp α' (L_prodUnit A)) (starMapId (L_prodObj A)) := by
      refine ⟨α', ?_, ?_⟩
      · apply ksHom_eq_iff.mp
        change KStar.comp (ksMk (L_prodUnit A)) (Quot.mk _ α') = KStar.id A
        rw [hα']; exact eA.hom_inv
      · apply ksHom_eq_iff.mp
        change KStar.comp (Quot.mk _ α') (ksMk (L_prodUnit A)) = KStar.id (L_prodObj A)
        rw [hα']; exact eA.inv_hom
    have hβ_iso : ∃ β' : StarMap (L_prodObj B) B,
        StarRel (starMapComp (L_prodUnit B) β') (starMapId B) ∧
        StarRel (starMapComp β' (L_prodUnit B)) (starMapId (L_prodObj B)) := by
      refine ⟨β', ?_, ?_⟩
      · apply ksHom_eq_iff.mp
        change KStar.comp (ksMk (L_prodUnit B)) (Quot.mk _ β') = KStar.id B
        rw [hβ']; exact eB.hom_inv
      · apply ksHom_eq_iff.mp
        change KStar.comp (Quot.mk _ β') (ksMk (L_prodUnit B)) = KStar.id (L_prodObj B)
        rw [hβ']; exact eB.inv_hom
    have hsq : starMapComp u (L_prodUnit B) = starMapComp (L_prodUnit A) (L_prodMap u) := by
      apply starMap_ext
      · apply chainMap_ext; intro k x; funext m
        exact (u.comm m k x).symm
      · intro m; exact chainMap_ext (fun _ _ => rfl)
    rcases coneStar_iso_of_isos u (L_prodMap u) (L_prodUnit A) (L_prodUnit B) hsq hα_iso hβ_iso with
      ⟨eCone⟩
    -- Strict isomorphism `coneStar (L_prodMap u) ≅ L_prodObj (coneStar u)`
    let swapF : StarMap (coneStar (L_prodMap u)) (L_prodObj (coneStar u)) := {
      apexMap := {
        map k := {
          toFun p m := (p.1 m, p.2 m)
          map_zero := rfl
          map_add _ _ := rfl
        }
        comm _ _ := rfl
      }
      leafMap m := chainMapId (coneCpx (u.leafMap m))
      comm _ _ _ := rfl
    }
    let swapG : StarMap (L_prodObj (coneStar u)) (coneStar (L_prodMap u)) := {
      apexMap := {
        map k := {
          toFun q := (fun m => (q m).1, fun m => (q m).2)
          map_zero := rfl
          map_add _ _ := rfl
        }
        comm _ _ := rfl
      }
      leafMap m := chainMapId (coneCpx (u.leafMap m))
      comm _ _ _ := rfl
    }
    let eSwap : Iso KStar.toPreCat (coneStar (L_prodMap u)) (L_prodObj (coneStar u)) := {
      hom := ksMk swapF
      inv := ksMk swapG
      hom_inv := rfl
      inv_hom := rfl
    }
    have hCone : D_prod.mem (coneStar u) := ⟨isoTrans eCone eSwap⟩
    exact D_prod.replete eZ hCone

/-! Counterexample showing `D_prod` is NOT closed under countable coproducts (`⊕ ℤ ≇ ∏ ℤ`). -/

private def basisStar (k : Nat) : StarCpx where
  apex := Z0Cpx
  leaf m := if m = k then Z0Cpx else zeroCpx
  proj m :=
    if h : m = k then
      { map j := abCast (by simp [h])
        comm j x := by
          have h0 : ∀ (X Y : ChainCpx) (heq : X = Y) (x : (X.deg j).carrier),
              (Y.diff j).toFun ((abCast (congrArg (fun C => C.deg j) heq)).toFun x) =
              (abCast (congrArg (fun C => C.deg (j + 1)) heq)).toFun ((X.diff j).toFun x) := by
            intro X Y heq x; subst heq; rfl
          exact h0 Z0Cpx (if m = k then Z0Cpx else zeroCpx) (by simp [h]) x }
    else
      chainMapZero Z0Cpx (if m = k then Z0Cpx else zeroCpx)

private theorem basisStar_mem (k : Nat) : D_prod.mem (basisStar k) := by
  let gApex : ChainMap (prodCpx (basisStar k).leaf) Z0Cpx := {
    map j := abHomComp (prodCpxProj (basisStar k).leaf k |>.map j) (abCast (by simp [basisStar]))
    comm j a := by
      have h0 : ∀ (X Y : ChainCpx) (heq : X = Y) (x : (X.deg j).carrier),
          (Y.diff j).toFun ((abCast (congrArg (fun C => C.deg j) heq)).toFun x) =
          (abCast (congrArg (fun C => C.deg (j + 1)) heq)).toFun ((X.diff j).toFun x) := by
        intro X Y heq x; subst heq; rfl
      exact h0 ((basisStar k).leaf k) Z0Cpx (by simp [basisStar]) (a k)
  }
  let g : StarMap (L_prodObj (basisStar k)) (basisStar k) := {
    apexMap := gApex
    leafMap m := chainMapId ((basisStar k).leaf m)
    comm m j a := by
      by_cases hm : m = k
      · subst hm
        dsimp only [chainMapId, abHomId, L_prodObj, prodCpx, gApex, basisStar]
        rw [dif_pos rfl]
        exact (abCast_inv _ _ (a m)).symm
      · have hzero : ((basisStar k).leaf m).deg j = zeroAb := by simp [basisStar, hm, zeroCpx]
        have hz : ∀ (G : AbGrp) (h : G = zeroAb) (x y : G.carrier), x = y := by
          intro G h x y; subst h; rfl
        exact hz _ hzero _ _
  }
  refine ⟨{
    hom := ksMk (L_prodUnit (basisStar k))
    inv := ksMk g
    hom_inv := by
      apply congrArg (Quot.mk _)
      apply starMap_ext
      · apply chainMap_ext; intro j x
        change (abCast _).toFun ((((basisStar k).proj k).map j).toFun x) = x
        have hp : (((basisStar k).proj k).map j).toFun x =
            (abCast (by simp [basisStar] : Z0Cpx.deg j = ((basisStar k).leaf k).deg j)).toFun x := by
          dsimp only [basisStar]
          rw [dif_pos rfl]
        rw [hp]
        exact abCast_inv _ _ x
      · intro m; exact chainMap_ext (fun _ _ => rfl)
    inv_hom := by
      apply congrArg (Quot.mk _)
      apply starMap_ext
      · apply chainMap_ext; intro j a; funext m
        by_cases hm : m = k
        · subst hm
          change (((basisStar m).proj m).map j).toFun ((gApex.map j).toFun a) = a m
          have hp : (((basisStar m).proj m).map j).toFun ((gApex.map j).toFun a) =
              (abCast (by simp [basisStar] : Z0Cpx.deg j = ((basisStar m).leaf m).deg j)).toFun
                ((abCast (by simp [basisStar] : ((basisStar m).leaf m).deg j = Z0Cpx.deg j)).toFun (a m)) := by
            dsimp only [basisStar, gApex, prodCpxProj, abHomComp]
            rw [dif_pos rfl]
          rw [hp]
          exact abCast_inv _ _ (a m)
        · have hzero : ((basisStar k).leaf m).deg j = zeroAb := by simp [basisStar, hm, zeroCpx]
          have hz : ∀ (G : AbGrp) (h : G = zeroAb) (x y : G.carrier), x = y := by
            intro G h x y; subst h; rfl
          exact hz _ hzero _ _
      · intro m; exact chainMap_ext (fun _ _ => rfl)
  }⟩

private theorem D_prod_not_localizing : ¬ IsLocalizing KStar D_prod Nat := by
  intro hLoc
  let P : Coprod KStar.toPreCat basisStar := Classical.choice (KStar_hasCoprods basisStar)
  have hPmem : D_prod.mem P.obj := hLoc.2 basisStar P basisStar_mem
  -- Also `P.obj ≅ coprodStar basisStar`, so `coprodStar basisStar ∈ D_prod`
  let Z := coprodStar basisStar
  have hZmem : D_prod.mem Z := by
    let φ : KStar.Hom P.obj Z := P.desc (fun n => ksMk (coprodStarInj basisStar n))
    let ψ : KStar.Hom Z P.obj :=
      ksMk (coprodStarDesc (fun n => Classical.choose (Quot.exists_rep (P.inj n))))
    have hφψ : KStar.comp φ ψ = KStar.id P.obj := by
      apply P.uniq
      intro n
      have hfac : KStar.comp (P.inj n) φ = ksMk (coprodStarInj basisStar n) :=
        P.fac (fun m => ksMk (coprodStarInj basisStar m)) n
      have hstep : KStar.comp (ksMk (coprodStarInj basisStar n)) ψ = P.inj n := by
        have h1 : starMapComp (coprodStarInj basisStar n)
            (coprodStarDesc (fun m => Classical.choose (Quot.exists_rep (P.inj m)))) =
            Classical.choose (Quot.exists_rep (P.inj n)) := coprodStarDesc_inj _ n
        show ksMk (starMapComp (coprodStarInj basisStar n)
            (coprodStarDesc (fun m => Classical.choose (Quot.exists_rep (P.inj m))))) = P.inj n
        exact (congrArg ksMk h1).trans (Classical.choose_spec (Quot.exists_rep (P.inj n)))
      calc KStar.comp (P.inj n) (KStar.comp φ ψ)
          = KStar.comp (KStar.comp (P.inj n) φ) ψ := (KStar.comp_assoc _ _ _).symm
        _ = KStar.comp (ksMk (coprodStarInj basisStar n)) ψ := congrArg (fun k => KStar.comp k ψ) hfac
        _ = P.inj n := hstep
        _ = KStar.comp (P.inj n) (KStar.id P.obj) := (KStar.comp_id (P.inj n)).symm
    have hψφ : KStar.comp ψ φ = KStar.id Z := by
      have hcomp : ∀ n, KStar.comp (ksMk (coprodStarInj basisStar n)) (KStar.comp ψ φ) =
          ksMk (coprodStarInj basisStar n) := fun n => by
        have hstep : KStar.comp (ksMk (coprodStarInj basisStar n)) ψ = P.inj n := by
          have h1 : starMapComp (coprodStarInj basisStar n)
              (coprodStarDesc (fun m => Classical.choose (Quot.exists_rep (P.inj m)))) =
              Classical.choose (Quot.exists_rep (P.inj n)) := coprodStarDesc_inj _ n
          show ksMk (starMapComp (coprodStarInj basisStar n)
              (coprodStarDesc (fun m => Classical.choose (Quot.exists_rep (P.inj m))))) = P.inj n
          exact (congrArg ksMk h1).trans (Classical.choose_spec (Quot.exists_rep (P.inj n)))
        have hfac : KStar.comp (P.inj n) φ = ksMk (coprodStarInj basisStar n) :=
          P.fac (fun m => ksMk (coprodStarInj basisStar m)) n
        exact (KStar.comp_assoc _ _ _).symm.trans
          ((congrArg (fun k => KStar.comp k φ) hstep).trans hfac)
      rcases Quot.exists_rep (KStar.comp ψ φ) with ⟨u, hu⟩
      rw [← hu]
      apply ksHom_eq_iff.mpr
      have hs : ∀ n, Nonempty (StarHtpy (starMapComp (coprodStarInj basisStar n) u)
          (starMapComp (coprodStarInj basisStar n) (starMapId Z))) := fun n => by
        have heq : ksMk (starMapComp (coprodStarInj basisStar n) u) =
            ksMk (starMapComp (coprodStarInj basisStar n) (starMapId Z)) := by
          change KStar.comp (ksMk (coprodStarInj basisStar n)) (Quot.mk _ u) = _
          rw [hu]; exact hcomp n
        exact ksHom_eq_iff.mp heq
      exact ⟨coprodStarHtpy (fun n => Classical.choice (hs n))⟩
    exact D_prod.replete ⟨φ, ψ, hφψ, hψφ⟩ hPmem
  -- By `reflectionUnitIso`, `L_prodUnit Z` is an isomorphism in `KStar`
  let eZ : Iso KStar.toPreCat Z (L_prodObj Z) := reflectionUnitIso L_prodReflection hZmem
  rcases Quot.exists_rep eZ.inv with ⟨g, hg⟩
  have hinv : ksMk (starMapComp g (L_prodUnit Z)) = ksMk (starMapId (L_prodObj Z)) := by
    change KStar.comp (Quot.mk _ g) (ksMk (L_prodUnit Z)) = KStar.id (L_prodObj Z)
    rw [hg]; exact eZ.inv_hom
  rcases ksHom_eq_iff.mp hinv with ⟨t⟩
  -- Build the constant-1 element `c` in `((L_prodObj Z).apex.deg (-1 + 1)).carrier`
  have hleafDeg : ∀ m : Nat, (((basisStar m).leaf m).deg (-1 + 1)) = intAb := fun m => by
    simp [basisStar, Z0Cpx]
  let c : ((L_prodObj Z).apex.deg (-1 + 1)).carrier := fun m =>
    (coprodAbInj (fun n => ((basisStar n).leaf m).deg (-1 + 1)) m).toFun
      ((abCast (hleafDeg m).symm).toFun ((1 : Int) : intAb.carrier))
  have ht := t.apexH.htpy (-1) c
  -- Both degree `-1` and degree `1` of `(L_prodObj Z).apex` are trivial, so the homotopy terms vanish
  have htriv : ∀ (j : Int), j ≠ 0 → ∀ x : ((L_prodObj Z).apex.deg j).carrier,
      x = ((L_prodObj Z).apex.deg j).zero := by
    intro j hj x
    funext m
    apply Subtype.ext
    funext n
    by_cases hmn : m = n
    · subst hmn
      have hdeg : ((basisStar m).leaf m).deg j = zeroAb := by simp [basisStar, Z0Cpx, hj]
      have hz : ∀ (G : AbGrp) (h : G = zeroAb) (y : G.carrier), y = G.zero := by
        intro G h y; subst h; rfl
      exact hz _ hdeg ((x m).1 m)
    · have hdeg : ((basisStar n).leaf m).deg j = zeroAb := by simp [basisStar, hmn, zeroCpx]
      have hz : ∀ (G : AbGrp) (h : G = zeroAb) (y : G.carrier), y = G.zero := by
        intro G h y; subst h; rfl
      exact hz _ hdeg ((x m).1 n)
  have hd1 : ((L_prodObj Z).apex.diff (-1)).toFun ((t.apexH.h (-1)).toFun c) =
      ((L_prodObj Z).apex.deg (-1 + 1)).zero := by
    rw [htriv (-1) (by omega) ((t.apexH.h (-1)).toFun c)]
    exact ((L_prodObj Z).apex.diff (-1)).map_zero
  have hd2 : (t.apexH.h (-1 + 1)).toFun (((L_prodObj Z).apex.diff (-1 + 1)).toFun c) =
      ((L_prodObj Z).apex.deg (-1 + 1)).zero := by
    rw [htriv (-1 + 1 + 1) (by omega) (((L_prodObj Z).apex.diff (-1 + 1)).toFun c)]
    exact (t.apexH.h (-1 + 1)).map_zero
  rw [hd1, hd2, ((L_prodObj Z).apex.deg (-1 + 1)).add_zero] at ht
  have heq_c : (((L_prodUnit Z).apexMap.map (-1 + 1)).toFun ((g.apexMap.map (-1 + 1)).toFun c)) = c :=
    (ab_sub_eq_zero_iff ((L_prodObj Z).apex.deg (-1 + 1))).mp ht
  -- `a := g(c)` lives in `coprodAb`, hence vanishes for all `n ≥ N`
  let a := (g.apexMap.map (-1 + 1)).toFun c
  rcases a.2 with ⟨N, hN⟩
  have hcoord : (((basisStar N).proj N).map (-1 + 1)).toFun (a.1 N) = (c N).1 N :=
    congrArg (fun f : ((L_prodObj Z).apex.deg (-1 + 1)).carrier => (f N).1 N) heq_c
  have haN : a.1 N = ((basisStar N).apex.deg (-1 + 1)).zero := hN N (Nat.le_refl N)
  rw [haN, (((basisStar N).proj N).map (-1 + 1)).map_zero] at hcoord
  have hcN : (c N).1 N = (abCast (hleafDeg N).symm).toFun ((1 : Int) : intAb.carrier) := by
    dsimp only [c, coprodAbInj]
    rw [dif_pos rfl]
  rw [hcN] at hcoord
  have hcast := congrArg (abCast (hleafDeg N)).toFun hcoord
  rw [(abCast (hleafDeg N)).map_zero] at hcast
  have hcast2 : (0 : Int) = (1 : Int) :=
    hcast.trans (abCast_inv (hleafDeg N) (hleafDeg N).symm ((1 : Int) : intAb.carrier))
  omega

private theorem part3 :
    ∃ (C₂ : TriCat.{1}) (D₂ : FullRepleteSubcat C₂),
      (∃ h : C₂.Obj = StarCpx, ∀ X Y : StarCpx,
        C₂.Hom (h.symm ▸ X) (h.symm ▸ Y) = KStarHom X Y) ∧
      HasCoprods C₂.toPreCat Nat ∧
      HasProds C₂.toPreCat Nat ∧
      IsExactReflective C₂ D₂ ∧
      IsColocalizing C₂ D₂ Nat ∧
      ¬ IsLocalizing C₂ D₂ Nat ∧
      IsLocalizing C₂ (LeftOrthogonal C₂ D₂) Nat := by
  have hb := part1b KStar D_prod L_prodReflection Nat D_prod_isTriSubcat
  exact ⟨KStar, D_prod, ⟨rfl, fun _ _ => rfl⟩, KStar_hasCoprods, KStar_hasProds,
    ⟨D_prod_isTriSubcat, ⟨L_prodReflection⟩⟩, hb.1, D_prod_not_localizing, hb.2.2⟩

end OMA.P_mo_112433

theorem OMA.solution : type_of% @OMA.S_mo_112433.main :=
  ⟨OMA.P_mo_112433.part1a, OMA.P_mo_112433.part1b, OMA.P_mo_112433.part1c,
   OMA.P_mo_112433.part2, OMA.P_mo_112433.part3⟩
