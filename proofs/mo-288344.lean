import OMAStatements.S_mo_288344

namespace OMA.S_mo_288344.Proof

open OMA.S_mo_288344

/-!
## Section 1: Basic Preadditive Category, Bifunctor, and Delta-Functor Lemmas
-/

private lemma add_zero (C : PreAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]

private lemma neg_add_cancel (C : PreAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero := by
  rw [C.add_comm, C.add_neg_cancel]

private lemma add_left_cancel (C : PreAddCat) {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) heq
  rw [← C.add_assoc, ← C.add_assoc, neg_add_cancel, C.zero_add, C.zero_add] at h1
  exact h1

private lemma add_right_cancel (C : PreAddCat) {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f h = C.add g h) : f = g := by
  apply add_left_cancel C (f := h)
  rw [C.add_comm h f, C.add_comm h g]
  exact heq

private lemma eq_neg_of_add_eq_zero (C : PreAddCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero) : g = C.neg f := by
  apply add_left_cancel C (f := f)
  rw [h, C.add_neg_cancel]

private lemma eq_of_add_neg_eq_zero (C : PreAddCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f (C.neg g) = C.zero) : f = g := by
  apply add_right_cancel C (h := C.neg g)
  rw [h, C.add_neg_cancel]

private lemma neg_neg (C : PreAddCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.neg (C.neg f) = f :=
  (eq_neg_of_add_eq_zero C (neg_add_cancel C f)).symm

private lemma comp_zero (C : PreAddCat) {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.zero (X := X) (Y := Y)) = C.zero := by
  apply add_left_cancel C (f := C.comp g C.zero)
  rw [← C.comp_add, C.zero_add, add_zero]

private lemma zero_comp (C : PreAddCat) {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zero (X := Y) (Y := Z)) f = C.zero := by
  apply add_left_cancel C (f := C.comp C.zero f)
  rw [← C.add_comp, C.zero_add, add_zero]

private lemma comp_neg (C : PreAddCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply eq_neg_of_add_eq_zero C
  rw [← C.comp_add, C.add_neg_cancel, comp_zero]

private lemma neg_comp (C : PreAddCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply eq_neg_of_add_eq_zero C
  rw [← C.add_comp, C.add_neg_cancel, zero_comp]

private lemma isMono_cancel (C : PreAddCat) {X Y T : C.Obj} {f : C.Hom X Y}
    (hf : IsMono C f) {u1 u2 : C.Hom T X} (heq : C.comp f u1 = C.comp f u2) : u1 = u2 := by
  apply eq_of_add_neg_eq_zero C
  apply hf
  rw [C.comp_add, comp_neg, heq, C.add_neg_cancel]

private lemma isMono_comp (C : PreAddCat) {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsMono C g) (hf : IsMono C f) : IsMono C (C.comp g f) := by
  intro T u hu
  rw [C.comp_assoc] at hu
  exact hf u (hg (C.comp f u) hu)

private lemma isEpi_cancel (C : PreAddCat) {X Y T : C.Obj} {f : C.Hom X Y}
    (hf : IsEpi C f) {v1 v2 : C.Hom Y T} (heq : C.comp v1 f = C.comp v2 f) : v1 = v2 := by
  apply eq_of_add_neg_eq_zero C
  apply hf
  rw [C.add_comp, neg_comp, heq, C.add_neg_cancel]

private lemma isEpi_comp (C : PreAddCat) {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsEpi C g) (hf : IsEpi C f) : IsEpi C (C.comp g f) := by
  intro T v hv
  rw [← C.comp_assoc] at hv
  exact hg v (hf (C.comp v g) hv)

private lemma bifunctor_map_zero_left {C : PreAddCat} (t : RightExactBifunctor C)
    {A1 A2 B1 B2 : C.Obj} (g : C.Hom B1 B2) :
    t.map (C.zero (X := A1) (Y := A2)) g = C.zero := by
  apply add_left_cancel C (f := t.map C.zero g)
  rw [← t.map_add_left, C.zero_add, add_zero]

private lemma bifunctor_map_zero_right {C : PreAddCat} (t : RightExactBifunctor C)
    {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) :
    t.map f (C.zero (X := B1) (Y := B2)) = C.zero := by
  apply add_left_cancel C (f := t.map f C.zero)
  rw [← t.map_add_right, C.zero_add, add_zero]

private lemma bifunctor_map_neg_left {C : PreAddCat} (t : RightExactBifunctor C)
    {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g : C.Hom B1 B2) :
    t.map (C.neg f) g = C.neg (t.map f g) := by
  apply eq_neg_of_add_eq_zero C
  rw [← t.map_add_left, C.add_neg_cancel, bifunctor_map_zero_left]

private lemma bifunctor_map_neg_right {C : PreAddCat} (t : RightExactBifunctor C)
    {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g : C.Hom B1 B2) :
    t.map f (C.neg g) = C.neg (t.map f g) := by
  apply eq_neg_of_add_eq_zero C
  rw [← t.map_add_right, C.add_neg_cancel, bifunctor_map_zero_right]

private lemma delta_map_zero {A : AbelianCat} {B : PreAddCat} (H : DeltaFunctor A B)
    (n : Nat) {X Y : A.Obj} :
    H.map n (A.zero (X := X) (Y := Y)) = B.zero := by
  apply add_left_cancel B (f := H.map n A.zero)
  rw [← H.map_add, A.zero_add, add_zero]

private lemma delta_map_neg {A : AbelianCat} {B : PreAddCat} (H : DeltaFunctor A B)
    (n : Nat) {X Y : A.Obj} (f : A.Hom X Y) :
    H.map n (A.neg f) = B.neg (H.map n f) := by
  apply eq_neg_of_add_eq_zero B
  rw [← H.map_add, A.add_neg_cancel, delta_map_zero]

private lemma eqRecHom_comp (B : PreAddCat) {X Y Z1 Z2 : B.Obj} (h : Z1 = Z2)
    (g : B.Hom Y Z1) (f : B.Hom X Y) :
    eqRecHom B h (B.comp g f) = B.comp (eqRecHom B h g) f := by
  cases h; rfl


private lemma eqRecHom_inj (B : PreAddCat) {X Y1 Y2 : B.Obj} (h : Y1 = Y2)
    {f g : B.Hom X Y1} (heq : eqRecHom B h f = eqRecHom B h g) : f = g := by
  cases h; exact heq

private lemma eqRecHom_symm_cancel (B : PreAddCat) {X Y1 Y2 : B.Obj} (h : Y1 = Y2)
    (f : B.Hom X Y2) :
    eqRecHom B h (eqRecHom B h.symm f) = f := by
  cases h; rfl

private lemma eqRecHom_zero (B : PreAddCat) {X Y1 Y2 : B.Obj} (h : Y1 = Y2) :
    eqRecHom B h (B.zero (X := X) (Y := Y1)) = B.zero := by
  cases h; rfl

private lemma signPow_comp_right (B : PreAddCat) {X Y Z : B.Obj}
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    ∀ p : Nat, B.comp (signPow B p g) f = signPow B p (B.comp g f)
  | 0 => rfl
  | p + 1 => by
    simp only [signPow]
    rw [neg_comp, signPow_comp_right B g f p]

private lemma signPow_comp_left (B : PreAddCat) {X Y Z : B.Obj}
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    ∀ p : Nat, B.comp g (signPow B p f) = signPow B p (B.comp g f)
  | 0 => rfl
  | p + 1 => by
    simp only [signPow]
    rw [comp_neg, signPow_comp_left B g f p]

private def biprodLift (A : AbelianCat) {T X Y : A.Obj}
    (f : A.Hom T X) (g : A.Hom T Y) : A.Hom T (A.biprod X Y) :=
  A.add (A.comp A.inl f) (A.comp A.inr g)

private lemma fst_biprodLift (A : AbelianCat) {T X Y : A.Obj}
    (f : A.Hom T X) (g : A.Hom T Y) :
    A.comp A.fst (biprodLift A f g) = f := by
  unfold biprodLift
  rw [A.comp_add, ← A.comp_assoc, ← A.comp_assoc, A.fst_inl, A.fst_inr,
    A.id_comp, zero_comp A.toPreAddCat, add_zero A.toPreAddCat]

private lemma snd_biprodLift (A : AbelianCat) {T X Y : A.Obj}
    (f : A.Hom T X) (g : A.Hom T Y) :
    A.comp A.snd (biprodLift A f g) = g := by
  unfold biprodLift
  rw [A.comp_add, ← A.comp_assoc, ← A.comp_assoc, A.snd_inl, A.snd_inr,
    A.id_comp, zero_comp A.toPreAddCat, A.zero_add]

private lemma biprodLift_comp (A : AbelianCat) {S T X Y : A.Obj}
    (f : A.Hom T X) (g : A.Hom T Y) (h : A.Hom S T) :
    A.comp (biprodLift A f g) h = biprodLift A (A.comp f h) (A.comp g h) := by
  unfold biprodLift
  rw [A.add_comp, A.comp_assoc, A.comp_assoc]

private lemma biprodLift_eta (A : AbelianCat) {T X Y : A.Obj}
    (u : A.Hom T (A.biprod X Y)) :
    biprodLift A (A.comp A.fst u) (A.comp A.snd u) = u := by
  unfold biprodLift
  rw [← A.comp_assoc, ← A.comp_assoc, ← A.add_comp, A.inl_fst_add_inr_snd, A.id_comp]

private def biprodDesc (A : AbelianCat) {X Y T : A.Obj}
    (f : A.Hom X T) (g : A.Hom Y T) : A.Hom (A.biprod X Y) T :=
  A.add (A.comp f A.fst) (A.comp g A.snd)

private lemma biprodDesc_inl (A : AbelianCat) {X Y T : A.Obj}
    (f : A.Hom X T) (g : A.Hom Y T) :
    A.comp (biprodDesc A f g) A.inl = f := by
  unfold biprodDesc
  rw [A.add_comp, A.comp_assoc, A.comp_assoc, A.fst_inl, A.snd_inl,
    A.comp_id, comp_zero A.toPreAddCat, add_zero A.toPreAddCat]

private lemma biprodDesc_inr (A : AbelianCat) {X Y T : A.Obj}
    (f : A.Hom X T) (g : A.Hom Y T) :
    A.comp (biprodDesc A f g) A.inr = g := by
  unfold biprodDesc
  rw [A.add_comp, A.comp_assoc, A.comp_assoc, A.fst_inr, A.snd_inr,
    A.comp_id, comp_zero A.toPreAddCat, A.zero_add]

private lemma biprodDesc_eta (A : AbelianCat) {X Y T : A.Obj}
    (v : A.Hom (A.biprod X Y) T) :
    biprodDesc A (A.comp v A.inl) (A.comp v A.inr) = v := by
  unfold biprodDesc
  rw [A.comp_assoc, A.comp_assoc, ← A.comp_add, A.inl_fst_add_inr_snd, A.comp_id]

private lemma biprodDesc_ext (A : AbelianCat) {X Y T : A.Obj}
    {u v : A.Hom (A.biprod X Y) T}
    (h1 : A.comp u A.inl = A.comp v A.inl) (h2 : A.comp u A.inr = A.comp v A.inr) : u = v := by
  rw [← biprodDesc_eta A u, ← biprodDesc_eta A v, h1, h2]

private lemma biprodDesc_biprodLift (A : AbelianCat) {S X Y T : A.Obj}
    (f1 : A.Hom X T) (f2 : A.Hom Y T) (g1 : A.Hom S X) (g2 : A.Hom S Y) :
    A.comp (biprodDesc A f1 f2) (biprodLift A g1 g2) =
      A.add (A.comp f1 g1) (A.comp f2 g2) := by
  unfold biprodLift
  rw [A.comp_add, ← A.comp_assoc, ← A.comp_assoc, biprodDesc_inl, biprodDesc_inr]

/-!
## Section 2: Pushout of Monomorphisms and Pullback of Epimorphisms
-/

private lemma biprodLift_isMono_of_left (A : AbelianCat) {T X Y : A.Obj}
    {f : A.Hom T X} (hf : IsMono A.toPreAddCat f) (g : A.Hom T Y) :
    IsMono A.toPreAddCat (biprodLift A f g) := by
  intro S u hu
  have h1 := congrArg (A.comp A.fst) hu
  rw [← A.comp_assoc, fst_biprodLift, comp_zero A.toPreAddCat] at h1
  exact hf u h1

private lemma biprodDesc_isEpi_of_right (A : AbelianCat) {X Y T : A.Obj}
    (f : A.Hom X T) {g : A.Hom Y T} (hg : IsEpi A.toPreAddCat g) :
    IsEpi A.toPreAddCat (biprodDesc A f g) := by
  intro S v hv
  have h1 := congrArg (fun m => A.comp m A.inr) hv
  rw [A.comp_assoc, biprodDesc_inr, zero_comp A.toPreAddCat] at h1
  exact hg v h1

private lemma pushout_comm (A : AbelianCat) {Z X Y : A.Obj}
    (i1 : A.Hom Z X) (i2 : A.Hom Z Y) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    A.comp (A.comp c A.inl) i1 = A.comp (A.comp c A.inr) i2 := by
  intro c
  have hc : A.comp c (A.add (A.comp A.inl i1) (A.comp A.inr (A.neg i2))) = A.zero :=
    (A.coker_isCokernel _).1
  rw [A.comp_add, comp_neg A.toPreAddCat, comp_neg A.toPreAddCat,
    ← A.comp_assoc, ← A.comp_assoc] at hc
  exact eq_of_add_neg_eq_zero A.toPreAddCat hc

private lemma pushout_inr_isMono (A : AbelianCat) {Z X Y : A.Obj}
    {i1 : A.Hom Z X} (hi1 : IsMono A.toPreAddCat i1) (i2 : A.Hom Z Y) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    IsMono A.toPreAddCat (A.comp c A.inr) := by
  intro c T u hu
  have hmono : IsMono A.toPreAddCat (biprodLift A i1 (A.neg i2)) :=
    biprodLift_isMono_of_left A hi1 (A.neg i2)
  have hker := A.mono_isKernel_of_coker hmono (A.coker_isCokernel _)
  have hzero : A.comp c (A.comp A.inr u) = A.zero := by
    rw [← A.comp_assoc]; exact hu
  obtain ⟨w, hw⟩ := hker.2.2 (A.comp A.inr u) hzero
  have hfst := congrArg (A.comp A.fst) hw
  rw [← A.comp_assoc, fst_biprodLift, ← A.comp_assoc, A.fst_inr,
    zero_comp A.toPreAddCat] at hfst
  have hw0 : w = A.zero := hi1 w hfst
  have hsnd := congrArg (A.comp A.snd) hw
  rw [← A.comp_assoc, snd_biprodLift, ← A.comp_assoc, A.snd_inr,
    A.id_comp, hw0, comp_zero A.toPreAddCat] at hsnd
  exact hsnd.symm

private lemma pushout_inl_isMono (A : AbelianCat) {Z X Y : A.Obj}
    {i1 : A.Hom Z X} (hi1 : IsMono A.toPreAddCat i1)
    {i2 : A.Hom Z Y} (hi2 : IsMono A.toPreAddCat i2) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    IsMono A.toPreAddCat (A.comp c A.inl) := by
  intro c T u hu
  have hmono : IsMono A.toPreAddCat (biprodLift A i1 (A.neg i2)) :=
    biprodLift_isMono_of_left A hi1 (A.neg i2)
  have hker := A.mono_isKernel_of_coker hmono (A.coker_isCokernel _)
  have hzero : A.comp c (A.comp A.inl u) = A.zero := by
    rw [← A.comp_assoc]; exact hu
  obtain ⟨w, hw⟩ := hker.2.2 (A.comp A.inl u) hzero
  have hsnd := congrArg (A.comp A.snd) hw
  rw [← A.comp_assoc, snd_biprodLift, ← A.comp_assoc, A.snd_inl,
    zero_comp A.toPreAddCat, neg_comp A.toPreAddCat] at hsnd
  have hi2w : A.comp i2 w = A.zero := by
    have hneg := congrArg A.neg hsnd
    rw [neg_neg A.toPreAddCat] at hneg
    have hz : A.neg (A.zero (X := T) (Y := Y)) = A.zero :=
      (eq_neg_of_add_eq_zero A.toPreAddCat (A.zero_add A.zero)).symm
    rw [hz] at hneg
    exact hneg
  have hw0 : w = A.zero := hi2 w hi2w
  have hfst := congrArg (A.comp A.fst) hw
  rw [← A.comp_assoc, fst_biprodLift, ← A.comp_assoc, A.fst_inl,
    A.id_comp, hw0, comp_zero A.toPreAddCat] at hfst
  exact hfst.symm

private lemma tensor_right_pushout_inr_isMono (A : AbelianCat)
    (tA : RightExactBifunctor A.toPreAddCat) {Z X Y W : A.Obj}
    {i1 : A.Hom Z X} (hi1 : IsMono A.toPreAddCat (tA.map i1 (A.id W))) (i2 : A.Hom Z Y) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    IsMono A.toPreAddCat (tA.map (A.comp c A.inr) (A.id W)) := by
  intro c T u hu
  let l := biprodLift A i1 (A.neg i2)
  have hfst_l : A.comp (tA.map A.fst (A.id W)) (tA.map l (A.id W)) = tA.map i1 (A.id W) := by
    rw [← tA.map_comp, A.id_comp, fst_biprodLift]
  have hsnd_l : A.comp (tA.map A.snd (A.id W)) (tA.map l (A.id W)) =
      A.neg (tA.map i2 (A.id W)) := by
    rw [← tA.map_comp, A.id_comp, snd_biprodLift, bifunctor_map_neg_left]
  have hmono_l : IsMono A.toPreAddCat (tA.map l (A.id W)) := by
    intro S v hv
    have h1 := congrArg (A.comp (tA.map A.fst (A.id W))) hv
    rw [← A.comp_assoc, hfst_l, comp_zero A.toPreAddCat] at h1
    exact hi1 v h1
  have hcoker : IsCokernel A.toPreAddCat (tA.map l (A.id W)) (tA.map c (A.id W)) :=
    tA.rightExact_left (A.coker_isCokernel l)
  have hker := A.mono_isKernel_of_coker hmono_l hcoker
  have hzero : A.comp (tA.map c (A.id W)) (A.comp (tA.map A.inr (A.id W)) u) = A.zero := by
    rw [← A.comp_assoc, ← tA.map_comp, A.id_comp]; exact hu
  obtain ⟨w, hw⟩ := hker.2.2 (A.comp (tA.map A.inr (A.id W)) u) hzero
  have hfst := congrArg (A.comp (tA.map A.fst (A.id W))) hw
  rw [← A.comp_assoc, hfst_l, ← A.comp_assoc, ← tA.map_comp, A.fst_inr,
    bifunctor_map_zero_left, zero_comp A.toPreAddCat] at hfst
  have hw0 : w = A.zero := hi1 w hfst
  have hsnd := congrArg (A.comp (tA.map A.snd (A.id W))) hw
  rw [← A.comp_assoc, hsnd_l, ← A.comp_assoc, ← tA.map_comp, A.snd_inr,
    A.id_comp, tA.map_id, A.id_comp, hw0, comp_zero A.toPreAddCat] at hsnd
  exact hsnd.symm

private lemma tensor_right_pushout_inl_isMono (A : AbelianCat)
    (tA : RightExactBifunctor A.toPreAddCat) {Z X Y W : A.Obj}
    {i1 : A.Hom Z X} (hi1 : IsMono A.toPreAddCat (tA.map i1 (A.id W)))
    {i2 : A.Hom Z Y} (hi2 : IsMono A.toPreAddCat (tA.map i2 (A.id W))) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    IsMono A.toPreAddCat (tA.map (A.comp c A.inl) (A.id W)) := by
  intro c T u hu
  let l := biprodLift A i1 (A.neg i2)
  have hfst_l : A.comp (tA.map A.fst (A.id W)) (tA.map l (A.id W)) = tA.map i1 (A.id W) := by
    rw [← tA.map_comp, A.id_comp, fst_biprodLift]
  have hsnd_l : A.comp (tA.map A.snd (A.id W)) (tA.map l (A.id W)) =
      A.neg (tA.map i2 (A.id W)) := by
    rw [← tA.map_comp, A.id_comp, snd_biprodLift, bifunctor_map_neg_left]
  have hmono_l : IsMono A.toPreAddCat (tA.map l (A.id W)) := by
    intro S v hv
    have h1 := congrArg (A.comp (tA.map A.fst (A.id W))) hv
    rw [← A.comp_assoc, hfst_l, comp_zero A.toPreAddCat] at h1
    exact hi1 v h1
  have hcoker : IsCokernel A.toPreAddCat (tA.map l (A.id W)) (tA.map c (A.id W)) :=
    tA.rightExact_left (A.coker_isCokernel l)
  have hker := A.mono_isKernel_of_coker hmono_l hcoker
  have hzero : A.comp (tA.map c (A.id W)) (A.comp (tA.map A.inl (A.id W)) u) = A.zero := by
    rw [← A.comp_assoc, ← tA.map_comp, A.id_comp]; exact hu
  obtain ⟨w, hw⟩ := hker.2.2 (A.comp (tA.map A.inl (A.id W)) u) hzero
  have hsnd := congrArg (A.comp (tA.map A.snd (A.id W))) hw
  rw [← A.comp_assoc, hsnd_l, ← A.comp_assoc, ← tA.map_comp, A.snd_inl,
    bifunctor_map_zero_left, zero_comp A.toPreAddCat, neg_comp A.toPreAddCat] at hsnd
  have hi2w : A.comp (tA.map i2 (A.id W)) w = A.zero := by
    have hneg := congrArg A.neg hsnd
    rw [neg_neg A.toPreAddCat] at hneg
    have hz : A.neg (A.zero (X := T) (Y := tA.obj Y W)) = A.zero :=
      (eq_neg_of_add_eq_zero A.toPreAddCat (A.zero_add A.zero)).symm
    rw [hz] at hneg
    exact hneg
  have hw0 : w = A.zero := hi2 w hi2w
  have hfst := congrArg (A.comp (tA.map A.fst (A.id W))) hw
  rw [← A.comp_assoc, hfst_l, ← A.comp_assoc, ← tA.map_comp, A.fst_inl,
    A.id_comp, tA.map_id, A.id_comp, hw0, comp_zero A.toPreAddCat] at hfst
  exact hfst.symm

private lemma tensor_left_pushout_inr_isMono (A : AbelianCat)
    (tA : RightExactBifunctor A.toPreAddCat) {W Z X Y : A.Obj}
    {i1 : A.Hom Z X} (hi1 : IsMono A.toPreAddCat (tA.map (A.id W) i1)) (i2 : A.Hom Z Y) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    IsMono A.toPreAddCat (tA.map (A.id W) (A.comp c A.inr)) := by
  intro c T u hu
  let l := biprodLift A i1 (A.neg i2)
  have hfst_l : A.comp (tA.map (A.id W) A.fst) (tA.map (A.id W) l) = tA.map (A.id W) i1 := by
    rw [← tA.map_comp, A.id_comp, fst_biprodLift]
  have hsnd_l : A.comp (tA.map (A.id W) A.snd) (tA.map (A.id W) l) =
      A.neg (tA.map (A.id W) i2) := by
    rw [← tA.map_comp, A.id_comp, snd_biprodLift, bifunctor_map_neg_right]
  have hmono_l : IsMono A.toPreAddCat (tA.map (A.id W) l) := by
    intro S v hv
    have h1 := congrArg (A.comp (tA.map (A.id W) A.fst)) hv
    rw [← A.comp_assoc, hfst_l, comp_zero A.toPreAddCat] at h1
    exact hi1 v h1
  have hcoker : IsCokernel A.toPreAddCat (tA.map (A.id W) l) (tA.map (A.id W) c) :=
    tA.rightExact_right (A.coker_isCokernel l)
  have hker := A.mono_isKernel_of_coker hmono_l hcoker
  have hzero : A.comp (tA.map (A.id W) c) (A.comp (tA.map (A.id W) A.inr) u) = A.zero := by
    rw [← A.comp_assoc, ← tA.map_comp, A.id_comp]; exact hu
  obtain ⟨w, hw⟩ := hker.2.2 (A.comp (tA.map (A.id W) A.inr) u) hzero
  have hfst := congrArg (A.comp (tA.map (A.id W) A.fst)) hw
  rw [← A.comp_assoc, hfst_l, ← A.comp_assoc, ← tA.map_comp, A.fst_inr,
    bifunctor_map_zero_right, zero_comp A.toPreAddCat] at hfst
  have hw0 : w = A.zero := hi1 w hfst
  have hsnd := congrArg (A.comp (tA.map (A.id W) A.snd)) hw
  rw [← A.comp_assoc, hsnd_l, ← A.comp_assoc, ← tA.map_comp, A.snd_inr,
    A.id_comp, tA.map_id, A.id_comp, hw0, comp_zero A.toPreAddCat] at hsnd
  exact hsnd.symm

private lemma tensor_left_pushout_inl_isMono (A : AbelianCat)
    (tA : RightExactBifunctor A.toPreAddCat) {W Z X Y : A.Obj}
    {i1 : A.Hom Z X} (hi1 : IsMono A.toPreAddCat (tA.map (A.id W) i1))
    {i2 : A.Hom Z Y} (hi2 : IsMono A.toPreAddCat (tA.map (A.id W) i2)) :
    let c := A.cokerHom (biprodLift A i1 (A.neg i2))
    IsMono A.toPreAddCat (tA.map (A.id W) (A.comp c A.inl)) := by
  intro c T u hu
  let l := biprodLift A i1 (A.neg i2)
  have hfst_l : A.comp (tA.map (A.id W) A.fst) (tA.map (A.id W) l) = tA.map (A.id W) i1 := by
    rw [← tA.map_comp, A.id_comp, fst_biprodLift]
  have hsnd_l : A.comp (tA.map (A.id W) A.snd) (tA.map (A.id W) l) =
      A.neg (tA.map (A.id W) i2) := by
    rw [← tA.map_comp, A.id_comp, snd_biprodLift, bifunctor_map_neg_right]
  have hmono_l : IsMono A.toPreAddCat (tA.map (A.id W) l) := by
    intro S v hv
    have h1 := congrArg (A.comp (tA.map (A.id W) A.fst)) hv
    rw [← A.comp_assoc, hfst_l, comp_zero A.toPreAddCat] at h1
    exact hi1 v h1
  have hcoker : IsCokernel A.toPreAddCat (tA.map (A.id W) l) (tA.map (A.id W) c) :=
    tA.rightExact_right (A.coker_isCokernel l)
  have hker := A.mono_isKernel_of_coker hmono_l hcoker
  have hzero : A.comp (tA.map (A.id W) c) (A.comp (tA.map (A.id W) A.inl) u) = A.zero := by
    rw [← A.comp_assoc, ← tA.map_comp, A.id_comp]; exact hu
  obtain ⟨w, hw⟩ := hker.2.2 (A.comp (tA.map (A.id W) A.inl) u) hzero
  have hsnd := congrArg (A.comp (tA.map (A.id W) A.snd)) hw
  rw [← A.comp_assoc, hsnd_l, ← A.comp_assoc, ← tA.map_comp, A.snd_inl,
    bifunctor_map_zero_right, zero_comp A.toPreAddCat, neg_comp A.toPreAddCat] at hsnd
  have hi2w : A.comp (tA.map (A.id W) i2) w = A.zero := by
    have hneg := congrArg A.neg hsnd
    rw [neg_neg A.toPreAddCat] at hneg
    have hz : A.neg (A.zero (X := T) (Y := tA.obj W Y)) = A.zero :=
      (eq_neg_of_add_eq_zero A.toPreAddCat (A.zero_add A.zero)).symm
    rw [hz] at hneg
    exact hneg
  have hw0 : w = A.zero := hi2 w hi2w
  have hfst := congrArg (A.comp (tA.map (A.id W) A.fst)) hw
  rw [← A.comp_assoc, hfst_l, ← A.comp_assoc, ← tA.map_comp, A.fst_inl,
    A.id_comp, tA.map_id, A.id_comp, hw0, comp_zero A.toPreAddCat] at hfst
  exact hfst.symm

private lemma pullback_epi_exists (A : AbelianCat) {T Y Z : A.Obj}
    (h : A.Hom T Z) {v : A.Hom Y Z} (hv : IsEpi A.toPreAddCat v) :
    ∃ (P : A.Obj) (piT : A.Hom P T) (piY : A.Hom P Y),
      IsEpi A.toPreAddCat piT ∧ A.comp h piT = A.comp v piY := by
  let d := biprodDesc A h (A.neg v)
  let k := A.kerHom d
  refine ⟨A.kerObj d, A.comp A.fst k, A.comp A.snd k, ?_, ?_⟩
  · intro S w hw
    have hepi : IsEpi A.toPreAddCat d := by
      apply biprodDesc_isEpi_of_right A h
      intro R q hq
      rw [comp_neg A.toPreAddCat] at hq
      have hq' : A.comp q v = A.zero := by
        have hn := congrArg A.neg hq
        rw [neg_neg A.toPreAddCat] at hn
        have hz : A.neg (A.zero (X := Y) (Y := R)) = A.zero :=
          (eq_neg_of_add_eq_zero A.toPreAddCat (A.zero_add A.zero)).symm
        rw [hz] at hn
        exact hn
      exact hv q hq'
    have hcoker := A.epi_isCokernel_of_ker hepi (A.ker_isKernel d)
    have hzero : A.comp (A.comp w A.fst) k = A.zero := by
      rw [A.comp_assoc]; exact hw
    obtain ⟨r, hr⟩ := hcoker.2.2 (A.comp w A.fst) hzero
    have hinr := congrArg (fun m => A.comp m A.inr) hr
    rw [A.comp_assoc, biprodDesc_inr, A.comp_assoc, A.fst_inr,
      comp_zero A.toPreAddCat, comp_neg A.toPreAddCat] at hinr
    have hrv : A.comp r v = A.zero := by
      have hn := congrArg A.neg hinr
      rw [neg_neg A.toPreAddCat] at hn
      have hz : A.neg (A.zero (X := Y) (Y := S)) = A.zero :=
        (eq_neg_of_add_eq_zero A.toPreAddCat (A.zero_add A.zero)).symm
      rw [hz] at hn
      exact hn
    have hr0 : r = A.zero := hv r hrv
    have hinl := congrArg (fun m => A.comp m A.inl) hr
    rw [A.comp_assoc, biprodDesc_inl, A.comp_assoc, A.fst_inl,
      A.comp_id, hr0, zero_comp A.toPreAddCat] at hinl
    exact hinl.symm
  · have hk : A.comp (A.add (A.comp h A.fst) (A.comp (A.neg v) A.snd)) k = A.zero :=
      (A.ker_isKernel d).1
    rw [A.add_comp, A.comp_assoc, A.comp_assoc, neg_comp A.toPreAddCat] at hk
    exact eq_of_add_neg_eq_zero A.toPreAddCat hk

/-!
## Section 3: The 3x3 Lemma and 3x3 Anticommutativity for Any Delta-Functor
-/

private lemma three_by_three_bottom_mono (A : AbelianCat)
    {A11 A12 A13 A21 A22 A23 A31 A32 : A.Obj}
    (row1 : SES A.toPreAddCat A11 A12 A13)
    (row2 : SES A.toPreAddCat A21 A22 A23)
    (col1 : SES A.toPreAddCat A11 A21 A31)
    (col2 : SES A.toPreAddCat A12 A22 A32)
    (u3 : A.Hom A13 A23) (hu3 : IsMono A.toPreAddCat u3)
    (f3 : A.Hom A31 A32)
    (hsq1 : A.comp col2.i row1.i = A.comp row2.i col1.i)
    (hsq2 : A.comp u3 row1.p = A.comp row2.p col2.i)
    (hsq3 : A.comp f3 col1.p = A.comp col2.p row2.i) :
    IsMono A.toPreAddCat f3 := by
  intro T h hh
  obtain ⟨P, piT, pi1, hpiT_epi, hpb⟩ := pullback_epi_exists A h col1.coker_p.2.1
  have hv2 : A.comp col2.p (A.comp row2.i pi1) = A.zero := by
    rw [← A.comp_assoc, ← hsq3, A.comp_assoc, ← hpb, ← A.comp_assoc, hh, zero_comp A.toPreAddCat]
  obtain ⟨a, ha⟩ := col2.ker_i.2.2 (A.comp row2.i pi1) hv2
  have hg1 : A.comp row1.p a = A.zero := by
    apply hu3
    rw [← A.comp_assoc, hsq2, A.comp_assoc, ha, ← A.comp_assoc, row2.ker_i.1,
      zero_comp A.toPreAddCat]
  obtain ⟨b, hb⟩ := row1.ker_i.2.2 a hg1
  have hpi1 : A.comp col1.i b = pi1 := by
    apply isMono_cancel A.toPreAddCat row2.ker_i.2.1
    rw [← A.comp_assoc, ← hsq1, A.comp_assoc, hb, ha]
  apply hpiT_epi
  rw [hpb, ← hpi1, ← A.comp_assoc, col1.ker_i.1, zero_comp A.toPreAddCat]

private lemma three_by_three_anticomm (A : AbelianCat) (B : PreAddCat)
    (H : DeltaFunctor A B) (n : Nat)
    {A11 A12 A13 A21 A22 A23 A31 A32 A33 : A.Obj}
    (row1 : SES A.toPreAddCat A11 A12 A13)
    (row2 : SES A.toPreAddCat A21 A22 A23)
    (row3 : SES A.toPreAddCat A31 A32 A33)
    (col1 : SES A.toPreAddCat A11 A21 A31)
    (col2 : SES A.toPreAddCat A12 A22 A32)
    (col3 : SES A.toPreAddCat A13 A23 A33)
    (h11 : A.comp col2.i row1.i = A.comp row2.i col1.i)
    (h12 : A.comp col3.i row1.p = A.comp row2.p col2.i)
    (h21 : A.comp row3.i col1.p = A.comp col2.p row2.i)
    (h22 : A.comp row3.p col2.p = A.comp col3.p row2.p) :
    B.comp (H.delta (n + 1) col1) (H.delta n row3) =
      B.neg (B.comp (H.delta (n + 1) row1) (H.delta n col3)) := by
  let diag : A.Hom A22 A33 := A.comp row3.p col2.p
  have hdiag_epi : IsEpi A.toPreAddCat diag :=
    isEpi_comp A.toPreAddCat row3.coker_p.2.1 col2.coker_p.2.1
  let D := A.kerObj diag
  let d : A.Hom D A22 := A.kerHom diag
  have hd_ker : IsKernel A.toPreAddCat diag d := A.ker_isKernel diag
  have hd_coker : IsCokernel A.toPreAddCat d diag := A.epi_isCokernel_of_ker hdiag_epi hd_ker
  let S_D : SES A.toPreAddCat D A22 A33 := ⟨d, diag, hd_ker, hd_coker⟩
  have hu2_diag : A.comp diag col2.i = A.zero := by
    unfold diag; rw [A.comp_assoc, col2.ker_i.1, comp_zero A.toPreAddCat]
  obtain ⟨j1, hj1⟩ := hd_ker.2.2 col2.i hu2_diag
  have hf2_diag : A.comp diag row2.i = A.zero := by
    unfold diag; rw [h22, A.comp_assoc, row2.ker_i.1, comp_zero A.toPreAddCat]
  obtain ⟨j2, hj2⟩ := hd_ker.2.2 row2.i hf2_diag
  have hr1_eq : A.comp row3.p (A.comp col2.p d) = A.zero := by
    rw [← A.comp_assoc]; exact hd_ker.1
  obtain ⟨r1, hr1⟩ := row3.ker_i.2.2 (A.comp col2.p d) hr1_eq
  have hr2_eq : A.comp col3.p (A.comp row2.p d) = A.zero := by
    rw [← A.comp_assoc, ← h22]; exact hd_ker.1
  obtain ⟨r2, hr2⟩ := col3.ker_i.2.2 (A.comp row2.p d) hr2_eq
  let inc : A.Hom A11 (A.biprod A12 A21) := biprodLift A row1.i (A.neg col1.i)
  let sumD : A.Hom (A.biprod A12 A21) D := biprodDesc A j1 j2
  have hcomp0 : A.comp sumD inc = A.zero := by
    apply isMono_cancel A.toPreAddCat hd_ker.2.1
    rw [comp_zero A.toPreAddCat]
    unfold sumD inc
    rw [biprodDesc_biprodLift, A.comp_add, ← A.comp_assoc, hj1,
      comp_neg A.toPreAddCat, comp_neg A.toPreAddCat,
      ← A.comp_assoc, hj2, h11, A.add_neg_cancel]
  have hinc_mono : IsMono A.toPreAddCat inc :=
    biprodLift_isMono_of_left A row1.ker_i.2.1 (A.neg col1.i)
  have hinc_ker : IsKernel A.toPreAddCat sumD inc := by
    refine ⟨hcomp0, hinc_mono, ?_⟩
    intro T u hu
    let x := A.comp A.fst u
    let y := A.comp A.snd u
    have hu_eta : biprodLift A x y = u := biprodLift_eta A u
    have hxy : A.add (A.comp col2.i x) (A.comp row2.i y) = A.zero := by
      have h1 := congrArg (A.comp d) hu
      rw [comp_zero A.toPreAddCat, ← hu_eta] at h1
      unfold sumD at h1
      rw [biprodDesc_biprodLift, A.comp_add, ← A.comp_assoc d j1 x, hj1,
        ← A.comp_assoc d j2 y, hj2] at h1
      exact h1
    have hg1x : A.comp row1.p x = A.zero := by
      apply col3.ker_i.2.1
      rw [← A.comp_assoc, h12, A.comp_assoc]
      have h2 := congrArg (A.comp row2.p) hxy
      rw [A.comp_add, ← A.comp_assoc row2.p row2.i y, row2.ker_i.1, zero_comp A.toPreAddCat,
        add_zero A.toPreAddCat, comp_zero A.toPreAddCat] at h2
      exact h2
    obtain ⟨w, hw⟩ := row1.ker_i.2.2 x hg1x
    have hy : y = A.neg (A.comp col1.i w) := by
      apply eq_neg_of_add_eq_zero A.toPreAddCat
      rw [A.add_comm]
      apply row2.ker_i.2.1
      rw [A.comp_add, ← A.comp_assoc row2.i col1.i w, ← h11, A.comp_assoc, hw, A.add_comm]
      exact hxy
    refine ⟨w, ?_⟩
    rw [← hu_eta]
    unfold inc
    rw [biprodLift_comp, hw, neg_comp A.toPreAddCat, ← hy]
  have hsumD_epi : IsEpi A.toPreAddCat sumD := by
    intro S q hq
    obtain ⟨P, piD, pi21, hpiD_epi, hpb⟩ := pullback_epi_exists A r1 col1.coker_p.2.1
    have hv2_eq : A.comp col2.p (A.add (A.comp d piD) (A.neg (A.comp row2.i pi21))) = A.zero := by
      rw [A.comp_add, comp_neg A.toPreAddCat, ← A.comp_assoc, ← hr1, A.comp_assoc, hpb,
        ← A.comp_assoc, ← A.comp_assoc, ← h21, A.comp_assoc, A.add_neg_cancel]
    obtain ⟨a, ha⟩ := col2.ker_i.2.2 _ hv2_eq
    have hpiD_eq : piD = A.comp sumD (biprodLift A a pi21) := by
      apply isMono_cancel A.toPreAddCat hd_ker.2.1
      unfold sumD
      rw [biprodDesc_biprodLift, A.comp_add, ← A.comp_assoc, hj1, ← A.comp_assoc, hj2, ha,
        A.add_assoc, neg_add_cancel A.toPreAddCat, add_zero A.toPreAddCat]
    apply hpiD_epi
    rw [hpiD_eq, ← A.comp_assoc, hq, zero_comp A.toPreAddCat]
  have hsumD_coker : IsCokernel A.toPreAddCat inc sumD :=
    A.epi_isCokernel_of_ker hsumD_epi hinc_ker
  let S_bip : SES A.toPreAddCat A11 (A.biprod A12 A21) D := ⟨inc, sumD, hinc_ker, hsumD_coker⟩
  let m1 : SESMor A.toPreAddCat S_D row3 :=
    ⟨r1, col2.p, A.id A33, hr1, by rw [A.id_comp]⟩
  let m2 : SESMor A.toPreAddCat S_D col3 :=
    ⟨r2, row2.p, A.id A33, hr2, by rw [A.id_comp]; exact h22.symm⟩
  let m3 : SESMor A.toPreAddCat S_bip col1 :=
    ⟨A.neg (A.id A11), A.snd, r1,
      by rw [comp_neg A.toPreAddCat, A.comp_id]; exact (snd_biprodLift A row1.i (A.neg col1.i)).symm,
      by
        apply biprodDesc_ext A
        · rw [A.comp_assoc, A.snd_inl, comp_zero A.toPreAddCat, A.comp_assoc, biprodDesc_inl]
          symm
          apply row3.ker_i.2.1
          rw [← A.comp_assoc, hr1, A.comp_assoc, hj1, col2.ker_i.1]
        · rw [A.comp_assoc, A.snd_inr, A.comp_id, A.comp_assoc, biprodDesc_inr]
          apply isMono_cancel A.toPreAddCat row3.ker_i.2.1
          rw [← A.comp_assoc, hr1, A.comp_assoc, hj2, ← h21]⟩
  let m4 : SESMor A.toPreAddCat S_bip row1 :=
    ⟨A.id A11, A.fst, r2,
      by rw [A.comp_id]; exact (fst_biprodLift A row1.i (A.neg col1.i)).symm,
      by
        apply biprodDesc_ext A
        · rw [A.comp_assoc, A.fst_inl, A.comp_id, A.comp_assoc, biprodDesc_inl]
          apply isMono_cancel A.toPreAddCat col3.ker_i.2.1
          rw [← A.comp_assoc, hr2, A.comp_assoc, hj1, ← h12]
        · rw [A.comp_assoc, A.fst_inr, comp_zero A.toPreAddCat, A.comp_assoc, biprodDesc_inr]
          symm
          apply col3.ker_i.2.1
          rw [← A.comp_assoc, hr2, A.comp_assoc, hj2, row2.ker_i.1]⟩
  have hm1 := H.delta_nat n m1
  simp only [m1, H.map_id, B.comp_id] at hm1
  have hm2 := H.delta_nat n m2
  simp only [m2, H.map_id, B.comp_id] at hm2
  have hm3 := H.delta_nat (n + 1) m3
  simp only [m3, delta_map_neg, H.map_id, neg_comp B, B.id_comp] at hm3
  have hm4 := H.delta_nat (n + 1) m4
  simp only [m4, H.map_id, B.id_comp] at hm4
  rw [hm1, ← B.comp_assoc, hm3, neg_comp B, hm2, ← B.comp_assoc, hm4]

/-!
## Section 4: Stage 1 — Degree `(0, q)` Cup Products
-/

private structure Phi0Layer (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (q : Nat) where
  val : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj q Y)) (H.obj q (tA.obj X Y))
  nat : ∀ {X1 X2 Y1 Y2 : A.Obj} (f : A.Hom X1 X2) (g : A.Hom Y1 Y2),
    B.comp (val X2 Y2) (tB.map (H.map 0 f) (H.map q g)) =
      B.comp (H.map q (tA.map f g)) (val X1 Y1)

private lemma phi0_factor_exists (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) {q : Nat} (L : Phi0Layer A B tA tB H q)
    (X : A.Obj) {Y E Q : A.Obj} (S : SES A.toPreAddCat Y E Q)
    (hE : B.id (H.obj (q + 1) E) = B.zero) (hXS : IsLeftTensorExact A tA X S) :
    ∃ u : B.Hom (tB.obj (H.obj 0 X) (H.obj (q + 1) Y)) (H.obj (q + 1) (tA.obj X Y)),
      B.comp u (tB.map (B.id (H.obj 0 X)) (H.delta q S)) =
        B.comp (H.delta q (tensorLeftSES A tA X S hXS)) (L.val X Q) := by
  have hcok : IsCokernel B (tB.map (B.id (H.obj 0 X)) (H.map q S.p))
      (tB.map (B.id (H.obj 0 X)) (H.delta q S)) :=
    tB.rightExact_right (H.delta_isCokernel_of_zero q S hE)
  have hcomp0 : B.comp (B.comp (H.delta q (tensorLeftSES A tA X S hXS)) (L.val X Q))
      (tB.map (B.id (H.obj 0 X)) (H.map q S.p)) = B.zero := by
    rw [B.comp_assoc, ← H.map_id 0 X, L.nat (A.id X) S.p, ← B.comp_assoc]
    have hd0 := H.delta_comp_map_p q (tensorLeftSES A tA X S hXS)
    change B.comp (B.comp (H.delta q (tensorLeftSES A tA X S hXS))
      (H.map q (tensorLeftSES A tA X S hXS).p)) (L.val X E) = B.zero
    rw [hd0, zero_comp B]
  obtain ⟨u, hu⟩ := hcok.2.2 _ hcomp0
  exact ⟨u, hu⟩

private noncomputable def phi0Step (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    {q : Nat} (L : Phi0Layer A B tA tB H q) :
    { L' : Phi0Layer A B tA tB H (q + 1) //
      ∀ (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'')
        (hXT : IsLeftTensorExact A tA X T),
        B.comp (L'.val X B') (tB.map (B.id (H.obj 0 X)) (H.delta q T)) =
          B.comp (H.delta q (tensorLeftSES A tA X T hXT)) (L.val X B'') } := by
  let effY (Y : A.Obj) := Classical.choose (hEff Y)
  let effQ (Y : A.Obj) := Classical.choose (Classical.choose_spec (hEff Y))
  let effS (Y : A.Obj) : SES A.toPreAddCat Y (effY Y) (effQ Y) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hEff Y)))
  have heffSpec (Y : A.Obj) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEff Y)))
  let val (X Y : A.Obj) :
      B.Hom (tB.obj (H.obj 0 X) (H.obj (q + 1) Y)) (H.obj (q + 1) (tA.obj X Y)) :=
    Classical.choose (phi0_factor_exists A B tA tB H L X (effS Y)
      ((heffSpec Y).1 q) ((heffSpec Y).2.1 X).2)
  have hval_eq (X Y : A.Obj) :
      B.comp (val X Y) (tB.map (B.id (H.obj 0 X)) (H.delta q (effS Y))) =
        B.comp (H.delta q (tensorLeftSES A tA X (effS Y) ((heffSpec Y).2.1 X).2))
          (L.val X (effQ Y)) :=
    Classical.choose_spec (phi0_factor_exists A B tA tB H L X (effS Y)
      ((heffSpec Y).1 q) ((heffSpec Y).2.1 X).2)
  have hdelta_right : ∀ (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'')
      (hXT : IsLeftTensorExact A tA X T),
      B.comp (val X B') (tB.map (B.id (H.obj 0 X)) (H.delta q T)) =
        B.comp (H.delta q (tensorLeftSES A tA X T hXT)) (L.val X B'') := by
    intro X B' B0 B'' T hXT
    let E1 := effY B'
    let Q1 := effQ B'
    let S1 := effS B'
    have hE1 := (heffSpec B').1
    have hS1_pure := (heffSpec B').2.1
    let c := A.cokerHom (biprodLift A T.i (A.neg S1.i))
    let P := A.cokerObj (biprodLift A T.i (A.neg S1.i))
    let v1 : A.Hom B0 P := A.comp c A.inl
    let v2 : A.Hom E1 P := A.comp c A.inr
    have hpo_comm : A.comp v1 T.i = A.comp v2 S1.i := pushout_comm A T.i S1.i
    let EP := effY P
    let SP := effS P
    have hEP := (heffSpec P).1
    have hSP_pure := (heffSpec P).2.1
    let k : A.Hom B' EP := A.comp SP.i (A.comp v1 T.i)
    have hk_mono : IsMono A.toPreAddCat k :=
      isMono_comp A.toPreAddCat SP.ker_i.2.1
        (isMono_comp A.toPreAddCat (pushout_inl_isMono A T.ker_i.2.1 S1.ker_i.2.1) T.ker_i.2.1)
    let qc := A.cokerHom k
    let Q' := A.cokerObj k
    let S' : SES A.toPreAddCat B' EP Q' :=
      ⟨k, qc, A.mono_isKernel_of_coker hk_mono (A.coker_isCokernel k), A.coker_isCokernel k⟩
    have hXS' : IsLeftTensorExact A tA X S' := by
      have hk_eq : tA.map (A.id X) S'.i =
          A.comp (tA.map (A.id X) SP.i) (A.comp (tA.map (A.id X) v1) (tA.map (A.id X) T.i)) := by
        rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.id_comp]
      change IsMono A.toPreAddCat (tA.map (A.id X) S'.i)
      rw [hk_eq]
      exact isMono_comp A.toPreAddCat (hSP_pure X).2
        (isMono_comp A.toPreAddCat
          (tensor_left_pushout_inl_isMono A tA hXT (hS1_pure X).2) hXT)
    have hT_zero : A.comp (A.comp qc (A.comp SP.i v1)) T.i = A.zero := by
      rw [A.comp_assoc, A.comp_assoc]; exact S'.ker_i.1
    obtain ⟨u1, hu1⟩ := T.coker_p.2.2 (A.comp qc (A.comp SP.i v1)) hT_zero
    let m1 : SESMor A.toPreAddCat T S' :=
      ⟨A.id B', A.comp SP.i v1, u1, by rw [A.comp_id, A.comp_assoc], hu1.symm⟩
    have hS1_zero : A.comp (A.comp qc (A.comp SP.i v2)) S1.i = A.zero := by
      rw [A.comp_assoc, A.comp_assoc, ← hpo_comm]; exact S'.ker_i.1
    obtain ⟨u2, hu2⟩ := S1.coker_p.2.2 (A.comp qc (A.comp SP.i v2)) hS1_zero
    let m2 : SESMor A.toPreAddCat S1 S' :=
      ⟨A.id B', A.comp SP.i v2, u2,
        by rw [A.comp_id, A.comp_assoc, ← hpo_comm], hu2.symm⟩
    let m1X : SESMor A.toPreAddCat (tensorLeftSES A tA X T hXT) (tensorLeftSES A tA X S' hXS') :=
      ⟨A.id (tA.obj X B'), tA.map (A.id X) m1.f, tA.map (A.id X) m1.f'',
        by
          change A.comp (tA.map (A.id X) S'.i) (A.id _) = A.comp (tA.map (A.id X) m1.f) (tA.map (A.id X) T.i)
          rw [A.comp_id, ← tA.map_comp, A.id_comp, ← m1.comm_left, A.comp_id],
        by
          change A.comp (tA.map (A.id X) S'.p) (tA.map (A.id X) m1.f) =
            A.comp (tA.map (A.id X) m1.f'') (tA.map (A.id X) T.p)
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, m1.comm_right]⟩
    let m2X : SESMor A.toPreAddCat (tensorLeftSES A tA X S1 (hS1_pure X).2)
        (tensorLeftSES A tA X S' hXS') :=
      ⟨A.id (tA.obj X B'), tA.map (A.id X) m2.f, tA.map (A.id X) m2.f'',
        by
          change A.comp (tA.map (A.id X) S'.i) (A.id _) = A.comp (tA.map (A.id X) m2.f) (tA.map (A.id X) S1.i)
          rw [A.comp_id, ← tA.map_comp, A.id_comp, ← m2.comm_left, A.comp_id],
        by
          change A.comp (tA.map (A.id X) S'.p) (tA.map (A.id X) m2.f) =
            A.comp (tA.map (A.id X) m2.f'') (tA.map (A.id X) S1.p)
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, m2.comm_right]⟩
    obtain ⟨w, hw⟩ := phi0_factor_exists A B tA tB H L X S' (hEP q) hXS'
    have hval_eq_w : val X B' = w := by
      have hcok1 : IsCokernel B (tB.map (B.id (H.obj 0 X)) (H.map q S1.p))
          (tB.map (B.id (H.obj 0 X)) (H.delta q S1)) :=
        tB.rightExact_right (H.delta_isCokernel_of_zero q S1 (hE1 q))
      apply isEpi_cancel B hcok1.2.1
      rw [hval_eq X B']
      have hnat2 := H.delta_nat q m2
      simp only [m2, H.map_id, B.id_comp] at hnat2
      have hnat2X := H.delta_nat q m2X
      simp only [m2X, H.map_id, B.id_comp] at hnat2X
      rw [← hnat2, ← B.id_comp (B.id (H.obj 0 X)), tB.map_comp, ← B.comp_assoc, hw,
        B.comp_assoc, ← H.map_id 0 X, L.nat (A.id X) u2, ← B.comp_assoc, hnat2X]
    have hnat1 := H.delta_nat q m1
    simp only [m1, H.map_id, B.id_comp] at hnat1
    have hnat1X := H.delta_nat q m1X
    simp only [m1X, H.map_id, B.id_comp] at hnat1X
    rw [hval_eq_w, ← hnat1, ← B.id_comp (B.id (H.obj 0 X)), tB.map_comp, ← B.comp_assoc, hw,
      B.comp_assoc, ← H.map_id 0 X, L.nat (A.id X) u1, ← B.comp_assoc, hnat1X]
  have hnat : ∀ {X1 X2 Y1 Y2 : A.Obj} (f : A.Hom X1 X2) (g : A.Hom Y1 Y2),
      B.comp (val X2 Y2) (tB.map (H.map 0 f) (H.map (q + 1) g)) =
        B.comp (H.map (q + 1) (tA.map f g)) (val X1 Y1) := by
    intro X1 X2 Y1 Y2 f g
    let S1 := effS Y1
    let S2 := effS Y2
    have hE1 := (heffSpec Y1).1
    have hS1_pure := (heffSpec Y1).2.1
    have hS2_pure := (heffSpec Y2).2.1
    let c := A.cokerHom (biprodLift A S1.i (A.neg (A.comp S2.i g)))
    let P := A.cokerObj (biprodLift A S1.i (A.neg (A.comp S2.i g)))
    let v1 : A.Hom (effY Y1) P := A.comp c A.inl
    let v2 : A.Hom (effY Y2) P := A.comp c A.inr
    have hpo_comm : A.comp v1 S1.i = A.comp v2 (A.comp S2.i g) :=
      pushout_comm A S1.i (A.comp S2.i g)
    let EP := effY P
    let SP := effS P
    have hSP_pure := (heffSpec P).2.1
    let k2 : A.Hom Y2 EP := A.comp SP.i (A.comp v2 S2.i)
    have hk2_mono : IsMono A.toPreAddCat k2 :=
      isMono_comp A.toPreAddCat SP.ker_i.2.1
        (isMono_comp A.toPreAddCat (pushout_inr_isMono A S1.ker_i.2.1 (A.comp S2.i g)) S2.ker_i.2.1)
    let qc2 := A.cokerHom k2
    let Q2' := A.cokerObj k2
    let S2' : SES A.toPreAddCat Y2 EP Q2' :=
      ⟨k2, qc2, A.mono_isKernel_of_coker hk2_mono (A.coker_isCokernel k2), A.coker_isCokernel k2⟩
    have hX2S2' : IsLeftTensorExact A tA X2 S2' := by
      have hk_eq : tA.map (A.id X2) S2'.i =
          A.comp (tA.map (A.id X2) SP.i) (A.comp (tA.map (A.id X2) v2) (tA.map (A.id X2) S2.i)) := by
        rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.id_comp]
      change IsMono A.toPreAddCat (tA.map (A.id X2) S2'.i)
      rw [hk_eq]
      exact isMono_comp A.toPreAddCat (hSP_pure X2).2
        (isMono_comp A.toPreAddCat
          (tensor_left_pushout_inr_isMono A tA (hS1_pure X2).2 (A.comp S2.i g))
          (hS2_pure X2).2)
    have hS1_zero : A.comp (A.comp qc2 (A.comp SP.i v1)) S1.i = A.zero := by
      rw [A.comp_assoc, A.comp_assoc, hpo_comm, ← A.comp_assoc v2 S2.i g,
        ← A.comp_assoc SP.i (A.comp v2 S2.i) g, ← A.comp_assoc qc2 _ g]
      have hk0 : A.comp qc2 (A.comp SP.i (A.comp v2 S2.i)) = A.zero := S2'.ker_i.1
      rw [hk0, zero_comp A.toPreAddCat]
    obtain ⟨gbar, hgbar⟩ := S1.coker_p.2.2 (A.comp qc2 (A.comp SP.i v1)) hS1_zero
    let mg : SESMor A.toPreAddCat S1 S2' :=
      ⟨g, A.comp SP.i v1, gbar,
        by
          change A.comp (A.comp SP.i (A.comp v2 S2.i)) g = A.comp (A.comp SP.i v1) S1.i
          rw [A.comp_assoc SP.i (A.comp v2 S2.i) g, A.comp_assoc v2 S2.i g,
            ← hpo_comm, ← A.comp_assoc],
        hgbar.symm⟩
    let mfg : SESMor A.toPreAddCat (tensorLeftSES A tA X1 S1 (hS1_pure X1).2)
        (tensorLeftSES A tA X2 S2' hX2S2') :=
      ⟨tA.map f g, tA.map f mg.f, tA.map f gbar,
        by
          change A.comp (tA.map (A.id X2) S2'.i) (tA.map f g) =
            A.comp (tA.map f mg.f) (tA.map (A.id X1) S1.i)
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.comp_id, mg.comm_left],
        by
          change A.comp (tA.map (A.id X2) S2'.p) (tA.map f mg.f) =
            A.comp (tA.map f gbar) (tA.map (A.id X1) S1.p)
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.comp_id, mg.comm_right]⟩
    have hcok1 : IsCokernel B (tB.map (B.id (H.obj 0 X1)) (H.map q S1.p))
        (tB.map (B.id (H.obj 0 X1)) (H.delta q S1)) :=
      tB.rightExact_right (H.delta_isCokernel_of_zero q S1 (hE1 q))
    apply isEpi_cancel B hcok1.2.1
    rw [B.comp_assoc, ← tB.map_comp, B.comp_id, ← H.delta_nat q mg,
      ← B.id_comp (H.map 0 f), ← B.comp_id (H.delta q S2'), tB.map_comp,
      B.comp_id, ← B.comp_assoc, hdelta_right X2 S2' hX2S2',
      B.comp_assoc, L.nat f gbar, ← B.comp_assoc,
      H.delta_nat q mfg, B.comp_assoc, ← hval_eq X1 Y1, ← B.comp_assoc]
  exact ⟨⟨val, hnat⟩, hdelta_right⟩

private noncomputable def phi0Rec (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (hphi : IsDegreeZeroPairing A B tA tB H phi) :
    ∀ q : Nat, Phi0Layer A B tA tB H q
  | 0 => ⟨phi, fun f g => hphi f g⟩
  | q + 1 => (phi0Step A B tA tB H hEff (phi0Rec A B tA tB H hEff phi hphi q)).1

private lemma phi0Rec_delta_right (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (hphi : IsDegreeZeroPairing A B tA tB H phi)
    (q : Nat) (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'')
    (hXT : IsLeftTensorExact A tA X T) :
    B.comp ((phi0Rec A B tA tB H hEff phi hphi (q + 1)).val X B')
      (tB.map (B.id (H.obj 0 X)) (H.delta q T)) =
      B.comp (H.delta q (tensorLeftSES A tA X T hXT))
        ((phi0Rec A B tA tB H hEff phi hphi q).val X B'') :=
  (phi0Step A B tA tB H hEff (phi0Rec A B tA tB H hEff phi hphi q)).2 X T hXT

/-!
## Section 5: Stage 2 — Degree `(p, q)` Cup Products and Right-Variable Compatibility
-/

private structure PhiLayer (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (p q : Nat) where
  val : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj p X) (H.obj q Y)) (H.obj (p + q) (tA.obj X Y))
  nat : ∀ {X1 X2 Y1 Y2 : A.Obj} (f : A.Hom X1 X2) (g : A.Hom Y1 Y2),
    B.comp (val X2 Y2) (tB.map (H.map p f) (H.map q g)) =
      B.comp (H.map (p + q) (tA.map f g)) (val X1 Y1)

private lemma phi_factor_exists (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) {p q : Nat} (L : PhiLayer A B tA tB H p q)
    {X E Q : A.Obj} (S : SES A.toPreAddCat X E Q) (Y : A.Obj)
    (hE : B.id (H.obj (p + 1) E) = B.zero) (hSY : IsRightTensorExact A tA S Y) :
    ∃ u : B.Hom (tB.obj (H.obj (p + 1) X) (H.obj q Y)) (H.obj ((p + 1) + q) (tA.obj X Y)),
      eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
        (B.comp u (tB.map (H.delta p S) (B.id (H.obj q Y)))) =
        B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (L.val Q Y) := by
  have hcok : IsCokernel B (tB.map (H.map p S.p) (B.id (H.obj q Y)))
      (tB.map (H.delta p S) (B.id (H.obj q Y))) :=
    tB.rightExact_left (H.delta_isCokernel_of_zero p S hE)
  let rhs : B.Hom (tB.obj (H.obj p Q) (H.obj q Y)) (H.obj ((p + 1) + q) (tA.obj X Y)) :=
    eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q).symm)
      (B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (L.val Q Y))
  have hcomp0 : B.comp rhs (tB.map (H.map p S.p) (B.id (H.obj q Y))) = B.zero := by
    apply eqRecHom_inj B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
    rw [eqRecHom_comp]
    have hinv : eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q)) rhs =
        B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (L.val Q Y) :=
      eqRecHom_symm_cancel B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q)) _
    have hz : eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
        (B.zero (X := tB.obj (H.obj p E) (H.obj q Y))) = B.zero :=
      eqRecHom_zero B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
    rw [hinv, hz, B.comp_assoc, ← H.map_id q Y, L.nat S.p (A.id Y), ← B.comp_assoc]
    have hd0 := H.delta_comp_map_p (p + q) (tensorRightSES A tA S Y hSY)
    change B.comp (B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY))
      (H.map (p + q) (tensorRightSES A tA S Y hSY).p)) (L.val E Y) = B.zero
    rw [hd0, zero_comp B]
  obtain ⟨u, hu⟩ := hcok.2.2 rhs hcomp0
  have hu' : eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
      (B.comp u (tB.map (H.delta p S) (B.id (H.obj q Y)))) =
      B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (L.val Q Y) := by
    rw [hu]
    exact eqRecHom_symm_cancel B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q)) _
  exact ⟨u, hu'⟩

private noncomputable def phiStep (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    {p q : Nat} (L : PhiLayer A B tA tB H p q) :
    { L' : PhiLayer A B tA tB H (p + 1) q //
      ∀ {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A'') (Y : A.Obj)
        (hSY : IsRightTensorExact A tA S Y),
        eqRecHom B (congrArg (fun k => H.obj k (tA.obj A' Y)) (Nat.succ_add p q))
          (B.comp (L'.val A' Y) (tB.map (H.delta p S) (B.id (H.obj q Y)))) =
          B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (L.val A'' Y) } := by
  let effX (X : A.Obj) := Classical.choose (hEff X)
  let effQ (X : A.Obj) := Classical.choose (Classical.choose_spec (hEff X))
  let effS (X : A.Obj) : SES A.toPreAddCat X (effX X) (effQ X) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hEff X)))
  have heffSpec (X : A.Obj) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEff X)))
  let val (X Y : A.Obj) :
      B.Hom (tB.obj (H.obj (p + 1) X) (H.obj q Y)) (H.obj ((p + 1) + q) (tA.obj X Y)) :=
    Classical.choose (phi_factor_exists A B tA tB H L (effS X) Y
      ((heffSpec X).1 p) ((heffSpec X).2.1 Y).1)
  have hval_eq (X Y : A.Obj) :
      eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
        (B.comp (val X Y) (tB.map (H.delta p (effS X)) (B.id (H.obj q Y)))) =
        B.comp (H.delta (p + q) (tensorRightSES A tA (effS X) Y ((heffSpec X).2.1 Y).1))
          (L.val (effQ X) Y) :=
    Classical.choose_spec (phi_factor_exists A B tA tB H L (effS X) Y
      ((heffSpec X).1 p) ((heffSpec X).2.1 Y).1)
  have hdelta_left : ∀ {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A'') (Y : A.Obj)
      (hSY : IsRightTensorExact A tA S Y),
      eqRecHom B (congrArg (fun k => H.obj k (tA.obj A' Y)) (Nat.succ_add p q))
        (B.comp (val A' Y) (tB.map (H.delta p S) (B.id (H.obj q Y)))) =
        B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY)) (L.val A'' Y) := by
    intro A' A0 A'' S Y hSY
    let E1 := effX A'
    let Q1 := effQ A'
    let S1 := effS A'
    have hE1 := (heffSpec A').1
    have hS1_pure := (heffSpec A').2.1
    let c := A.cokerHom (biprodLift A S.i (A.neg S1.i))
    let P := A.cokerObj (biprodLift A S.i (A.neg S1.i))
    let v1 : A.Hom A0 P := A.comp c A.inl
    let v2 : A.Hom E1 P := A.comp c A.inr
    have hpo_comm : A.comp v1 S.i = A.comp v2 S1.i := pushout_comm A S.i S1.i
    let EP := effX P
    let SP := effS P
    have hEP := (heffSpec P).1
    have hSP_pure := (heffSpec P).2.1
    let k : A.Hom A' EP := A.comp SP.i (A.comp v1 S.i)
    have hk_mono : IsMono A.toPreAddCat k :=
      isMono_comp A.toPreAddCat SP.ker_i.2.1
        (isMono_comp A.toPreAddCat (pushout_inl_isMono A S.ker_i.2.1 S1.ker_i.2.1) S.ker_i.2.1)
    let qc := A.cokerHom k
    let Q' := A.cokerObj k
    let S' : SES A.toPreAddCat A' EP Q' :=
      ⟨k, qc, A.mono_isKernel_of_coker hk_mono (A.coker_isCokernel k), A.coker_isCokernel k⟩
    have hS'Y : IsRightTensorExact A tA S' Y := by
      have hk_eq : tA.map S'.i (A.id Y) =
          A.comp (tA.map SP.i (A.id Y)) (A.comp (tA.map v1 (A.id Y)) (tA.map S.i (A.id Y))) := by
        rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.id_comp]
      change IsMono A.toPreAddCat (tA.map S'.i (A.id Y))
      rw [hk_eq]
      exact isMono_comp A.toPreAddCat (hSP_pure Y).1
        (isMono_comp A.toPreAddCat
          (tensor_right_pushout_inl_isMono A tA hSY (hS1_pure Y).1) hSY)
    have hS_zero : A.comp (A.comp qc (A.comp SP.i v1)) S.i = A.zero := by
      rw [A.comp_assoc, A.comp_assoc]; exact S'.ker_i.1
    obtain ⟨u1, hu1⟩ := S.coker_p.2.2 (A.comp qc (A.comp SP.i v1)) hS_zero
    let m1 : SESMor A.toPreAddCat S S' :=
      ⟨A.id A', A.comp SP.i v1, u1, by rw [A.comp_id, A.comp_assoc], hu1.symm⟩
    have hS1_zero : A.comp (A.comp qc (A.comp SP.i v2)) S1.i = A.zero := by
      rw [A.comp_assoc, A.comp_assoc, ← hpo_comm]; exact S'.ker_i.1
    obtain ⟨u2, hu2⟩ := S1.coker_p.2.2 (A.comp qc (A.comp SP.i v2)) hS1_zero
    let m2 : SESMor A.toPreAddCat S1 S' :=
      ⟨A.id A', A.comp SP.i v2, u2, by rw [A.comp_id, A.comp_assoc, ← hpo_comm], hu2.symm⟩
    let m1Y : SESMor A.toPreAddCat (tensorRightSES A tA S Y hSY) (tensorRightSES A tA S' Y hS'Y) :=
      ⟨A.id (tA.obj A' Y), tA.map m1.f (A.id Y), tA.map m1.f'' (A.id Y),
        by
          change A.comp (tA.map S'.i (A.id Y)) (A.id _) = A.comp (tA.map m1.f (A.id Y)) (tA.map S.i (A.id Y))
          rw [A.comp_id, ← tA.map_comp, A.id_comp, ← m1.comm_left, A.comp_id],
        by
          change A.comp (tA.map S'.p (A.id Y)) (tA.map m1.f (A.id Y)) =
            A.comp (tA.map m1.f'' (A.id Y)) (tA.map S.p (A.id Y))
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, m1.comm_right]⟩
    let m2Y : SESMor A.toPreAddCat (tensorRightSES A tA S1 Y (hS1_pure Y).1)
        (tensorRightSES A tA S' Y hS'Y) :=
      ⟨A.id (tA.obj A' Y), tA.map m2.f (A.id Y), tA.map m2.f'' (A.id Y),
        by
          change A.comp (tA.map S'.i (A.id Y)) (A.id _) = A.comp (tA.map m2.f (A.id Y)) (tA.map S1.i (A.id Y))
          rw [A.comp_id, ← tA.map_comp, A.id_comp, ← m2.comm_left, A.comp_id],
        by
          change A.comp (tA.map S'.p (A.id Y)) (tA.map m2.f (A.id Y)) =
            A.comp (tA.map m2.f'' (A.id Y)) (tA.map S1.p (A.id Y))
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, m2.comm_right]⟩
    obtain ⟨w, hw⟩ := phi_factor_exists A B tA tB H L S' Y (hEP p) hS'Y
    have hval_eq_w : val A' Y = w := by
      have hcok1 : IsCokernel B (tB.map (H.map p S1.p) (B.id (H.obj q Y)))
          (tB.map (H.delta p S1) (B.id (H.obj q Y))) :=
        tB.rightExact_left (H.delta_isCokernel_of_zero p S1 (hE1 p))
      apply isEpi_cancel B hcok1.2.1
      apply eqRecHom_inj B (congrArg (fun k => H.obj k (tA.obj A' Y)) (Nat.succ_add p q))
      rw [hval_eq A' Y]
      have hnat2 := H.delta_nat p m2
      simp only [m2, H.map_id, B.id_comp] at hnat2
      have hnat2Y := H.delta_nat (p + q) m2Y
      simp only [m2Y, H.map_id, B.id_comp] at hnat2Y
      rw [← hnat2, ← B.id_comp (B.id (H.obj q Y)), tB.map_comp, ← B.comp_assoc,
        eqRecHom_comp, hw, B.comp_assoc, ← H.map_id q Y, L.nat u2 (A.id Y),
        ← B.comp_assoc, hnat2Y]
    have hnat1 := H.delta_nat p m1
    simp only [m1, H.map_id, B.id_comp] at hnat1
    have hnat1Y := H.delta_nat (p + q) m1Y
    simp only [m1Y, H.map_id, B.id_comp] at hnat1Y
    rw [hval_eq_w, ← hnat1, ← B.id_comp (B.id (H.obj q Y)), tB.map_comp, ← B.comp_assoc,
      eqRecHom_comp, hw, B.comp_assoc, ← H.map_id q Y, L.nat u1 (A.id Y),
      ← B.comp_assoc, hnat1Y]
  have hnat : ∀ {X1 X2 Y1 Y2 : A.Obj} (f : A.Hom X1 X2) (g : A.Hom Y1 Y2),
      B.comp (val X2 Y2) (tB.map (H.map (p + 1) f) (H.map q g)) =
        B.comp (H.map ((p + 1) + q) (tA.map f g)) (val X1 Y1) := by
    intro X1 X2 Y1 Y2 f g
    let S1 := effS X1
    let S2 := effS X2
    have hE1 := (heffSpec X1).1
    have hS1_pure := (heffSpec X1).2.1
    have hS2_pure := (heffSpec X2).2.1
    let c := A.cokerHom (biprodLift A S1.i (A.neg (A.comp S2.i f)))
    let P := A.cokerObj (biprodLift A S1.i (A.neg (A.comp S2.i f)))
    let v1 : A.Hom (effX X1) P := A.comp c A.inl
    let v2 : A.Hom (effX X2) P := A.comp c A.inr
    have hpo_comm : A.comp v1 S1.i = A.comp v2 (A.comp S2.i f) :=
      pushout_comm A S1.i (A.comp S2.i f)
    let EP := effX P
    let SP := effS P
    have hSP_pure := (heffSpec P).2.1
    let k2 : A.Hom X2 EP := A.comp SP.i (A.comp v2 S2.i)
    have hk2_mono : IsMono A.toPreAddCat k2 :=
      isMono_comp A.toPreAddCat SP.ker_i.2.1
        (isMono_comp A.toPreAddCat (pushout_inr_isMono A S1.ker_i.2.1 (A.comp S2.i f)) S2.ker_i.2.1)
    let qc2 := A.cokerHom k2
    let Q2' := A.cokerObj k2
    let S2' : SES A.toPreAddCat X2 EP Q2' :=
      ⟨k2, qc2, A.mono_isKernel_of_coker hk2_mono (A.coker_isCokernel k2), A.coker_isCokernel k2⟩
    have hS2'Y2 : IsRightTensorExact A tA S2' Y2 := by
      have hk_eq : tA.map S2'.i (A.id Y2) =
          A.comp (tA.map SP.i (A.id Y2)) (A.comp (tA.map v2 (A.id Y2)) (tA.map S2.i (A.id Y2))) := by
        rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.id_comp]
      change IsMono A.toPreAddCat (tA.map S2'.i (A.id Y2))
      rw [hk_eq]
      exact isMono_comp A.toPreAddCat (hSP_pure Y2).1
        (isMono_comp A.toPreAddCat
          (tensor_right_pushout_inr_isMono A tA (hS1_pure Y2).1 (A.comp S2.i f))
          (hS2_pure Y2).1)
    have hS1_zero : A.comp (A.comp qc2 (A.comp SP.i v1)) S1.i = A.zero := by
      rw [A.comp_assoc, A.comp_assoc, hpo_comm, ← A.comp_assoc v2 S2.i f,
        ← A.comp_assoc SP.i (A.comp v2 S2.i) f, ← A.comp_assoc qc2 _ f]
      have hk0 : A.comp qc2 (A.comp SP.i (A.comp v2 S2.i)) = A.zero := S2'.ker_i.1
      rw [hk0, zero_comp A.toPreAddCat]
    obtain ⟨fbar, hfbar⟩ := S1.coker_p.2.2 (A.comp qc2 (A.comp SP.i v1)) hS1_zero
    let mf : SESMor A.toPreAddCat S1 S2' :=
      ⟨f, A.comp SP.i v1, fbar,
        by
          change A.comp (A.comp SP.i (A.comp v2 S2.i)) f = A.comp (A.comp SP.i v1) S1.i
          rw [A.comp_assoc SP.i (A.comp v2 S2.i) f, A.comp_assoc v2 S2.i f,
            ← hpo_comm, ← A.comp_assoc],
        hfbar.symm⟩
    let mfg : SESMor A.toPreAddCat (tensorRightSES A tA S1 Y1 (hS1_pure Y1).1)
        (tensorRightSES A tA S2' Y2 hS2'Y2) :=
      ⟨tA.map f g, tA.map mf.f g, tA.map fbar g,
        by
          change A.comp (tA.map S2'.i (A.id Y2)) (tA.map f g) =
            A.comp (tA.map mf.f g) (tA.map S1.i (A.id Y1))
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.comp_id, mf.comm_left],
        by
          change A.comp (tA.map S2'.p (A.id Y2)) (tA.map mf.f g) =
            A.comp (tA.map fbar g) (tA.map S1.p (A.id Y1))
          rw [← tA.map_comp, ← tA.map_comp, A.id_comp, A.comp_id, mf.comm_right]⟩
    have hcok1 : IsCokernel B (tB.map (H.map p S1.p) (B.id (H.obj q Y1)))
        (tB.map (H.delta p S1) (B.id (H.obj q Y1))) :=
      tB.rightExact_left (H.delta_isCokernel_of_zero p S1 (hE1 p))
    apply isEpi_cancel B hcok1.2.1
    apply eqRecHom_inj B (congrArg (fun k => H.obj k (tA.obj X2 Y2)) (Nat.succ_add p q))
    have hmap_cast :
        eqRecHom B (congrArg (fun k => H.obj k (tA.obj X2 Y2)) (Nat.succ_add p q))
          (B.comp (B.comp (H.map ((p + 1) + q) (tA.map f g)) (val X1 Y1))
            (tB.map (H.delta p S1) (B.id (H.obj q Y1)))) =
        B.comp (H.map ((p + q) + 1) (tA.map f g))
          (eqRecHom B (congrArg (fun k => H.obj k (tA.obj X1 Y1)) (Nat.succ_add p q))
            (B.comp (val X1 Y1) (tB.map (H.delta p S1) (B.id (H.obj q Y1))))) := by
      have haux : ∀ (m1 m2 : Nat) (hm : m1 = m2)
          (u : B.Hom (tB.obj (H.obj p (effQ X1)) (H.obj q Y1)) (H.obj m1 (tA.obj X1 Y1))),
          eqRecHom B (congrArg (fun k => H.obj k (tA.obj X2 Y2)) hm)
            (B.comp (H.map m1 (tA.map f g)) u) =
            B.comp (H.map m2 (tA.map f g))
              (eqRecHom B (congrArg (fun k => H.obj k (tA.obj X1 Y1)) hm) u) := by
        intro m1 m2 hm u
        cases hm; rfl
      rw [B.comp_assoc]
      exact haux ((p + 1) + q) ((p + q) + 1) (Nat.succ_add p q) _
    rw [hmap_cast, hval_eq X1 Y1, ← B.comp_assoc, ← H.delta_nat (p + q) mfg, B.comp_assoc]
    rw [B.comp_assoc, ← tB.map_comp, B.comp_id, ← H.delta_nat p mf,
      ← B.comp_id (H.delta p S2'), ← B.id_comp (H.map q g), tB.map_comp,
      B.comp_id, ← B.comp_assoc, eqRecHom_comp, hdelta_left S2' Y2 hS2'Y2,
      B.comp_assoc, L.nat fbar g]
  exact ⟨⟨val, hnat⟩, hdelta_left⟩

private noncomputable def phiRec (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (hphi : IsDegreeZeroPairing A B tA tB H phi) :
    ∀ (p q : Nat), PhiLayer A B tA tB H p q
  | 0, q =>
    let L0 := phi0Rec A B tA tB H hEff phi hphi q
    ⟨fun X Y => eqRecHom B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.zero_add q).symm)
        (L0.val X Y),
     fun {X1 X2 Y1 Y2} f g => by
       have h := L0.nat f g
       have haux : ∀ (m : Nat) (hm : q = m),
           B.comp (eqRecHom B (congrArg (fun k => H.obj k (tA.obj X2 Y2)) hm) (L0.val X2 Y2))
             (tB.map (H.map 0 f) (H.map q g)) =
             B.comp (H.map m (tA.map f g))
               (eqRecHom B (congrArg (fun k => H.obj k (tA.obj X1 Y1)) hm) (L0.val X1 Y1)) := by
         intro m hm
         cases hm
         exact h
       exact haux (0 + q) (Nat.zero_add q).symm⟩
  | p + 1, q => (phiStep A B tA tB H hEff (phiRec A B tA tB H hEff phi hphi p q)).1

private lemma phiRec_delta_left (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (hphi : IsDegreeZeroPairing A B tA tB H phi)
    (p q : Nat) {A' A0 A'' : A.Obj} (S : SES A.toPreAddCat A' A0 A'') (Y : A.Obj)
    (hSY : IsRightTensorExact A tA S Y) :
    eqRecHom B (congrArg (fun k => H.obj k (tA.obj A' Y)) (Nat.succ_add p q))
      (B.comp ((phiRec A B tA tB H hEff phi hphi (p + 1) q).val A' Y)
        (tB.map (H.delta p S) (B.id (H.obj q Y)))) =
      B.comp (H.delta (p + q) (tensorRightSES A tA S Y hSY))
        ((phiRec A B tA tB H hEff phi hphi p q).val A'' Y) :=
  (phiStep A B tA tB H hEff (phiRec A B tA tB H hEff phi hphi p q)).2 S Y hSY

private lemma phiRec_delta_right (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (hphi : IsDegreeZeroPairing A B tA tB H phi) :
    ∀ (p q : Nat) (X : A.Obj) {B' B0 B'' : A.Obj} (T : SES A.toPreAddCat B' B0 B'')
      (hXT : IsLeftTensorExact A tA X T),
      B.comp ((phiRec A B tA tB H hEff phi hphi p (q + 1)).val X B')
        (tB.map (B.id (H.obj p X)) (H.delta q T)) =
        signPow B p (B.comp (H.delta (p + q) (tensorLeftSES A tA X T hXT))
          ((phiRec A B tA tB H hEff phi hphi p q).val X B''))
  | 0, q, X, B', B0, B'', T, hXT => by
    have h0 := phi0Rec_delta_right A B tA tB H hEff phi hphi q X T hXT
    simp only [phiRec, signPow]
    have hcast : ∀ (m : Nat) (hm : q = m),
        B.comp (eqRecHom B (congrArg (fun k => H.obj k (tA.obj X B')) (congrArg Nat.succ hm))
            ((phi0Rec A B tA tB H hEff phi hphi (q + 1)).val X B'))
          (tB.map (B.id (H.obj 0 X)) (H.delta q T)) =
          B.comp (H.delta m (tensorLeftSES A tA X T hXT))
            (eqRecHom B (congrArg (fun k => H.obj k (tA.obj X B'')) hm)
              ((phi0Rec A B tA tB H hEff phi hphi q).val X B'')) := by
      intro m hm
      cases hm
      exact h0
    exact hcast (0 + q) (Nat.zero_add q).symm
  | p + 1, q, X, B', B0, B'', T, hXT => by
    obtain ⟨E, Q, S, hE, hS_pure, hE_pres⟩ := hEff X
    have hET : IsLeftTensorExact A tA E T := hE_pres T hXT
    have hQT : IsLeftTensorExact A tA Q T := by
      apply three_by_three_bottom_mono A
        (tensorLeftSES A tA X T hXT)
        (tensorLeftSES A tA E T hET)
        (tensorRightSES A tA S B' (hS_pure B').1)
        (tensorRightSES A tA S B0 (hS_pure B0).1)
        (tA.map S.i (A.id B''))
        (hS_pure B'').1
        (tA.map (A.id Q) T.i)
      · change A.comp (tA.map S.i (A.id B0)) (tA.map (A.id X) T.i) =
          A.comp (tA.map (A.id E) T.i) (tA.map S.i (A.id B'))
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id]
      · change A.comp (tA.map S.i (A.id B'')) (tA.map (A.id X) T.p) =
          A.comp (tA.map (A.id E) T.p) (tA.map S.i (A.id B0))
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id]
      · change A.comp (tA.map (A.id Q) T.i) (tA.map S.p (A.id B')) =
          A.comp (tA.map S.p (A.id B0)) (tA.map (A.id E) T.i)
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id]
    have hcok : IsCokernel B (tB.map (H.map p S.p) (B.id (H.obj q B'')))
        (tB.map (H.delta p S) (B.id (H.obj q B''))) :=
      tB.rightExact_left (H.delta_isCokernel_of_zero p S (hE p))
    apply isEpi_cancel B hcok.2.1
    apply eqRecHom_inj B
      (congrArg (fun k => H.obj k (tA.obj X B')) (Nat.succ_add p (q + 1)))
    have hL1 : B.comp (tB.map (B.id (H.obj (p + 1) X)) (H.delta q T))
        (tB.map (H.delta p S) (B.id (H.obj q B''))) =
        B.comp (tB.map (H.delta p S) (B.id (H.obj (q + 1) B')))
          (tB.map (B.id (H.obj p Q)) (H.delta q T)) := by
      rw [← tB.map_comp, ← tB.map_comp, B.id_comp, B.comp_id, B.comp_id, B.id_comp]
    rw [B.comp_assoc, hL1, ← B.comp_assoc, eqRecHom_comp,
      phiRec_delta_left A B tA tB H hEff phi hphi p (q + 1) S B' (hS_pure B').1,
      B.comp_assoc, phiRec_delta_right A B tA tB H hEff phi hphi p q Q T hQT,
      signPow_comp_left B, ← B.comp_assoc]
    have hanti := three_by_three_anticomm A B H (p + q)
      (tensorLeftSES A tA X T hXT)
      (tensorLeftSES A tA E T hET)
      (tensorLeftSES A tA Q T hQT)
      (tensorRightSES A tA S B' (hS_pure B').1)
      (tensorRightSES A tA S B0 (hS_pure B0).1)
      (tensorRightSES A tA S B'' (hS_pure B'').1)
      (by
        change A.comp (tA.map S.i (A.id B0)) (tA.map (A.id X) T.i) =
          A.comp (tA.map (A.id E) T.i) (tA.map S.i (A.id B'))
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id])
      (by
        change A.comp (tA.map S.i (A.id B'')) (tA.map (A.id X) T.p) =
          A.comp (tA.map (A.id E) T.p) (tA.map S.i (A.id B0))
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id])
      (by
        change A.comp (tA.map (A.id Q) T.i) (tA.map S.p (A.id B')) =
          A.comp (tA.map S.p (A.id B0)) (tA.map (A.id E) T.i)
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id])
      (by
        change A.comp (tA.map (A.id Q) T.p) (tA.map S.p (A.id B0)) =
          A.comp (tA.map S.p (A.id B'')) (tA.map (A.id E) T.p)
        rw [← tA.map_comp, ← tA.map_comp, A.comp_id, A.id_comp, A.id_comp, A.comp_id])
    change signPow B p
        (B.comp (B.comp (H.delta ((p + q) + 1) (tensorRightSES A tA S B' (hS_pure B').1))
          (H.delta (p + q) (tensorLeftSES A tA Q T hQT)))
          ((phiRec A B tA tB H hEff phi hphi p q).val Q B'')) = _
    rw [hanti, neg_comp B, B.comp_assoc]
    have hR : eqRecHom B
        (congrArg (fun k => H.obj k (tA.obj X B')) (Nat.succ_add p (q + 1)))
        (B.comp (signPow B (p + 1) (B.comp (H.delta ((p + 1) + q) (tensorLeftSES A tA X T hXT))
          ((phiRec A B tA tB H hEff phi hphi (p + 1) q).val X B'')))
          (tB.map (H.delta p S) (B.id (H.obj q B'')))) =
        signPow B (p + 1) (B.comp (H.delta ((p + q) + 1) (tensorLeftSES A tA X T hXT))
          (B.comp (H.delta (p + q) (tensorRightSES A tA S B'' (hS_pure B'').1))
            ((phiRec A B tA tB H hEff phi hphi p q).val Q B''))) := by
      rw [signPow_comp_right B, B.comp_assoc]
      have hL := phiRec_delta_left A B tA tB H hEff phi hphi p q S B'' (hS_pure B'').1
      have hstep : ∀ (m1 m2 : Nat) (hm : m1 = m2)
          (f : B.Hom (tB.obj (H.obj p Q) (H.obj q B'')) (H.obj m1 (tA.obj X B'')))
          (g : B.Hom (tB.obj (H.obj p Q) (H.obj q B'')) (H.obj m2 (tA.obj X B''))),
          eqRecHom B (congrArg (fun k => H.obj k (tA.obj X B'')) hm) f = g →
          eqRecHom B (congrArg (fun k => H.obj k (tA.obj X B')) (congrArg Nat.succ hm))
            (signPow B (p + 1) (B.comp (H.delta m1 (tensorLeftSES A tA X T hXT)) f)) =
            signPow B (p + 1) (B.comp (H.delta m2 (tensorLeftSES A tA X T hXT)) g) := by
        intro m1 m2 hm f g hfg
        cases hm
        change f = g at hfg
        rw [hfg]
        rfl
      exact hstep ((p + 1) + q) ((p + q) + 1) (Nat.succ_add p q) _ _ hL
    rw [hR]
    simp only [signPow]
    have hsign_neg : ∀ (k : Nat) {U V : B.Obj} (f : B.Hom U V),
        signPow B k (B.neg f) = B.neg (signPow B k f) := by
      intro k U V f
      induction k with
      | zero => rfl
      | succ k ih => simp only [signPow, ih]
    rw [hsign_neg p]

/-!
## Section 6: Uniqueness and Final Assembly
-/

private lemma cupProduct_unique (A : AbelianCat) (B : PreAddCat)
    (tA : RightExactBifunctor A.toPreAddCat) (tB : RightExactBifunctor B)
    (H : DeltaFunctor A B) (hEff : HasPureEffacements A B tA H)
    (phi : ∀ X Y : A.Obj, B.Hom (tB.obj (H.obj 0 X) (H.obj 0 Y)) (H.obj 0 (tA.obj X Y)))
    (Phi Psi : ∀ (p q : Nat) (X Y : A.Obj),
      B.Hom (tB.obj (H.obj p X) (H.obj q Y)) (H.obj (p + q) (tA.obj X Y)))
    (hPhi : IsCupProduct A B tA tB H phi Phi)
    (hPsi : IsCupProduct A B tA tB H phi Psi) :
    ∀ (p q : Nat) (X Y : A.Obj), Psi p q X Y = Phi p q X Y := by
  have hzero : ∀ (q : Nat) (X Y : A.Obj), Psi 0 q X Y = Phi 0 q X Y := by
    intro q
    induction q with
    | zero =>
      intro X Y
      rw [hPsi.1 X Y, hPhi.1 X Y]
    | succ q ih =>
      intro X Y
      obtain ⟨E, Q, S, hE, hS_pure, _⟩ := hEff Y
      have hcok : IsCokernel B (tB.map (B.id (H.obj 0 X)) (H.map q S.p))
          (tB.map (B.id (H.obj 0 X)) (H.delta q S)) :=
        tB.rightExact_right (H.delta_isCokernel_of_zero q S (hE q))
      apply isEpi_cancel B hcok.2.1
      rw [hPsi.2.2.2 0 q X S (hS_pure X).2, hPhi.2.2.2 0 q X S (hS_pure X).2, ih X Q]
  intro p
  induction p with
  | zero => exact hzero
  | succ p ih =>
    intro q X Y
    obtain ⟨E, Q, S, hE, hS_pure, _⟩ := hEff X
    have hcok : IsCokernel B (tB.map (H.map p S.p) (B.id (H.obj q Y)))
        (tB.map (H.delta p S) (B.id (H.obj q Y))) :=
      tB.rightExact_left (H.delta_isCokernel_of_zero p S (hE p))
    apply isEpi_cancel B hcok.2.1
    apply eqRecHom_inj B (congrArg (fun k => H.obj k (tA.obj X Y)) (Nat.succ_add p q))
    rw [hPsi.2.2.1 p q S Y (hS_pure Y).1, hPhi.2.2.1 p q S Y (hS_pure Y).1, ih q Q Y]

private theorem main_proved : type_of% @OMA.S_mo_288344.main := by
  intro A B tA tB H hEff phi hphi
  let Phi : ∀ (p q : Nat) (X Y : A.Obj),
      B.Hom (tB.obj (H.obj p X) (H.obj q Y)) (H.obj (p + q) (tA.obj X Y)) :=
    fun p q X Y => (phiRec A B tA tB H hEff phi hphi p q).val X Y
  have hPhi : IsCupProduct A B tA tB H phi Phi := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X Y; rfl
    · intro p q X1 X2 Y1 Y2 f g
      exact (phiRec A B tA tB H hEff phi hphi p q).nat f g
    · intro p q A' A0 A'' S Y hSY
      exact phiRec_delta_left A B tA tB H hEff phi hphi p q S Y hSY
    · intro p q X B' B0 B'' T hXT
      exact phiRec_delta_right A B tA tB H hEff phi hphi p q X T hXT
  exact ⟨Phi, hPhi, fun Psi hPsi => cupProduct_unique A B tA tB H hEff phi Phi Psi hPhi hPsi⟩

end OMA.S_mo_288344.Proof

theorem OMA.solution : type_of% @OMA.S_mo_288344.main :=
  OMA.S_mo_288344.Proof.main_proved
