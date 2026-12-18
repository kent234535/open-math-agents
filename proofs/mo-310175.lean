import OMAStatements.S_mo_310175

namespace OMA.S_mo_310175

/-! ## Section 1: General Helper Lemmas for `homCast` and `SmallCat` -/

private theorem homCast_rfl {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) :
    homCast (C := C) rfl rfl f = f := rfl

private theorem homCast_comp {C : SmallCat} {x₁ x₂ y₁ y₂ z₁ z₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (g : C.Hom y₁ z₁) (f : C.Hom x₁ y₁) :
    homCast (C := C) hx hz (C.comp g f) =
      C.comp (homCast (C := C) hy hz g) (homCast (C := C) hx hy f) := by
  subst hx; subst hy; subst hz; rfl

private theorem homCast_trans {C : SmallCat} {x₁ x₂ x₃ y₁ y₂ y₃ : C.Obj}
    (hx₁ : x₁ = x₂) (hx₂ : x₂ = x₃) (hy₁ : y₁ = y₂) (hy₂ : y₂ = y₃)
    (f : C.Hom x₁ y₁) :
    homCast (C := C) hx₂ hy₂ (homCast (C := C) hx₁ hy₁ f) =
      homCast (C := C) (hx₁.trans hx₂) (hy₁.trans hy₂) f := by
  subst hx₁; subst hx₂; subst hy₁; subst hy₂; rfl

private theorem cat_comm_inv_right {C : SmallCat} {a b c d : C.Obj}
    (u : C.Hom c d) (uInv : C.Hom d c) (v : C.Hom a c)
    (w : C.Hom b d) (t : C.Hom a b) (tInv : C.Hom b a)
    (hcomm : C.comp u v = C.comp w t)
    (hu : C.comp uInv u = C.id c)
    (ht : C.comp t tInv = C.id b) :
    C.comp v tInv = C.comp uInv w := by
  calc
    C.comp v tInv
      = C.comp (C.comp (C.id c) v) tInv := by rw [C.id_comp]
    _ = C.comp (C.comp (C.comp uInv u) v) tInv := by rw [hu]
    _ = C.comp uInv (C.comp (C.comp u v) tInv) := by rw [C.assoc, C.assoc, C.assoc]
    _ = C.comp uInv (C.comp (C.comp w t) tInv) := by rw [hcomm]
    _ = C.comp uInv (C.comp w (C.comp t tInv)) := by rw [C.assoc]
    _ = C.comp uInv (C.comp w (C.id b)) := by rw [ht]
    _ = C.comp uInv w := by rw [C.comp_id]

/-! ## Section 2: Induced Strict Monoidal Structure on `HoCat R.toRelCat` -/

private def hoFwd (R : RelCat) {x y : R.cat.Obj} (f : R.cat.Hom x y) :
    (HoCat R).Hom x y :=
  Quot.mk (HoRel R) (.fwd f (.nil y))

private def hoBwd (R : RelCat) {x y : R.cat.Obj} (w : R.cat.Hom y x) (hw : R.W w) :
    (HoCat R).Hom x y :=
  Quot.mk (HoRel R) (.bwd w hw (.nil y))

private theorem hoFwd_comp (R : RelCat) {x y z : R.cat.Obj}
    (g : R.cat.Hom y z) (f : R.cat.Hom x y) :
    (HoCat R).comp (hoFwd R g) (hoFwd R f) = hoFwd R (R.cat.comp g f) :=
  Quot.sound (HoRel.fwd_comp f g (.nil z))

private theorem hoBwd_comp_fwd (R : RelCat) {x y : R.cat.Obj}
    (w : R.cat.Hom x y) (hw : R.W w) :
    (HoCat R).comp (hoBwd R w hw) (hoFwd R w) = (HoCat R).id x :=
  Quot.sound (HoRel.bwd_fwd w hw (.nil x))

private theorem hoFwd_comp_bwd (R : RelCat) {x y : R.cat.Obj}
    (w : R.cat.Hom y x) (hw : R.W w) :
    (HoCat R).comp (hoFwd R w) (hoBwd R w hw) = (HoCat R).id x :=
  Quot.sound (HoRel.fwd_bwd w hw (.nil x))

private theorem ho_mk_fwd (R : RelCat) {x y z : R.cat.Obj}
    (f : R.cat.Hom x y) (rest : ZigZag R y z) :
    Quot.mk (HoRel R) (.fwd f rest) = (HoCat R).comp (Quot.mk (HoRel R) rest) (hoFwd R f) :=
  rfl

private theorem ho_mk_bwd (R : RelCat) {x y z : R.cat.Obj}
    (w : R.cat.Hom y x) (hw : R.W w) (rest : ZigZag R y z) :
    Quot.mk (HoRel R) (.bwd w hw rest) = (HoCat R).comp (Quot.mk (HoRel R) rest) (hoBwd R w hw) :=
  rfl

private def zzCast {R : RelCat} {x₁ x₂ y₁ y₂ : R.cat.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : ZigZag R x₁ y₁) : ZigZag R x₂ y₂ :=
  hx ▸ hy ▸ p

private theorem hoCast_mk {R : RelCat} {x₁ x₂ y₁ y₂ : R.cat.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : ZigZag R x₁ y₁) :
    homCast (C := HoCat R) hx hy (Quot.mk (HoRel R) p) = Quot.mk (HoRel R) (zzCast hx hy p) := by
  subst hx; subst hy; rfl

private theorem zzCast_nil {R : RelCat} {x₁ x₂ : R.cat.Obj} (hx : x₁ = x₂) :
    zzCast (R := R) hx hx (.nil x₁) = .nil x₂ := by
  subst hx; rfl

private theorem zzCast_fwd {R : RelCat} {x₁ x₂ y₁ y₂ z₁ z₂ : R.cat.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (f : R.cat.Hom x₁ y₁) (rest : ZigZag R y₁ z₁) :
    zzCast (R := R) hx hz (.fwd f rest) =
      .fwd (homCast (C := R.cat) hx hy f) (zzCast hy hz rest) := by
  subst hx; subst hy; subst hz; rfl

private theorem zzCast_bwd {R : RelCat} {x₁ x₂ y₁ y₂ z₁ z₂ : R.cat.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (w : R.cat.Hom y₁ x₁) (hw : R.W w) (rest : ZigZag R y₁ z₁) :
    zzCast (R := R) hx hz (.bwd w hw rest) =
      .bwd (homCast (C := R.cat) hy hx w) (by subst hx; subst hy; exact hw) (zzCast hy hz rest) := by
  subst hx; subst hy; subst hz; rfl

private theorem zz_bwd_congr {R : RelCat} {x y z : R.cat.Obj}
    {w₁ w₂ : R.cat.Hom y x} (hw : w₁ = w₂) (h₁ : R.W w₁) (h₂ : R.W w₂)
    {r₁ r₂ : ZigZag R y z} (hr : r₁ = r₂) :
    ZigZag.bwd w₁ h₁ r₁ = ZigZag.bwd w₂ h₂ r₂ := by
  subst hw; subst hr; rfl

private def zzTensorRight (R : RelMonoidalCat) {x₁ y₁ : R.toRelCat.cat.Obj} :
    ZigZag R.toRelCat x₁ y₁ → (z : R.mon.cat.Obj) →
    ZigZag R.toRelCat (R.mon.tensorObj x₁ z) (R.mon.tensorObj y₁ z)
  | .nil x, z => ZigZag.nil (R := R.toRelCat) (R.mon.tensorObj x z)
  | .fwd f rest, z =>
      .fwd (R.mon.tensorHom f (R.mon.cat.id z)) (zzTensorRight R rest z)
  | .bwd w hw rest, z =>
      .bwd (R.mon.tensorHom w (R.mon.cat.id z)) (R.W_tensor hw (R.W_id z)) (zzTensorRight R rest z)

private def zzTensorLeft (R : RelMonoidalCat) (x : R.mon.cat.Obj) {x₂ y₂ : R.toRelCat.cat.Obj} :
    ZigZag R.toRelCat x₂ y₂ →
    ZigZag R.toRelCat (R.mon.tensorObj x x₂) (R.mon.tensorObj x y₂)
  | .nil y => ZigZag.nil (R := R.toRelCat) (R.mon.tensorObj x y)
  | .fwd g rest =>
      .fwd (R.mon.tensorHom (R.mon.cat.id x) g) (zzTensorLeft R x rest)
  | .bwd w hw rest =>
      .bwd (R.mon.tensorHom (R.mon.cat.id x) w) (R.W_tensor (R.W_id x) hw) (zzTensorLeft R x rest)

private theorem zzTensorRight_append (R : RelMonoidalCat) {x y w : R.toRelCat.cat.Obj} :
    (p : ZigZag R.toRelCat x y) → (q : ZigZag R.toRelCat y w) → (z : R.mon.cat.Obj) →
    zzTensorRight R (p.append q) z = (zzTensorRight R p z).append (zzTensorRight R q z)
  | .nil _, _, _ => rfl
  | .fwd _ rest, q, z => congrArg (ZigZag.fwd _) (zzTensorRight_append R rest q z)
  | .bwd _ _ rest, q, z => congrArg (ZigZag.bwd _ _) (zzTensorRight_append R rest q z)

private theorem zzTensorLeft_append (R : RelMonoidalCat) (x : R.mon.cat.Obj)
    {y z w : R.toRelCat.cat.Obj} :
    (p : ZigZag R.toRelCat y z) → (q : ZigZag R.toRelCat z w) →
    zzTensorLeft R x (p.append q) = (zzTensorLeft R x p).append (zzTensorLeft R x q)
  | .nil _, _ => rfl
  | .fwd _ rest, q => congrArg (ZigZag.fwd _) (zzTensorLeft_append R x rest q)
  | .bwd _ _ rest, q => congrArg (ZigZag.bwd _ _) (zzTensorLeft_append R x rest q)

private theorem zzTensorRight_hoRel (R : RelMonoidalCat) {x y : R.toRelCat.cat.Obj}
    {p q : ZigZag R.toRelCat x y} (z : R.mon.cat.Obj) (h : HoRel R.toRelCat p q) :
    HoRel R.toRelCat (zzTensorRight R p z) (zzTensorRight R q z) :=
  match h with
  | .fwd_id p => by
      show HoRel R.toRelCat (.fwd (R.mon.tensorHom (R.mon.cat.id _) (R.mon.cat.id z)) _) _
      erw [R.mon.tensor_id]
      exact HoRel.fwd_id (zzTensorRight R p z)
  | .fwd_comp f g p => by
      show HoRel R.toRelCat
        (.fwd (R.mon.tensorHom f (R.mon.cat.id z))
          (.fwd (R.mon.tensorHom g (R.mon.cat.id z)) (zzTensorRight R p z)))
        (.fwd (R.mon.tensorHom (R.mon.cat.comp g f) (R.mon.cat.id z)) (zzTensorRight R p z))
      have hcomp : R.mon.tensorHom (R.mon.cat.comp g f) (R.mon.cat.id z) =
          R.mon.cat.comp (R.mon.tensorHom g (R.mon.cat.id z)) (R.mon.tensorHom f (R.mon.cat.id z)) := by
        erw [← R.mon.tensor_comp, R.mon.cat.id_comp]
      rw [hcomp]
      exact HoRel.fwd_comp _ _ (zzTensorRight R p z)
  | .bwd_fwd w hw p => by
      change HoRel R.toRelCat
        (.fwd (R.mon.tensorHom w (R.mon.cat.id z))
          (.bwd (R.mon.tensorHom w (R.mon.cat.id z)) (R.W_tensor hw (R.W_id z)) (zzTensorRight R p z)))
        (zzTensorRight R p z)
      exact HoRel.bwd_fwd _ _ (zzTensorRight R p z)
  | .fwd_bwd w hw p => by
      change HoRel R.toRelCat
        (.bwd (R.mon.tensorHom w (R.mon.cat.id z)) (R.W_tensor hw (R.W_id z))
          (.fwd (R.mon.tensorHom w (R.mon.cat.id z)) (zzTensorRight R p z)))
        (zzTensorRight R p z)
      exact HoRel.fwd_bwd _ _ (zzTensorRight R p z)
  | .cong_fwd f h' => by
      change HoRel R.toRelCat
        (.fwd (R.mon.tensorHom f (R.mon.cat.id z)) _)
        (.fwd (R.mon.tensorHom f (R.mon.cat.id z)) _)
      exact HoRel.cong_fwd _ (zzTensorRight_hoRel R z h')
  | .cong_bwd w hw h' => by
      change HoRel R.toRelCat
        (.bwd (R.mon.tensorHom w (R.mon.cat.id z)) (R.W_tensor hw (R.W_id z)) _)
        (.bwd (R.mon.tensorHom w (R.mon.cat.id z)) (R.W_tensor hw (R.W_id z)) _)
      exact HoRel.cong_bwd _ _ (zzTensorRight_hoRel R z h')

private theorem zzTensorLeft_hoRel (R : RelMonoidalCat) (x : R.mon.cat.Obj)
    {y z : R.toRelCat.cat.Obj} {p q : ZigZag R.toRelCat y z} (h : HoRel R.toRelCat p q) :
    HoRel R.toRelCat (zzTensorLeft R x p) (zzTensorLeft R x q) :=
  match h with
  | .fwd_id p => by
      show HoRel R.toRelCat (.fwd (R.mon.tensorHom (R.mon.cat.id x) (R.mon.cat.id _)) _) _
      erw [R.mon.tensor_id]
      exact HoRel.fwd_id (zzTensorLeft R x p)
  | .fwd_comp f g p => by
      show HoRel R.toRelCat
        (.fwd (R.mon.tensorHom (R.mon.cat.id x) f)
          (.fwd (R.mon.tensorHom (R.mon.cat.id x) g) (zzTensorLeft R x p)))
        (.fwd (R.mon.tensorHom (R.mon.cat.id x) (R.mon.cat.comp g f)) (zzTensorLeft R x p))
      have hcomp : R.mon.tensorHom (R.mon.cat.id x) (R.mon.cat.comp g f) =
          R.mon.cat.comp (R.mon.tensorHom (R.mon.cat.id x) g) (R.mon.tensorHom (R.mon.cat.id x) f) := by
        erw [← R.mon.tensor_comp, R.mon.cat.id_comp]
      rw [hcomp]
      exact HoRel.fwd_comp _ _ (zzTensorLeft R x p)
  | .bwd_fwd w hw p => by
      change HoRel R.toRelCat
        (.fwd (R.mon.tensorHom (R.mon.cat.id x) w)
          (.bwd (R.mon.tensorHom (R.mon.cat.id x) w) (R.W_tensor (R.W_id x) hw) (zzTensorLeft R x p)))
        (zzTensorLeft R x p)
      exact HoRel.bwd_fwd _ _ (zzTensorLeft R x p)
  | .fwd_bwd w hw p => by
      change HoRel R.toRelCat
        (.bwd (R.mon.tensorHom (R.mon.cat.id x) w) (R.W_tensor (R.W_id x) hw)
          (.fwd (R.mon.tensorHom (R.mon.cat.id x) w) (zzTensorLeft R x p)))
        (zzTensorLeft R x p)
      exact HoRel.fwd_bwd _ _ (zzTensorLeft R x p)
  | .cong_fwd f h' => by
      change HoRel R.toRelCat
        (.fwd (R.mon.tensorHom (R.mon.cat.id x) f) _)
        (.fwd (R.mon.tensorHom (R.mon.cat.id x) f) _)
      exact HoRel.cong_fwd _ (zzTensorLeft_hoRel R x h')
  | .cong_bwd w hw h' => by
      change HoRel R.toRelCat
        (.bwd (R.mon.tensorHom (R.mon.cat.id x) w) (R.W_tensor (R.W_id x) hw) _)
        (.bwd (R.mon.tensorHom (R.mon.cat.id x) w) (R.W_tensor (R.W_id x) hw) _)
      exact HoRel.cong_bwd _ _ (zzTensorLeft_hoRel R x h')

private def hoTensorRight (R : RelMonoidalCat) {x₁ y₁ : R.mon.cat.Obj}
    (f : (HoCat R.toRelCat).Hom x₁ y₁) (z : R.mon.cat.Obj) :
    (HoCat R.toRelCat).Hom (R.mon.tensorObj x₁ z) (R.mon.tensorObj y₁ z) :=
  Quot.lift (fun p => Quot.mk (HoRel R.toRelCat) (zzTensorRight R p z))
    (fun _ _ h => Quot.sound (zzTensorRight_hoRel R z h)) f

private def hoTensorLeft (R : RelMonoidalCat) (x : R.mon.cat.Obj) {x₂ y₂ : R.mon.cat.Obj}
    (g : (HoCat R.toRelCat).Hom x₂ y₂) :
    (HoCat R.toRelCat).Hom (R.mon.tensorObj x x₂) (R.mon.tensorObj x y₂) :=
  Quot.lift (fun q => Quot.mk (HoRel R.toRelCat) (zzTensorLeft R x q))
    (fun _ _ h => Quot.sound (zzTensorLeft_hoRel R x h)) g

private theorem hoTensorRight_id (R : RelMonoidalCat) (x z : R.mon.cat.Obj) :
    hoTensorRight R ((HoCat R.toRelCat).id x) z = (HoCat R.toRelCat).id (R.mon.tensorObj x z) :=
  rfl

private theorem hoTensorLeft_id (R : RelMonoidalCat) (x y : R.mon.cat.Obj) :
    hoTensorLeft R x ((HoCat R.toRelCat).id y) = (HoCat R.toRelCat).id (R.mon.tensorObj x y) :=
  rfl

private theorem hoTensorRight_comp (R : RelMonoidalCat) {x y w : R.mon.cat.Obj}
    (g : (HoCat R.toRelCat).Hom y w) (f : (HoCat R.toRelCat).Hom x y) (z : R.mon.cat.Obj) :
    hoTensorRight R ((HoCat R.toRelCat).comp g f) z =
      (HoCat R.toRelCat).comp (hoTensorRight R g z) (hoTensorRight R f z) := by
  induction f using Quot.ind with
  | _ p =>
    induction g using Quot.ind with
    | _ q =>
      exact congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorRight_append R p q z)

private theorem hoTensorLeft_comp (R : RelMonoidalCat) (x : R.mon.cat.Obj)
    {y z w : R.mon.cat.Obj}
    (g : (HoCat R.toRelCat).Hom z w) (f : (HoCat R.toRelCat).Hom y z) :
    hoTensorLeft R x ((HoCat R.toRelCat).comp g f) =
      (HoCat R.toRelCat).comp (hoTensorLeft R x g) (hoTensorLeft R x f) := by
  induction f using Quot.ind with
  | _ p =>
    induction g using Quot.ind with
    | _ q =>
      exact congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorLeft_append R x p q)

private theorem ho_comm_fwd_fwd (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (f : R.mon.cat.Hom x₁ y₁) (g : R.mon.cat.Hom x₂ y₂) :
    (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) g))
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id x₂))) =
    (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id y₂)))
      (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) g)) := by
  have h1 : (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) g))
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id x₂))) =
      hoFwd R.toRelCat (R.mon.cat.comp
        (R.mon.tensorHom (R.mon.cat.id y₁) g)
        (R.mon.tensorHom f (R.mon.cat.id x₂))) :=
    hoFwd_comp R.toRelCat _ _
  have h2 : (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id y₂)))
      (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) g)) =
      hoFwd R.toRelCat (R.mon.cat.comp
        (R.mon.tensorHom f (R.mon.cat.id y₂))
        (R.mon.tensorHom (R.mon.cat.id x₁) g)) :=
    hoFwd_comp R.toRelCat _ _
  have h3 : R.mon.cat.comp (R.mon.tensorHom (R.mon.cat.id y₁) g)
        (R.mon.tensorHom f (R.mon.cat.id x₂)) =
      R.mon.cat.comp (R.mon.tensorHom f (R.mon.cat.id y₂))
        (R.mon.tensorHom (R.mon.cat.id x₁) g) := by
    rw [← R.mon.tensor_comp, ← R.mon.tensor_comp,
        R.mon.cat.id_comp, R.mon.cat.comp_id, R.mon.cat.comp_id, R.mon.cat.id_comp]
  exact h1.trans ((congrArg (hoFwd R.toRelCat) h3).trans h2.symm)

private theorem ho_comm_fwd_bwd (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (f : R.mon.cat.Hom x₁ y₁) (w : R.mon.cat.Hom y₂ x₂) (hw : R.W w) :
    (HoCat R.toRelCat).comp
      (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w) (R.W_tensor (R.W_id y₁) hw))
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id x₂))) =
    (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id y₂)))
      (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w) (R.W_tensor (R.W_id x₁) hw)) :=
  (cat_comm_inv_right (C := HoCat R.toRelCat)
    (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w))
    (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w) (R.W_tensor (R.W_id y₁) hw))
    (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id y₂)))
    (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id x₂)))
    (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w))
    (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w) (R.W_tensor (R.W_id x₁) hw))
    (ho_comm_fwd_fwd R f w)
    (hoBwd_comp_fwd R.toRelCat _ _)
    (hoFwd_comp_bwd R.toRelCat _ _)).symm

private theorem ho_comm_bwd_fwd (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (u : R.mon.cat.Hom y₁ x₁) (hu : R.W u) (g : R.mon.cat.Hom x₂ y₂) :
    (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) g))
      (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)) (R.W_tensor hu (R.W_id x₂))) =
    (HoCat R.toRelCat).comp
      (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)) (R.W_tensor hu (R.W_id y₂)))
      (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) g)) :=
  cat_comm_inv_right (C := HoCat R.toRelCat)
    (hoFwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)))
    (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)) (R.W_tensor hu (R.W_id y₂)))
    (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) g))
    (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) g))
    (hoFwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)))
    (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)) (R.W_tensor hu (R.W_id x₂)))
    (ho_comm_fwd_fwd R u g).symm
    (hoBwd_comp_fwd R.toRelCat _ _)
    (hoFwd_comp_bwd R.toRelCat _ _)

private theorem ho_comm_bwd_bwd (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (u : R.mon.cat.Hom y₁ x₁) (hu : R.W u) (w : R.mon.cat.Hom y₂ x₂) (hw : R.W w) :
    (HoCat R.toRelCat).comp
      (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w) (R.W_tensor (R.W_id y₁) hw))
      (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)) (R.W_tensor hu (R.W_id x₂))) =
    (HoCat R.toRelCat).comp
      (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)) (R.W_tensor hu (R.W_id y₂)))
      (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w) (R.W_tensor (R.W_id x₁) hw)) :=
  (cat_comm_inv_right (C := HoCat R.toRelCat)
    (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w))
    (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w) (R.W_tensor (R.W_id y₁) hw))
    (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)) (R.W_tensor hu (R.W_id y₂)))
    (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)) (R.W_tensor hu (R.W_id x₂)))
    (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w))
    (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w) (R.W_tensor (R.W_id x₁) hw))
    (ho_comm_bwd_fwd R u hu w)
    (hoBwd_comp_fwd R.toRelCat _ _)
    (hoFwd_comp_bwd R.toRelCat _ _)).symm

private theorem ho_comm_fwd_left (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (f : R.mon.cat.Hom x₁ y₁) (q : ZigZag R.toRelCat x₂ y₂) :
    (HoCat R.toRelCat).comp
      (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) q))
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id x₂))) =
    (HoCat R.toRelCat).comp
      (hoFwd R.toRelCat (R.mon.tensorHom f (R.mon.cat.id y₂)))
      (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) q)) :=
  match q with
  | .nil _ => by
      change (HoCat R.toRelCat).comp ((HoCat R.toRelCat).id _) _ =
             (HoCat R.toRelCat).comp _ ((HoCat R.toRelCat).id _)
      exact ((HoCat R.toRelCat).id_comp _).trans ((HoCat R.toRelCat).comp_id _).symm
  | .fwd g rest => by
      have ih := ho_comm_fwd_left R f rest
      have hL : hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) (.fwd g rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) g)) := rfl
      have hR : hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) (.fwd g rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) g)) := rfl
      erw [hL, hR, (HoCat R.toRelCat).assoc, ho_comm_fwd_fwd,
           ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc]
  | .bwd w hw rest => by
      have ih := ho_comm_fwd_left R f rest
      have hL : hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) (.bwd w hw rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w) (R.W_tensor (R.W_id y₁) hw)) := rfl
      have hR : hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) (.bwd w hw rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w) (R.W_tensor (R.W_id x₁) hw)) := rfl
      erw [hL, hR, (HoCat R.toRelCat).assoc, ho_comm_fwd_bwd R f w hw,
           ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc]

private theorem ho_comm_bwd_left (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (u : R.mon.cat.Hom y₁ x₁) (hu : R.W u) (q : ZigZag R.toRelCat x₂ y₂) :
    (HoCat R.toRelCat).comp
      (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) q))
      (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)) (R.W_tensor hu (R.W_id x₂))) =
    (HoCat R.toRelCat).comp
      (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)) (R.W_tensor hu (R.W_id y₂)))
      (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) q)) :=
  match q with
  | .nil _ => by
      change (HoCat R.toRelCat).comp ((HoCat R.toRelCat).id _) _ =
             (HoCat R.toRelCat).comp _ ((HoCat R.toRelCat).id _)
      exact ((HoCat R.toRelCat).id_comp _).trans ((HoCat R.toRelCat).comp_id _).symm
  | .fwd g rest => by
      have ih := ho_comm_bwd_left R u hu rest
      have hL : hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) (.fwd g rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) g)) := rfl
      have hR : hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) (.fwd g rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoFwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) g)) := rfl
      erw [hL, hR, (HoCat R.toRelCat).assoc, ho_comm_bwd_fwd R u hu g,
           ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc]
  | .bwd w hw rest => by
      have ih := ho_comm_bwd_left R u hu rest
      have hL : hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) (.bwd w hw rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id y₁) w) (R.W_tensor (R.W_id y₁) hw)) := rfl
      have hR : hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) (.bwd w hw rest)) =
          (HoCat R.toRelCat).comp (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) rest))
            (hoBwd R.toRelCat (R.mon.tensorHom (R.mon.cat.id x₁) w) (R.W_tensor (R.W_id x₁) hw)) := rfl
      erw [hL, hR, (HoCat R.toRelCat).assoc, ho_comm_bwd_bwd R u hu w hw,
           ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc]

private theorem hoTensorLeft_right_comm_zz (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (p : ZigZag R.toRelCat x₁ y₁) (q : ZigZag R.toRelCat x₂ y₂) :
    (HoCat R.toRelCat).comp
      (hoTensorLeft R y₁ (Quot.mk (HoRel R.toRelCat) q))
      (hoTensorRight R (Quot.mk (HoRel R.toRelCat) p) x₂) =
    (HoCat R.toRelCat).comp
      (hoTensorRight R (Quot.mk (HoRel R.toRelCat) p) y₂)
      (hoTensorLeft R x₁ (Quot.mk (HoRel R.toRelCat) q)) :=
  match p with
  | .nil _ => by
      change (HoCat R.toRelCat).comp _ ((HoCat R.toRelCat).id _) =
             (HoCat R.toRelCat).comp ((HoCat R.toRelCat).id _) _
      erw [(HoCat R.toRelCat).comp_id, (HoCat R.toRelCat).id_comp]
  | .fwd e rest => by
      have ih := hoTensorLeft_right_comm_zz R rest q
      have hR1 : hoTensorRight R (Quot.mk (HoRel R.toRelCat) (.fwd e rest)) x₂ =
          (HoCat R.toRelCat).comp (hoTensorRight R (Quot.mk (HoRel R.toRelCat) rest) x₂)
            (hoFwd R.toRelCat (R.mon.tensorHom e (R.mon.cat.id x₂))) := rfl
      have hR2 : hoTensorRight R (Quot.mk (HoRel R.toRelCat) (.fwd e rest)) y₂ =
          (HoCat R.toRelCat).comp (hoTensorRight R (Quot.mk (HoRel R.toRelCat) rest) y₂)
            (hoFwd R.toRelCat (R.mon.tensorHom e (R.mon.cat.id y₂))) := rfl
      erw [hR1, hR2, ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc,
           ho_comm_fwd_left R e q, ← (HoCat R.toRelCat).assoc]
  | .bwd u hu rest => by
      have ih := hoTensorLeft_right_comm_zz R rest q
      have hR1 : hoTensorRight R (Quot.mk (HoRel R.toRelCat) (.bwd u hu rest)) x₂ =
          (HoCat R.toRelCat).comp (hoTensorRight R (Quot.mk (HoRel R.toRelCat) rest) x₂)
            (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id x₂)) (R.W_tensor hu (R.W_id x₂))) := rfl
      have hR2 : hoTensorRight R (Quot.mk (HoRel R.toRelCat) (.bwd u hu rest)) y₂ =
          (HoCat R.toRelCat).comp (hoTensorRight R (Quot.mk (HoRel R.toRelCat) rest) y₂)
            (hoBwd R.toRelCat (R.mon.tensorHom u (R.mon.cat.id y₂)) (R.W_tensor hu (R.W_id y₂))) := rfl
      erw [hR1, hR2, ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc,
           ho_comm_bwd_left R u hu q, ← (HoCat R.toRelCat).assoc]

private theorem hoTensorLeft_right_comm (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (f : (HoCat R.toRelCat).Hom x₁ y₁) (g : (HoCat R.toRelCat).Hom x₂ y₂) :
    (HoCat R.toRelCat).comp (hoTensorLeft R y₁ g) (hoTensorRight R f x₂) =
      (HoCat R.toRelCat).comp (hoTensorRight R f y₂) (hoTensorLeft R x₁ g) := by
  induction g using Quot.ind with
  | _ q =>
    induction f using Quot.ind with
    | _ p =>
      exact hoTensorLeft_right_comm_zz R p q

private def hoTensorHom (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.mon.cat.Obj}
    (f : (HoCat R.toRelCat).Hom x₁ y₁) (g : (HoCat R.toRelCat).Hom x₂ y₂) :
    (HoCat R.toRelCat).Hom (R.mon.tensorObj x₁ x₂) (R.mon.tensorObj y₁ y₂) :=
  (HoCat R.toRelCat).comp (hoTensorLeft R y₁ g) (hoTensorRight R f x₂)

private theorem zzTensorRight_right_assoc (R : RelMonoidalCat)
    {x₁ y₁ : R.mon.cat.Obj} (p : ZigZag R.toRelCat x₁ y₁) (x₂ x₃ : R.mon.cat.Obj) :
    zzCast (R := R.toRelCat) (R.mon.tensor_assoc x₁ x₂ x₃) (R.mon.tensor_assoc y₁ x₂ x₃)
      (zzTensorRight R (zzTensorRight R p x₂) x₃) =
    zzTensorRight R p (R.mon.tensorObj x₂ x₃) :=
  match p with
  | .nil z => zzCast_nil (R := R.toRelCat) (R.mon.tensor_assoc z x₂ x₃)
  | .fwd f rest => by
      have ih := zzTensorRight_right_assoc R rest x₂ x₃
      erw [zzTensorRight, zzTensorRight,
           zzCast_fwd (R := R.toRelCat) (R.mon.tensor_assoc _ x₂ x₃) (R.mon.tensor_assoc _ x₂ x₃)
             (R.mon.tensor_assoc y₁ x₂ x₃),
           R.mon.tensorHom_assoc, R.mon.tensor_id, ih]
  | .bwd w hw rest => by
      have ih := zzTensorRight_right_assoc R rest x₂ x₃
      erw [zzTensorRight, zzTensorRight,
           zzCast_bwd (R := R.toRelCat) (R.mon.tensor_assoc _ x₂ x₃) (R.mon.tensor_assoc _ x₂ x₃)
             (R.mon.tensor_assoc y₁ x₂ x₃)]
      exact zz_bwd_congr (R := R.toRelCat)
        ((R.mon.tensorHom_assoc w (R.mon.cat.id x₂) (R.mon.cat.id x₃)).trans
          (congrArg (R.mon.tensorHom w) (R.mon.tensor_id x₂ x₃))) _ _ ih

private theorem zzTensorLeft_right_assoc (R : RelMonoidalCat)
    (y₁ : R.mon.cat.Obj) {x₂ y₂ : R.mon.cat.Obj} (q : ZigZag R.toRelCat x₂ y₂) (x₃ : R.mon.cat.Obj) :
    zzCast (R := R.toRelCat) (R.mon.tensor_assoc y₁ x₂ x₃) (R.mon.tensor_assoc y₁ y₂ x₃)
      (zzTensorRight R (zzTensorLeft R y₁ q) x₃) =
    zzTensorLeft R y₁ (zzTensorRight R q x₃) :=
  match q with
  | .nil z => zzCast_nil (R := R.toRelCat) (R.mon.tensor_assoc y₁ z x₃)
  | .fwd g rest => by
      have ih := zzTensorLeft_right_assoc R y₁ rest x₃
      erw [zzTensorLeft, zzTensorRight,
           zzCast_fwd (R := R.toRelCat) (R.mon.tensor_assoc y₁ _ x₃) (R.mon.tensor_assoc y₁ _ x₃)
             (R.mon.tensor_assoc y₁ y₂ x₃),
           R.mon.tensorHom_assoc, ih]
      rfl
  | .bwd w hw rest => by
      have ih := zzTensorLeft_right_assoc R y₁ rest x₃
      erw [zzTensorLeft, zzTensorRight,
           zzCast_bwd (R := R.toRelCat) (R.mon.tensor_assoc y₁ _ x₃) (R.mon.tensor_assoc y₁ _ x₃)
             (R.mon.tensor_assoc y₁ y₂ x₃)]
      exact zz_bwd_congr (R := R.toRelCat)
        (R.mon.tensorHom_assoc (R.mon.cat.id y₁) w (R.mon.cat.id x₃)) _ _ ih

private theorem zzTensorLeft_left_assoc (R : RelMonoidalCat)
    (y₁ y₂ : R.mon.cat.Obj) {x₃ y₃ : R.mon.cat.Obj} (r : ZigZag R.toRelCat x₃ y₃) :
    zzCast (R := R.toRelCat) (R.mon.tensor_assoc y₁ y₂ x₃) (R.mon.tensor_assoc y₁ y₂ y₃)
      (zzTensorLeft R (R.mon.tensorObj y₁ y₂) r) =
    zzTensorLeft R y₁ (zzTensorLeft R y₂ r) :=
  match r with
  | .nil z => zzCast_nil (R := R.toRelCat) (R.mon.tensor_assoc y₁ y₂ z)
  | .fwd h rest => by
      have ih := zzTensorLeft_left_assoc R y₁ y₂ rest
      erw [zzTensorLeft,
           zzCast_fwd (R := R.toRelCat) (R.mon.tensor_assoc y₁ y₂ _) (R.mon.tensor_assoc y₁ y₂ _)
             (R.mon.tensor_assoc y₁ y₂ y₃),
           ← R.mon.tensor_id, R.mon.tensorHom_assoc, ih]
      rfl
  | .bwd w hw rest => by
      have ih := zzTensorLeft_left_assoc R y₁ y₂ rest
      erw [zzTensorLeft,
           zzCast_bwd (R := R.toRelCat) (R.mon.tensor_assoc y₁ y₂ _) (R.mon.tensor_assoc y₁ y₂ _)
             (R.mon.tensor_assoc y₁ y₂ y₃)]
      have hcast : homCast (C := R.mon.cat) (R.mon.tensor_assoc y₁ y₂ _) (R.mon.tensor_assoc y₁ y₂ _)
          (R.mon.tensorHom (R.mon.cat.id (R.mon.tensorObj y₁ y₂)) w) =
          R.mon.tensorHom (R.mon.cat.id y₁) (R.mon.tensorHom (R.mon.cat.id y₂) w) := by
        erw [← R.mon.tensor_id, R.mon.tensorHom_assoc]
      exact zz_bwd_congr (R := R.toRelCat) hcast _ _ ih

private theorem zzTensorLeft_unit (R : RelMonoidalCat)
    {x y : R.mon.cat.Obj} (p : ZigZag R.toRelCat x y) :
    zzCast (R := R.toRelCat) (R.mon.left_unit x) (R.mon.left_unit y)
      (zzTensorLeft R R.mon.unit p) = p :=
  match p with
  | .nil z => zzCast_nil (R := R.toRelCat) (R.mon.left_unit z)
  | .fwd f rest => by
      have ih := zzTensorLeft_unit R rest
      erw [zzTensorLeft,
           zzCast_fwd (R := R.toRelCat) (R.mon.left_unit _) (R.mon.left_unit _) (R.mon.left_unit y),
           R.mon.tensorHom_left_unit, ih]
  | .bwd w hw rest => by
      have ih := zzTensorLeft_unit R rest
      erw [zzTensorLeft,
           zzCast_bwd (R := R.toRelCat) (R.mon.left_unit _) (R.mon.left_unit _) (R.mon.left_unit y)]
      exact zz_bwd_congr (R := R.toRelCat) (R.mon.tensorHom_left_unit w) _ _ ih

private theorem zzTensorRight_unit (R : RelMonoidalCat)
    {x y : R.mon.cat.Obj} (p : ZigZag R.toRelCat x y) :
    zzCast (R := R.toRelCat) (R.mon.right_unit x) (R.mon.right_unit y)
      (zzTensorRight R p R.mon.unit) = p :=
  match p with
  | .nil z => zzCast_nil (R := R.toRelCat) (R.mon.right_unit z)
  | .fwd f rest => by
      have ih := zzTensorRight_unit R rest
      erw [zzTensorRight,
           zzCast_fwd (R := R.toRelCat) (R.mon.right_unit _) (R.mon.right_unit _) (R.mon.right_unit y),
           R.mon.tensorHom_right_unit, ih]
  | .bwd w hw rest => by
      have ih := zzTensorRight_unit R rest
      erw [zzTensorRight,
           zzCast_bwd (R := R.toRelCat) (R.mon.right_unit _) (R.mon.right_unit _) (R.mon.right_unit y)]
      exact zz_bwd_congr (R := R.toRelCat) (R.mon.tensorHom_right_unit w) _ _ ih

private def hoMonCat (R : RelMonoidalCat) : StrictMonCat where
  cat := HoCat R.toRelCat
  unit := R.mon.unit
  tensorObj := R.mon.tensorObj
  tensorHom := fun f g => hoTensorHom R f g
  tensor_id := fun x y => by
    change (HoCat R.toRelCat).comp (hoTensorLeft R x ((HoCat R.toRelCat).id y))
             (hoTensorRight R ((HoCat R.toRelCat).id x) y) =
           (HoCat R.toRelCat).id (R.mon.tensorObj x y)
    erw [hoTensorLeft_id, hoTensorRight_id, (HoCat R.toRelCat).id_comp]
  tensor_comp := fun {x₁ y₁ z₁ x₂ y₂ z₂} g₁ f₁ g₂ f₂ => by
    change (HoCat R.toRelCat).comp
             (hoTensorLeft R z₁ ((HoCat R.toRelCat).comp g₂ f₂))
             (hoTensorRight R ((HoCat R.toRelCat).comp g₁ f₁) x₂) =
           (HoCat R.toRelCat).comp
             ((HoCat R.toRelCat).comp (hoTensorLeft R z₁ g₂) (hoTensorRight R g₁ y₂))
             ((HoCat R.toRelCat).comp (hoTensorLeft R y₁ f₂) (hoTensorRight R f₁ x₂))
    erw [hoTensorLeft_comp, hoTensorRight_comp,
         (HoCat R.toRelCat).assoc,
         ← (HoCat R.toRelCat).assoc (hoTensorLeft R z₁ f₂) (hoTensorRight R g₁ x₂) (hoTensorRight R f₁ x₂),
         hoTensorLeft_right_comm R g₁ f₂,
         (HoCat R.toRelCat).assoc,
         ← (HoCat R.toRelCat).assoc]
  tensor_assoc := R.mon.tensor_assoc
  left_unit := R.mon.left_unit
  right_unit := R.mon.right_unit
  tensorHom_assoc := fun {x₁ y₁ x₂ y₂ x₃ y₃} f g h => by
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        induction h using Quot.ind with
        | _ r =>
          change homCast (C := HoCat R.toRelCat)
                   (R.mon.tensor_assoc x₁ x₂ x₃) (R.mon.tensor_assoc y₁ y₂ y₃)
                   ((HoCat R.toRelCat).comp
                     (hoTensorLeft R (R.mon.tensorObj y₁ y₂) (Quot.mk _ r))
                     (hoTensorRight R
                       ((HoCat R.toRelCat).comp
                         (hoTensorLeft R y₁ (Quot.mk _ q))
                         (hoTensorRight R (Quot.mk _ p) x₂)) x₃)) =
                 (HoCat R.toRelCat).comp
                   (hoTensorLeft R y₁
                     ((HoCat R.toRelCat).comp
                       (hoTensorLeft R y₂ (Quot.mk _ r))
                       (hoTensorRight R (Quot.mk _ q) x₃)))
                   (hoTensorRight R (Quot.mk _ p) (R.mon.tensorObj x₂ x₃))
          erw [hoTensorRight_comp, hoTensorLeft_comp,
               homCast_comp (C := HoCat R.toRelCat)
                 (R.mon.tensor_assoc x₁ x₂ x₃) (R.mon.tensor_assoc y₁ y₂ x₃)
                 (R.mon.tensor_assoc y₁ y₂ y₃),
               homCast_comp (C := HoCat R.toRelCat)
                 (R.mon.tensor_assoc x₁ x₂ x₃) (R.mon.tensor_assoc y₁ x₂ x₃)
                 (R.mon.tensor_assoc y₁ y₂ x₃)]
          have h1 : homCast (C := HoCat R.toRelCat)
              (R.mon.tensor_assoc x₁ x₂ x₃) (R.mon.tensor_assoc y₁ x₂ x₃)
              (hoTensorRight R (hoTensorRight R (Quot.mk _ p) x₂) x₃) =
              hoTensorRight R (Quot.mk _ p) (R.mon.tensorObj x₂ x₃) :=
            (hoCast_mk _ _ _).trans
              (congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorRight_right_assoc R p x₂ x₃))
          have h2 : homCast (C := HoCat R.toRelCat)
              (R.mon.tensor_assoc y₁ x₂ x₃) (R.mon.tensor_assoc y₁ y₂ x₃)
              (hoTensorRight R (hoTensorLeft R y₁ (Quot.mk _ q)) x₃) =
              hoTensorLeft R y₁ (hoTensorRight R (Quot.mk _ q) x₃) :=
            (hoCast_mk _ _ _).trans
              (congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorLeft_right_assoc R y₁ q x₃))
          have h3 : homCast (C := HoCat R.toRelCat)
              (R.mon.tensor_assoc y₁ y₂ x₃) (R.mon.tensor_assoc y₁ y₂ y₃)
              (hoTensorLeft R (R.mon.tensorObj y₁ y₂) (Quot.mk _ r)) =
              hoTensorLeft R y₁ (hoTensorLeft R y₂ (Quot.mk _ r)) :=
            (hoCast_mk _ _ _).trans
              (congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorLeft_left_assoc R y₁ y₂ r))
          erw [h1, h2, h3, (HoCat R.toRelCat).assoc]
  tensorHom_left_unit := fun {x y} f => by
    induction f using Quot.ind with
    | _ p =>
      change homCast (C := HoCat R.toRelCat) (R.mon.left_unit x) (R.mon.left_unit y)
               ((HoCat R.toRelCat).comp
                 (hoTensorLeft R R.mon.unit (Quot.mk _ p))
                 (hoTensorRight R ((HoCat R.toRelCat).id R.mon.unit) x)) =
             Quot.mk (HoRel R.toRelCat) p
      erw [hoTensorRight_id, (HoCat R.toRelCat).comp_id]
      exact (hoCast_mk _ _ _).trans (congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorLeft_unit R p))
  tensorHom_right_unit := fun {x y} f => by
    induction f using Quot.ind with
    | _ p =>
      change homCast (C := HoCat R.toRelCat) (R.mon.right_unit x) (R.mon.right_unit y)
               ((HoCat R.toRelCat).comp
                 (hoTensorLeft R y ((HoCat R.toRelCat).id R.mon.unit))
                 (hoTensorRight R (Quot.mk _ p) R.mon.unit)) =
             Quot.mk (HoRel R.toRelCat) p
      erw [hoTensorLeft_id, (HoCat R.toRelCat).id_comp]
      exact (hoCast_mk _ _ _).trans (congrArg (Quot.mk (HoRel R.toRelCat)) (zzTensorRight_unit R p))

/-! ## Section 3: Induced Strict Monoidal Structure on `pi0Cat X` & Relative Tensor Functor -/

private def toZero1 : SimplexMap 1 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

private theorem comp_toZero1_face1 :
    SimplexMap.comp toZero1 SimplexMap.face1 = SimplexMap.id 0 := by
  change SimplexMap.mk _ _ = SimplexMap.mk _ _
  congr 1; funext i
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm

private theorem comp_toZero1_face0 :
    SimplexMap.comp toZero1 SimplexMap.face0 = SimplexMap.id 0 := by
  change SimplexMap.mk _ _ = SimplexMap.mk _ _
  congr 1; funext i
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm

private theorem pi0Cast_mk {X : SimpMonoidalCat} {x₁ x₂ y₁ y₂ : X.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : X.Hom 0 x₁ y₁) :
    homCast (C := pi0Cat X) hx hy (Quot.mk (SimpHomEdge X) f) =
      Quot.mk (SimpHomEdge X) (hx ▸ hy ▸ f) := by
  subst hx; subst hy; rfl

private def pi0TensorHom (X : SimpMonoidalCat) {x₁ y₁ x₂ y₂ : X.Obj}
    (f : (pi0Cat X).Hom x₁ y₁) (g : (pi0Cat X).Hom x₂ y₂) :
    (pi0Cat X).Hom (X.tensorObj x₁ x₂) (X.tensorObj y₁ y₂) :=
  Quot.lift (fun f0 =>
    Quot.lift (fun g0 => Quot.mk (SimpHomEdge X) (X.tensorHom f0 g0))
      (fun _ _ ⟨e, h1, h0⟩ =>
        Quot.sound ⟨X.tensorHom (X.reindex toZero1 f0) e,
          by rw [X.tensor_reindex, ← X.reindex_comp, comp_toZero1_face1, X.reindex_id, h1],
          by rw [X.tensor_reindex, ← X.reindex_comp, comp_toZero1_face0, X.reindex_id, h0]⟩) g)
    (fun _ _ ⟨e, h1, h0⟩ => by
      induction g using Quot.ind with
      | _ g0 =>
        exact Quot.sound ⟨X.tensorHom e (X.reindex toZero1 g0),
          by rw [X.tensor_reindex, ← X.reindex_comp, comp_toZero1_face1, X.reindex_id, h1],
          by rw [X.tensor_reindex, ← X.reindex_comp, comp_toZero1_face0, X.reindex_id, h0]⟩) f

private def pi0MonCat (X : SimpMonoidalCat) : StrictMonCat where
  cat := pi0Cat X
  unit := X.unit
  tensorObj := X.tensorObj
  tensorHom := fun f g => pi0TensorHom X f g
  tensor_id := fun x y => congrArg (Quot.mk (SimpHomEdge X)) (X.tensor_id 0 x y)
  tensor_comp := fun g₁ f₁ g₂ f₂ => by
    induction f₁ using Quot.ind with
    | _ f1 =>
      induction g₁ using Quot.ind with
      | _ g1 =>
        induction f₂ using Quot.ind with
        | _ f2 =>
          induction g₂ using Quot.ind with
          | _ g2 =>
            exact congrArg (Quot.mk (SimpHomEdge X)) (X.tensor_comp g1 f1 g2 f2)
  tensor_assoc := X.tensor_assoc
  left_unit := X.left_unit
  right_unit := X.right_unit
  tensorHom_assoc := fun f g h => by
    induction f using Quot.ind with
    | _ f0 =>
      induction g using Quot.ind with
      | _ g0 =>
        induction h using Quot.ind with
        | _ h0 =>
          exact (pi0Cast_mk _ _ _).trans
            (congrArg (Quot.mk (SimpHomEdge X)) (X.tensorHom_assoc f0 g0 h0))
  tensorHom_left_unit := fun f => by
    induction f using Quot.ind with
    | _ f0 =>
      exact (pi0Cast_mk _ _ _).trans
        (congrArg (Quot.mk (SimpHomEdge X)) (X.tensorHom_left_unit f0))
  tensorHom_right_unit := fun f => by
    induction f using Quot.ind with
    | _ f0 =>
      exact (pi0Cast_mk _ _ _).trans
        (congrArg (Quot.mk (SimpHomEdge X)) (X.tensorHom_right_unit f0))

private def relTensorFunctor (X : SimpMonoidalCat) :
    RelFunctor (relCatOfSimpProd X) (relCatOfSimpMon X) where
  toFunctor :=
    { obj := fun a => (a.1, X.tensorObj a.2.1 a.2.2)
      map := fun af => (af.1, X.tensorHom af.2.1 af.2.2)
      map_id := fun a => by
        show (SimplexMap.id a.1, X.tensorHom (X.id a.1 a.2.1) (X.id a.1 a.2.2)) =
             (SimplexMap.id a.1, X.id a.1 (X.tensorObj a.2.1 a.2.2))
        rw [X.tensor_id]
      map_comp := fun bg af => by
        show (SimplexMap.comp af.1 bg.1,
              X.tensorHom (X.comp bg.2.1 (X.reindex bg.1 af.2.1))
                          (X.comp bg.2.2 (X.reindex bg.1 af.2.2))) =
             (SimplexMap.comp af.1 bg.1,
              X.comp (X.tensorHom bg.2.1 bg.2.2)
                     (X.reindex bg.1 (X.tensorHom af.2.1 af.2.2)))
        rw [X.tensor_reindex, X.tensor_comp] }
  map_W := fun hf => by
    cases hf with
    | cart m n x y α =>
      show RelSimpW X (a := (m, X.tensorObj x y)) (b := (n, X.tensorObj x y))
        (α, X.tensorHom (X.id n x) (X.id n y))
      rw [X.tensor_id]
      exact RelSimpW.cart m n (X.tensorObj x y) α

/-! ## Section 4: Thin-Hom Stabilization Theorem (Part 3d, also used for Part 2a) -/

private theorem thin_hom_braiding (M : StrictMonCat)
    (hsub : ∀ (x y : M.cat.Obj) (f g : M.cat.Hom x y), f = g)
    (β : ∀ x y : M.cat.Obj, M.cat.Hom (M.tensorObj x y) (M.tensorObj y x)) :
    ∃ B : Braiding M, B.beta = β ∧ B.IsSymmetric :=
  ⟨{ beta := β
     betaInv := fun x y => β y x
     left_inv := fun _ _ => hsub _ _ _ _
     right_inv := fun _ _ => hsub _ _ _ _
     nat := fun _ _ => hsub _ _ _ _
     hex1 := fun _ _ _ => hsub _ _ _ _
     hex2 := fun _ _ _ => hsub _ _ _ _ },
   rfl,
   fun _ _ => hsub _ _ _ _⟩

/-! ## Section 5: `wordInvRelMon` — Symmetric on `Ho`, No On-the-Nose Braiding (Part 2a–2b) -/

private theorem countFalse_append (u v : List Bool) :
    countFalse (u ++ v) = countFalse u + countFalse v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    cases b
    · show countFalse (u ++ v) + 1 = (countFalse u + 1) + countFalse v; rw [ih]; omega
    · exact ih

private theorem countTrue_append (u v : List Bool) :
    countTrue (u ++ v) = countTrue u + countTrue v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    cases b
    · exact ih
    · show countTrue (u ++ v) + 1 = (countTrue u + 1) + countTrue v; rw [ih]; omega

private theorem invCount_append (u v : List Bool) :
    invCount (u ++ v) = invCount u + invCount v + countTrue u * countFalse v := by
  induction u with
  | nil =>
    show invCount v = 0 + invCount v + 0 * countFalse v
    rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  | cons b u ih =>
    cases b
    · exact ih
    · show countFalse (u ++ v) + invCount (u ++ v) =
           (countFalse u + invCount u) + invCount v + (countTrue u + 1) * countFalse v
      rw [countFalse_append, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem countFalse_replicate_false (k : Nat) :
    countFalse (List.replicate k false) = k := by
  induction k with
  | zero => rfl
  | succ k ih => show countFalse (List.replicate k false) + 1 = k + 1; rw [ih]

private theorem countTrue_replicate_false (k : Nat) :
    countTrue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem countFalse_replicate_true (k : Nat) :
    countFalse (List.replicate k true) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem countTrue_replicate_true (k : Nat) :
    countTrue (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ k ih => show countTrue (List.replicate k true) + 1 = k + 1; rw [ih]

private theorem invCount_replicate_false (k : Nat) :
    invCount (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem invCount_replicate_true (k : Nat) :
    invCount (List.replicate k true) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show countFalse (List.replicate k true) + invCount (List.replicate k true) = 0
    rw [countFalse_replicate_true, ih]

private def sortedWord (u : List Bool) : List Bool :=
  List.replicate (countFalse u) false ++ List.replicate (countTrue u) true

private theorem countFalse_sortedWord (u : List Bool) :
    countFalse (sortedWord u) = countFalse u := by
  rw [sortedWord, countFalse_append, countFalse_replicate_false, countFalse_replicate_true,
      Nat.add_zero]

private theorem countTrue_sortedWord (u : List Bool) :
    countTrue (sortedWord u) = countTrue u := by
  rw [sortedWord, countTrue_append, countTrue_replicate_false, countTrue_replicate_true,
      Nat.zero_add]

private theorem invCount_sortedWord (u : List Bool) :
    invCount (sortedWord u) = 0 := by
  rw [sortedWord, invCount_append, invCount_replicate_false, invCount_replicate_true,
      countTrue_replicate_false, Nat.zero_mul]

private def fromSorted (u : List Bool) :
    wordInvRelMon.mon.cat.Hom (sortedWord u) u :=
  ⟨⟨countFalse_sortedWord u, countTrue_sortedWord u,
    by rw [invCount_sortedWord]; exact Nat.zero_le _⟩⟩

private theorem sortedWord_eq_of_hom {u v : List Bool}
    (f : wordInvRelMon.mon.cat.Hom u v) : sortedWord u = sortedWord v := by
  rw [sortedWord, sortedWord, f.down.1, f.down.2.1]

private theorem sortedWord_eq_of_zz {u v : List Bool}
    (p : ZigZag wordInvRelMon.toRelCat u v) : sortedWord u = sortedWord v :=
  match p with
  | .nil _ => rfl
  | .fwd f rest => (sortedWord_eq_of_hom f).trans (sortedWord_eq_of_zz rest)
  | .bwd w _ rest => (sortedWord_eq_of_hom w).symm.trans (sortedWord_eq_of_zz rest)

private def canonWordHom {u v : List Bool} (h : sortedWord u = sortedWord v) :
    (HoCat wordInvRelMon.toRelCat).Hom u v :=
  (HoCat wordInvRelMon.toRelCat).comp
    (hoFwd wordInvRelMon.toRelCat (fromSorted v))
    (homCast (C := HoCat wordInvRelMon.toRelCat) rfl h
      (hoBwd wordInvRelMon.toRelCat (fromSorted u) trivial))

private theorem wordInv_hom_eq {a b : List Bool}
    (f g : wordInvRelMon.mon.cat.Hom a b) : f = g := by
  cases f; cases g; rfl

private theorem hoFwd_homCast {R : RelCat} {x₁ x₂ y₁ y₂ : R.cat.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : R.cat.Hom x₁ y₁) :
    hoFwd R (homCast (C := R.cat) hx hy f) = homCast (C := HoCat R) hx hy (hoFwd R f) := by
  subst hx; subst hy; rfl

private theorem hoBwd_comp_homCast_fwd {R : RelCat} {a b c d : R.cat.Obj}
    (h : a = b) (w : R.cat.Hom b c) (hw : R.W w) (g : (HoCat R).Hom d a) :
    (HoCat R).comp
      ((HoCat R).comp (hoBwd R w hw) (homCast (C := HoCat R) h.symm rfl (hoFwd R w))) g =
    homCast (C := HoCat R) rfl h g := by
  subst h
  erw [homCast_rfl, homCast_rfl, hoBwd_comp_fwd, (HoCat R).id_comp]

private theorem hoBwd_bwd_cancel {R : RelCat} {a b c d : R.cat.Obj}
    (h : a = b) (w : R.cat.Hom c d) (hw : R.W w)
    (u : R.cat.Hom a c) (hu : R.W u) (v : R.cat.Hom b d) (hv : R.W v)
    (htri : (HoCat R).comp (hoFwd R w) (hoFwd R u) =
            homCast (C := HoCat R) h.symm rfl (hoFwd R v)) :
    (HoCat R).comp
      ((HoCat R).comp (hoBwd R u hu)
        ((HoCat R).comp (hoBwd R w hw) (hoFwd R v)))
      (hoBwd R v hv) =
    homCast (C := HoCat R) rfl h.symm (hoBwd R v hv) := by
  subst h
  erw [homCast_rfl] at htri ⊢
  erw [← htri, ← (HoCat R).assoc (hoBwd R w hw), hoBwd_comp_fwd, (HoCat R).id_comp,
       hoBwd_comp_fwd, (HoCat R).id_comp]

private theorem zz_eq_canonWordHom {u v : List Bool}
    (p : ZigZag wordInvRelMon.toRelCat u v) :
    Quot.mk (HoRel wordInvRelMon.toRelCat) p = canonWordHom (sortedWord_eq_of_zz p) :=
  match p with
  | .nil z =>
      (hoFwd_comp_bwd wordInvRelMon.toRelCat (fromSorted z) trivial).symm
  | @ZigZag.fwd _ x y z f rest => by
      have ih := zz_eq_canonWordHom rest
      have hxy : sortedWord x = sortedWord y := sortedWord_eq_of_hom f
      have hyz : sortedWord y = sortedWord z := sortedWord_eq_of_zz rest
      rw [ho_mk_fwd, ih]
      change (HoCat wordInvRelMon.toRelCat).comp
        ((HoCat wordInvRelMon.toRelCat).comp
          (hoFwd wordInvRelMon.toRelCat (fromSorted z))
          (homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyz
            (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)))
        (hoFwd wordInvRelMon.toRelCat f) =
        (HoCat wordInvRelMon.toRelCat).comp
          (hoFwd wordInvRelMon.toRelCat (fromSorted z))
          (homCast (C := HoCat wordInvRelMon.toRelCat) rfl (hxy.trans hyz)
            (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial))
      erw [(HoCat wordInvRelMon.toRelCat).assoc]
      apply congrArg ((HoCat wordInvRelMon.toRelCat).comp _)
      have htri : (HoCat wordInvRelMon.toRelCat).comp
          (hoFwd wordInvRelMon.toRelCat f)
          (hoFwd wordInvRelMon.toRelCat (fromSorted x)) =
          homCast (C := HoCat wordInvRelMon.toRelCat) hxy.symm rfl
            (hoFwd wordInvRelMon.toRelCat (fromSorted y)) :=
        (hoFwd_comp wordInvRelMon.toRelCat f (fromSorted x)).trans
          ((congrArg (hoFwd wordInvRelMon.toRelCat)
              (wordInv_hom_eq _ (homCast (C := wordInvRelMon.mon.cat) hxy.symm rfl (fromSorted y)))).trans
            (hoFwd_homCast (R := wordInvRelMon.toRelCat) hxy.symm rfl (fromSorted y)))
      have hstep : (HoCat wordInvRelMon.toRelCat).comp
          (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
          (hoFwd wordInvRelMon.toRelCat f) =
          homCast (C := HoCat wordInvRelMon.toRelCat) rfl hxy
            (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) := by
        calc
          (HoCat wordInvRelMon.toRelCat).comp
            (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
            (hoFwd wordInvRelMon.toRelCat f)
            = (HoCat wordInvRelMon.toRelCat).comp
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
                  (hoFwd wordInvRelMon.toRelCat f))
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoFwd wordInvRelMon.toRelCat (fromSorted x))
                  (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial)) := by
                erw [hoFwd_comp_bwd, (HoCat wordInvRelMon.toRelCat).comp_id]
          _ = (HoCat wordInvRelMon.toRelCat).comp
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
                  ((HoCat wordInvRelMon.toRelCat).comp
                    (hoFwd wordInvRelMon.toRelCat f)
                    (hoFwd wordInvRelMon.toRelCat (fromSorted x))))
                (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) := by
                erw [(HoCat wordInvRelMon.toRelCat).assoc]
          _ = (HoCat wordInvRelMon.toRelCat).comp
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
                  (homCast (C := HoCat wordInvRelMon.toRelCat) hxy.symm rfl
                    (hoFwd wordInvRelMon.toRelCat (fromSorted y))))
                (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) := by rw [htri]
          _ = homCast (C := HoCat wordInvRelMon.toRelCat) rfl hxy
                (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) :=
                hoBwd_comp_homCast_fwd (R := wordInvRelMon.toRelCat) hxy (fromSorted y) trivial
                  (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial)
      have hcast_comp : (HoCat wordInvRelMon.toRelCat).comp
          (homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyz
            (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial))
          (hoFwd wordInvRelMon.toRelCat f) =
          homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyz
            ((HoCat wordInvRelMon.toRelCat).comp
              (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
              (hoFwd wordInvRelMon.toRelCat f)) :=
        (homCast_comp (C := HoCat wordInvRelMon.toRelCat) rfl rfl hyz _ _).symm
      erw [hcast_comp, hstep, homCast_trans]
  | @ZigZag.bwd _ x y z w hw rest => by
      have ih := zz_eq_canonWordHom rest
      have hyx : sortedWord y = sortedWord x := sortedWord_eq_of_hom w
      have hyz : sortedWord y = sortedWord z := sortedWord_eq_of_zz rest
      rw [ho_mk_bwd, ih]
      change (HoCat wordInvRelMon.toRelCat).comp
        ((HoCat wordInvRelMon.toRelCat).comp
          (hoFwd wordInvRelMon.toRelCat (fromSorted z))
          (homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyz
            (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)))
        (hoBwd wordInvRelMon.toRelCat w hw) =
        (HoCat wordInvRelMon.toRelCat).comp
          (hoFwd wordInvRelMon.toRelCat (fromSorted z))
          (homCast (C := HoCat wordInvRelMon.toRelCat) rfl (hyx.symm.trans hyz)
            (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial))
      erw [(HoCat wordInvRelMon.toRelCat).assoc]
      apply congrArg ((HoCat wordInvRelMon.toRelCat).comp _)
      have htri : (HoCat wordInvRelMon.toRelCat).comp
          (hoFwd wordInvRelMon.toRelCat w)
          (hoFwd wordInvRelMon.toRelCat (fromSorted y)) =
          homCast (C := HoCat wordInvRelMon.toRelCat) hyx.symm rfl
            (hoFwd wordInvRelMon.toRelCat (fromSorted x)) :=
        (hoFwd_comp wordInvRelMon.toRelCat w (fromSorted y)).trans
          ((congrArg (hoFwd wordInvRelMon.toRelCat)
              (wordInv_hom_eq _ (homCast (C := wordInvRelMon.mon.cat) hyx.symm rfl (fromSorted x)))).trans
            (hoFwd_homCast (R := wordInvRelMon.toRelCat) hyx.symm rfl (fromSorted x)))
      have hstep : (HoCat wordInvRelMon.toRelCat).comp
          (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
          (hoBwd wordInvRelMon.toRelCat w hw) =
          homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyx.symm
            (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) := by
        calc
          (HoCat wordInvRelMon.toRelCat).comp
            (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
            (hoBwd wordInvRelMon.toRelCat w hw)
            = (HoCat wordInvRelMon.toRelCat).comp
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
                  (hoBwd wordInvRelMon.toRelCat w hw))
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoFwd wordInvRelMon.toRelCat (fromSorted x))
                  (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial)) := by
                erw [hoFwd_comp_bwd, (HoCat wordInvRelMon.toRelCat).comp_id]
          _ = (HoCat wordInvRelMon.toRelCat).comp
                ((HoCat wordInvRelMon.toRelCat).comp
                  (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
                  ((HoCat wordInvRelMon.toRelCat).comp
                    (hoBwd wordInvRelMon.toRelCat w hw)
                    (hoFwd wordInvRelMon.toRelCat (fromSorted x))))
                (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) := by
                erw [(HoCat wordInvRelMon.toRelCat).assoc]
          _ = homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyx.symm
                (hoBwd wordInvRelMon.toRelCat (fromSorted x) trivial) :=
                hoBwd_bwd_cancel hyx w hw (fromSorted y) trivial (fromSorted x) trivial htri
      have hcast_comp : (HoCat wordInvRelMon.toRelCat).comp
          (homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyz
            (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial))
          (hoBwd wordInvRelMon.toRelCat w hw) =
          homCast (C := HoCat wordInvRelMon.toRelCat) rfl hyz
            ((HoCat wordInvRelMon.toRelCat).comp
              (hoBwd wordInvRelMon.toRelCat (fromSorted y) trivial)
              (hoBwd wordInvRelMon.toRelCat w hw)) :=
        (homCast_comp (C := HoCat wordInvRelMon.toRelCat) rfl rfl hyz _ _).symm
      erw [hcast_comp, hstep, homCast_trans]

private theorem hoWordInv_subsingleton (u v : List Bool)
    (a b : (HoCat wordInvRelMon.toRelCat).Hom u v) : a = b := by
  induction a using Quot.ind with
  | _ p =>
    induction b using Quot.ind with
    | _ q =>
      rw [zz_eq_canonWordHom p, zz_eq_canonWordHom q]

private theorem wordInv_ho_has_symm_braiding :
    ∃ (M : StrictMonCat) (B : Braiding M),
      M.cat = HoCat wordInvRelMon.toRelCat ∧
      HEq M.unit wordInvRelMon.mon.unit ∧
      HEq M.tensorObj wordInvRelMon.mon.tensorObj ∧
      B.IsSymmetric := by
  let β : ∀ u v : List Bool,
      (hoMonCat wordInvRelMon).cat.Hom
        ((hoMonCat wordInvRelMon).tensorObj u v)
        ((hoMonCat wordInvRelMon).tensorObj v u) :=
    fun u v => canonWordHom (by
      show sortedWord (u ++ v) = sortedWord (v ++ u)
      rw [sortedWord, sortedWord, countFalse_append, countFalse_append,
          countTrue_append, countTrue_append, Nat.add_comm (countFalse u),
          Nat.add_comm (countTrue u)])
  obtain ⟨B, _, hsym⟩ := thin_hom_braiding (hoMonCat wordInvRelMon) hoWordInv_subsingleton β
  exact ⟨hoMonCat wordInvRelMon, B, rfl, HEq.rfl, HEq.rfl, hsym⟩

private theorem wordInv_no_strict_braiding : ¬ Nonempty (Braiding wordInvRelMon.mon) := by
  rintro ⟨B⟩
  have h := (B.beta [true] [false]).down.2.2
  exact Nat.not_succ_le_zero 0 h

/-! ## Section 6: `intBraidMonCat` — Non-Symmetric Braiding & Failed Hexagon (Part 2c & 3c) -/

private theorem intBraid_homCast_snd {x₁ x₂ y₁ y₂ : Int}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : intBraidMonCat.cat.Hom x₁ y₁) :
    (homCast (C := intBraidMonCat.cat) hx hy f).2 = f.2 := by
  subst hx; subst hy; rfl

private def intBraid : Braiding intBraidMonCat where
  beta := fun (m n : Int) => (⟨Int.add_comm m n⟩, m * n)
  betaInv := fun (m n : Int) => (⟨Int.add_comm n m⟩, -(m * n))
  left_inv := fun (m n : Int) => by
    apply Prod.ext
    · rfl
    · exact Int.add_left_neg (m * n)
  right_inv := fun (m n : Int) => by
    apply Prod.ext
    · rfl
    · exact Int.add_right_neg (m * n)
  nat := fun {x₁ _ x₂ _} f g => by
    apply Prod.ext
    · rfl
    · cases f with
      | mk hf kf =>
        cases g with
        | mk hg kg =>
          cases hf with
          | up hf =>
            cases hg with
            | up hg =>
              subst hf; subst hg
              have hx : ∀ (a b : Int), a * b + (kf + kg) = (kg + kf) + a * b := fun a b => by omega
              exact hx x₁ x₂
  hex1 := fun (x y z : Int) => by
    apply Prod.ext
    · rfl
    · change (0 + x * z) +
        (homCast (C := intBraidMonCat.cat) (Int.add_assoc x y z) (Int.add_assoc y x z)
          (intBraidMonCat.tensorHom (⟨Int.add_comm x y⟩, x * y) (intBraidMonCat.cat.id z))).2 =
        (homCast (C := intBraidMonCat.cat) rfl (Int.add_assoc y z x)
          (⟨Int.add_comm x (y + z)⟩, x * (y + z))).2
      erw [intBraid_homCast_snd, intBraid_homCast_snd]
      change (0 + x * z) + (x * y + 0) = x * (y + z)
      rw [Int.zero_add, Int.add_zero, Int.mul_add, Int.add_comm]
  hex2 := fun (x y z : Int) => by
    apply Prod.ext
    · rfl
    · change (x * z + 0) +
        (homCast (C := intBraidMonCat.cat) (Int.add_assoc x y z).symm (Int.add_assoc x z y).symm
          (intBraidMonCat.tensorHom (intBraidMonCat.cat.id x) (⟨Int.add_comm y z⟩, y * z))).2 =
        (homCast (C := intBraidMonCat.cat) rfl (Int.add_assoc z x y).symm
          (⟨Int.add_comm (x + y) z⟩, (x + y) * z)).2
      erw [intBraid_homCast_snd, intBraid_homCast_snd]
      change (x * z + 0) + (0 + y * z) = (x + y) * z
      rw [Int.add_zero, Int.zero_add, Int.add_mul]

private theorem intBraid_not_symm : ¬ intBraid.IsSymmetric := by
  intro hsym
  have h := congrArg Prod.snd (hsym (1 : Int) (1 : Int))
  exact absurd h (by decide)

private theorem intBraid_const_one_fails_hex :
    let γ : ∀ m n : Int, intBraidMonCat.cat.Hom (m + n) (n + m) :=
      fun m n => (⟨Int.add_comm m n⟩, 1)
    (∀ m n : Int, ∃ inv : intBraidMonCat.cat.Hom (n + m) (m + n),
      intBraidMonCat.cat.comp inv (γ m n) = intBraidMonCat.cat.id (m + n) ∧
      intBraidMonCat.cat.comp (γ m n) inv = intBraidMonCat.cat.id (n + m)) ∧
    (¬ ∃ B : Braiding intBraidMonCat, B.beta = γ) := by
  refine ⟨fun m n => ⟨(⟨Int.add_comm n m⟩, -1), ?_, ?_⟩, ?_⟩
  · apply Prod.ext; rfl; exact Int.add_left_neg 1
  · apply Prod.ext; rfl; exact Int.add_right_neg 1
  · rintro ⟨B, hB⟩
    have hhex := congrArg Prod.snd (B.hex1 (1 : Int) (1 : Int) (1 : Int))
    rw [hB] at hhex
    change (0 + (1 : Int)) +
      (homCast (C := intBraidMonCat.cat) (Int.add_assoc (1 : Int) 1 1) (Int.add_assoc (1 : Int) 1 1)
        (intBraidMonCat.tensorHom (⟨Int.add_comm (1 : Int) 1⟩, 1) (intBraidMonCat.cat.id (1 : Int)))).2 =
      (homCast (C := intBraidMonCat.cat) rfl (Int.add_assoc (1 : Int) 1 1)
        (⟨Int.add_comm (1 : Int) (1 + 1)⟩, 1)).2 at hhex
    erw [intBraid_homCast_snd] at hhex
    exact absurd hhex (by decide)

/-! ## Section 7: `bZ2MonCat` & `bZ2SimpMon` — Symmetric yet Disconnected Hom-Space (Part 3a–3b) -/

private def bZ2Braiding : Braiding bZ2MonCat where
  beta := fun _ _ => false
  betaInv := fun _ _ => false
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun f g => by cases f <;> cases g <;> rfl
  hex1 := fun _ _ _ => rfl
  hex2 := fun _ _ _ => rfl

private theorem bZ2Braiding_symm : bZ2Braiding.IsSymmetric :=
  fun _ _ => rfl

private theorem bZ2_pi0_disconnected :
    ∃ a b : (pi0Cat bZ2SimpMon).Hom () (), a ≠ b := by
  refine ⟨Quot.mk (SimpHomEdge bZ2SimpMon) false,
          Quot.mk (SimpHomEdge bZ2SimpMon) true, ?_⟩
  intro heq
  let eval : (pi0Cat bZ2SimpMon).Hom () () → Bool :=
    Quot.lift id (fun _ _ ⟨_, h1, h0⟩ => h1.symm.trans h0)
  have h : false = true := congrArg eval heq
  exact Bool.noConfusion h

/-! ## Section 8: Proof of Main Theorem (MO 310175) -/

private theorem main_proof :
    -- (1) Explicit E₁-monoidal data on relative and simplicial categories (no biclosedness)
    ((∀ R : RelMonoidalCat,
        ∃ M : StrictMonCat,
          M.cat = HoCat R.toRelCat ∧
          HEq M.unit R.mon.unit ∧
          HEq M.tensorObj R.mon.tensorObj) ∧
     (∀ X : SimpMonoidalCat,
        (∃ M : StrictMonCat,
          M.cat = pi0Cat X ∧
          HEq M.unit X.unit ∧
          HEq M.tensorObj X.tensorObj) ∧
        (∃ F : RelFunctor (relCatOfSimpProd X) (relCatOfSimpMon X),
          ∀ a : Nat × (X.Obj × X.Obj), F.toFunctor.obj a = (a.1, X.tensorObj a.2.1 a.2.2)))) ∧
    -- (2) Not all E₂ enhancements are represented by on-the-nose braidings; braided ≠ symmetric
    ((∃ (M : StrictMonCat) (B : Braiding M),
        M.cat = HoCat wordInvRelMon.toRelCat ∧
        HEq M.unit wordInvRelMon.mon.unit ∧
        HEq M.tensorObj wordInvRelMon.mon.tensorObj ∧
        B.IsSymmetric) ∧
     ¬ Nonempty (Braiding wordInvRelMon.mon) ∧
     (∃ B : Braiding intBraidMonCat, ¬ B.IsSymmetric)) ∧
    -- (3) Function-complex connectedness vs. Eₙ-monoidality & thin-hom stabilization
    ((∃ B : Braiding bZ2MonCat, B.IsSymmetric) ∧
     (∃ a b : (pi0Cat bZ2SimpMon).Hom () (), a ≠ b) ∧
     (let γ : ∀ m n : Int, intBraidMonCat.cat.Hom (m + n) (n + m) := fun m n => (⟨Int.add_comm m n⟩, 1)
      (∀ m n : Int, ∃ inv : intBraidMonCat.cat.Hom (n + m) (m + n),
        intBraidMonCat.cat.comp inv (γ m n) = intBraidMonCat.cat.id (m + n) ∧
        intBraidMonCat.cat.comp (γ m n) inv = intBraidMonCat.cat.id (n + m)) ∧
      (¬ ∃ B : Braiding intBraidMonCat, B.beta = γ)) ∧
     (∀ (M : StrictMonCat),
        (∀ (x y : M.cat.Obj) (f g : M.cat.Hom x y), f = g) →
        ∀ β : ∀ x y : M.cat.Obj, M.cat.Hom (M.tensorObj x y) (M.tensorObj y x),
          ∃ B : Braiding M, B.beta = β ∧ B.IsSymmetric)) :=
  ⟨⟨fun R => ⟨hoMonCat R, rfl, HEq.rfl, HEq.rfl⟩,
    fun X => ⟨⟨pi0MonCat X, rfl, HEq.rfl, HEq.rfl⟩,
              ⟨relTensorFunctor X, fun _ => rfl⟩⟩⟩,
   ⟨wordInv_ho_has_symm_braiding,
    wordInv_no_strict_braiding,
    ⟨intBraid, intBraid_not_symm⟩⟩,
   ⟨⟨bZ2Braiding, bZ2Braiding_symm⟩,
    bZ2_pi0_disconnected,
    intBraid_const_one_fails_hex,
    thin_hom_braiding⟩⟩

end OMA.S_mo_310175

theorem OMA.solution : type_of% @OMA.S_mo_310175.main :=
  OMA.S_mo_310175.main_proof
