import OMAStatements.S_mo_356829

open OMA.S_mo_356829

/-!
# Proof of MathOverflow 356829: Tensor Algebras and Hopf Monoids in 2Vect_KV vs 2Vect_BC

All helpers are `private` and constructively proved without `Classical.choice`.
-/

/-! ### Part 1: Universal Street Hopf Monoid Equivalence -/

private lemma castHom_rfl {C : StrictMonCat} {X Y : C.Obj} (f : C.Hom X Y) :
    castHom rfl rfl f = f := rfl

private lemma eqRec_eq_castHom {C : StrictMonCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (f : C.Hom X₁ Y₁) :
    Eq.rec (motive := fun U _ => C.Hom U Y₂)
      (Eq.rec (motive := fun V _ => C.Hom X₁ V) f hy) hx =
    castHom hx hy f := by
  cases hx; cases hy; rfl

private lemma castHom_castHom {C : StrictMonCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hx₁ : X₁ = X₂) (hy₁ : Y₁ = Y₂) (hx₂ : X₂ = X₃) (hy₂ : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    castHom hx₂ hy₂ (castHom hx₁ hy₁ f) = castHom (hx₁.trans hx₂) (hy₁.trans hy₂) f := by
  cases hx₁; cases hy₁; cases hx₂; cases hy₂; rfl

private lemma castHom_comp {C : StrictMonCat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (hz : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (castHom hy hz g) (castHom hx hy f) = castHom hx hz (C.comp g f) := by
  cases hx; cases hy; cases hz; rfl

private lemma castHom_comp_left {C : StrictMonCat} {X₁ X₂ Y Z : C.Obj}
    (hx : X₁ = X₂) (g : C.Hom Y Z) (f : C.Hom X₁ Y) :
    C.comp g (castHom hx rfl f) = castHom hx rfl (C.comp g f) := by
  cases hx; rfl

private lemma castHom_comp_right {C : StrictMonCat} {X Y Z₁ Z₂ : C.Obj}
    (hz : Z₁ = Z₂) (g : C.Hom Y Z₁) (f : C.Hom X Y) :
    C.comp (castHom rfl hz g) f = castHom rfl hz (C.comp g f) := by
  cases hz; rfl

private lemma comp_castHom_left {C : StrictMonCat} {X Y₁ Y₂ Z : C.Obj}
    (hy : Y₁ = Y₂) (g : C.Hom Y₂ Z) (f : C.Hom X Y₁) :
    C.comp g (castHom rfl hy f) = C.comp (castHom hy.symm rfl g) f := by
  cases hy; rfl

private lemma comp_castHom_both {C : StrictMonCat} {X Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hy : Y₁ = Y₂) (hz : Z₁ = Z₂) (g : C.Hom Y₁ Z₁) (f : C.Hom X Y₂) :
    C.comp (castHom hy hz g) f = castHom rfl hz (C.comp g (castHom rfl hy.symm f)) := by
  cases hy; cases hz; rfl

private lemma comp_castHom_id_left {C : StrictMonCat} {X Y₁ Y₂ : C.Obj}
    (hy : Y₁ = Y₂) (f : C.Hom X Y₁) :
    C.comp (castHom rfl hy (C.id Y₁)) f = castHom rfl hy f := by
  cases hy; exact C.id_comp f

private lemma comp_castHom_id_left_inv {C : StrictMonCat} {X Y₁ Y₂ : C.Obj}
    (hy : Y₁ = Y₂) (f : C.Hom X Y₂) :
    C.comp (castHom hy rfl (C.id Y₁)) f = castHom rfl hy.symm f := by
  cases hy; exact C.id_comp f

private lemma tensorMor_castHom_left {C : StrictMonCat}
    {X₁ X₁' Y₁ Y₁' X₂ Y₂ : C.Obj}
    (hx₁ : X₁ = X₁') (hy₁ : Y₁ = Y₁') (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    C.tensorMor (castHom hx₁ hy₁ f₁) f₂ =
    castHom (congrArg (fun Z => C.tensorObj Z X₂) hx₁)
      (congrArg (fun Z => C.tensorObj Z Y₂) hy₁) (C.tensorMor f₁ f₂) := by
  cases hx₁; cases hy₁; rfl

private lemma tensorMor_castHom_right {C : StrictMonCat}
    {X₁ Y₁ X₂ X₂' Y₂ Y₂' : C.Obj}
    (hx₂ : X₂ = X₂') (hy₂ : Y₂ = Y₂') (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) :
    C.tensorMor f₁ (castHom hx₂ hy₂ f₂) =
    castHom (congrArg (C.tensorObj X₁) hx₂)
      (congrArg (C.tensorObj Y₁) hy₂) (C.tensorMor f₁ f₂) := by
  cases hx₂; cases hy₂; rfl

private lemma tensorMor_unit_left_cast {C : StrictMonCat} {X Y : C.Obj} (f : C.Hom X Y) :
    castHom (C.tensorObj_unit_left X) (C.tensorObj_unit_left Y)
      (C.tensorMor (C.id C.unitObj) f) = f := by
  rw [← eqRec_eq_castHom]
  exact C.tensorMor_unit_left f

private lemma tensorMor_unit_right_cast {C : StrictMonCat} {X Y : C.Obj} (f : C.Hom X Y) :
    castHom (C.tensorObj_unit_right X) (C.tensorObj_unit_right Y)
      (C.tensorMor f (C.id C.unitObj)) = f := by
  rw [← eqRec_eq_castHom]
  exact C.tensorMor_unit_right f

private lemma tensorMor_assoc_cast {C : StrictMonCat}
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    castHom (C.tensorObj_assoc X₁ X₂ X₃) (C.tensorObj_assoc Y₁ Y₂ Y₃)
      (C.tensorMor (C.tensorMor f₁ f₂) f₃) = C.tensorMor f₁ (C.tensorMor f₂ f₃) := by
  rw [← eqRec_eq_castHom]
  exact C.tensorMor_assoc f₁ f₂ f₃

private lemma tensorMor_assoc_cast_symm {C : StrictMonCat}
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃) :
    castHom (C.tensorObj_assoc X₁ X₂ X₃).symm (C.tensorObj_assoc Y₁ Y₂ Y₃).symm
      (C.tensorMor f₁ (C.tensorMor f₂ f₃)) = C.tensorMor (C.tensorMor f₁ f₂) f₃ := by
  rw [← tensorMor_assoc_cast f₁ f₂ f₃, castHom_castHom]
  rfl

private def conv {C : StrictMonCat} (H : Bimonoid C) (f g : C.Hom H.X H.X) : C.Hom H.X H.X :=
  C.comp H.mul (C.comp (C.tensorMor f g) H.comul)

private lemma mul_assoc_cast {C : StrictMonCat} (H : Bimonoid C) :
    C.comp H.mul (C.tensorMor H.mul (C.id H.X)) =
    castHom (C.tensorObj_assoc H.X H.X H.X).symm rfl
      (C.comp H.mul (C.tensorMor (C.id H.X) H.mul)) := by
  have h := H.mul_assoc
  have h1 : ∀ {U V : C.Obj} (e : U = V) (k : C.Hom V H.X),
      C.comp k (castHom rfl e (C.id U)) = castHom e.symm rfl k := by
    intro U V e k; cases e; exact C.comp_id k
  rw [← C.assoc, h1 (C.tensorObj_assoc H.X H.X H.X)] at h
  exact h

private lemma comul_coassoc_cast {C : StrictMonCat} (H : Bimonoid C) :
    C.comp (C.tensorMor H.comul (C.id H.X)) H.comul =
    castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
      (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul) := by
  have h := H.comul_coassoc
  rw [comp_castHom_id_left_inv] at h
  exact h

private lemma conv_assoc {C : StrictMonCat} (H : Bimonoid C)
    (f g h : C.Hom H.X H.X) :
    conv H (conv H f g) h = conv H f (conv H g h) := by
  unfold conv
  have hL1 : C.tensorMor (C.comp H.mul (C.comp (C.tensorMor f g) H.comul)) h =
      C.comp (C.tensorMor H.mul (C.id H.X))
        (C.comp (C.tensorMor (C.tensorMor f g) h) (C.tensorMor H.comul (C.id H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.comp_id, C.id_comp]
  have hR1 : C.tensorMor f (C.comp H.mul (C.comp (C.tensorMor g h) H.comul)) =
      C.comp (C.tensorMor (C.id H.X) H.mul)
        (C.comp (C.tensorMor f (C.tensorMor g h)) (C.tensorMor (C.id H.X) H.comul)) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.comp_id, C.id_comp]
  have hL : C.comp H.mul (C.comp (C.tensorMor (C.comp H.mul (C.comp (C.tensorMor f g) H.comul)) h) H.comul) =
      C.comp (C.comp H.mul (C.tensorMor H.mul (C.id H.X)))
        (C.comp (C.tensorMor (C.tensorMor f g) h) (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul)) := by
    rw [hL1, C.assoc (C.tensorMor H.mul (C.id H.X)), C.assoc (C.tensorMor (C.tensorMor f g) h),
        ← C.assoc H.mul]
  have hR : C.comp H.mul (C.comp (C.tensorMor f (C.comp H.mul (C.comp (C.tensorMor g h) H.comul))) H.comul) =
      C.comp (C.comp H.mul (C.tensorMor (C.id H.X) H.mul))
        (C.comp (C.tensorMor f (C.tensorMor g h)) (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul)) := by
    rw [hR1, C.assoc (C.tensorMor (C.id H.X) H.mul), C.assoc (C.tensorMor f (C.tensorMor g h)),
        ← C.assoc H.mul]
  rw [hL, hR, mul_assoc_cast, comul_coassoc_cast, ← tensorMor_assoc_cast f g h]
  have hGen : ∀ {U V : C.Obj} (e : U = V)
      (a : C.Hom V H.X) (b : C.Hom U U) (c : C.Hom H.X V),
      C.comp (castHom e.symm rfl a) (C.comp b (castHom rfl e.symm c)) =
      C.comp a (C.comp (castHom e e b) c) := by
    intro U V e a b c; cases e; rfl
  exact hGen (C.tensorObj_assoc H.X H.X H.X)
    (C.comp H.mul (C.tensorMor (C.id H.X) H.mul))
    (C.tensorMor (C.tensorMor f g) h)
    (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul)

private lemma conv_unit_left {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    conv H (C.comp H.unit H.counit) f = f := by
  unfold conv
  have hSplit : C.tensorMor (C.comp H.unit H.counit) f =
      C.comp (C.tensorMor H.unit (C.id H.X))
        (C.comp (C.tensorMor (C.id C.unitObj) f) (C.tensorMor H.counit (C.id H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.id_comp]
  rw [hSplit, C.assoc (C.tensorMor H.unit (C.id H.X)), C.assoc (C.tensorMor (C.id C.unitObj) f),
      ← C.assoc H.mul, H.mul_unit_left, H.comul_counit_left]
  have hGen : ∀ {U : C.Obj} (hU : U = H.X) (k : C.Hom U U),
      castHom hU hU k = f →
      C.comp (castHom hU.symm rfl (C.id H.X))
        (C.comp k (castHom rfl hU.symm (C.id H.X))) = f := by
    intro U hU k hk
    cases hU
    rw [castHom_rfl, C.id_comp, C.comp_id]
    exact hk
  exact hGen (C.tensorObj_unit_left H.X) (C.tensorMor (C.id C.unitObj) f)
    (tensorMor_unit_left_cast f)

private lemma conv_unit_right {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    conv H f (C.comp H.unit H.counit) = f := by
  unfold conv
  have hSplit : C.tensorMor f (C.comp H.unit H.counit) =
      C.comp (C.tensorMor (C.id H.X) H.unit)
        (C.comp (C.tensorMor f (C.id C.unitObj)) (C.tensorMor (C.id H.X) H.counit)) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.id_comp]
  rw [hSplit, C.assoc (C.tensorMor (C.id H.X) H.unit), C.assoc (C.tensorMor f (C.id C.unitObj)),
      ← C.assoc H.mul, H.mul_unit_right, H.comul_counit_right]
  have hGen : ∀ {U : C.Obj} (hU : U = H.X) (k : C.Hom U U),
      castHom hU hU k = f →
      C.comp (castHom hU.symm rfl (C.id H.X))
        (C.comp k (castHom rfl hU.symm (C.id H.X))) = f := by
    intro U hU k hk
    cases hU
    rw [castHom_rfl, C.id_comp, C.comp_id]
    exact hk
  exact hGen (C.tensorObj_unit_right H.X) (C.tensorMor f (C.id C.unitObj))
    (tensorMor_unit_right_cast f)

private lemma antipode_left_eq_right {C : StrictMonCat} (H : Bimonoid C)
    (S S' : C.Hom H.X H.X)
    (hL : conv H S (C.id H.X) = C.comp H.unit H.counit)
    (hR : conv H (C.id H.X) S' = C.comp H.unit H.counit) : S = S' := by
  calc S = conv H S (C.comp H.unit H.counit) := (conv_unit_right H S).symm
    _ = conv H S (conv H (C.id H.X) S') := by rw [hR]
    _ = conv H (conv H S (C.id H.X)) S' := (conv_assoc H S (C.id H.X) S').symm
    _ = conv H (C.comp H.unit H.counit) S' := by rw [hL]
    _ = S' := conv_unit_left H S'

private def shearLeftWith {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X) :=
  C.comp (C.tensorMor H.mul (C.id H.X))
    (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
      (C.comp (C.tensorMor (C.id H.X) (C.tensorMor f (C.id H.X)))
        (C.tensorMor (C.id H.X) H.comul)))

private def shearRightWith {C : StrictMonCat} (H : Bimonoid C) (f : C.Hom H.X H.X) :
    C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X) :=
  C.comp (C.tensorMor (C.id H.X) H.mul)
    (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
      (C.comp (C.tensorMor (C.tensorMor (C.id H.X) f) (C.id H.X))
        (C.tensorMor H.comul (C.id H.X))))

private lemma shearLeftWith_id {C : StrictMonCat} (H : Bimonoid C) :
    shearLeftWith H (C.id H.X) = shearLeft H := by
  unfold shearLeftWith shearLeft
  rw [C.tensorMor_id, C.tensorMor_id, C.id_comp, comp_castHom_id_left_inv]

private lemma shearRightWith_id {C : StrictMonCat} (H : Bimonoid C) :
    shearRightWith H (C.id H.X) = shearRight H := by
  unfold shearRightWith shearRight
  rw [C.tensorMor_id, C.tensorMor_id, C.id_comp, comp_castHom_id_left]

private lemma shearLeftWith_unit {C : StrictMonCat} (H : Bimonoid C) :
    shearLeftWith H (C.comp H.unit H.counit) = C.id (C.tensorObj H.X H.X) := by
  unfold shearLeftWith
  have hSplit : C.tensorMor (C.comp H.unit H.counit) (C.id H.X) =
      C.comp (C.tensorMor H.unit (C.id H.X)) (C.tensorMor H.counit (C.id H.X)) := by
    rw [C.tensorMor_comp, C.id_comp]
  have hInner :
      C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.comp H.unit H.counit) (C.id H.X)))
        (C.tensorMor (C.id H.X) H.comul) =
      C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.unit (C.id H.X)))
        (C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_unit_left H.X).symm (C.id H.X))) := by
    rw [C.tensorMor_comp, C.id_comp, hSplit, C.assoc, H.comul_counit_left,
        C.tensorMor_comp, C.id_comp]
  rw [hInner, comp_castHom_left (C.tensorObj_assoc H.X H.X H.X).symm,
      ← C.assoc (castHom _ rfl _), ← tensorMor_assoc_cast (C.id H.X) H.unit (C.id H.X)]
  have h1 : C.comp (castHom (C.tensorObj_assoc H.X H.X H.X).symm.symm rfl
      (C.tensorMor H.mul (C.id H.X)))
      (castHom (C.tensorObj_assoc H.X C.unitObj H.X) (C.tensorObj_assoc H.X H.X H.X)
        (C.tensorMor (C.tensorMor (C.id H.X) H.unit) (C.id H.X))) =
      castHom (C.tensorObj_assoc H.X C.unitObj H.X) rfl
        (C.tensorMor (C.comp H.mul (C.tensorMor (C.id H.X) H.unit)) (C.id H.X)) := by
    rw [castHom_comp (C.tensorObj_assoc H.X C.unitObj H.X) (C.tensorObj_assoc H.X H.X H.X) rfl,
        C.tensorMor_comp, C.comp_id]
  rw [h1, H.mul_unit_right]
  have h2 := tensorMor_castHom_left (C.tensorObj_unit_right H.X).symm rfl (C.id H.X) (C.id H.X)
  rw [C.tensorMor_id] at h2
  rw [h2, castHom_castHom]
  have h3 := tensorMor_castHom_right rfl (C.tensorObj_unit_left H.X).symm (C.id H.X) (C.id H.X)
  rw [C.tensorMor_id] at h3
  rw [h3]
  have hGen : ∀ {U : C.Obj} (e : C.tensorObj H.X H.X = U),
      C.comp (castHom e rfl (C.id (C.tensorObj H.X H.X)))
        (castHom rfl e (C.id (C.tensorObj H.X H.X))) = C.id (C.tensorObj H.X H.X) := by
    intro U e; cases e; exact C.id_comp _
  exact hGen (congrArg (C.tensorObj H.X) (C.tensorObj_unit_left H.X).symm)

private lemma shearRightWith_unit {C : StrictMonCat} (H : Bimonoid C) :
    shearRightWith H (C.comp H.unit H.counit) = C.id (C.tensorObj H.X H.X) := by
  unfold shearRightWith
  have hSplit : C.tensorMor (C.id H.X) (C.comp H.unit H.counit) =
      C.comp (C.tensorMor (C.id H.X) H.unit) (C.tensorMor (C.id H.X) H.counit) := by
    rw [C.tensorMor_comp, C.id_comp]
  have hInner :
      C.comp (C.tensorMor (C.tensorMor (C.id H.X) (C.comp H.unit H.counit)) (C.id H.X))
        (C.tensorMor H.comul (C.id H.X)) =
      C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.unit) (C.id H.X))
        (C.tensorMor (castHom rfl (C.tensorObj_unit_right H.X).symm (C.id H.X)) (C.id H.X)) := by
    rw [C.tensorMor_comp, C.id_comp, hSplit, C.assoc, H.comul_counit_right,
        C.tensorMor_comp, C.id_comp]
  rw [hInner, comp_castHom_left (C.tensorObj_assoc H.X H.X H.X),
      ← C.assoc (castHom _ rfl _), ← tensorMor_assoc_cast_symm (C.id H.X) H.unit (C.id H.X)]
  have h1 : C.comp (castHom (C.tensorObj_assoc H.X H.X H.X).symm rfl
      (C.tensorMor (C.id H.X) H.mul))
      (castHom (C.tensorObj_assoc H.X C.unitObj H.X).symm (C.tensorObj_assoc H.X H.X H.X).symm
        (C.tensorMor (C.id H.X) (C.tensorMor H.unit (C.id H.X)))) =
      castHom (C.tensorObj_assoc H.X C.unitObj H.X).symm rfl
        (C.tensorMor (C.id H.X) (C.comp H.mul (C.tensorMor H.unit (C.id H.X)))) := by
    rw [castHom_comp (C.tensorObj_assoc H.X C.unitObj H.X).symm (C.tensorObj_assoc H.X H.X H.X).symm rfl,
        C.tensorMor_comp, C.comp_id]
  rw [h1, H.mul_unit_left]
  have h2 := tensorMor_castHom_right (C.tensorObj_unit_left H.X).symm rfl (C.id H.X) (C.id H.X)
  rw [C.tensorMor_id] at h2
  rw [h2, castHom_castHom]
  have h3 := tensorMor_castHom_left rfl (C.tensorObj_unit_right H.X).symm (C.id H.X) (C.id H.X)
  rw [C.tensorMor_id] at h3
  rw [h3]
  have hGen : ∀ {U : C.Obj} (e : C.tensorObj H.X H.X = U),
      C.comp (castHom e rfl (C.id (C.tensorObj H.X H.X)))
        (castHom rfl e (C.id (C.tensorObj H.X H.X))) = C.id (C.tensorObj H.X H.X) := by
    intro U e; cases e; exact C.id_comp _
  exact hGen (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_unit_right H.X).symm)

private lemma shearLeftWith_comp {C : StrictMonCat} (H : Bimonoid C)
    (g f : C.Hom H.X H.X) :
    C.comp (shearLeftWith H g) (shearLeftWith H f) = shearLeftWith H (conv H f g) := by
  unfold shearLeftWith conv
  have hG : C.comp (C.tensorMor (C.id H.X) (C.tensorMor g (C.id H.X)))
      (C.tensorMor (C.id H.X) H.comul) =
      C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hG]
  have h1 : C.comp (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul))
      (C.tensorMor H.mul (C.id H.X)) =
      C.comp (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X)))
        (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.comp (C.tensorMor g (C.id H.X)) H.comul)) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  rw [C.assoc (C.tensorMor H.mul (C.id H.X)), castHom_comp_right,
      comp_castHom_left (C.tensorObj_assoc H.X H.X H.X).symm,
      ← C.assoc (C.tensorMor (C.id H.X) (C.comp (C.tensorMor g (C.id H.X)) H.comul)), h1]
  have hMulPull :
      C.comp (castHom (C.tensorObj_assoc H.X H.X H.X).symm.symm rfl (C.tensorMor H.mul (C.id H.X)))
        (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X))) =
      castHom (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X) rfl
        (C.tensorMor (C.comp H.mul (C.tensorMor H.mul (C.id H.X))) (C.id H.X)) := by
    rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast H.mul (C.id H.X) (C.id H.X),
        castHom_comp (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X) (C.tensorObj_assoc H.X H.X H.X) rfl,
        C.tensorMor_comp, C.comp_id]
  rw [C.assoc (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X))), ← C.assoc (castHom _ rfl _),
      hMulPull, mul_assoc_cast]
  have hM := tensorMor_castHom_left (C.tensorObj_assoc H.X H.X H.X).symm rfl
    (C.comp H.mul (C.tensorMor (C.id H.X) H.mul)) (C.id H.X)
  rw [hM, castHom_castHom]
  have hSplitG : C.tensorMor (C.id (C.tensorObj H.X H.X))
      (C.comp (C.tensorMor g (C.id H.X)) H.comul) =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.tensorMor g (C.id H.X)))
        (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.comul) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hSplitG, C.assoc (C.tensorMor (C.id (C.tensorObj H.X H.X)) _)]
  have hPullComul :
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.comul)
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor f (C.id H.X)))
            (C.tensorMor (C.id H.X) H.comul))) =
      castHom rfl (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm
        (C.comp (C.tensorMor (C.id H.X) (C.tensorMor f (C.id (C.tensorObj H.X H.X))))
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.comul))
            (C.tensorMor (C.id H.X) H.comul))) := by
    rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast_symm (C.id H.X) (C.id H.X) H.comul]
    rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X).symm
        (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm]
    congr 1
    rw [← C.assoc, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp,
        C.tensorMor_comp, C.id_comp, C.comp_id]
    have hSwap : C.tensorMor f H.comul =
        C.comp (C.tensorMor f (C.tensorMor (C.id H.X) (C.id H.X))) (C.tensorMor (C.id H.X) H.comul) := by
      rw [C.tensorMor_id, C.tensorMor_comp, C.comp_id, C.id_comp]
    rw [hSwap, C.assoc, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp]
  rw [hPullComul]
  have hCo2 : C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.comul))
      (C.tensorMor (C.id H.X) H.comul) =
      C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
        (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul)) := by
    rw [C.tensorMor_comp, C.id_comp, comul_coassoc_cast, castHom_castHom, castHom_rfl]
  rw [hCo2]
  have hMid :
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) (C.tensorMor g (C.id H.X)))
        (castHom rfl (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor f (C.id (C.tensorObj H.X H.X))))
            (C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
              (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul))))) =
      castHom rfl ((congrArg (C.tensorObj H.X) (C.tensorObj_assoc H.X H.X H.X)).trans
        (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm)
        (C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.tensorMor f g) (C.id H.X)))
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.comul (C.id H.X)))
            (C.tensorMor (C.id H.X) H.comul))) := by
    rw [← C.tensorMor_id H.X H.X,
        ← tensorMor_assoc_cast_symm (C.id H.X) (C.id H.X) (C.tensorMor g (C.id H.X))]
    rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm
        (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm]
    rw [← C.assoc, C.tensorMor_comp, C.id_comp,
        C.tensorMor_comp (C.id H.X) f (C.tensorMor g (C.id H.X)) (C.tensorMor (C.id H.X) (C.id H.X)),
        C.id_comp, C.tensorMor_id, C.comp_id]
    rw [tensorMor_castHom_right rfl (C.tensorObj_assoc H.X H.X H.X),
        comp_castHom_left (congrArg (C.tensorObj H.X) (C.tensorObj_assoc H.X H.X H.X))]
    have hFG :
        C.comp (castHom (congrArg (C.tensorObj H.X) (C.tensorObj_assoc H.X H.X H.X)).symm rfl
            (C.tensorMor (C.id H.X) (C.tensorMor f (C.tensorMor g (C.id H.X)))))
          (C.tensorMor (C.id H.X) (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul)) =
        castHom rfl (congrArg (C.tensorObj H.X) (C.tensorObj_assoc H.X H.X H.X))
          (C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.tensorMor f g) (C.id H.X)))
            (C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.comul (C.id H.X)))
              (C.tensorMor (C.id H.X) H.comul))) := by
      rw [← tensorMor_assoc_cast f g (C.id H.X)]
      rw [tensorMor_castHom_right (C.tensorObj_assoc H.X H.X H.X) (C.tensorObj_assoc H.X H.X H.X)
          (C.id H.X) (C.tensorMor (C.tensorMor f g) (C.id H.X))]
      rw [castHom_castHom]
      rw [← castHom_comp_right (congrArg (C.tensorObj H.X) (C.tensorObj_assoc H.X H.X H.X))]
      congr 1
      rw [C.tensorMor_comp, C.id_comp]
    rw [hFG, castHom_castHom]
  rw [hMid]
  have hEnd :
      C.comp (castHom (C.tensorObj_assoc H.X (C.tensorObj H.X H.X) H.X) rfl
          (C.tensorMor (C.comp H.mul (C.tensorMor (C.id H.X) H.mul)) (C.id H.X)))
        (C.tensorMor (C.id H.X) (C.tensorMor (C.tensorMor f g) (C.id H.X))) =
      C.comp (C.tensorMor H.mul (C.id H.X))
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
          (C.tensorMor (C.id H.X) (C.tensorMor (C.comp H.mul (C.tensorMor f g)) (C.id H.X)))) := by
    have hMulSplit : C.tensorMor (C.comp H.mul (C.tensorMor (C.id H.X) H.mul)) (C.id H.X) =
        C.comp (C.tensorMor H.mul (C.id H.X))
          (C.tensorMor (C.tensorMor (C.id H.X) H.mul) (C.id H.X)) := by
      rw [C.tensorMor_comp, C.id_comp]
    rw [hMulSplit, ← castHom_comp_left (C.tensorObj_assoc H.X (C.tensorObj H.X H.X) H.X),
        C.assoc]
    congr 1
    rw [← tensorMor_assoc_cast_symm (C.id H.X) H.mul (C.id H.X), castHom_castHom]
    rw [castHom_comp_right, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.comp_id]
  rw [comp_castHom_left ((congrArg (C.tensorObj H.X) (C.tensorObj_assoc H.X H.X H.X)).trans
      (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm),
      castHom_castHom]
  rw [← C.assoc, hEnd, C.assoc]
  congr 1
  rw [castHom_comp_right (C.tensorObj_assoc H.X H.X H.X).symm]
  congr 1
  rw [C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp]
  congr 1
  rw [← C.assoc, C.tensorMor_comp, C.id_comp, C.assoc]

private lemma shearRightWith_comp {C : StrictMonCat} (H : Bimonoid C)
    (g f : C.Hom H.X H.X) :
    C.comp (shearRightWith H g) (shearRightWith H f) = shearRightWith H (conv H g f) := by
  unfold shearRightWith conv
  have hG : C.comp (C.tensorMor (C.tensorMor (C.id H.X) g) (C.id H.X))
      (C.tensorMor H.comul (C.id H.X)) =
      C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hG]
  have h1 : C.comp (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X))
      (C.tensorMor (C.id H.X) H.mul) =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul)
        (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id (C.tensorObj H.X H.X))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.comp_id, C.comp_id, C.id_comp]
  rw [C.assoc (C.tensorMor (C.id H.X) H.mul), castHom_comp_right,
      comp_castHom_left (C.tensorObj_assoc H.X H.X H.X),
      ← C.assoc (C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul) (C.id H.X)), h1]
  have hMulPull :
      C.comp (castHom (C.tensorObj_assoc H.X H.X H.X).symm rfl (C.tensorMor (C.id H.X) H.mul))
        (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul) =
      castHom (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm rfl
        (C.tensorMor (C.id H.X) (C.comp H.mul (C.tensorMor (C.id H.X) H.mul))) := by
    rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast_symm (C.id H.X) (C.id H.X) H.mul,
        castHom_comp (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm
          (C.tensorObj_assoc H.X H.X H.X).symm rfl,
        C.tensorMor_comp, C.comp_id]
  rw [C.assoc (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul), ← C.assoc (castHom _ rfl _),
      hMulPull]
  have hMulSymm : C.comp H.mul (C.tensorMor (C.id H.X) H.mul) =
      castHom (C.tensorObj_assoc H.X H.X H.X) rfl
        (C.comp H.mul (C.tensorMor H.mul (C.id H.X))) := by
    rw [mul_assoc_cast, castHom_castHom, castHom_rfl]
  rw [hMulSymm]
  have hM := tensorMor_castHom_right (C.tensorObj_assoc H.X H.X H.X) rfl
    (C.id H.X) (C.comp H.mul (C.tensorMor H.mul (C.id H.X)))
  rw [hM, castHom_castHom]
  have hSplitG : C.tensorMor (C.comp (C.tensorMor (C.id H.X) g) H.comul)
      (C.id (C.tensorObj H.X H.X)) =
      C.comp (C.tensorMor (C.tensorMor (C.id H.X) g) (C.id (C.tensorObj H.X H.X)))
        (C.tensorMor H.comul (C.id (C.tensorObj H.X H.X))) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hSplitG, C.assoc (C.tensorMor _ (C.id (C.tensorObj H.X H.X)))]
  have hPullComul :
      C.comp (C.tensorMor H.comul (C.id (C.tensorObj H.X H.X)))
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
          (C.comp (C.tensorMor (C.tensorMor (C.id H.X) f) (C.id H.X))
            (C.tensorMor H.comul (C.id H.X)))) =
      castHom rfl (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)
        (C.comp (C.tensorMor (C.tensorMor (C.id (C.tensorObj H.X H.X)) f) (C.id H.X))
          (C.comp (C.tensorMor (C.tensorMor H.comul (C.id H.X)) (C.id H.X))
            (C.tensorMor H.comul (C.id H.X)))) := by
    rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast H.comul (C.id H.X) (C.id H.X)]
    rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X)
        (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)]
    congr 1
    rw [← C.assoc, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp,
        C.tensorMor_comp, C.id_comp, C.comp_id]
    have hSwap : C.tensorMor H.comul f =
        C.comp (C.tensorMor (C.tensorMor (C.id H.X) (C.id H.X)) f) (C.tensorMor H.comul (C.id H.X)) := by
      rw [C.tensorMor_id, C.tensorMor_comp, C.id_comp, C.comp_id]
    rw [hSwap, C.assoc, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp]
  rw [hPullComul]
  have hCo2 : C.comp (C.tensorMor (C.tensorMor H.comul (C.id H.X)) (C.id H.X))
      (C.tensorMor H.comul (C.id H.X)) =
      C.tensorMor (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
        (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul)) (C.id H.X) := by
    rw [C.tensorMor_comp, C.id_comp, comul_coassoc_cast]
  rw [hCo2]
  have hMid :
      C.comp (C.tensorMor (C.tensorMor (C.id H.X) g) (C.id (C.tensorObj H.X H.X)))
        (castHom rfl (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)
          (C.comp (C.tensorMor (C.tensorMor (C.id (C.tensorObj H.X H.X)) f) (C.id H.X))
            (C.tensorMor (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
              (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul)) (C.id H.X)))) =
      castHom rfl ((congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_assoc H.X H.X H.X).symm).trans
        (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X))
        (C.comp (C.tensorMor (C.tensorMor (C.id H.X) (C.tensorMor g f)) (C.id H.X))
          (C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.comul) (C.id H.X))
            (C.tensorMor H.comul (C.id H.X)))) := by
    rw [← C.tensorMor_id H.X H.X,
        ← tensorMor_assoc_cast (C.tensorMor (C.id H.X) g) (C.id H.X) (C.id H.X)]
    rw [castHom_comp rfl (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)
        (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)]
    rw [← C.assoc, C.tensorMor_comp, C.id_comp,
        C.tensorMor_comp (C.tensorMor (C.id H.X) g) (C.tensorMor (C.id H.X) (C.id H.X)) (C.id H.X) f,
        C.tensorMor_id, C.comp_id, C.id_comp]
    rw [tensorMor_castHom_left rfl (C.tensorObj_assoc H.X H.X H.X).symm,
        comp_castHom_left (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_assoc H.X H.X H.X).symm)]
    have hGF :
        C.comp (castHom (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_assoc H.X H.X H.X)) rfl
            (C.tensorMor (C.tensorMor (C.tensorMor (C.id H.X) g) f) (C.id H.X)))
          (C.tensorMor (C.comp (C.tensorMor (C.id H.X) H.comul) H.comul) (C.id H.X)) =
        castHom rfl (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_assoc H.X H.X H.X).symm)
          (C.comp (C.tensorMor (C.tensorMor (C.id H.X) (C.tensorMor g f)) (C.id H.X))
            (C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.comul) (C.id H.X))
              (C.tensorMor H.comul (C.id H.X)))) := by
      rw [← tensorMor_assoc_cast_symm (C.id H.X) g f]
      rw [tensorMor_castHom_left (C.tensorObj_assoc H.X H.X H.X).symm (C.tensorObj_assoc H.X H.X H.X).symm
          (C.tensorMor (C.id H.X) (C.tensorMor g f)) (C.id H.X)]
      rw [castHom_castHom]
      rw [← castHom_comp_right (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_assoc H.X H.X H.X).symm)]
      congr 1
      rw [C.tensorMor_comp, C.id_comp]
    rw [hGF, castHom_castHom]
  rw [hMid]
  have hEnd :
      C.comp (castHom (C.tensorObj_assoc H.X (C.tensorObj H.X H.X) H.X).symm rfl
          (C.tensorMor (C.id H.X) (C.comp H.mul (C.tensorMor H.mul (C.id H.X)))))
        (C.tensorMor (C.tensorMor (C.id H.X) (C.tensorMor g f)) (C.id H.X)) =
      C.comp (C.tensorMor (C.id H.X) H.mul)
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
          (C.tensorMor (C.tensorMor (C.id H.X) (C.comp H.mul (C.tensorMor g f))) (C.id H.X))) := by
    have hMulSplit : C.tensorMor (C.id H.X) (C.comp H.mul (C.tensorMor H.mul (C.id H.X))) =
        C.comp (C.tensorMor (C.id H.X) H.mul)
          (C.tensorMor (C.id H.X) (C.tensorMor H.mul (C.id H.X))) := by
      rw [C.tensorMor_comp, C.id_comp]
    rw [hMulSplit, ← castHom_comp_left (C.tensorObj_assoc H.X (C.tensorObj H.X H.X) H.X).symm,
        C.assoc]
    congr 1
    rw [← tensorMor_assoc_cast (C.id H.X) H.mul (C.id H.X), castHom_castHom]
    rw [castHom_comp_right, C.tensorMor_comp, C.comp_id, C.tensorMor_comp, C.id_comp]
  rw [comp_castHom_left ((congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_assoc H.X H.X H.X).symm).trans
      (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)),
      castHom_castHom]
  rw [← C.assoc, hEnd, C.assoc]
  congr 1
  rw [castHom_comp_right (C.tensorObj_assoc H.X H.X H.X)]
  congr 1
  rw [C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp, C.tensorMor_comp, C.id_comp]
  congr 1
  rw [← C.assoc, C.tensorMor_comp, C.id_comp, C.assoc]

private lemma shearLeft_comod {C : StrictMonCat} (H : Bimonoid C) :
    C.comp (C.tensorMor (C.id H.X) H.comul) (shearLeft H) =
    castHom rfl (C.tensorObj_assoc H.X H.X H.X)
      (C.comp (C.tensorMor (shearLeft H) (C.id H.X))
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
          (C.tensorMor (C.id H.X) H.comul))) := by
  unfold shearLeft
  rw [comp_castHom_id_left_inv, ← C.assoc (C.tensorMor (C.id H.X) H.comul),
      C.tensorMor_comp, C.id_comp, C.comp_id]
  have hSwap : C.tensorMor H.mul H.comul =
      C.comp (C.tensorMor H.mul (C.id (C.tensorObj H.X H.X)))
        (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.comul) := by
    rw [C.tensorMor_comp, C.comp_id, C.id_comp]
  rw [hSwap, C.assoc]
  rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast_symm (C.id H.X) (C.id H.X) H.comul]
  rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X).symm
      (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm]
  rw [C.tensorMor_comp, C.id_comp]
  have hCo : C.comp (C.tensorMor (C.id H.X) H.comul) H.comul =
      castHom rfl (C.tensorObj_assoc H.X H.X H.X) (C.comp (C.tensorMor H.comul (C.id H.X)) H.comul) := by
    rw [comul_coassoc_cast, castHom_castHom, castHom_rfl]
  rw [hCo, tensorMor_castHom_right rfl (C.tensorObj_assoc H.X H.X H.X), castHom_castHom]
  have hRHS1 : C.tensorMor
      (C.comp (C.tensorMor H.mul (C.id H.X))
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm (C.tensorMor (C.id H.X) H.comul)))
      (C.id H.X) =
      C.comp (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X))
        (C.tensorMor (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm (C.tensorMor (C.id H.X) H.comul)) (C.id H.X)) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hRHS1, ← tensorMor_assoc_cast H.mul (C.id H.X) (C.id H.X)]
  rw [C.assoc (C.tensorMor (C.tensorMor H.mul (C.id H.X)) (C.id H.X)),
      comp_castHom_both (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X) (C.tensorObj_assoc H.X H.X H.X)]
  congr 1
  congr 1
  rw [castHom_castHom]
  rw [tensorMor_castHom_left rfl (C.tensorObj_assoc H.X H.X H.X).symm, castHom_comp_right]
  rw [← tensorMor_assoc_cast_symm (C.id H.X) H.comul (C.id H.X)]
  rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X).symm (C.tensorObj_assoc H.X (C.tensorObj H.X H.X) H.X).symm]
  rw [C.tensorMor_comp, C.id_comp, castHom_castHom]

private lemma shearRight_comod {C : StrictMonCat} (H : Bimonoid C) :
    C.comp (C.tensorMor H.comul (C.id H.X)) (shearRight H) =
    castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
      (C.comp (C.tensorMor (C.id H.X) (shearRight H))
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
          (C.tensorMor H.comul (C.id H.X)))) := by
  unfold shearRight
  rw [comp_castHom_id_left, ← C.assoc (C.tensorMor H.comul (C.id H.X)),
      C.tensorMor_comp, C.id_comp, C.comp_id]
  have hSwap : C.tensorMor H.comul H.mul =
      C.comp (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.mul)
        (C.tensorMor H.comul (C.id (C.tensorObj H.X H.X))) := by
    rw [C.tensorMor_comp, C.id_comp, C.comp_id]
  rw [hSwap, C.assoc]
  rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast H.comul (C.id H.X) (C.id H.X)]
  rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X)
      (C.tensorObj_assoc (C.tensorObj H.X H.X) H.X H.X)]
  rw [C.tensorMor_comp, C.id_comp, comul_coassoc_cast,
      tensorMor_castHom_left rfl (C.tensorObj_assoc H.X H.X H.X).symm, castHom_castHom]
  have hRHS1 : C.tensorMor (C.id H.X)
      (C.comp (C.tensorMor (C.id H.X) H.mul)
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) =
      C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul))
        (C.tensorMor (C.id H.X) (castHom rfl (C.tensorObj_assoc H.X H.X H.X) (C.tensorMor H.comul (C.id H.X)))) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hRHS1, ← tensorMor_assoc_cast_symm (C.id H.X) (C.id H.X) H.mul]
  rw [C.assoc (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.mul)),
      comp_castHom_both (C.tensorObj_assoc H.X H.X (C.tensorObj H.X H.X)).symm
      (C.tensorObj_assoc H.X H.X H.X).symm]
  congr 1
  congr 1
  rw [castHom_castHom]
  rw [tensorMor_castHom_right rfl (C.tensorObj_assoc H.X H.X H.X), castHom_comp_right]
  rw [← tensorMor_assoc_cast (C.id H.X) H.comul (C.id H.X)]
  rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X) (C.tensorObj_assoc H.X (C.tensorObj H.X H.X) H.X)]
  rw [C.tensorMor_comp, C.id_comp, castHom_castHom]

private lemma left_antipode_of_iso_shearLeft {C : StrictMonCat} (H : Bimonoid C)
    (invL : C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X))
    (hL : C.comp invL (shearLeft H) = C.id (C.tensorObj H.X H.X))
    (hR : C.comp (shearLeft H) invL = C.id (C.tensorObj H.X H.X)) :
    ∃ S : C.Hom H.X H.X, conv H S (C.id H.X) = C.comp H.unit H.counit := by
  have hInvComod :
      C.comp (C.tensorMor (C.id H.X) H.comul) invL =
      castHom rfl (C.tensorObj_assoc H.X H.X H.X)
        (C.comp (C.tensorMor invL (C.id H.X))
          (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
            (C.tensorMor (C.id H.X) H.comul))) := by
    have hStep := congrArg (fun k => C.comp k invL) (shearLeft_comod H)
    rw [C.assoc, hR, C.comp_id] at hStep
    have hStep2 := congrArg (fun k =>
      C.comp (C.tensorMor invL (C.id H.X))
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm k)) hStep
    rw [castHom_comp_right, castHom_castHom, castHom_rfl,
        ← C.assoc (C.tensorMor invL (C.id H.X)), ← C.assoc (C.tensorMor invL (C.id H.X)),
        C.tensorMor_comp, hL, C.id_comp, C.tensorMor_id, C.id_comp] at hStep2
    have hFinal := congrArg (castHom rfl (C.tensorObj_assoc H.X H.X H.X)) hStep2
    rw [castHom_comp_right, castHom_castHom, castHom_rfl] at hFinal
    exact hFinal.symm
  let S : C.Hom H.X H.X :=
    castHom (C.tensorObj_unit_left H.X) (C.tensorObj_unit_right H.X)
      (C.comp (C.tensorMor (C.id H.X) H.counit)
        (C.comp invL (C.tensorMor H.unit (C.id H.X))))
  refine ⟨S, ?_⟩
  have hSDelta : C.comp (C.tensorMor S (C.id H.X)) H.comul =
      castHom (C.tensorObj_unit_left H.X) rfl (C.comp invL (C.tensorMor H.unit (C.id H.X))) := by
    dsimp only [S]
    rw [tensorMor_castHom_left (C.tensorObj_unit_left H.X) (C.tensorObj_unit_right H.X)]
    have hS1 : C.tensorMor (C.comp (C.tensorMor (C.id H.X) H.counit) (C.comp invL (C.tensorMor H.unit (C.id H.X)))) (C.id H.X) =
        C.comp (C.tensorMor (C.tensorMor (C.id H.X) H.counit) (C.id H.X))
          (C.comp (C.tensorMor invL (C.id H.X)) (C.tensorMor (C.tensorMor H.unit (C.id H.X)) (C.id H.X))) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
    rw [hS1]
    have hU2 : C.comp (C.tensorMor (C.tensorMor H.unit (C.id H.X)) (C.id H.X))
        (castHom rfl (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_unit_left H.X).symm) H.comul) =
        castHom (C.tensorObj_unit_left H.X) (C.tensorObj_assoc H.X H.X H.X).symm
          (C.comp (C.tensorMor (C.id H.X) H.comul) (C.tensorMor H.unit (C.id H.X))) := by
      rw [← tensorMor_assoc_cast_symm H.unit (C.id H.X) (C.id H.X)]
      have hUL := tensorMor_unit_left_cast H.comul
      rw [← hUL, castHom_castHom]
      rw [castHom_comp (C.tensorObj_unit_left H.X) (C.tensorObj_assoc C.unitObj H.X H.X).symm
          (C.tensorObj_assoc H.X H.X H.X).symm]
      congr 1
      rw [C.tensorMor_id, C.tensorMor_comp, C.comp_id, C.id_comp,
          C.tensorMor_comp, C.id_comp, C.comp_id, hUL]
    rw [comp_castHom_both (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_unit_left H.X))
          (congrArg (fun Z => C.tensorObj Z H.X) (C.tensorObj_unit_right H.X)),
        C.assoc, C.assoc, hU2]
    have hC := congrArg (fun k => C.comp k (C.tensorMor H.unit (C.id H.X))) hInvComod
    have hC2 : C.comp (C.tensorMor invL (C.id H.X))
        (castHom (C.tensorObj_unit_left H.X) (C.tensorObj_assoc H.X H.X H.X).symm
          (C.comp (C.tensorMor (C.id H.X) H.comul) (C.tensorMor H.unit (C.id H.X)))) =
        castHom (C.tensorObj_unit_left H.X) (C.tensorObj_assoc H.X H.X H.X).symm
          (C.comp (C.tensorMor (C.id H.X) H.comul) (C.comp invL (C.tensorMor H.unit (C.id H.X)))) := by
      have hC3 : C.comp (C.tensorMor invL (C.id H.X))
          (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
            (C.comp (C.tensorMor (C.id H.X) H.comul) (C.tensorMor H.unit (C.id H.X)))) =
          castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
            (C.comp (C.tensorMor (C.id H.X) H.comul) (C.comp invL (C.tensorMor H.unit (C.id H.X)))) := by
        rw [← C.assoc, hC, castHom_comp_right, castHom_castHom, castHom_rfl, C.assoc, castHom_comp_right]
      have hGen : ∀ {U V W : C.Obj} (e1 : U = V) (e2 : W = C.tensorObj (C.tensorObj H.X H.X) H.X)
          (a : C.Hom (C.tensorObj (C.tensorObj H.X H.X) H.X) (C.tensorObj (C.tensorObj H.X H.X) H.X))
          (b : C.Hom U W),
          C.comp a (castHom e1 e2 b) = castHom e1 rfl (C.comp a (castHom rfl e2 b)) := by
        intro U V W e1 e2 a b; cases e1; cases e2; rfl
      rw [hGen, hC3, castHom_castHom]
    rw [hC2, ← tensorMor_assoc_cast_symm (C.id H.X) H.counit (C.id H.X)]
    rw [castHom_comp (C.tensorObj_unit_left H.X) (C.tensorObj_assoc H.X H.X H.X).symm
        (C.tensorObj_assoc H.X C.unitObj H.X).symm]
    rw [← C.assoc, C.tensorMor_comp, C.id_comp, H.comul_counit_left]
    have hUR := tensorMor_castHom_right rfl (C.tensorObj_unit_left H.X).symm (C.id H.X) (C.id H.X)
    rw [C.tensorMor_id] at hUR
    rw [hUR, castHom_comp_right, C.id_comp, castHom_castHom, castHom_castHom]
  have hApply := congrArg (fun k =>
    castHom rfl (C.tensorObj_unit_right H.X)
      (C.comp (C.tensorMor (C.id H.X) H.counit) (C.comp (shearLeft H) k))) hSDelta
  have hRHS :
      castHom rfl (C.tensorObj_unit_right H.X)
        (C.comp (C.tensorMor (C.id H.X) H.counit)
          (C.comp (shearLeft H)
            (castHom (C.tensorObj_unit_left H.X) rfl
              (C.comp invL (C.tensorMor H.unit (C.id H.X)))))) =
      C.comp H.unit H.counit := by
    rw [castHom_comp_left, castHom_comp_left, castHom_castHom,
        ← C.assoc (shearLeft H), hR, C.id_comp,
        C.tensorMor_comp, C.id_comp, C.comp_id]
    have hSplit : C.tensorMor H.unit H.counit =
        C.comp (C.tensorMor H.unit (C.id C.unitObj)) (C.tensorMor (C.id C.unitObj) H.counit) := by
      rw [C.tensorMor_comp, C.comp_id, C.id_comp]
    rw [hSplit, ← castHom_comp (C.tensorObj_unit_left H.X) (C.tensorObj_unit_left C.unitObj)
        (C.tensorObj_unit_right H.X)]
    rw [tensorMor_unit_left_cast H.counit]
    exact congrArg (fun k => C.comp k H.counit) (tensorMor_unit_right_cast H.unit)
  have hLHS :
      castHom rfl (C.tensorObj_unit_right H.X)
        (C.comp (C.tensorMor (C.id H.X) H.counit)
          (C.comp (shearLeft H) (C.comp (C.tensorMor S (C.id H.X)) H.comul))) =
      conv H S (C.id H.X) := by
    unfold shearLeft conv
    rw [comp_castHom_id_left_inv, ← C.assoc (C.tensorMor (C.id H.X) H.counit),
        ← C.assoc (C.tensorMor (C.id H.X) H.counit), C.tensorMor_comp, C.id_comp, C.comp_id]
    have hSwap : C.tensorMor H.mul H.counit =
        C.comp (C.tensorMor H.mul (C.id C.unitObj)) (C.tensorMor (C.id (C.tensorObj H.X H.X)) H.counit) := by
      rw [C.tensorMor_comp, C.comp_id, C.id_comp]
    rw [hSwap, C.assoc (C.tensorMor H.mul (C.id C.unitObj))]
    rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast_symm (C.id H.X) (C.id H.X) H.counit]
    rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X).symm
        (C.tensorObj_assoc H.X H.X C.unitObj).symm]
    rw [C.tensorMor_comp, C.id_comp, H.comul_counit_right]
    have hUR := tensorMor_castHom_right rfl (C.tensorObj_unit_right H.X).symm (C.id H.X) (C.id H.X)
    rw [C.tensorMor_id] at hUR
    rw [hUR, castHom_castHom, C.assoc]
    rw [← castHom_comp rfl (C.tensorObj_unit_right (C.tensorObj H.X H.X)) (C.tensorObj_unit_right H.X)]
    rw [tensorMor_unit_right_cast H.mul, castHom_comp_right, castHom_castHom, castHom_rfl, C.id_comp]
  rw [← hLHS, hApply, hRHS]

private lemma right_antipode_of_iso_shearRight {C : StrictMonCat} (H : Bimonoid C)
    (invR : C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X))
    (hL : C.comp invR (shearRight H) = C.id (C.tensorObj H.X H.X))
    (hR : C.comp (shearRight H) invR = C.id (C.tensorObj H.X H.X)) :
    ∃ S' : C.Hom H.X H.X, conv H (C.id H.X) S' = C.comp H.unit H.counit := by
  have hInvComod :
      C.comp (C.tensorMor H.comul (C.id H.X)) invR =
      castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm
        (C.comp (C.tensorMor (C.id H.X) invR)
          (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
            (C.tensorMor H.comul (C.id H.X)))) := by
    have hStep := congrArg (fun k => C.comp k invR) (shearRight_comod H)
    rw [C.assoc, hR, C.comp_id] at hStep
    have hStep2 := congrArg (fun k =>
      C.comp (C.tensorMor (C.id H.X) invR)
        (castHom rfl (C.tensorObj_assoc H.X H.X H.X) k)) hStep
    rw [castHom_comp_right, castHom_castHom, castHom_rfl,
        ← C.assoc (C.tensorMor (C.id H.X) invR), ← C.assoc (C.tensorMor (C.id H.X) invR),
        C.tensorMor_comp, hL, C.id_comp, C.tensorMor_id, C.id_comp] at hStep2
    have hFinal := congrArg (castHom rfl (C.tensorObj_assoc H.X H.X H.X).symm) hStep2
    rw [castHom_comp_right, castHom_castHom, castHom_rfl] at hFinal
    exact hFinal.symm
  let S' : C.Hom H.X H.X :=
    castHom (C.tensorObj_unit_right H.X) (C.tensorObj_unit_left H.X)
      (C.comp (C.tensorMor H.counit (C.id H.X))
        (C.comp invR (C.tensorMor (C.id H.X) H.unit)))
  refine ⟨S', ?_⟩
  have hSDelta : C.comp (C.tensorMor (C.id H.X) S') H.comul =
      castHom (C.tensorObj_unit_right H.X) rfl (C.comp invR (C.tensorMor (C.id H.X) H.unit)) := by
    dsimp only [S']
    rw [tensorMor_castHom_right (C.tensorObj_unit_right H.X) (C.tensorObj_unit_left H.X)]
    have hS1 : C.tensorMor (C.id H.X)
        (C.comp (C.tensorMor H.counit (C.id H.X)) (C.comp invR (C.tensorMor (C.id H.X) H.unit))) =
        C.comp (C.tensorMor (C.id H.X) (C.tensorMor H.counit (C.id H.X)))
          (C.comp (C.tensorMor (C.id H.X) invR) (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.unit))) := by
      rw [C.tensorMor_comp, C.tensorMor_comp, C.id_comp, C.id_comp]
    rw [hS1]
    have hU2 : C.comp (C.tensorMor (C.id H.X) (C.tensorMor (C.id H.X) H.unit))
        (castHom rfl (congrArg (C.tensorObj H.X) (C.tensorObj_unit_right H.X).symm) H.comul) =
        castHom (C.tensorObj_unit_right H.X) (C.tensorObj_assoc H.X H.X H.X)
          (C.comp (C.tensorMor H.comul (C.id H.X)) (C.tensorMor (C.id H.X) H.unit)) := by
      rw [← tensorMor_assoc_cast (C.id H.X) (C.id H.X) H.unit]
      have hUR := tensorMor_unit_right_cast H.comul
      rw [← hUR, castHom_castHom]
      rw [castHom_comp (C.tensorObj_unit_right H.X) (C.tensorObj_assoc H.X H.X C.unitObj)
          (C.tensorObj_assoc H.X H.X H.X)]
      congr 1
      rw [C.tensorMor_id, C.tensorMor_comp, C.id_comp, C.comp_id,
          C.tensorMor_comp, C.comp_id, C.id_comp, hUR]
    rw [comp_castHom_both (congrArg (C.tensorObj H.X) (C.tensorObj_unit_right H.X))
          (congrArg (C.tensorObj H.X) (C.tensorObj_unit_left H.X)),
        C.assoc, C.assoc, hU2]
    have hC := congrArg (fun k => C.comp k (C.tensorMor (C.id H.X) H.unit)) hInvComod
    have hC2 : C.comp (C.tensorMor (C.id H.X) invR)
        (castHom (C.tensorObj_unit_right H.X) (C.tensorObj_assoc H.X H.X H.X)
          (C.comp (C.tensorMor H.comul (C.id H.X)) (C.tensorMor (C.id H.X) H.unit))) =
        castHom (C.tensorObj_unit_right H.X) (C.tensorObj_assoc H.X H.X H.X)
          (C.comp (C.tensorMor H.comul (C.id H.X)) (C.comp invR (C.tensorMor (C.id H.X) H.unit))) := by
      have hC3 : C.comp (C.tensorMor (C.id H.X) invR)
          (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
            (C.comp (C.tensorMor H.comul (C.id H.X)) (C.tensorMor (C.id H.X) H.unit))) =
          castHom rfl (C.tensorObj_assoc H.X H.X H.X)
            (C.comp (C.tensorMor H.comul (C.id H.X)) (C.comp invR (C.tensorMor (C.id H.X) H.unit))) := by
        rw [← C.assoc, hC, castHom_comp_right, castHom_castHom, castHom_rfl, C.assoc, castHom_comp_right]
      have hGen : ∀ {U V W : C.Obj} (e1 : U = V) (e2 : W = C.tensorObj H.X (C.tensorObj H.X H.X))
          (a : C.Hom (C.tensorObj H.X (C.tensorObj H.X H.X)) (C.tensorObj H.X (C.tensorObj H.X H.X)))
          (b : C.Hom U W),
          C.comp a (castHom e1 e2 b) = castHom e1 rfl (C.comp a (castHom rfl e2 b)) := by
        intro U V W e1 e2 a b; cases e1; cases e2; rfl
      rw [hGen, hC3, castHom_castHom]
    rw [hC2, ← tensorMor_assoc_cast (C.id H.X) H.counit (C.id H.X)]
    rw [castHom_comp (C.tensorObj_unit_right H.X) (C.tensorObj_assoc H.X H.X H.X)
        (C.tensorObj_assoc H.X C.unitObj H.X)]
    rw [← C.assoc, C.tensorMor_comp, C.id_comp, H.comul_counit_right]
    have hUL := tensorMor_castHom_left rfl (C.tensorObj_unit_right H.X).symm (C.id H.X) (C.id H.X)
    rw [C.tensorMor_id] at hUL
    rw [hUL, castHom_comp_right, C.id_comp, castHom_castHom, castHom_castHom]
  have hApply := congrArg (fun k =>
    castHom rfl (C.tensorObj_unit_left H.X)
      (C.comp (C.tensorMor H.counit (C.id H.X)) (C.comp (shearRight H) k))) hSDelta
  have hRHS :
      castHom rfl (C.tensorObj_unit_left H.X)
        (C.comp (C.tensorMor H.counit (C.id H.X))
          (C.comp (shearRight H)
            (castHom (C.tensorObj_unit_right H.X) rfl
              (C.comp invR (C.tensorMor (C.id H.X) H.unit))))) =
      C.comp H.unit H.counit := by
    rw [castHom_comp_left, castHom_comp_left, castHom_castHom,
        ← C.assoc (shearRight H), hR, C.id_comp,
        C.tensorMor_comp, C.id_comp, C.comp_id]
    have hSplit : C.tensorMor H.counit H.unit =
        C.comp (C.tensorMor (C.id C.unitObj) H.unit) (C.tensorMor H.counit (C.id C.unitObj)) := by
      rw [C.tensorMor_comp, C.id_comp, C.comp_id]
    rw [hSplit, ← castHom_comp (C.tensorObj_unit_right H.X) (C.tensorObj_unit_right C.unitObj)
        (C.tensorObj_unit_left H.X)]
    rw [tensorMor_unit_right_cast H.counit]
    exact congrArg (fun k => C.comp k H.counit) (tensorMor_unit_left_cast H.unit)
  have hLHS :
      castHom rfl (C.tensorObj_unit_left H.X)
        (C.comp (C.tensorMor H.counit (C.id H.X))
          (C.comp (shearRight H) (C.comp (C.tensorMor (C.id H.X) S') H.comul))) =
      conv H (C.id H.X) S' := by
    unfold shearRight conv
    rw [comp_castHom_id_left, ← C.assoc (C.tensorMor H.counit (C.id H.X)),
        ← C.assoc (C.tensorMor H.counit (C.id H.X)), C.tensorMor_comp, C.id_comp, C.comp_id]
    have hSwap : C.tensorMor H.counit H.mul =
        C.comp (C.tensorMor (C.id C.unitObj) H.mul) (C.tensorMor H.counit (C.id (C.tensorObj H.X H.X))) := by
      rw [C.tensorMor_comp, C.id_comp, C.comp_id]
    rw [hSwap, C.assoc (C.tensorMor (C.id C.unitObj) H.mul)]
    rw [← C.tensorMor_id H.X H.X, ← tensorMor_assoc_cast H.counit (C.id H.X) (C.id H.X)]
    rw [castHom_comp rfl (C.tensorObj_assoc H.X H.X H.X)
        (C.tensorObj_assoc C.unitObj H.X H.X)]
    rw [C.tensorMor_comp, C.id_comp, H.comul_counit_left]
    have hUL := tensorMor_castHom_left rfl (C.tensorObj_unit_left H.X).symm (C.id H.X) (C.id H.X)
    rw [C.tensorMor_id] at hUL
    rw [hUL, castHom_castHom, C.assoc]
    rw [← castHom_comp rfl (C.tensorObj_unit_left (C.tensorObj H.X H.X)) (C.tensorObj_unit_left H.X)]
    rw [tensorMor_unit_left_cast H.mul, castHom_comp_right, castHom_castHom, castHom_rfl, C.id_comp]
  rw [← hLHS, hApply, hRHS]

private lemma street_hopf_monoid_iff (C : StrictMonCat) (H : Bimonoid C) :
    HasAntipode H ↔ (IsIso C (shearLeft H) ∧ IsIso C (shearRight H)) := by
  constructor
  · rintro ⟨S, hSL, hSR⟩
    change conv H S (C.id H.X) = C.comp H.unit H.counit at hSL
    change conv H (C.id H.X) S = C.comp H.unit H.counit at hSR
    refine ⟨⟨shearLeftWith H S, ?_, ?_⟩, ⟨shearRightWith H S, ?_, ?_⟩⟩
    · rw [← shearLeftWith_id, shearLeftWith_comp, hSR, shearLeftWith_unit]
    · rw [← shearLeftWith_id, shearLeftWith_comp, hSL, shearLeftWith_unit]
    · rw [← shearRightWith_id, shearRightWith_comp, hSL, shearRightWith_unit]
    · rw [← shearRightWith_id, shearRightWith_comp, hSR, shearRightWith_unit]
  · rintro ⟨⟨invL, hLL, hLR⟩, ⟨invR, hRL, hRR⟩⟩
    rcases left_antipode_of_iso_shearLeft H invL hLL hLR with ⟨S, hSL⟩
    rcases right_antipode_of_iso_shearRight H invR hRL hRR with ⟨S', hSR⟩
    have hEq : S = S' := antipode_left_eq_right H S S' hSL hSR
    exact ⟨S, hSL, hEq ▸ hSR⟩

/-! ### Part 2: Universal Zerosumfree (`2Vect_KV`) Obstruction for Primitive Tensor Bialgebras -/

private lemma ofNatR_one (R : CommSemiringData) : ofNatR R 1 = R.one :=
  R.zero_add R.one

private lemma zerosumfree_no_tensor_antipode (R : CommSemiringData)
    (hZ : IsZeroSumFree R) (h10 : R.one ≠ R.zero) :
    ¬ ∃ S : Nat → Nat → R.Carrier, IsTensorAntipode R S := by
  rintro ⟨S, hS⟩
  have h00 := (hS 0 0).1
  dsimp only [tensorLeftConv, tensorUnitCounit, sumRange, binom] at h00
  rw [ofNatR_one, R.zero_add, R.one_mul] at h00
  have h11 := (hS 1 1).1
  dsimp only [tensorLeftConv, tensorUnitCounit, sumRange, binom] at h11
  rw [ofNatR_one, R.zero_add, R.one_mul, R.one_mul] at h11
  have hZero := (hZ (S 0 0) (S 1 1) h11).1
  exact h10 (h00.symm.trans hZero)

private lemma zerosumfree_no_tensor_shear_inv (R : CommSemiringData)
    (hZ : IsZeroSumFree R) (h10 : R.one ≠ R.zero) :
    ¬ ∃ T : (Nat × Nat) → (Nat × Nat) → R.Carrier, IsTensorShearLeftInv R T := by
  rintro ⟨T, _, hRL, _⟩
  have h0101 := hRL (0, 1) (0, 1)
  dsimp only [pairMatComp, tensorShearLeft, pairKronecker, sumRange] at h0101
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero, Nat.zero_add, Nat.le_refl,
      and_self, and_true, ite_true, ite_false, binom,
      show ¬ (1 ≤ 0) from by omega, show ¬ (1 + 0 = 0) from by omega,
      ofNatR_one, R.mul_zero, R.mul_one, R.zero_add, R.add_zero] at h0101
  have h0110 := hRL (0, 1) (1, 0)
  dsimp only [pairMatComp, tensorShearLeft, pairKronecker, sumRange] at h0110
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero, Nat.zero_add, Nat.le_refl,
      and_self, and_false, ite_true, ite_false, binom,
      show ¬ (0 = 1) from by omega, show (0 : Nat) ≤ 1 from by omega,
      show ¬ ((0, 1) = (1, 0)) from by decide,
      ofNatR_one, R.mul_zero, R.mul_one, R.zero_add] at h0110
  have hZero := (hZ (T (0, 1) (0, 1)) (T (0, 1) (1, 0)) h0110).1
  exact h10 (h0101.symm.trans hZero)

/-! ### Part 3: Concrete `2Vect_KV` (`Nat`) vs `2Vect_BC` (`Int`) Separation -/

private lemma nat_isZeroSumFree : IsZeroSumFree natSemiring := by
  intro (a : Nat) (b : Nat) h
  change a + b = 0 at h
  change a = 0 ∧ b = 0
  omega

private lemma int_not_isZeroSumFree : ¬ IsZeroSumFree intSemiring := by
  intro hZ
  have h1 : intSemiring.add (1 : Int) (-1 : Int) = intSemiring.zero := rfl
  have h0 : (1 : Int) = (0 : Int) := (hZ (1 : Int) (-1 : Int) h1).1
  exact absurd h0 (by decide)

private def intPowNeg1 : Nat → Int
  | 0 => 1
  | n + 1 => -intPowNeg1 n

private lemma intPowNeg1_add (a b : Nat) :
    intPowNeg1 (a + b) = intPowNeg1 a * intPowNeg1 b := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact (Int.one_mul _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [intPowNeg1]
    rw [ih, Int.neg_mul]

private def ofNatInt (n : Nat) : Int :=
  ofNatR intSemiring n

private lemma ofNatInt_succ (n : Nat) :
    ofNatInt (n + 1) = ofNatInt n + 1 := rfl

private lemma ofNatInt_eq (n : Nat) : ofNatInt n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ofNatInt_succ, ih]
    omega

private def sumInt (n : Nat) (f : Nat → Int) : Int :=
  sumRange intSemiring n f

private lemma sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

private lemma sumInt_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ, sumInt_succ,
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma sumInt_zero (n : Nat) (f : Nat → Int)
    (h : ∀ k, k < n → f k = 0) :
    sumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    rfl

private lemma sumInt_single (n i : Nat) (hi : i < n) (f : Nat → Int)
    (h : ∀ k, k < n → k ≠ i → f k = 0) :
    sumInt n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumInt_succ]
    by_cases hni : n = i
    · subst hni
      rw [sumInt_zero n f (fun k hk => h k (Nat.lt_succ_of_lt hk) (by omega)), Int.zero_add]
    · have hi' : i < n := by omega
      rw [ih hi' (fun k hk hki => h k (Nat.lt_succ_of_lt hk) hki),
          h n (Nat.lt_succ_self n) hni, Int.add_zero]

private lemma sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    omega

private lemma sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun k => c * f k) = c * sumInt n f := by
  induction n with
  | zero => exact (Int.mul_zero c).symm
  | succ n ih =>
    rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

private lemma sumInt_succ_shift (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
    rw [sumInt_succ]
    change (0 : Int) + f 0 = f 0 + 0
    omega
  | succ n ih =>
    rw [sumInt_succ (n + 1), ih, sumInt_succ]
    omega

private lemma sumInt_split (M N : Nat) (f : Nat → Int) :
    sumInt (M + N) f = sumInt M f + sumInt N (fun k => f (M + k)) := by
  induction N with
  | zero =>
    rw [Nat.add_zero]
    change sumInt M f = sumInt M f + 0
    omega
  | succ N ih =>
    rw [← Nat.add_assoc, sumInt_succ, sumInt_succ, ih]
    omega

private lemma binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

private lemma binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [binom]
    rw [ih, binom_gt_zero n (n + 1) (Nat.lt_succ_self n)]

private lemma binom_symm (n k : Nat) (hk : k ≤ n) : binom n (n - k) = binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ihn =>
    cases k with
    | zero =>
      rw [Nat.sub_zero]
      exact binom_self (n + 1)
    | succ k' =>
      by_cases hk' : k' = n
      · rw [hk']
        have h0 : n + 1 - (n + 1) = 0 := by omega
        rw [h0]
        exact (binom_self (n + 1)).symm
      · have hS1 : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [hS1]
        dsimp only [binom]
        have hS2 : n - (k' + 1) + 1 = n - k' := by omega
        rw [hS2, ihn (k' + 1) (by omega), ihn k' (by omega), Nat.add_comm]

private lemma alt_binom_sum (n : Nat) :
    sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 k) =
    if n = 0 then (1 : Int) else 0 := by
  induction n with
  | zero => rfl
  | succ n _ =>
    rw [sumInt_succ_shift]
    dsimp only [binom, intPowNeg1]
    have hStep :
        sumInt (n + 1)
          (fun k => ((binom n k + binom n (k + 1) : Nat) : Int) * (-intPowNeg1 k)) =
        sumInt (n + 1) (fun k => -((binom n k : Int) * intPowNeg1 k)) +
        sumInt (n + 1) (fun k => -((binom n (k + 1) : Int) * intPowNeg1 k)) := by
      rw [← sumInt_add]
      apply sumInt_congr
      intro k _
      have hCast : ((binom n k + binom n (k + 1) : Nat) : Int) =
          (binom n k : Int) + (binom n (k + 1) : Int) := by omega
      rw [hCast, Int.add_mul, Int.mul_neg, Int.mul_neg]
    rw [hStep]
    have hNeg1 : sumInt (n + 1) (fun k => -((binom n k : Int) * intPowNeg1 k)) =
        -(sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 k)) := by
      have hM := sumInt_mul_left (n + 1) (-1 : Int) (fun k => (binom n k : Int) * intPowNeg1 k)
      have hEq : sumInt (n + 1) (fun k => -((binom n k : Int) * intPowNeg1 k)) =
          sumInt (n + 1) (fun k => (-1 : Int) * ((binom n k : Int) * intPowNeg1 k)) := by
        apply sumInt_congr; intro k _; omega
      rw [hEq, hM]; omega
    have hShift :
        (1 : Int) * 1 +
          sumInt (n + 1) (fun k => -((binom n (k + 1) : Int) * intPowNeg1 k)) =
        sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 k) := by
      have hLast : binom n (n + 1) = 0 := binom_gt_zero n (n + 1) (Nat.lt_succ_self n)
      rw [sumInt_succ, hLast]
      have h1 := sumInt_succ_shift n (fun k => (binom n k : Int) * intPowNeg1 k)
      rw [h1]
      dsimp only [binom, intPowNeg1]
      have hCon : sumInt n (fun k => -((binom n (k + 1) : Int) * intPowNeg1 k)) =
          sumInt n (fun k => (binom n (k + 1) : Int) * (-intPowNeg1 k)) := by
        apply sumInt_congr; intro k _; rw [Int.mul_neg]
      rw [hCon]
      have hZeroTerm : ((0 : Nat) : Int) * intPowNeg1 n = 0 := Int.zero_mul _
      have hB0 : binom n 0 = 1 := by cases n <;> rfl
      rw [hZeroTerm, hB0]
      omega
    rw [hNeg1]
    omega

private lemma alt_binom_sum_rev (n : Nat) :
    sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 (n - k)) =
    if n = 0 then (1 : Int) else 0 := by
  have hsq : ∀ m : Nat, intPowNeg1 m * intPowNeg1 m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [intPowNeg1]
      rw [Int.neg_mul_neg, ih]
  have hEq : sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 (n - k)) =
      intPowNeg1 n * sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 k) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro k hk
    have hn : intPowNeg1 n = intPowNeg1 (n - k) * intPowNeg1 k := by
      have hAdd : n = (n - k) + k := by omega
      rw [← intPowNeg1_add, ← hAdd]
    rw [hn]
    calc (binom n k : Int) * intPowNeg1 (n - k)
        = (binom n k : Int) * (intPowNeg1 (n - k) * (intPowNeg1 k * intPowNeg1 k)) := by
            rw [hsq k, Int.mul_one]
      _ = intPowNeg1 (n - k) * intPowNeg1 k * ((binom n k : Int) * intPowNeg1 k) := by
            rw [Int.mul_assoc, Int.mul_left_comm (binom n k : Int),
                ← Int.mul_assoc (intPowNeg1 (n - k)), Int.mul_left_comm (intPowNeg1 k),
                Int.mul_assoc]
  rw [hEq, alt_binom_sum]
  cases n with
  | zero => rfl
  | succ _ => exact Int.mul_zero _

private def intTensorAntipode (n m : Nat) : Int :=
  if n = m then intPowNeg1 n else 0

private lemma intTensorAntipode_spec : IsTensorAntipode intSemiring intTensorAntipode := by
  intro n m
  constructor
  · unfold tensorLeftConv tensorUnitCounit intTensorAntipode
    change sumInt (n + 1)
        (fun k => if n - k ≤ m then ofNatInt (binom n k) *
          (if k = m - (n - k) then intPowNeg1 k else (0 : Int)) else (0 : Int)) =
      if n = 0 ∧ m = 0 then (1 : Int) else 0
    by_cases hnm : n = m
    · subst hnm
      have hCon : sumInt (n + 1)
          (fun k => if n - k ≤ n then ofNatInt (binom n k) *
            (if k = n - (n - k) then intPowNeg1 k else (0 : Int)) else (0 : Int)) =
          sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 k) := by
        apply sumInt_congr
        intro k hk
        have hle : n - k ≤ n := Nat.sub_le n k
        have heq : k = n - (n - k) := by omega
        rw [if_pos hle, if_pos heq, ofNatInt_eq]
      rw [hCon, alt_binom_sum]
      by_cases hn : n = 0
      · subst hn; rfl
      · rw [if_neg hn, if_neg (fun h => hn h.1)]
    · have hZ : sumInt (n + 1)
          (fun k => if n - k ≤ m then ofNatInt (binom n k) *
            (if k = m - (n - k) then intPowNeg1 k else (0 : Int)) else (0 : Int)) = 0 := by
        apply sumInt_zero
        intro k hk
        by_cases hle : n - k ≤ m
        · have hne : k ≠ m - (n - k) := by omega
          rw [if_pos hle, if_neg hne]
          exact Int.mul_zero _
        · rw [if_neg hle]
      rw [hZ, if_neg (fun h => hnm (h.1.trans h.2.symm))]
  · unfold tensorRightConv tensorUnitCounit intTensorAntipode
    change sumInt (n + 1)
        (fun k => if k ≤ m then ofNatInt (binom n k) *
          (if n - k = m - k then intPowNeg1 (n - k) else (0 : Int)) else (0 : Int)) =
      if n = 0 ∧ m = 0 then (1 : Int) else 0
    by_cases hnm : n = m
    · subst hnm
      have hCon : sumInt (n + 1)
          (fun k => if k ≤ n then ofNatInt (binom n k) *
            (if n - k = n - k then intPowNeg1 (n - k) else (0 : Int)) else (0 : Int)) =
          sumInt (n + 1) (fun k => (binom n k : Int) * intPowNeg1 (n - k)) := by
        apply sumInt_congr
        intro k hk
        have hle : k ≤ n := by omega
        rw [if_pos hle, if_pos rfl, ofNatInt_eq]
      rw [hCon, alt_binom_sum_rev]
      by_cases hn : n = 0
      · subst hn; rfl
      · rw [if_neg hn, if_neg (fun h => hn h.1)]
    · have hZ : sumInt (n + 1)
          (fun k => if k ≤ m then ofNatInt (binom n k) *
            (if n - k = m - k then intPowNeg1 (n - k) else (0 : Int)) else (0 : Int)) = 0 := by
        apply sumInt_zero
        intro k hk
        by_cases hle : k ≤ m
        · have hne : n - k ≠ m - k := by omega
          rw [if_pos hle, if_neg hne]
          exact Int.mul_zero _
        · rw [if_neg hle]
      rw [hZ, if_neg (fun h => hnm (h.1.trans h.2.symm))]

private lemma binom_absorption (x y : Nat) :
    (y + 1) * binom (x + 1) (y + 1) = (x + 1) * binom x y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' =>
      dsimp only [binom]
      rw [Nat.mul_zero, Nat.mul_zero]
  | succ x ihx =>
    cases y with
    | zero =>
      have h1x : ∀ z, binom z 1 = z := by
        intro z; induction z with
        | zero => rfl
        | succ z ihz =>
          change binom z 0 + binom z 1 = z + 1
          have h0 : binom z 0 = 1 := by cases z <;> rfl
          rw [h0, ihz]; omega
      change 1 * binom (x + 2) 1 = (x + 2) * binom (x + 1) 0
      rw [h1x (x + 2)]
      change 1 * (x + 2) = (x + 2) * 1
      omega
    | succ y' =>
      have hL := ihx y'
      have hR := ihx (y' + 1)
      have hStep : (y' + 2) * (binom (x + 1) (y' + 1) + binom (x + 1) (y' + 2)) =
          (y' + 1) * binom (x + 1) (y' + 1) + binom (x + 1) (y' + 1) +
          (y' + 2) * binom (x + 1) (y' + 2) := by
        rw [Nat.mul_add]
        have hSplit : (y' + 2) * binom (x + 1) (y' + 1) =
            (y' + 1) * binom (x + 1) (y' + 1) + binom (x + 1) (y' + 1) := by
          rw [show y' + 2 = (y' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        omega
      change (y' + 2) * (binom (x + 1) (y' + 1) + binom (x + 1) (y' + 2)) =
          (x + 2) * (binom x y' + binom x (y' + 1))
      rw [hStep, hL, hR]
      have hSplitR : (x + 2) * (binom x y' + binom x (y' + 1)) =
          (x + 1) * binom x y' + (binom x y' + binom x (y' + 1)) +
          (x + 1) * binom x (y' + 1) := by
        rw [Nat.mul_add]
        have h1 : (x + 2) * binom x y' = (x + 1) * binom x y' + binom x y' := by
          rw [show x + 2 = (x + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        have h2 : (x + 2) * binom x (y' + 1) = (x + 1) * binom x (y' + 1) + binom x (y' + 1) := by
          rw [show x + 2 = (x + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        omega
      have hPas : binom (x + 1) (y' + 1) = binom x y' + binom x (y' + 1) := rfl
      rw [hSplitR, hPas]

private lemma binom_mul_binom (b e d : Nat) (hde : d ≤ e) (heb : e ≤ b) :
    binom b e * binom e d = binom b d * binom (b - d) (e - d) := by
  induction b generalizing e d with
  | zero =>
    have he : e = 0 := by omega
    have hd : d = 0 := by omega
    subst he; subst hd; rfl
  | succ b ih =>
    cases e with
    | zero =>
      have hd : d = 0 := by omega
      subst hd
      dsimp only [binom]
      rw [Nat.sub_zero]
      rfl
    | succ e' =>
      cases d with
      | zero =>
        rw [Nat.sub_zero, Nat.sub_zero]
        change binom (b + 1) (e' + 1) * 1 = 1 * binom (b + 1) (e' + 1)
        rw [Nat.mul_one, Nat.one_mul]
      | succ d' =>
        have hde' : d' ≤ e' := by omega
        have heb' : e' ≤ b := by omega
        have h1 : (b + 1) - (d' + 1) = b - d' := by omega
        have h2 : (e' + 1) - (d' + 1) = e' - d' := by omega
        rw [h1, h2]
        have hA := ih e' d' hde' heb'
        have hMul : (e' + 1) * (binom (b + 1) (e' + 1) * binom (e' + 1) (d' + 1)) =
            (e' + 1) * (binom (b + 1) (d' + 1) * binom (b - d') (e' - d')) := by
          have hL1 : (e' + 1) * (binom (b + 1) (e' + 1) * binom (e' + 1) (d' + 1)) =
              (b + 1) * binom b e' * binom (e' + 1) (d' + 1) := by
            rw [← Nat.mul_assoc, binom_absorption b e']
          have hBoth : (d' + 1) * ((e' + 1) * (binom (b + 1) (e' + 1) * binom (e' + 1) (d' + 1))) =
              (d' + 1) * ((e' + 1) * (binom (b + 1) (d' + 1) * binom (b - d') (e' - d'))) := by
            calc (d' + 1) * ((e' + 1) * (binom (b + 1) (e' + 1) * binom (e' + 1) (d' + 1)))
                = (b + 1) * (binom b e' * ((d' + 1) * binom (e' + 1) (d' + 1))) := by
                    rw [hL1, Nat.mul_assoc, Nat.mul_left_comm (d' + 1), Nat.mul_left_comm (d' + 1)]
              _ = (b + 1) * (binom b e' * ((e' + 1) * binom e' d')) := by
                    rw [binom_absorption e' d']
              _ = (e' + 1) * ((b + 1) * (binom b e' * binom e' d')) := by
                    rw [Nat.mul_left_comm (binom b e'), Nat.mul_left_comm (b + 1)]
              _ = (e' + 1) * ((b + 1) * (binom b d' * binom (b - d') (e' - d'))) := by
                    rw [hA]
              _ = (e' + 1) * (((b + 1) * binom b d') * binom (b - d') (e' - d')) := by
                    rw [Nat.mul_assoc]
              _ = (e' + 1) * (((d' + 1) * binom (b + 1) (d' + 1)) * binom (b - d') (e' - d')) := by
                    rw [← binom_absorption b d']
              _ = (d' + 1) * ((e' + 1) * (binom (b + 1) (d' + 1) * binom (b - d') (e' - d'))) := by
                    rw [Nat.mul_assoc, Nat.mul_left_comm (e' + 1)]
          exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d') hBoth
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos e') hMul

private def intShearLeftInv (p q : Nat × Nat) : Int :=
  if q.2 ≤ p.2 ∧ p.1 + (p.2 - q.2) = q.1 then
    intPowNeg1 (p.2 - q.2) * (binom p.2 q.2 : Int)
  else 0

private lemma intShearLeftInv_spec : IsTensorShearLeftInv intSemiring intShearLeftInv := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hgt
    unfold intShearLeftInv
    rw [if_neg (by omega)]
    rfl
  · intro p q
    unfold pairMatComp tensorShearLeft intShearLeftInv pairKronecker
    change sumInt (p.1 + p.2 + 1)
        (fun s => sumInt (s + 1)
          (fun a =>
            (if s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a then
              intPowNeg1 (p.2 - (s - a)) * (binom p.2 (s - a) : Int) else (0 : Int)) *
            (if q.2 ≤ s - a ∧ a + (s - a - q.2) = q.1 then
              ofNatInt (binom (s - a) q.2) else (0 : Int)))) =
      if p = q then (1 : Int) else 0
    by_cases hsum : q.1 + q.2 = p.1 + p.2
    · have hOuter :
          sumInt (p.1 + p.2 + 1)
            (fun s => sumInt (s + 1)
              (fun a =>
                (if s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a then
                  intPowNeg1 (p.2 - (s - a)) * (binom p.2 (s - a) : Int) else (0 : Int)) *
                (if q.2 ≤ s - a ∧ a + (s - a - q.2) = q.1 then
                  ofNatInt (binom (s - a) q.2) else (0 : Int)))) =
          sumInt (p.1 + p.2 + 1)
            (fun a =>
              (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                intPowNeg1 (p.2 - (p.1 + p.2 - a)) * (binom p.2 (p.1 + p.2 - a) : Int) else (0 : Int)) *
              (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                ofNatInt (binom (p.1 + p.2 - a) q.2) else (0 : Int))) := by
        apply sumInt_single (p.1 + p.2 + 1) (p.1 + p.2) (Nat.lt_succ_self _)
        intro s hs hne
        apply sumInt_zero
        intro a ha
        have hBad : ¬ (s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a) := by omega
        rw [if_neg hBad]
        exact Int.zero_mul _
      rw [hOuter]
      by_cases hle : q.2 ≤ p.2
      · have hSumEq :
            sumInt (p.1 + p.2 + 1)
              (fun a =>
                (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                  intPowNeg1 (p.2 - (p.1 + p.2 - a)) * (binom p.2 (p.1 + p.2 - a) : Int) else (0 : Int)) *
                (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                  ofNatInt (binom (p.1 + p.2 - a) q.2) else (0 : Int))) =
            (binom p.2 q.2 : Int) *
              sumInt (p.2 - q.2 + 1)
                (fun j => (binom (p.2 - q.2) j : Int) * intPowNeg1 j) := by
          rw [← sumInt_mul_left]
          have hLen : p.1 + p.2 + 1 = (p.1 + (p.2 - q.2 + 1)) + q.2 := by omega
          rw [hLen, sumInt_split (p.1 + (p.2 - q.2 + 1)) q.2,
              sumInt_split p.1 (p.2 - q.2 + 1)]
          have hZ1 : sumInt p.1
              (fun a =>
                (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                  intPowNeg1 (p.2 - (p.1 + p.2 - a)) * (binom p.2 (p.1 + p.2 - a) : Int) else (0 : Int)) *
                (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                  ofNatInt (binom (p.1 + p.2 - a) q.2) else (0 : Int))) = 0 := by
            apply sumInt_zero; intro a ha
            rw [if_neg (by omega)]; exact Int.zero_mul _
          have hZ2 : sumInt q.2
              (fun k =>
                (if p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) ≤ p.2 ∧
                    p.1 + (p.2 - (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k))) =
                    p.1 + (p.2 - q.2 + 1) + k then
                  intPowNeg1 (p.2 - (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k))) *
                    (binom p.2 (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k)) : Int) else (0 : Int)) *
                (if q.2 ≤ p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) ∧
                    p.1 + (p.2 - q.2 + 1) + k + (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) - q.2) = q.1 then
                  ofNatInt (binom (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k)) q.2)
                else (0 : Int))) = 0 := by
            apply sumInt_zero; intro k hk
            have hBad : ¬ (q.2 ≤ p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) ∧
                p.1 + (p.2 - q.2 + 1) + k + (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) - q.2) = q.1) := by omega
            rw [if_neg hBad]; exact Int.mul_zero _
          rw [hZ1, hZ2, Int.zero_add, Int.add_zero]
          apply sumInt_congr
          intro j hj
          have h1 : p.1 + p.2 - (p.1 + j) ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - (p.1 + j))) = p.1 + j := by omega
          have h2 : q.2 ≤ p.1 + p.2 - (p.1 + j) ∧ p.1 + j + (p.1 + p.2 - (p.1 + j) - q.2) = q.1 := by omega
          rw [if_pos h1, if_pos h2, ofNatInt_eq]
          have hSub : p.2 - (p.1 + p.2 - (p.1 + j)) = j := by omega
          rw [hSub]
          have hBin := binom_mul_binom p.2 (p.1 + p.2 - (p.1 + j)) q.2 (by omega) (by omega)
          have hIdx : p.1 + p.2 - (p.1 + j) - q.2 = (p.2 - q.2) - j := by omega
          rw [hIdx, binom_symm (p.2 - q.2) j (by omega)] at hBin
          have hInt : ((binom p.2 (p.1 + p.2 - (p.1 + j)) : Int) *
              (binom (p.1 + p.2 - (p.1 + j)) q.2 : Int)) =
              (binom p.2 q.2 : Int) * (binom (p.2 - q.2) j : Int) := by
            have := congrArg (fun z : Nat => (z : Int)) hBin
            rw [Int.natCast_mul, Int.natCast_mul] at this
            exact this
          rw [Int.mul_assoc, hInt, Int.mul_left_comm (intPowNeg1 j),
              Int.mul_comm (intPowNeg1 j)]
        rw [hSumEq, alt_binom_sum]
        by_cases hpq : p = q
        · subst hpq
          have h0 : p.2 - p.2 = 0 := by omega
          rw [h0, if_pos rfl, if_pos rfl, Int.mul_one, binom_self p.2]
          rfl
        · have hne0 : p.2 - q.2 ≠ 0 := by
            intro h0
            apply hpq
            rcases p with ⟨p1, p2⟩
            rcases q with ⟨q1, q2⟩
            dsimp only at hsum hle h0
            have h1 : p1 = q1 := by omega
            have h2 : p2 = q2 := by omega
            subst h1; subst h2; rfl
          rw [if_neg hne0, if_neg hpq, Int.mul_zero]
      · have hZ : sumInt (p.1 + p.2 + 1)
            (fun a =>
              (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                intPowNeg1 (p.2 - (p.1 + p.2 - a)) * (binom p.2 (p.1 + p.2 - a) : Int) else (0 : Int)) *
              (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                ofNatInt (binom (p.1 + p.2 - a) q.2) else (0 : Int))) = 0 := by
          apply sumInt_zero; intro a ha
          by_cases h1 : p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a
          · rw [if_pos h1, if_neg (by omega)]; exact Int.mul_zero _
          · rw [if_neg h1]; exact Int.zero_mul _
        rw [hZ, if_neg (fun h => hle (by rw [h]; exact Nat.le_refl _))]
    · have hZ :
          sumInt (p.1 + p.2 + 1)
            (fun s => sumInt (s + 1)
              (fun a =>
                (if s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a then
                  intPowNeg1 (p.2 - (s - a)) * (binom p.2 (s - a) : Int) else (0 : Int)) *
                (if q.2 ≤ s - a ∧ a + (s - a - q.2) = q.1 then
                  ofNatInt (binom (s - a) q.2) else (0 : Int)))) = 0 := by
        apply sumInt_zero; intro s hs
        apply sumInt_zero; intro a ha
        by_cases h1 : s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a
        · rw [if_pos h1, if_neg (by omega)]; exact Int.mul_zero _
        · rw [if_neg h1]; exact Int.zero_mul _
      rw [hZ, if_neg (fun h => hsum (by rw [h]))]
  · intro p q
    unfold pairMatComp tensorShearLeft intShearLeftInv pairKronecker
    change sumInt (p.1 + p.2 + 1)
        (fun s => sumInt (s + 1)
          (fun a =>
            (if s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a then
              ofNatInt (binom p.2 (s - a)) else (0 : Int)) *
            (if q.2 ≤ s - a ∧ a + (s - a - q.2) = q.1 then
              intPowNeg1 (s - a - q.2) * (binom (s - a) q.2 : Int) else (0 : Int)))) =
      if p = q then (1 : Int) else 0
    by_cases hsum : q.1 + q.2 = p.1 + p.2
    · have hOuter :
          sumInt (p.1 + p.2 + 1)
            (fun s => sumInt (s + 1)
              (fun a =>
                (if s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a then
                  ofNatInt (binom p.2 (s - a)) else (0 : Int)) *
                (if q.2 ≤ s - a ∧ a + (s - a - q.2) = q.1 then
                  intPowNeg1 (s - a - q.2) * (binom (s - a) q.2 : Int) else (0 : Int)))) =
          sumInt (p.1 + p.2 + 1)
            (fun a =>
              (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                ofNatInt (binom p.2 (p.1 + p.2 - a)) else (0 : Int)) *
              (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                intPowNeg1 (p.1 + p.2 - a - q.2) * (binom (p.1 + p.2 - a) q.2 : Int) else (0 : Int))) := by
        apply sumInt_single (p.1 + p.2 + 1) (p.1 + p.2) (Nat.lt_succ_self _)
        intro s hs hne
        apply sumInt_zero; intro a ha
        rw [if_neg (by omega)]; exact Int.zero_mul _
      rw [hOuter]
      by_cases hle : q.2 ≤ p.2
      · have hSumEq :
            sumInt (p.1 + p.2 + 1)
              (fun a =>
                (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                  ofNatInt (binom p.2 (p.1 + p.2 - a)) else (0 : Int)) *
                (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                  intPowNeg1 (p.1 + p.2 - a - q.2) * (binom (p.1 + p.2 - a) q.2 : Int) else (0 : Int))) =
            (binom p.2 q.2 : Int) *
              sumInt (p.2 - q.2 + 1)
                (fun j => (binom (p.2 - q.2) j : Int) * intPowNeg1 ((p.2 - q.2) - j)) := by
          rw [← sumInt_mul_left]
          have hLen : p.1 + p.2 + 1 = (p.1 + (p.2 - q.2 + 1)) + q.2 := by omega
          rw [hLen, sumInt_split (p.1 + (p.2 - q.2 + 1)) q.2,
              sumInt_split p.1 (p.2 - q.2 + 1)]
          have hZ1 : sumInt p.1
              (fun a =>
                (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                  ofNatInt (binom p.2 (p.1 + p.2 - a)) else (0 : Int)) *
                (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                  intPowNeg1 (p.1 + p.2 - a - q.2) * (binom (p.1 + p.2 - a) q.2 : Int) else (0 : Int))) = 0 := by
            apply sumInt_zero; intro a ha
            rw [if_neg (by omega)]; exact Int.zero_mul _
          have hZ2 : sumInt q.2
              (fun k =>
                (if p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) ≤ p.2 ∧
                    p.1 + (p.2 - (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k))) =
                    p.1 + (p.2 - q.2 + 1) + k then
                  ofNatInt (binom p.2 (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k)))
                else (0 : Int)) *
                (if q.2 ≤ p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) ∧
                    p.1 + (p.2 - q.2 + 1) + k + (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) - q.2) = q.1 then
                  intPowNeg1 (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) - q.2) *
                    (binom (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k)) q.2 : Int) else (0 : Int))) = 0 := by
            apply sumInt_zero; intro k hk
            have hBad : ¬ (q.2 ≤ p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) ∧
                p.1 + (p.2 - q.2 + 1) + k + (p.1 + p.2 - (p.1 + (p.2 - q.2 + 1) + k) - q.2) = q.1) := by omega
            rw [if_neg hBad]; exact Int.mul_zero _
          rw [hZ1, hZ2, Int.zero_add, Int.add_zero]
          apply sumInt_congr
          intro j hj
          have h1 : p.1 + p.2 - (p.1 + j) ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - (p.1 + j))) = p.1 + j := by omega
          have h2 : q.2 ≤ p.1 + p.2 - (p.1 + j) ∧ p.1 + j + (p.1 + p.2 - (p.1 + j) - q.2) = q.1 := by omega
          rw [if_pos h1, if_pos h2, ofNatInt_eq]
          have hIdx : p.1 + p.2 - (p.1 + j) - q.2 = (p.2 - q.2) - j := by omega
          rw [hIdx]
          have hBin := binom_mul_binom p.2 (p.1 + p.2 - (p.1 + j)) q.2 (by omega) (by omega)
          rw [hIdx, binom_symm (p.2 - q.2) j (by omega)] at hBin
          have hInt : ((binom p.2 (p.1 + p.2 - (p.1 + j)) : Int) *
              (binom (p.1 + p.2 - (p.1 + j)) q.2 : Int)) =
              (binom p.2 q.2 : Int) * (binom (p.2 - q.2) j : Int) := by
            have := congrArg (fun z : Nat => (z : Int)) hBin
            rw [Int.natCast_mul, Int.natCast_mul] at this
            exact this
          rw [Int.mul_left_comm (binom p.2 (p.1 + p.2 - (p.1 + j)) : Int), hInt,
              Int.mul_left_comm (intPowNeg1 (p.2 - q.2 - j)),
              Int.mul_comm (intPowNeg1 (p.2 - q.2 - j))]
        rw [hSumEq, alt_binom_sum_rev]
        by_cases hpq : p = q
        · subst hpq
          have h0 : p.2 - p.2 = 0 := by omega
          rw [h0, if_pos rfl, if_pos rfl, Int.mul_one, binom_self p.2]
          rfl
        · have hne0 : p.2 - q.2 ≠ 0 := by
            intro h0
            apply hpq
            rcases p with ⟨p1, p2⟩
            rcases q with ⟨q1, q2⟩
            dsimp only at hsum hle h0
            have h1 : p1 = q1 := by omega
            have h2 : p2 = q2 := by omega
            subst h1; subst h2; rfl
          rw [if_neg hne0, if_neg hpq, Int.mul_zero]
      · have hZ : sumInt (p.1 + p.2 + 1)
            (fun a =>
              (if p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a then
                ofNatInt (binom p.2 (p.1 + p.2 - a)) else (0 : Int)) *
              (if q.2 ≤ p.1 + p.2 - a ∧ a + (p.1 + p.2 - a - q.2) = q.1 then
                intPowNeg1 (p.1 + p.2 - a - q.2) * (binom (p.1 + p.2 - a) q.2 : Int) else (0 : Int))) = 0 := by
          apply sumInt_zero; intro a ha
          by_cases h1 : p.1 + p.2 - a ≤ p.2 ∧ p.1 + (p.2 - (p.1 + p.2 - a)) = a
          · rw [if_pos h1, if_neg (by omega)]; exact Int.mul_zero _
          · rw [if_neg h1]; exact Int.zero_mul _
        rw [hZ, if_neg (fun h => hle (by rw [h]; exact Nat.le_refl _))]
    · have hZ :
          sumInt (p.1 + p.2 + 1)
            (fun s => sumInt (s + 1)
              (fun a =>
                (if s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a then
                  ofNatInt (binom p.2 (s - a)) else (0 : Int)) *
                (if q.2 ≤ s - a ∧ a + (s - a - q.2) = q.1 then
                  intPowNeg1 (s - a - q.2) * (binom (s - a) q.2 : Int) else (0 : Int)))) = 0 := by
        apply sumInt_zero; intro s hs
        apply sumInt_zero; intro a ha
        by_cases h1 : s - a ≤ p.2 ∧ p.1 + (p.2 - (s - a)) = a
        · rw [if_pos h1, if_neg (by omega)]; exact Int.mul_zero _
        · rw [if_neg h1]; exact Int.zero_mul _
      rw [hZ, if_neg (fun h => hsum (by rw [h]))]

/-! ### Part 4: Concrete `2Vect_G` Group-Like Contrast in `2Vect_KV` (`Nat[Z/2Z]`) -/

private def natZ2Antipode (g h : Bool) : Nat :=
  if g = h then 1 else 0

private lemma natZ2Antipode_spec : IsZ2Antipode natSemiring natZ2Antipode := by
  intro g h
  cases g <;> cases h <;> exact ⟨rfl, rfl⟩

private lemma natZ2ShearLeftInv_spec :
    IsZ2ShearLeftInv natSemiring (z2ShearLeft natSemiring) := by
  constructor
  · intro ⟨p1, p2⟩ ⟨q1, q2⟩
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl
  · intro ⟨p1, p2⟩ ⟨q1, q2⟩
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_356829.main := by
  refine ⟨street_hopf_monoid_iff, ?_, ?_, ?_⟩
  · intro R hZ h10
    exact ⟨zerosumfree_no_tensor_antipode R hZ h10, zerosumfree_no_tensor_shear_inv R hZ h10⟩
  · refine ⟨nat_isZeroSumFree, Nat.one_ne_zero,
      zerosumfree_no_tensor_antipode natSemiring nat_isZeroSumFree Nat.one_ne_zero,
      zerosumfree_no_tensor_shear_inv natSemiring nat_isZeroSumFree Nat.one_ne_zero,
      int_not_isZeroSumFree,
      ⟨intTensorAntipode, intTensorAntipode_spec⟩,
      ⟨intShearLeftInv, intShearLeftInv_spec⟩⟩
  · exact ⟨⟨natZ2Antipode, natZ2Antipode_spec⟩, ⟨z2ShearLeft natSemiring, natZ2ShearLeftInv_spec⟩⟩
