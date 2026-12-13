import OMAStatements.S_mo_229455

/-!
# Proof of MO-229455: Transgression map in the Grothendieck spectral sequence of Ext

Constructive diagram-chase proof of Colliot-Thelene--Sansuc Lemma 1.A.4
(zero classical choice, zero sorry).
-/

open OMA.S_mo_229455

private lemma eq_neg_of_add_eq_zero_right_grp {A : Type} [AddCommGroup A] {x y : A}
    (h : x + y = 0) : y = -x := by
  have h1 : -x + (x + y) = -x + 0 := congrArg (-x + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

private lemma neg_zero_grp {A : Type} [AddCommGroup A] : -(0 : A) = 0 :=
  (eq_neg_of_add_eq_zero_right_grp (add_zero (0 : A))).symm

private lemma sub_zero_grp {A : Type} [AddCommGroup A] (x : A) : x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero_grp, add_zero]

private lemma sub_self_grp {A : Type} [AddCommGroup A] (x : A) : x - x = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma neg_neg_grp {A : Type} [AddCommGroup A] (x : A) : -(-x) = x :=
  (eq_neg_of_add_eq_zero_right_grp (neg_add_cancel x)).symm

private lemma map_neg_hom {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x : A) : f (-x) = -(f x) := by
  have h : f x + f (-x) = 0 := by
    rw [← f.map_add, add_neg_cancel, f.map_zero]
  exact eq_neg_of_add_eq_zero_right_grp h

private lemma map_sub_hom {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, f.map_add, map_neg_hom, ← sub_eq_add_neg]

private lemma eq_of_sub_eq_zero_grp {A : Type} [AddCommGroup A] {x y : A}
    (h : x - y = 0) : x = y := by
  have h1 : x - y + y = 0 + y := congrArg (· + y) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

private lemma yoneda_exists (E : FourTermExact)
    (w : E.W.obj 0) (hw : E.W.d 0 w = (E.W.inst 1).zero) :
    ∃ z y x, IsYonedaLift E w z y x ∧ E.X.d 2 x = (E.X.inst 3).zero := by
  obtain ⟨z, hz⟩ := E.delta_surj 0 w
  have hdz : E.delta.f 1 (E.Z.d 0 z) = (E.W.inst 1).zero := by
    rw [E.delta.comm 0 z, hz, hw]
  obtain ⟨y, hy⟩ := E.exact_Z 1 (E.Z.d 0 z) hdz
  have hdy : E.v.f 2 (E.Y.d 1 y) = (E.Z.inst 2).zero := by
    rw [E.v.comm 1 y, hy, E.Z.d_comp 0 z]
  obtain ⟨x, hx⟩ := E.exact_Y 2 (E.Y.d 1 y) hdy
  have hdx : E.X.d 2 x = (E.X.inst 3).zero := by
    apply E.u_inj 3
    rw [E.u.comm 2 x, hx, E.Y.d_comp 1 y]
  exact ⟨z, y, x, ⟨hz, hy, hx⟩, hdx⟩

private lemma yoneda_well_defined (E : FourTermExact)
    (w : E.W.obj 0) (z₁ : E.Z.obj 0) (y₁ : E.Y.obj 1) (x₁ : E.X.obj 2)
    (z₂ : E.Z.obj 0) (y₂ : E.Y.obj 1) (x₂ : E.X.obj 2)
    (h1 : IsYonedaLift E w z₁ y₁ x₁) (h2 : IsYonedaLift E w z₂ y₂ x₂) :
    InH2Eq E.X x₁ x₂ := by
  let _ := E.X.inst 1
  let _ := E.X.inst 2
  let _ := E.Y.inst 0
  let _ := E.Y.inst 1
  let _ := E.Y.inst 2
  let _ := E.Z.inst 0
  let _ := E.Z.inst 1
  let _ := E.W.inst 0
  have hdz : E.delta.f 0 (z₁ - z₂) = (E.W.inst 0).zero := by
    change E.delta.f 0 (z₁ - z₂) = 0
    rw [map_sub_hom, h1.1, h2.1, sub_self_grp]
  obtain ⟨y₀, hy₀⟩ := E.exact_Z 0 (z₁ - z₂) hdz
  have hvy : E.v.f 1 (y₁ - y₂ - E.Y.d 0 y₀) = (E.Z.inst 1).zero := by
    change E.v.f 1 (y₁ - y₂ - E.Y.d 0 y₀) = 0
    rw [map_sub_hom, map_sub_hom, h1.2.1, h2.2.1, E.v.comm 0 y₀, hy₀, map_sub_hom, sub_self_grp]
  obtain ⟨s, hs⟩ := E.exact_Y 1 (y₁ - y₂ - E.Y.d 0 y₀) hvy
  have hux : E.u.f 2 (x₁ - x₂ - E.X.d 1 s) = (E.Y.inst 2).zero := by
    change E.u.f 2 (x₁ - x₂ - E.X.d 1 s) = 0
    rw [map_sub_hom, map_sub_hom, h1.2.2, h2.2.2, E.u.comm 1 s, hs,
        map_sub_hom, map_sub_hom]
    have hcomp : E.Y.d 1 (E.Y.d 0 y₀) = 0 := E.Y.d_comp 0 y₀
    rw [hcomp, sub_zero_grp, sub_self_grp]
  have hx0 : x₁ - x₂ - E.X.d 1 s = 0 := E.u_inj 2 (x₁ - x₂ - E.X.d 1 s) hux
  exact ⟨s, eq_of_sub_eq_zero_grp hx0⟩

private lemma transgression_well_defined (K : Bicomplex)
    (k01 : K.obj 0 1) (k10 : K.obj 1 0) (k01' : K.obj 0 1) (k10' : K.obj 1 0)
    (h1 : IsTransgressionLift K k01 k10) (h2 : IsTransgressionLift K k01' k10')
    (heq : InE2_01_Eq K k01 k01') :
    K.dv 2 0 (K.dh 1 0 k10) = (K.inst 2 1).zero ∧
    K.dh 2 0 (K.dh 1 0 k10) = (K.inst 3 0).zero ∧
    InE2_20_Eq K (K.dh 1 0 k10) (K.dh 1 0 k10') := by
  let _ := K.inst 0 0
  let _ := K.inst 0 1
  let _ := K.inst 1 0
  let _ := K.inst 1 1
  let _ := K.inst 2 0
  let _ := K.inst 2 1
  have hdv : K.dv 2 0 (K.dh 1 0 k10) = (K.inst 2 1).zero := by
    change K.dv 2 0 (K.dh 1 0 k10) = 0
    rw [K.comm 1 0 k10, h1.2, map_neg_hom]
    have hsq : K.dh 1 1 (K.dh 0 1 k01) = 0 := K.dh_sq 0 1 k01
    rw [hsq, neg_zero_grp]
  have hdh : K.dh 2 0 (K.dh 1 0 k10) = (K.inst 3 0).zero := K.dh_sq 1 0 k10
  refine ⟨hdv, hdh, ?_⟩
  obtain ⟨s, hs⟩ := heq
  refine ⟨k10 - k10' + K.dh 0 0 s, ?_, ?_⟩
  · rw [(K.dv 1 0).map_add, map_sub_hom, h1.2, h2.2, K.comm 0 0 s, ← hs, map_sub_hom]
    rw [sub_eq_add_neg, neg_neg_grp, sub_eq_add_neg, add_assoc]
    rw [add_comm (K.dh 0 1 k01') (K.dh 0 1 k01 + -(K.dh 0 1 k01'))]
    rw [add_assoc, neg_add_cancel, add_zero, neg_add_cancel]
  · rw [(K.dh 1 0).map_add, map_sub_hom]
    have hsq : K.dh 1 0 (K.dh 0 0 s) = 0 := K.dh_sq 0 0 s
    rw [hsq, add_zero]

private lemma transgression_eq_neg_yoneda (E : FourTermExact) (K : Bicomplex)
    (L : GrothendieckLift E K)
    (w : E.W.obj 0) (z : E.Z.obj 0) (y : E.Y.obj 1) (x : E.X.obj 2)
    (hY : IsYonedaLift E w z y x) :
    letI := K.inst 1 0
    letI := K.inst 2 0
    IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) ∧
    K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) ∧
    ∀ k01 k10, IsTransgressionLift K k01 k10 →
      InE2_01_Eq K k01 (L.b 0 z) →
      InE2_20_Eq K (K.dh 1 0 k10) (-(L.iota 2 x)) := by
  let _ := K.inst 1 0
  let _ := K.inst 1 1
  let _ := K.inst 2 0
  have htr : IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) := by
    refine ⟨L.b_dv 0 z, ?_⟩
    rw [map_neg_hom, L.dv_a 1 y, hY.2.1, L.b_dh 0 z]
  have hval : K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) := by
    rw [map_neg_hom, ← L.a_dh 1 y, ← hY.2.2, L.a_u 2 x]
  refine ⟨htr, hval, ?_⟩
  intro k01 k10 hk heq
  have hwd := (transgression_well_defined K k01 k10 (L.b 0 z) (-(L.a 1 y)) hk htr heq).2.2
  rw [hval] at hwd
  exact hwd

theorem OMA.solution : type_of% @OMA.S_mo_229455.main := by
  intro E K L
  exact ⟨yoneda_exists E, yoneda_well_defined E,
    transgression_well_defined K, transgression_eq_neg_yoneda E K L⟩
