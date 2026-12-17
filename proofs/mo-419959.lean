import OMAStatements.S_mo_419959
import Mathlib.Logic.Basic

open OMA.S_mo_419959

namespace OMA.P_mo_419959

section GroupLemmas

private theorem inv_mul_cancel {G C : Type} (M : MCGWithTwists G C) (x : G) :
    M.mul (M.inv x) x = M.one := by
  have hIdem : M.mul (M.mul (M.inv x) x) (M.mul (M.inv x) x) = M.mul (M.inv x) x := by
    rw [M.mul_assoc (M.inv x) x (M.mul (M.inv x) x),
        ← M.mul_assoc x (M.inv x) x, M.mul_inv_cancel, M.one_mul]
  have hMulOne : M.mul (M.mul (M.inv x) x) M.one = M.one := by
    calc M.mul (M.mul (M.inv x) x) M.one
        = M.mul (M.mul (M.inv x) x) (M.mul (M.mul (M.inv x) x) (M.inv (M.mul (M.inv x) x))) := by
          rw [M.mul_inv_cancel]
      _ = M.mul (M.mul (M.mul (M.inv x) x) (M.mul (M.inv x) x)) (M.inv (M.mul (M.inv x) x)) := by
          rw [← M.mul_assoc]
      _ = M.mul (M.mul (M.inv x) x) (M.inv (M.mul (M.inv x) x)) := by rw [hIdem]
      _ = M.one := M.mul_inv_cancel _
  rw [M.mul_one] at hMulOne
  exact hMulOne

private theorem inv_unique {G C : Type} (M : MCGWithTwists G C) {x y : G}
    (h : M.mul x y = M.one) : y = M.inv x := by
  calc y = M.mul M.one y := (M.one_mul y).symm
    _ = M.mul (M.mul (M.inv x) x) y := by rw [inv_mul_cancel]
    _ = M.mul (M.inv x) (M.mul x y) := M.mul_assoc _ _ _
    _ = M.mul (M.inv x) M.one := by rw [h]
    _ = M.inv x := M.mul_one _

private theorem inv_inv {G C : Type} (M : MCGWithTwists G C) (x : G) :
    M.inv (M.inv x) = x :=
  (inv_unique M (inv_mul_cancel M x)).symm

private theorem inv_one {G C : Type} (M : MCGWithTwists G C) :
    M.inv M.one = M.one :=
  (inv_unique M (M.one_mul M.one)).symm

private theorem inv_mul {G C : Type} (M : MCGWithTwists G C) (x y : G) :
    M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  refine (inv_unique M ?_).symm
  calc M.mul (M.mul x y) (M.mul (M.inv y) (M.inv x))
      = M.mul x (M.mul y (M.mul (M.inv y) (M.inv x))) := M.mul_assoc _ _ _
    _ = M.mul x (M.mul (M.mul y (M.inv y)) (M.inv x)) := by rw [← M.mul_assoc y]
    _ = M.mul x (M.mul M.one (M.inv x)) := by rw [M.mul_inv_cancel]
    _ = M.mul x (M.inv x) := by rw [M.one_mul]
    _ = M.one := M.mul_inv_cancel x

private theorem revConj_inv {G C : Type} (M : MCGWithTwists G C) (x : G) :
    M.revConj (M.inv x) = M.inv (M.revConj x) := by
  refine inv_unique M ?_
  rw [← M.revConj_mul, M.mul_inv_cancel, M.revConj_one]

private theorem revConj_pos_to_neg {G C : Type} (M : MCGWithTwists G C) {g : G}
    (hg : InPosMonoid M g) : InNegMonoid M (M.revConj g) := by
  induction hg with
  | one =>
    rw [M.revConj_one]
    exact InNegMonoid.one
  | twist_mul c _ ih =>
    rw [M.revConj_mul, M.revConj_twist]
    exact InNegMonoid.negTwist_mul (M.revCurve c) ih

private theorem revConj_neg_to_pos {G C : Type} (M : MCGWithTwists G C) {g : G}
    (hg : InNegMonoid M g) : InPosMonoid M (M.revConj g) := by
  induction hg with
  | one =>
    rw [M.revConj_one]
    exact InPosMonoid.one
  | negTwist_mul c _ ih =>
    rw [M.revConj_mul, revConj_inv, M.revConj_twist, inv_inv]
    exact InPosMonoid.twist_mul (M.revCurve c) ih

private theorem pos_mul_pos {G C : Type} (M : MCGWithTwists G C) {x y : G}
    (hx : InPosMonoid M x) (hy : InPosMonoid M y) : InPosMonoid M (M.mul x y) := by
  induction hx with
  | one =>
    rw [M.one_mul]
    exact hy
  | twist_mul c _ ih =>
    rw [M.mul_assoc]
    exact InPosMonoid.twist_mul c ih

private theorem neg_mul_neg {G C : Type} (M : MCGWithTwists G C) {x y : G}
    (hx : InNegMonoid M x) (hy : InNegMonoid M y) : InNegMonoid M (M.mul x y) := by
  induction hx with
  | one =>
    rw [M.one_mul]
    exact hy
  | negTwist_mul c _ ih =>
    rw [M.mul_assoc]
    exact InNegMonoid.negTwist_mul c ih

private theorem pos_to_inv_neg {G C : Type} (M : MCGWithTwists G C) {g : G}
    (hg : InPosMonoid M g) : InNegMonoid M (M.inv g) := by
  induction hg with
  | one =>
    rw [inv_one]
    exact InNegMonoid.one
  | @twist_mul c _ _ ih =>
    rw [inv_mul]
    exact neg_mul_neg M ih (by
      have h := InNegMonoid.negTwist_mul c (InNegMonoid.one (M := M))
      rw [M.mul_one] at h
      exact h)

private theorem inv_neg_to_pos {G C : Type} (M : MCGWithTwists G C) {g : G}
    (hg : InNegMonoid M (M.inv g)) : InPosMonoid M g := by
  have h : ∀ u : G, InNegMonoid M u → InPosMonoid M (M.inv u) := by
    intro u hu
    induction hu with
    | one =>
      rw [inv_one]
      exact InPosMonoid.one
    | @negTwist_mul c _ _ ih =>
      rw [inv_mul, inv_inv]
      exact pos_mul_pos M ih (by
        have h1 := InPosMonoid.twist_mul c (InPosMonoid.one (M := M))
        rw [M.mul_one] at h1
        exact h1)
  have h2 := h (M.inv g) hg
  rw [inv_inv] at h2
  exact h2

private theorem part1 :
    ∀ {G C : Type} (M : MCGWithTwists G C),
      (∃ (φ : { g : G // InPosMonoid M g } → { g : G // InNegMonoid M g })
         (ψ : { g : G // InNegMonoid M g } → { g : G // InPosMonoid M g }),
         (∀ x, ψ (φ x) = x) ∧
         (∀ y, φ (ψ y) = y) ∧
         (φ ⟨M.one, InPosMonoid.one⟩).1 = M.one ∧
         (∀ x y (hxy : InPosMonoid M (M.mul x.1 y.1)),
           (φ ⟨M.mul x.1 y.1, hxy⟩).1 = M.mul (φ x).1 (φ y).1)) ∧
      (∀ g : G, InPosMonoid M g ↔ InNegMonoid M (M.inv g)) := by
  intro G C M
  refine ⟨⟨fun x => ⟨M.revConj x.1, revConj_pos_to_neg M x.2⟩,
           fun y => ⟨M.revConj y.1, revConj_neg_to_pos M y.2⟩,
           ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    exact M.revConj_invol x.1
  · intro y
    apply Subtype.ext
    exact M.revConj_invol y.1
  · exact M.revConj_one
  · intro x y _
    exact M.revConj_mul x.1 y.1
  · intro g
    exact ⟨pos_to_inv_neg M, inv_neg_to_pos M⟩

end GroupLemmas

section SL2ZLemmas

private def mat2Id : Mat2Z := ⟨1, 0, 0, 1⟩

private def mat2Inv (A : Mat2Z) : Mat2Z :=
  ⟨A.a22, -A.a12, -A.a21, A.a11⟩

private theorem mat2_ext {A B : Mat2Z}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp only at h11 h12 h21 h22; subst h11 h12 h21 h22; rfl

private theorem mat2Mul_assoc (A B C : Mat2Z) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  cases A; cases B; cases C
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [mat2Mul, Int.add_mul, Int.mul_add, Int.mul_assoc] <;>
    omega

private theorem mat2Id_mul (A : Mat2Z) : mat2Mul mat2Id A = A := by
  cases A
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [mat2Mul, mat2Id] <;> omega

private theorem mat2Mul_id (A : Mat2Z) : mat2Mul A mat2Id = A := by
  cases A
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [mat2Mul, mat2Id] <;> omega

private theorem mat2Refl_sq : mat2Mul mat2Refl mat2Refl = mat2Id := rfl

private theorem mat2Det_mul (A B : Mat2Z) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  cases A with | mk a b c d =>
  cases B with | mk e f g h =>
  simp only [mat2Det, mat2Mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : (a * e) * (c * f) = (a * f) * (c * e) := by
    calc (a * e) * (c * f) = a * (e * (c * f)) := Int.mul_assoc _ _ _
      _ = a * (c * (e * f)) := by rw [Int.mul_left_comm e c f]
      _ = a * (c * (f * e)) := by rw [Int.mul_comm e f]
      _ = a * (f * (c * e)) := by rw [Int.mul_left_comm c f e]
      _ = (a * f) * (c * e) := (Int.mul_assoc _ _ _).symm
  have h2 : (b * g) * (d * h) = (b * h) * (d * g) := by
    calc (b * g) * (d * h) = b * (g * (d * h)) := Int.mul_assoc _ _ _
      _ = b * (d * (g * h)) := by rw [Int.mul_left_comm g d h]
      _ = b * (d * (h * g)) := by rw [Int.mul_comm g h]
      _ = b * (h * (d * g)) := by rw [Int.mul_left_comm d h g]
      _ = (b * h) * (d * g) := (Int.mul_assoc _ _ _).symm
  have h3 : (a * e) * (d * h) = (a * d) * (e * h) := by
    rw [Int.mul_assoc, Int.mul_left_comm e d h, ← Int.mul_assoc]
  have h4 : (b * g) * (c * f) = (b * c) * (f * g) := by
    rw [Int.mul_assoc, Int.mul_left_comm g c f, ← Int.mul_assoc, Int.mul_comm g f]
  have h5 : (a * f) * (d * g) = (a * d) * (f * g) := by
    rw [Int.mul_assoc, Int.mul_left_comm f d g, ← Int.mul_assoc]
  have h6 : (b * h) * (c * e) = (b * c) * (e * h) := by
    rw [Int.mul_assoc, Int.mul_left_comm h c e, ← Int.mul_assoc, Int.mul_comm h e]
  omega

private theorem mat2Det_inv (A : Mat2Z) (h : mat2Det A = 1) :
    mat2Det (mat2Inv A) = 1 := by
  cases A with | mk a b c d =>
  simp only [mat2Det, mat2Inv, Int.neg_mul, Int.mul_neg, Int.neg_neg] at h ⊢
  have hc1 : d * a = a * d := Int.mul_comm d a
  have hc2 : b * c = c * b := Int.mul_comm b c
  omega

private theorem mat2Mul_inv (A : Mat2Z) (h : mat2Det A = 1) :
    mat2Mul A (mat2Inv A) = mat2Id := by
  cases A with | mk a b c d =>
  simp only [mat2Det] at h
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [mat2Mul, mat2Inv, mat2Id, Int.mul_neg]
  · have hc : b * c = c * b := Int.mul_comm b c
    omega
  · have hc : a * b = b * a := Int.mul_comm a b
    omega
  · have hc : c * d = d * c := Int.mul_comm c d
    omega
  · have hc1 : d * a = a * d := Int.mul_comm d a
    have hc2 : c * b = b * c := Int.mul_comm c b
    omega

private def sl2Mul (X Y : SL2Z) : SL2Z :=
  ⟨mat2Mul X.1 Y.1, by rw [mat2Det_mul, X.2, Y.2]; rfl⟩

private def sl2One : SL2Z := ⟨mat2Id, rfl⟩

private def sl2Inv (X : SL2Z) : SL2Z :=
  ⟨mat2Inv X.1, mat2Det_inv X.1 X.2⟩

private def sl2RevConj (X : SL2Z) : SL2Z :=
  ⟨mat2Mul (mat2Mul mat2Refl X.1) mat2Refl, by
    rw [mat2Det_mul, mat2Det_mul, X.2]
    rfl⟩

private def sl2MCG : MCGWithTwists SL2Z Bool where
  mul := sl2Mul
  one := sl2One
  inv := sl2Inv
  mul_assoc X Y Z := Subtype.ext (mat2Mul_assoc X.1 Y.1 Z.1)
  one_mul X := Subtype.ext (mat2Id_mul X.1)
  mul_one X := Subtype.ext (mat2Mul_id X.1)
  mul_inv_cancel X := Subtype.ext (mat2Mul_inv X.1 X.2)
  twist b := if b then sl2TwistA else sl2TwistB
  revCurve b := b
  revConj := sl2RevConj
  revConj_one := Subtype.ext rfl
  revConj_mul X Y := Subtype.ext (by
    simp only [sl2RevConj, sl2Mul]
    calc mat2Mul (mat2Mul mat2Refl (mat2Mul X.1 Y.1)) mat2Refl
        = mat2Mul (mat2Mul (mat2Mul mat2Refl X.1) Y.1) mat2Refl := by
          rw [← mat2Mul_assoc mat2Refl X.1 Y.1]
      _ = mat2Mul (mat2Mul (mat2Mul mat2Refl X.1) mat2Id) (mat2Mul Y.1 mat2Refl) := by
          rw [mat2Mul_id, mat2Mul_assoc]
      _ = mat2Mul (mat2Mul (mat2Mul mat2Refl X.1) (mat2Mul mat2Refl mat2Refl)) (mat2Mul Y.1 mat2Refl) := by
          rw [mat2Refl_sq]
      _ = mat2Mul (mat2Mul (mat2Mul mat2Refl X.1) mat2Refl) (mat2Mul (mat2Mul mat2Refl Y.1) mat2Refl) := by
          rw [← mat2Mul_assoc (mat2Mul mat2Refl X.1) mat2Refl mat2Refl,
              mat2Mul_assoc (mat2Mul (mat2Mul mat2Refl X.1) mat2Refl) mat2Refl (mat2Mul Y.1 mat2Refl),
              ← mat2Mul_assoc mat2Refl Y.1 mat2Refl])
  revConj_invol X := Subtype.ext (by
    simp only [sl2RevConj]
    calc mat2Mul (mat2Mul mat2Refl (mat2Mul (mat2Mul mat2Refl X.1) mat2Refl)) mat2Refl
        = mat2Mul (mat2Mul (mat2Mul mat2Refl mat2Refl) X.1) (mat2Mul mat2Refl mat2Refl) := by
          rw [← mat2Mul_assoc mat2Refl (mat2Mul mat2Refl X.1) mat2Refl,
              ← mat2Mul_assoc mat2Refl mat2Refl X.1,
              mat2Mul_assoc (mat2Mul (mat2Mul mat2Refl mat2Refl) X.1) mat2Refl mat2Refl]
      _ = X.1 := by rw [mat2Refl_sq, mat2Id_mul, mat2Mul_id])
  revConj_twist b := by
    cases b <;> exact Subtype.ext rfl
  revCurve_invol _ := rfl

private theorem part2 :
    ∃ M : MCGWithTwists SL2Z Bool,
      M.twist true = sl2TwistA ∧
      M.twist false = sl2TwistB ∧
      M.mul (M.mul sl2TwistA sl2TwistB) sl2TwistA =
        M.mul (M.mul sl2TwistB sl2TwistA) sl2TwistB ∧
      mat2Det mat2Refl = -1 ∧
      ∀ X : SL2Z, (M.revConj X).1 = mat2Mul (mat2Mul mat2Refl X.1) mat2Refl := by
  refine ⟨sl2MCG, rfl, rfl, Subtype.ext rfl, rfl, fun _ => rfl⟩

end SL2ZLemmas

section ContactChiralityLemmas

private def vec3Add (u v : Vec3Z) : Vec3Z :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

private def vec3Smul (k : Int) (u : Vec3Z) : Vec3Z :=
  ⟨k * u.x, k * u.y, k * u.z⟩

private theorem det3_add_1 (u1 u2 v w : Vec3Z) :
    det3 (vec3Add u1 u2) v w = det3 u1 v w + det3 u2 v w := by
  simp only [det3, vec3Add, Int.add_mul, Int.mul_add, Int.mul_sub]
  omega

private theorem det3_add_2 (u v1 v2 w : Vec3Z) :
    det3 u (vec3Add v1 v2) w = det3 u v1 w + det3 u v2 w := by
  simp only [det3, vec3Add, Int.add_mul, Int.mul_add, Int.mul_sub]
  omega

private theorem det3_add_3 (u v w1 w2 : Vec3Z) :
    det3 u v (vec3Add w1 w2) = det3 u v w1 + det3 u v w2 := by
  simp only [det3, vec3Add, Int.add_mul, Int.mul_add, Int.mul_sub]
  omega

private theorem det3_smul_1 (k : Int) (u v w : Vec3Z) :
    det3 (vec3Smul k u) v w = k * det3 u v w := by
  simp only [det3, vec3Smul, Int.mul_add, Int.mul_sub]
  have h0a : (k * u.x) * (v.y * w.z) = k * (u.x * (v.y * w.z)) := Int.mul_assoc _ _ _
  have h0b : (k * u.x) * (v.z * w.y) = k * (u.x * (v.z * w.y)) := Int.mul_assoc _ _ _
  have h1 : v.x * ((k * u.y) * w.z) = k * (v.x * (u.y * w.z)) := by
    rw [Int.mul_assoc k u.y w.z, Int.mul_left_comm v.x k (u.y * w.z)]
  have h2 : v.x * (k * u.z * w.y) = k * (v.x * (u.z * w.y)) := by
    rw [Int.mul_assoc k u.z w.y, Int.mul_left_comm v.x k (u.z * w.y)]
  have h3 : w.x * (k * u.y * v.z) = k * (w.x * (u.y * v.z)) := by
    rw [Int.mul_assoc k u.y v.z, Int.mul_left_comm w.x k (u.y * v.z)]
  have h4 : w.x * (k * u.z * v.y) = k * (w.x * (u.z * v.y)) := by
    rw [Int.mul_assoc k u.z v.y, Int.mul_left_comm w.x k (u.z * v.y)]
  omega

private theorem det3_smul_2 (k : Int) (u v w : Vec3Z) :
    det3 u (vec3Smul k v) w = k * det3 u v w := by
  simp only [det3, vec3Smul, Int.mul_add, Int.mul_sub]
  have h0a : (k * v.x) * (u.y * w.z) = k * (v.x * (u.y * w.z)) := Int.mul_assoc _ _ _
  have h0b : (k * v.x) * (u.z * w.y) = k * (v.x * (u.z * w.y)) := Int.mul_assoc _ _ _
  have h1 : u.x * ((k * v.y) * w.z) = k * (u.x * (v.y * w.z)) := by
    rw [Int.mul_assoc k v.y w.z, Int.mul_left_comm u.x k (v.y * w.z)]
  have h2 : u.x * ((k * v.z) * w.y) = k * (u.x * (v.z * w.y)) := by
    rw [Int.mul_assoc k v.z w.y, Int.mul_left_comm u.x k (v.z * w.y)]
  have h3 : w.x * (u.y * (k * v.z)) = k * (w.x * (u.y * v.z)) := by
    rw [Int.mul_left_comm u.y k v.z, Int.mul_left_comm w.x k (u.y * v.z)]
  have h4 : w.x * (u.z * (k * v.y)) = k * (w.x * (u.z * v.y)) := by
    rw [Int.mul_left_comm u.z k v.y, Int.mul_left_comm w.x k (u.z * v.y)]
  omega

private theorem det3_smul_3 (k : Int) (u v w : Vec3Z) :
    det3 u v (vec3Smul k w) = k * det3 u v w := by
  simp only [det3, vec3Smul, Int.mul_add, Int.mul_sub]
  have h0a : (k * w.x) * (u.y * v.z) = k * (w.x * (u.y * v.z)) := Int.mul_assoc _ _ _
  have h0b : (k * w.x) * (u.z * v.y) = k * (w.x * (u.z * v.y)) := Int.mul_assoc _ _ _
  have h1 : u.x * (v.y * (k * w.z)) = k * (u.x * (v.y * w.z)) := by
    rw [Int.mul_left_comm v.y k w.z, Int.mul_left_comm u.x k (v.y * w.z)]
  have h2 : u.x * (v.z * (k * w.y)) = k * (u.x * (v.z * w.y)) := by
    rw [Int.mul_left_comm v.z k w.y, Int.mul_left_comm u.x k (v.z * w.y)]
  have h3 : v.x * (u.y * (k * w.z)) = k * (v.x * (u.y * w.z)) := by
    rw [Int.mul_left_comm u.y k w.z, Int.mul_left_comm v.x k (u.y * w.z)]
  have h4 : v.x * (u.z * (k * w.y)) = k * (v.x * (u.z * w.y)) := by
    rw [Int.mul_left_comm u.z k w.y, Int.mul_left_comm v.x k (u.z * w.y)]
  omega

private theorem det3_self_12 (u w : Vec3Z) : det3 u u w = 0 := by
  simp only [det3, Int.mul_sub]
  have h1 : w.x * (u.y * u.z) = w.x * (u.z * u.y) := by
    rw [Int.mul_comm u.y u.z]
  omega

private theorem det3_self_23 (u v : Vec3Z) : det3 u v v = 0 := by
  simp only [det3, Int.mul_sub]
  have h1 : u.x * (v.y * v.z) = u.x * (v.z * v.y) := by
    rw [Int.mul_comm v.y v.z]
  omega

private theorem det3_self_13 (u v : Vec3Z) : det3 u v u = 0 := by
  simp only [det3, Int.mul_sub]
  have h1 : u.x * (v.y * u.z) = u.x * (u.z * v.y) := by
    rw [Int.mul_comm v.y u.z]
  have h2 : u.x * (v.z * u.y) = u.x * (u.y * v.z) := by
    rw [Int.mul_comm v.z u.y]
  have h3 : v.x * (u.y * u.z) = v.x * (u.z * u.y) := by
    rw [Int.mul_comm u.y u.z]
  omega

private theorem det3_swap_12 (u v w : Vec3Z) : det3 u v w = -det3 v u w := by
  simp only [det3, Int.mul_sub]
  have h1 : w.x * (u.y * v.z) = w.x * (v.z * u.y) := by rw [Int.mul_comm u.y v.z]
  have h2 : w.x * (u.z * v.y) = w.x * (v.y * u.z) := by rw [Int.mul_comm u.z v.y]
  omega

private theorem det3_swap_23 (u v w : Vec3Z) : det3 u v w = -det3 u w v := by
  simp only [det3, Int.mul_sub]
  have h1 : u.x * (v.y * w.z) = u.x * (w.z * v.y) := by rw [Int.mul_comm v.y w.z]
  have h2 : u.x * (v.z * w.y) = u.x * (w.y * v.z) := by rw [Int.mul_comm v.z w.y]
  omega

private theorem det3_swap_13 (u v w : Vec3Z) : det3 u v w = -det3 w v u := by
  rw [det3_swap_12, det3_swap_23, det3_swap_12]
  omega

private theorem apply3_eq (P : Mat3Z) (u : Vec3Z) :
    apply3 P u = vec3Add (vec3Smul u.x P.c1) (vec3Add (vec3Smul u.y P.c2) (vec3Smul u.z P.c3)) := by
  simp only [apply3, vec3Add, vec3Smul, Int.add_assoc]

private theorem det3_apply3_basis (P : Mat3Z) (u v w : Vec3Z) :
    det3 (apply3 P u) v w =
      u.x * det3 P.c1 v w + u.y * det3 P.c2 v w + u.z * det3 P.c3 v w := by
  rw [apply3_eq, det3_add_1, det3_add_1, det3_smul_1, det3_smul_1, det3_smul_1]
  omega

private theorem det3_apply3_2 (P : Mat3Z) (c v w : Vec3Z) :
    det3 c (apply3 P v) w =
      v.x * det3 c P.c1 w + v.y * det3 c P.c2 w + v.z * det3 c P.c3 w := by
  rw [apply3_eq, det3_add_2, det3_add_2, det3_smul_2, det3_smul_2, det3_smul_2]
  omega

private theorem det3_apply3_3 (P : Mat3Z) (c1 c2 w : Vec3Z) :
    det3 c1 c2 (apply3 P w) =
      w.x * det3 c1 c2 P.c1 + w.y * det3 c1 c2 P.c2 + w.z * det3 c1 c2 P.c3 := by
  rw [apply3_eq, det3_add_3, det3_add_3, det3_smul_3, det3_smul_3, det3_smul_3]
  omega

private theorem det3_apply3 (P : Mat3Z) (u v w : Vec3Z) :
    det3 (apply3 P u) (apply3 P v) (apply3 P w) = mat3Det P * det3 u v w := by
  rw [det3_apply3_basis]
  rw [det3_apply3_2 P P.c1, det3_apply3_2 P P.c2, det3_apply3_2 P P.c3]
  rw [det3_apply3_3 P P.c1 P.c1, det3_apply3_3 P P.c1 P.c2, det3_apply3_3 P P.c1 P.c3,
      det3_apply3_3 P P.c2 P.c1, det3_apply3_3 P P.c2 P.c2, det3_apply3_3 P P.c2 P.c3,
      det3_apply3_3 P P.c3 P.c1, det3_apply3_3 P P.c3 P.c2, det3_apply3_3 P P.c3 P.c3]
  simp only [det3_self_12, det3_self_23, det3_self_13,
             det3_swap_12 P.c2 P.c1 P.c3,
             det3_swap_23 P.c1 P.c3 P.c2,
             det3_swap_13 P.c3 P.c2 P.c1]
  have hcyc1 : det3 P.c2 P.c3 P.c1 = det3 P.c1 P.c2 P.c3 := by
    rw [det3_swap_23, det3_swap_12, Int.neg_neg]
  have hcyc2 : det3 P.c3 P.c1 P.c2 = det3 P.c1 P.c2 P.c3 := by
    rw [det3_swap_12, det3_swap_23, Int.neg_neg]
  rw [hcyc1, hcyc2]
  have hmat : mat3Det P = det3 P.c1 P.c2 P.c3 := rfl
  have hdet_rhs : det3 u v w =
      u.x * (v.y * w.z - v.z * w.y) - v.x * (u.y * w.z - u.z * w.y) +
        w.x * (u.y * v.z - u.z * v.y) := rfl
  rw [hmat, hdet_rhs]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_zero, Int.add_zero, Int.zero_add]
  have h1 : u.x * (v.y * (w.z * det3 P.c1 P.c2 P.c3)) =
      det3 P.c1 P.c2 P.c3 * (u.x * (v.y * w.z)) := by
    rw [Int.mul_comm w.z _, Int.mul_left_comm v.y _ w.z, Int.mul_left_comm u.x _ (v.y * w.z)]
  have h2 : u.x * (v.z * (w.y * det3 P.c1 P.c2 P.c3)) =
      det3 P.c1 P.c2 P.c3 * (u.x * (v.z * w.y)) := by
    rw [Int.mul_comm w.y _, Int.mul_left_comm v.z _ w.y, Int.mul_left_comm u.x _ (v.z * w.y)]
  have h3 : u.y * (v.x * (w.z * det3 P.c1 P.c2 P.c3)) =
      det3 P.c1 P.c2 P.c3 * (v.x * (u.y * w.z)) := by
    rw [Int.mul_comm w.z _, Int.mul_left_comm v.x _ w.z, Int.mul_left_comm u.y _ (v.x * w.z),
        Int.mul_left_comm v.x u.y w.z]
  have h4 : u.y * (v.z * (w.x * det3 P.c1 P.c2 P.c3)) =
      det3 P.c1 P.c2 P.c3 * (w.x * (u.y * v.z)) := by
    rw [Int.mul_comm w.x _, Int.mul_left_comm v.z _ w.x, Int.mul_left_comm u.y _ (v.z * w.x),
        ← Int.mul_assoc u.y v.z w.x, Int.mul_comm (u.y * v.z) w.x]
  have h5 : u.z * (v.x * (w.y * det3 P.c1 P.c2 P.c3)) =
      det3 P.c1 P.c2 P.c3 * (v.x * (u.z * w.y)) := by
    rw [Int.mul_comm w.y _, Int.mul_left_comm v.x _ w.y, Int.mul_left_comm u.z _ (v.x * w.y),
        Int.mul_left_comm v.x u.z w.y]
  have h6 : u.z * (v.y * (w.x * det3 P.c1 P.c2 P.c3)) =
      det3 P.c1 P.c2 P.c3 * (w.x * (u.z * v.y)) := by
    rw [Int.mul_comm w.x _, Int.mul_left_comm v.y _ w.x, Int.mul_left_comm u.z _ (v.y * w.x),
        ← Int.mul_assoc u.z v.y w.x, Int.mul_comm (u.z * v.y) w.x]
  omega

private theorem part3 :
    ∀ (c : Int) (P : Mat3Z), c > 0 → mat3Det P = -1 →
      ∀ u v w : Vec3Z,
        contactFormEval c (apply3 P u) (apply3 P v) (apply3 P w) =
          contactFormEval (-c) u v w ∧ (-c) < 0 := by
  intro c _ hc hdet u v w
  refine ⟨?_, by omega⟩
  simp only [contactFormEval]
  rw [det3_apply3, hdet]
  have hneg1 : (-1 : Int) * det3 u v w = -det3 u v w := by omega
  rw [hneg1, Int.mul_neg, Int.neg_mul]

end ContactChiralityLemmas

end OMA.P_mo_419959

theorem OMA.solution : type_of% @OMA.S_mo_419959.main :=
  ⟨OMA.P_mo_419959.part1, OMA.P_mo_419959.part2, OMA.P_mo_419959.part3⟩
