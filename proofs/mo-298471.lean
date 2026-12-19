import OMAStatements.S_mo_298471

open OMA.S_mo_298471

/-!
# Complete Constructive Proof for `mo-298471`
(*The algebraic structures on $H^{1,1}(X,\mathbb C)$ induced by Kahler classes*)

Pure `Mathlib.Init`, all auxiliary declarations `private`.
-/

/-! ## Section 1: Constructive Witness of an Ordered Field (`QRat`) -/

private def qEquiv (a b : Int × Nat) : Prop :=
  a.1 * ((b.2 : Int) + 1) = b.1 * ((a.2 : Int) + 1)

private def QRat : Type := Quot qEquiv

private def qMk (p : Int) (q : Nat) : QRat := Quot.mk qEquiv (p, q)

private def qLift2 {β : Type} (f : (Int × Nat) → (Int × Nat) → β)
    (hr : ∀ a b1 b2, qEquiv b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, qEquiv a1 a2 → f a1 b = f a2 b)
    (x y : QRat) : β :=
  Quot.liftOn x (fun a => Quot.liftOn y (fun b => f a b) (fun b1 b2 h => hr a b1 b2 h))
    (fun a1 a2 h => Quot.inductionOn y (fun b => hl a1 a2 b h))

private theorem int_mul4_swap (a b c d : Int) : a * b * (c * d) = a * d * (c * b) := by
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b c d, Int.mul_comm b d, Int.mul_left_comm c d b]

private theorem int_mul4_mid (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b c d]

private theorem qDen_mul (q1 q2 : Nat) :
    ((q1 * q2 + q1 + q2 : Nat) : Int) + 1 = ((q1 : Int) + 1) * ((q2 : Int) + 1) := by
  have h1 : ((q1 * q2 + q1 + q2 : Nat) : Int) = (q1 : Int) * (q2 : Int) + (q1 : Int) + (q2 : Int) := by
    omega
  rw [h1, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

private def qAddRaw (a b : Int × Nat) : Int × Nat :=
  (a.1 * ((b.2 : Int) + 1) + b.1 * ((a.2 : Int) + 1), a.2 * b.2 + a.2 + b.2)

private def qAdd (x y : QRat) : QRat :=
  qLift2 (fun a b => Quot.mk qEquiv (qAddRaw a b))
    (fun a b1 b2 h => Quot.sound (by
      unfold qEquiv qAddRaw at *; dsimp only
      rw [qDen_mul, qDen_mul, Int.add_mul (a.1 * ((b1.2 : Int) + 1)), Int.add_mul (a.1 * ((b2.2 : Int) + 1))]
      have t1 : a.1 * ((b1.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b2.2 : Int) + 1)) =
          a.1 * ((b2.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b1.2 : Int) + 1)) :=
        int_mul4_swap _ _ _ _
      have t2 : b1.1 * ((a.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b2.2 : Int) + 1)) =
          b2.1 * ((a.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b1.2 : Int) + 1)) := by
        rw [int_mul4_swap b1.1, h, ← int_mul4_swap b2.1]
      rw [t1, t2]))
    (fun a1 a2 b h => Quot.sound (by
      unfold qEquiv qAddRaw at *; dsimp only
      rw [qDen_mul, qDen_mul, Int.add_mul (a1.1 * ((b.2 : Int) + 1)), Int.add_mul (a2.1 * ((b.2 : Int) + 1))]
      have t1 : a1.1 * ((b.2 : Int) + 1) * (((a2.2 : Int) + 1) * ((b.2 : Int) + 1)) =
          a2.1 * ((b.2 : Int) + 1) * (((a1.2 : Int) + 1) * ((b.2 : Int) + 1)) := by
        rw [int_mul4_mid a1.1, h, ← int_mul4_mid a2.1]
      have t2 : b.1 * ((a1.2 : Int) + 1) * (((a2.2 : Int) + 1) * ((b.2 : Int) + 1)) =
          b.1 * ((a2.2 : Int) + 1) * (((a1.2 : Int) + 1) * ((b.2 : Int) + 1)) :=
        int_mul4_mid _ _ _ _
      rw [t1, t2])) x y

private def qNeg (x : QRat) : QRat :=
  Quot.liftOn x (fun a => Quot.mk qEquiv (-a.1, a.2))
    (fun a b h => Quot.sound (by
      unfold qEquiv at *; dsimp only
      rw [Int.neg_mul, Int.neg_mul, h]))

private def qMulRaw (a b : Int × Nat) : Int × Nat :=
  (a.1 * b.1, a.2 * b.2 + a.2 + b.2)

private def qMul (x y : QRat) : QRat :=
  qLift2 (fun a b => Quot.mk qEquiv (qMulRaw a b))
    (fun a b1 b2 h => Quot.sound (by
      unfold qEquiv qMulRaw at *; dsimp only
      rw [qDen_mul, qDen_mul]
      calc a.1 * b1.1 * (((a.2 : Int) + 1) * ((b2.2 : Int) + 1))
          = a.1 * ((a.2 : Int) + 1) * (b1.1 * ((b2.2 : Int) + 1)) := int_mul4_mid _ _ _ _
        _ = a.1 * ((a.2 : Int) + 1) * (b2.1 * ((b1.2 : Int) + 1)) := by rw [h]
        _ = a.1 * b2.1 * (((a.2 : Int) + 1) * ((b1.2 : Int) + 1)) := (int_mul4_mid _ _ _ _).symm))
    (fun a1 a2 b h => Quot.sound (by
      unfold qEquiv qMulRaw at *; dsimp only
      rw [qDen_mul, qDen_mul]
      calc a1.1 * b.1 * (((a2.2 : Int) + 1) * ((b.2 : Int) + 1))
          = (a1.1 * ((a2.2 : Int) + 1)) * (b.1 * ((b.2 : Int) + 1)) := int_mul4_mid _ _ _ _
        _ = (a2.1 * ((a1.2 : Int) + 1)) * (b.1 * ((b.2 : Int) + 1)) := by rw [h]
        _ = a2.1 * b.1 * (((a1.2 : Int) + 1) * ((b.2 : Int) + 1)) := (int_mul4_mid _ _ _ _).symm)) x y

private def qInvRaw (a : Int × Nat) : Int × Nat :=
  if 0 < a.1 then ((a.2 : Int) + 1, a.1.toNat - 1)
  else if a.1 < 0 then (-((a.2 : Int) + 1), (-a.1).toNat - 1)
  else (0, 0)

private def qInv (x : QRat) : QRat :=
  Quot.liftOn x (fun a => Quot.mk qEquiv (qInvRaw a))
    (fun a b h => Quot.sound (by
      unfold qEquiv qInvRaw at *
      have ha_pos : (0 : Int) < (a.2 : Int) + 1 := by omega
      have hb_pos : (0 : Int) < (b.2 : Int) + 1 := by omega
      cases Int.lt_trichotomy 0 a.1 with
      | inl hap =>
        have hbp : 0 < b.1 := by
          have hm : 0 < a.1 * ((b.2 : Int) + 1) := Int.mul_pos hap hb_pos
          rw [h] at hm
          cases Int.lt_trichotomy 0 b.1 with
          | inl hlt => exact hlt
          | inr hle =>
            rcases hle with h0 | hgt
            · rw [← h0, Int.zero_mul] at hm; omega
            · have : b.1 * ((a.2 : Int) + 1) < 0 := Int.mul_neg_of_neg_of_pos hgt ha_pos; omega
        rw [if_pos hap, if_pos hbp]; dsimp only
        have ea : ((a.1.toNat - 1 : Nat) : Int) + 1 = a.1 := by omega
        have eb : ((b.1.toNat - 1 : Nat) : Int) + 1 = b.1 := by omega
        rw [ea, eb, Int.mul_comm ((a.2 : Int) + 1), Int.mul_comm ((b.2 : Int) + 1), h]
      | inr hle =>
        rcases hle with ha0 | han
        · have hb0 : b.1 = 0 := by
            rw [← ha0, Int.zero_mul] at h
            rcases Int.mul_eq_zero.mp h.symm with h1 | h2
            · exact h1
            · omega
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · have hbn : b.1 < 0 := by
            have hm : a.1 * ((b.2 : Int) + 1) < 0 := Int.mul_neg_of_neg_of_pos han hb_pos
            rw [h] at hm
            cases Int.lt_trichotomy b.1 0 with
            | inl hlt => exact hlt
            | inr hge =>
              rcases hge with h0 | hgt
              · rw [h0, Int.zero_mul] at hm; omega
              · have : 0 < b.1 * ((a.2 : Int) + 1) := Int.mul_pos hgt ha_pos; omega
          rw [if_neg (by omega), if_pos han, if_neg (by omega), if_pos hbn]; dsimp only
          have ea : (((-a.1).toNat - 1 : Nat) : Int) + 1 = -a.1 := by omega
          have eb : (((-b.1).toNat - 1 : Nat) : Int) + 1 = -b.1 := by omega
          rw [ea, eb, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [Int.mul_comm ((a.2 : Int) + 1), Int.mul_comm ((b.2 : Int) + 1), h]))

private theorem qLt_raw_resp_r (a b1 b2 : Int × Nat) (h : qEquiv b1 b2) :
    (a.1 * ((b1.2 : Int) + 1) < b1.1 * ((a.2 : Int) + 1)) ↔
    (a.1 * ((b2.2 : Int) + 1) < b2.1 * ((a.2 : Int) + 1)) := by
  unfold qEquiv at h
  have hb1 : (0 : Int) < (b1.2 : Int) + 1 := by omega
  have hb2 : (0 : Int) < (b2.2 : Int) + 1 := by omega
  constructor
  · intro hlt
    have m := Int.mul_lt_mul_of_pos_right hlt hb2
    have eL : a.1 * ((b1.2 : Int) + 1) * ((b2.2 : Int) + 1) = a.1 * ((b2.2 : Int) + 1) * ((b1.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((b1.2 : Int) + 1), ← Int.mul_assoc]
    have eR : b1.1 * ((a.2 : Int) + 1) * ((b2.2 : Int) + 1) = b2.1 * ((a.2 : Int) + 1) * ((b1.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((a.2 : Int) + 1), ← Int.mul_assoc, h,
          Int.mul_assoc, Int.mul_comm ((b1.2 : Int) + 1), ← Int.mul_assoc]
    rw [eL, eR] at m
    exact Int.lt_of_mul_lt_mul_right m (by omega)
  · intro hlt
    have m := Int.mul_lt_mul_of_pos_right hlt hb1
    have eL : a.1 * ((b2.2 : Int) + 1) * ((b1.2 : Int) + 1) = a.1 * ((b1.2 : Int) + 1) * ((b2.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((b2.2 : Int) + 1), ← Int.mul_assoc]
    have eR : b2.1 * ((a.2 : Int) + 1) * ((b1.2 : Int) + 1) = b1.1 * ((a.2 : Int) + 1) * ((b2.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((a.2 : Int) + 1), ← Int.mul_assoc, ← h,
          Int.mul_assoc, Int.mul_comm ((b2.2 : Int) + 1), ← Int.mul_assoc]
    rw [eL, eR] at m
    exact Int.lt_of_mul_lt_mul_right m (by omega)

private theorem qLt_raw_resp_l (a1 a2 b : Int × Nat) (h : qEquiv a1 a2) :
    (a1.1 * ((b.2 : Int) + 1) < b.1 * ((a1.2 : Int) + 1)) ↔
    (a2.1 * ((b.2 : Int) + 1) < b.1 * ((a2.2 : Int) + 1)) := by
  unfold qEquiv at h
  have ha1 : (0 : Int) < (a1.2 : Int) + 1 := by omega
  have ha2 : (0 : Int) < (a2.2 : Int) + 1 := by omega
  constructor
  · intro hlt
    have m := Int.mul_lt_mul_of_pos_right hlt ha2
    have eL : a1.1 * ((b.2 : Int) + 1) * ((a2.2 : Int) + 1) = a2.1 * ((b.2 : Int) + 1) * ((a1.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((b.2 : Int) + 1), ← Int.mul_assoc, h,
          Int.mul_assoc, Int.mul_comm ((a1.2 : Int) + 1), ← Int.mul_assoc]
    have eR : b.1 * ((a1.2 : Int) + 1) * ((a2.2 : Int) + 1) = b.1 * ((a2.2 : Int) + 1) * ((a1.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((a1.2 : Int) + 1), ← Int.mul_assoc]
    rw [eL, eR] at m
    exact Int.lt_of_mul_lt_mul_right m (by omega)
  · intro hlt
    have m := Int.mul_lt_mul_of_pos_right hlt ha1
    have eL : a2.1 * ((b.2 : Int) + 1) * ((a1.2 : Int) + 1) = a1.1 * ((b.2 : Int) + 1) * ((a2.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((b.2 : Int) + 1), ← Int.mul_assoc, ← h,
          Int.mul_assoc, Int.mul_comm ((a2.2 : Int) + 1), ← Int.mul_assoc]
    have eR : b.1 * ((a2.2 : Int) + 1) * ((a1.2 : Int) + 1) = b.1 * ((a1.2 : Int) + 1) * ((a2.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((a2.2 : Int) + 1), ← Int.mul_assoc]
    rw [eL, eR] at m
    exact Int.lt_of_mul_lt_mul_right m (by omega)

private def qLt (x y : QRat) : Prop :=
  Quot.liftOn x
    (fun a => Quot.liftOn y (fun b => a.1 * ((b.2 : Int) + 1) < b.1 * ((a.2 : Int) + 1))
      (fun b1 b2 h => propext (qLt_raw_resp_r a b1 b2 h)))
    (fun a1 a2 h => Quot.inductionOn y (fun b => propext (qLt_raw_resp_l a1 a2 b h)))

private theorem qLt_mk (a b : Int × Nat) :
    qLt (Quot.mk qEquiv a) (Quot.mk qEquiv b) ↔
    a.1 * ((b.2 : Int) + 1) < b.1 * ((a.2 : Int) + 1) := Iff.rfl

private def qOrderedField : OrderedField QRat where
  zero := qMk 0 0
  one := qMk 1 0
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  lt := qLt
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => Quot.sound (by
    unfold qEquiv qAddRaw; dsimp only
    rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, qDen_mul]
    rw [Int.add_mul (a.1 * ((b.2 : Int) + 1)),
        Int.add_mul (a.1 * ((b.2 : Int) + 1) * ((c.2 : Int) + 1) + b.1 * ((a.2 : Int) + 1) * ((c.2 : Int) + 1)),
        Int.add_mul (a.1 * ((b.2 : Int) + 1) * ((c.2 : Int) + 1)),
        Int.add_mul (a.1 * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))),
        Int.add_mul (b.1 * ((c.2 : Int) + 1)),
        Int.add_mul (b.1 * ((c.2 : Int) + 1) * ((a.2 : Int) + 1))]
    rw [Int.add_assoc]
    have t1 : a.1 * ((b.2 : Int) + 1) * ((c.2 : Int) + 1) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))) =
        a.1 * (((b.2 : Int) + 1) * ((c.2 : Int) + 1)) * ((((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * ((c.2 : Int) + 1)) := by
      simp only [Int.mul_assoc]
    have t2 : b.1 * ((a.2 : Int) + 1) * ((c.2 : Int) + 1) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))) =
        b.1 * ((c.2 : Int) + 1) * ((a.2 : Int) + 1) * ((((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * ((c.2 : Int) + 1)) := by
      rw [Int.mul_assoc b.1 ((a.2 : Int) + 1), Int.mul_comm ((a.2 : Int) + 1) ((c.2 : Int) + 1)]
      simp only [Int.mul_assoc]
    have t3 : c.1 * (((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))) =
        c.1 * ((b.2 : Int) + 1) * ((a.2 : Int) + 1) * ((((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * ((c.2 : Int) + 1)) := by
      calc c.1 * (((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1)))
          = c.1 * (((b.2 : Int) + 1) * ((a.2 : Int) + 1)) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))) := by
              congr 2; exact Int.mul_comm _ _
        _ = c.1 * ((b.2 : Int) + 1) * ((a.2 : Int) + 1) * ((((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * ((c.2 : Int) + 1)) := by
              simp only [Int.mul_assoc]
    rw [t1, t2, t3])
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    unfold qEquiv qAddRaw; dsimp only
    rw [qDen_mul, qDen_mul, Int.add_comm (a.1 * _), Int.mul_comm ((b.2 : Int) + 1)])
  zero_add := fun x => Quot.inductionOn x fun a => Quot.sound (by
    unfold qEquiv qAddRaw; dsimp only
    rw [qDen_mul]; simp only [Int.natCast_zero, Int.zero_add, Int.zero_mul, Int.one_mul, Int.mul_one])
  add_left_neg := fun x => Quot.inductionOn x fun a => Quot.sound (by
    unfold qEquiv qAddRaw; dsimp only
    rw [qDen_mul, Int.neg_mul]; omega)
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => Quot.sound (by
    unfold qEquiv qMulRaw; dsimp only
    rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul]
    simp only [Int.mul_assoc])
  mul_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (by
    unfold qEquiv qMulRaw; dsimp only
    rw [qDen_mul, qDen_mul, Int.mul_comm a.1, Int.mul_comm ((b.2 : Int) + 1)])
  one_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by
    unfold qEquiv qMulRaw; dsimp only
    rw [qDen_mul]; simp only [Int.natCast_zero, Int.zero_add, Int.one_mul])
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => Quot.sound (by
    unfold qEquiv qAddRaw qMulRaw; dsimp only
    rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, qDen_mul]
    rw [Int.mul_add,
        Int.add_mul (a.1 * (b.1 * ((c.2 : Int) + 1))),
        Int.add_mul (a.1 * b.1 * (((a.2 : Int) + 1) * ((c.2 : Int) + 1)))]
    have t1 : a.1 * (b.1 * ((c.2 : Int) + 1)) * (((a.2 : Int) + 1) * ((b.2 : Int) + 1) * (((a.2 : Int) + 1) * ((c.2 : Int) + 1))) =
        a.1 * b.1 * (((a.2 : Int) + 1) * ((c.2 : Int) + 1)) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))) := by
      simp only [Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_left_comm ((c.2 : Int) + 1) ((a.2 : Int) + 1)]
      congr 1; congr 1
      exact Int.mul_left_comm ((b.2 : Int) + 1) ((a.2 : Int) + 1) ((c.2 : Int) + 1)
    have t2 : a.1 * (c.1 * ((b.2 : Int) + 1)) * (((a.2 : Int) + 1) * ((b.2 : Int) + 1) * (((a.2 : Int) + 1) * ((c.2 : Int) + 1))) =
        a.1 * c.1 * (((a.2 : Int) + 1) * ((b.2 : Int) + 1)) * (((a.2 : Int) + 1) * (((b.2 : Int) + 1) * ((c.2 : Int) + 1))) := by
      simp only [Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_left_comm ((b.2 : Int) + 1) ((a.2 : Int) + 1)]
      congr 1; congr 1
      exact Int.mul_left_comm ((b.2 : Int) + 1) ((a.2 : Int) + 1) ((c.2 : Int) + 1)
    rw [t1, t2])
  zero_lt_one := by
    dsimp only [qMk]; rw [qLt_mk]; omega
  mul_inv_cancel := fun x => Quot.inductionOn x fun a ha => Quot.sound (by
    have hne : a.1 ≠ 0 := fun h0 => ha (Quot.sound (by unfold qEquiv; dsimp only; rw [h0]; omega))
    unfold qEquiv qMulRaw qInvRaw; dsimp only
    cases Int.lt_trichotomy 0 a.1 with
    | inl hap =>
      rw [if_pos hap]; dsimp only
      rw [qDen_mul]
      have ea : ((a.1.toNat - 1 : Nat) : Int) + 1 = a.1 := by omega
      rw [ea]; simp only [Int.natCast_zero, Int.zero_add, Int.mul_one, Int.one_mul]; rw [Int.mul_comm]
    | inr hge =>
      rcases hge with h0 | han
      · exact False.elim (hne h0.symm)
      · rw [if_neg (by omega), if_pos han]; dsimp only
        rw [qDen_mul]
        have ea : (((-a.1).toNat - 1 : Nat) : Int) + 1 = -a.1 := by omega
        rw [ea]; simp only [Int.natCast_zero, Int.zero_add, Int.mul_one, Int.one_mul, Int.mul_neg]; rw [Int.mul_comm])
  inv_zero := rfl
  lt_irrefl := fun x => Quot.inductionOn x fun a h => by
    rw [qLt_mk] at h; omega
  lt_trans := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c h1 h2 => by
    rw [qLt_mk] at h1 h2 ⊢
    have hap : (0 : Int) < (a.2 : Int) + 1 := by omega
    have hcp : (0 : Int) < (c.2 : Int) + 1 := by omega
    have m1 := Int.mul_lt_mul_of_pos_right h1 hcp
    have m2 := Int.mul_lt_mul_of_pos_right h2 hap
    have e1 : b.1 * ((a.2 : Int) + 1) * ((c.2 : Int) + 1) = b.1 * ((c.2 : Int) + 1) * ((a.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((a.2 : Int) + 1), ← Int.mul_assoc]
    have h3 : a.1 * ((b.2 : Int) + 1) * ((c.2 : Int) + 1) < c.1 * ((b.2 : Int) + 1) * ((a.2 : Int) + 1) :=
      Int.lt_trans m1 (by rw [e1]; exact m2)
    have eL : a.1 * ((b.2 : Int) + 1) * ((c.2 : Int) + 1) = a.1 * ((c.2 : Int) + 1) * ((b.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((b.2 : Int) + 1), ← Int.mul_assoc]
    have eR : c.1 * ((b.2 : Int) + 1) * ((a.2 : Int) + 1) = c.1 * ((a.2 : Int) + 1) * ((b.2 : Int) + 1) := by
      rw [Int.mul_assoc, Int.mul_comm ((b.2 : Int) + 1), ← Int.mul_assoc]
    rw [eL, eR] at h3
    exact Int.lt_of_mul_lt_mul_right h3 (by omega)
  lt_total := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    cases Int.lt_trichotomy (a.1 * ((b.2 : Int) + 1)) (b.1 * ((a.2 : Int) + 1)) with
    | inl hlt => exact Or.inl ((qLt_mk a b).mpr hlt)
    | inr hge =>
      rcases hge with heq | hgt
      · exact Or.inr (Or.inl (Quot.sound heq))
      · exact Or.inr (Or.inr ((qLt_mk b a).mpr hgt))
  add_lt_add_left := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c h => by
    dsimp only [qAdd, qLift2]
    rw [qLt_mk] at h ⊢
    unfold qAddRaw; dsimp only
    rw [qDen_mul, qDen_mul, Int.add_mul (c.1 * ((a.2 : Int) + 1)), Int.add_mul (c.1 * ((b.2 : Int) + 1))]
    have t1 : c.1 * ((a.2 : Int) + 1) * (((c.2 : Int) + 1) * ((b.2 : Int) + 1)) =
        c.1 * ((b.2 : Int) + 1) * (((c.2 : Int) + 1) * ((a.2 : Int) + 1)) :=
      int_mul4_swap _ _ _ _
    have hpos : (0 : Int) < ((c.2 : Int) + 1) * ((c.2 : Int) + 1) := Int.mul_pos (by omega) (by omega)
    have hm := Int.mul_lt_mul_of_pos_right h hpos
    have eL : a.1 * ((c.2 : Int) + 1) * (((c.2 : Int) + 1) * ((b.2 : Int) + 1)) =
        a.1 * ((b.2 : Int) + 1) * (((c.2 : Int) + 1) * ((c.2 : Int) + 1)) :=
      int_mul4_swap _ _ _ _
    have eR : b.1 * ((c.2 : Int) + 1) * (((c.2 : Int) + 1) * ((a.2 : Int) + 1)) =
        b.1 * ((a.2 : Int) + 1) * (((c.2 : Int) + 1) * ((c.2 : Int) + 1)) :=
      int_mul4_swap _ _ _ _
    rw [t1, eL, eR]
    omega
  mul_pos := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b ha hb => by
    change qLt (Quot.mk qEquiv (0, 0)) _ at ha hb ⊢
    dsimp only [qMul, qLift2]
    rw [qLt_mk] at ha hb ⊢
    unfold qMulRaw; dsimp only
    simp only [Int.natCast_zero, Int.zero_add, Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_pos ha hb

/-! ## Section 2: OrderedField, VecSpace, and MetricCommAlgebra Lemmas -/

section FieldAlgebra

variable {K : Type} (F : OrderedField K)

private theorem of_add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem of_add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem of_add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem of_neg_unique {a b : K} (h : F.add a b = F.zero) : b = F.neg a := by
  apply of_add_left_cancel F (a := a)
  rw [h, of_add_right_neg]

private theorem of_neg_neg (a : K) : F.neg (F.neg a) = a :=
  (of_neg_unique F (F.add_left_neg a)).symm

private theorem of_neg_zero : F.neg F.zero = F.zero :=
  (of_neg_unique F (F.zero_add F.zero)).symm

private theorem of_neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply of_neg_unique F
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add (F.add (F.add a b) (F.neg a)) (F.neg b) := (F.add_assoc _ _ _).symm
    _ = F.add (F.add (F.add b a) (F.neg a)) (F.neg b) := by rw [F.add_comm a b]
    _ = F.add (F.add b (F.add a (F.neg a))) (F.neg b) := by rw [F.add_assoc b a]
    _ = F.add b (F.neg b) := by rw [of_add_right_neg, of_add_zero]
    _ = F.zero := of_add_right_neg F b

private theorem of_right_distrib (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem of_mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem of_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  have h : F.add (F.mul F.zero a) (F.mul F.zero a) = F.add (F.mul F.zero a) F.zero := by
    rw [← of_right_distrib, F.zero_add, of_add_zero]
  exact of_add_left_cancel F h

private theorem of_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  rw [F.mul_comm, of_zero_mul]

private theorem of_neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply of_neg_unique F
  rw [← of_right_distrib, of_add_right_neg, of_zero_mul]

private theorem of_mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, of_neg_mul, F.mul_comm]

private theorem of_neg_mul_neg (a b : K) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [of_neg_mul, of_mul_neg, of_neg_neg]

private theorem of_pos_ne_zero {a : K} (h : F.lt F.zero a) : a ≠ F.zero := by
  intro heq; rw [heq] at h; exact F.lt_irrefl F.zero h

private theorem of_add_pos {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h1 := F.add_lt_add_left F.zero b a hb
  rw [of_add_zero] at h1
  exact F.lt_trans F.zero a (F.add a b) ha h1

private theorem of_neg_pos {a : K} (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.add_lt_add_left a F.zero (F.neg a) h
  rw [F.add_left_neg, of_add_zero] at h1
  exact h1

private theorem of_sq_pos {a : K} (ha : a ≠ F.zero) : F.lt F.zero (F.mul a a) := by
  rcases F.lt_total F.zero a with hpos | heq | hneg
  · exact F.mul_pos a a hpos hpos
  · exact False.elim (ha heq.symm)
  · rw [← of_neg_mul_neg]
    have hnp := of_neg_pos F hneg
    exact F.mul_pos (F.neg a) (F.neg a) hnp hnp

private theorem of_add_nonneg_of_pos {a b : K} (ha : F.lt F.zero a ∨ a = F.zero)
    (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  rcases ha with hpos | rfl
  · exact of_add_pos F hpos hb
  · rw [F.zero_add]; exact hb

private theorem of_add_pos_of_nonneg {a b : K} (ha : F.lt F.zero a)
    (hb : F.lt F.zero b ∨ b = F.zero) : F.lt F.zero (F.add a b) := by
  rw [F.add_comm]; exact of_add_nonneg_of_pos F hb ha

private theorem of_ofNat_pos : ∀ (n : Nat), 0 < n → F.lt F.zero (ofNat F n)
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by dsimp only [ofNat]; rw [F.zero_add]; exact F.zero_lt_one
  | n + 2, _ => by
    dsimp only [ofNat]
    exact of_add_pos F (of_ofNat_pos (n + 1) (Nat.zero_lt_succ n)) F.zero_lt_one

private theorem of_ofNat_add (m n : Nat) :
    ofNat F (m + n) = F.add (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => dsimp only [ofNat]; rw [Nat.add_zero, of_add_zero]
  | succ k ih =>
    rw [Nat.add_succ]; dsimp only [ofNat]
    rw [ih, F.add_assoc]

private theorem of_inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem of_mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) :
    b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, of_inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

private theorem of_inv_pos {a : K} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.lt_total F.zero (F.inv a) with hpos | heq | hneg
  · exact hpos
  · have hc := F.mul_inv_cancel a (of_pos_ne_zero F ha)
    rw [← heq, of_mul_zero] at hc
    exact False.elim (of_pos_ne_zero F F.zero_lt_one hc.symm)
  · have hnp := of_neg_pos F hneg
    have hmul := F.mul_pos a (F.neg (F.inv a)) ha hnp
    rw [of_mul_neg, F.mul_inv_cancel a (of_pos_ne_zero F ha)] at hmul
    have h2 := F.add_lt_add_left F.zero (F.neg F.one) F.one hmul
    rw [of_add_zero, of_add_right_neg] at h2
    exact False.elim (F.lt_irrefl F.zero (F.lt_trans F.zero F.one F.zero F.zero_lt_one h2))

private theorem of_ofNat_2_eq : ofNat F 2 = F.add F.one F.one := by
  dsimp only [ofNat]; rw [F.zero_add]

private theorem of_ofNat_2_ne_zero : ofNat F 2 ≠ F.zero :=
  of_pos_ne_zero F (of_ofNat_pos F 2 (by decide))

private theorem of_half_add_half : F.add (F.inv (ofNat F 2)) (F.inv (ofNat F 2)) = F.one := by
  have h := F.mul_inv_cancel (ofNat F 2) (of_ofNat_2_ne_zero F)
  have h2 : F.mul (ofNat F 2) (F.inv (ofNat F 2)) =
      F.add (F.inv (ofNat F 2)) (F.inv (ofNat F 2)) := by
    calc F.mul (ofNat F 2) (F.inv (ofNat F 2))
        = F.mul (F.add F.one F.one) (F.inv (ofNat F 2)) := by rw [of_ofNat_2_eq]
      _ = F.add (F.mul F.one (F.inv (ofNat F 2))) (F.mul F.one (F.inv (ofNat F 2))) :=
          of_right_distrib F _ _ _
      _ = F.add (F.inv (ofNat F 2)) (F.inv (ofNat F 2)) := by rw [F.one_mul]
  exact h2.symm.trans h

private theorem ofFinSum_zero : ∀ {n : Nat}, ofFinSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | _ + 1 => by dsimp only [ofFinSum]; rw [ofFinSum_zero, F.zero_add]

private theorem ofFinSum_add : ∀ {n : Nat} (f g : Fin n → K),
    ofFinSum F (fun i => F.add (f i) (g i)) = F.add (ofFinSum F f) (ofFinSum F g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | _ + 1, f, g => by
    dsimp only [ofFinSum]
    rw [ofFinSum_add]
    rw [F.add_assoc, ← F.add_assoc (g ⟨0, _⟩), F.add_comm (g ⟨0, _⟩), F.add_assoc, ← F.add_assoc]

private theorem ofFinSum_smul : ∀ {n : Nat} (a : K) (f : Fin n → K),
    ofFinSum F (fun i => F.mul a (f i)) = F.mul a (ofFinSum F f)
  | 0, a, _ => (of_mul_zero F a).symm
  | _ + 1, a, f => by
    dsimp only [ofFinSum]
    rw [ofFinSum_smul, F.left_distrib]

private theorem ofFinSum_congr : ∀ {n : Nat} {f g : Fin n → K},
    (∀ i, f i = g i) → ofFinSum F f = ofFinSum F g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    dsimp only [ofFinSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, ofFinSum_congr (fun i => h i.succ)]

private theorem ofFinSum_nonneg : ∀ {n : Nat} (f : Fin n → K),
    (∀ i, F.lt F.zero (f i) ∨ f i = F.zero) →
    F.lt F.zero (ofFinSum F f) ∨ ofFinSum F f = F.zero
  | 0, _, _ => Or.inr rfl
  | _ + 1, f, hf => by
    dsimp only [ofFinSum]
    have h0 := hf ⟨0, Nat.zero_lt_succ _⟩
    have hr := ofFinSum_nonneg (fun i => f i.succ) (fun i => hf i.succ)
    rcases h0 with h0p | h0z
    · exact Or.inl (of_add_pos_of_nonneg F h0p hr)
    · rw [h0z, F.zero_add]; exact hr

private theorem ofFinSum_pos_of_pos : ∀ {n : Nat} (f : Fin n → K),
    (∀ i, F.lt F.zero (f i) ∨ f i = F.zero) →
    (∃ i : Fin n, F.lt F.zero (f i)) →
    F.lt F.zero (ofFinSum F f)
  | 0, _, _, ⟨i, _⟩ => False.elim (Nat.not_lt_zero i.1 i.2)
  | _ + 1, f, hf, ⟨i, hi⟩ => by
    dsimp only [ofFinSum]
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      exact of_add_pos_of_nonneg F hi (ofFinSum_nonneg F (fun j => f j.succ) (fun j => hf j.succ))
    | succ j =>
      have htail : F.lt F.zero (ofFinSum F (fun k => f k.succ)) :=
        ofFinSum_pos_of_pos (fun k => f k.succ) (fun k => hf k.succ) ⟨⟨j, Nat.lt_of_succ_lt_succ hiv⟩, hi⟩
      exact of_add_nonneg_of_pos F (hf ⟨0, Nat.zero_lt_succ _⟩) htail

end FieldAlgebra

section VecAlgebra

variable {K V : Type} {F : OrderedField K} (VS : VecSpace F V)

private theorem vs_vadd_zero (u : V) : VS.vadd u VS.vzero = u := by
  rw [VS.vadd_comm, VS.vzero_add]

private theorem vs_vadd_right_neg (u : V) : VS.vadd u (VS.vneg u) = VS.vzero := by
  rw [VS.vadd_comm, VS.vadd_left_neg]

private theorem vs_vadd_left_cancel {u v w : V} (h : VS.vadd u v = VS.vadd u w) : v = w := by
  have h1 := congrArg (VS.vadd (VS.vneg u)) h
  rw [← VS.vadd_assoc, ← VS.vadd_assoc, VS.vadd_left_neg, VS.vzero_add, VS.vzero_add] at h1
  exact h1

private theorem vs_vneg_unique {u v : V} (h : VS.vadd u v = VS.vzero) : v = VS.vneg u := by
  apply vs_vadd_left_cancel VS (u := u)
  rw [h, vs_vadd_right_neg]

private theorem vs_zero_vsmul (u : V) : VS.vsmul F.zero u = VS.vzero := by
  have h : VS.vadd (VS.vsmul F.zero u) (VS.vsmul F.zero u) = VS.vadd (VS.vsmul F.zero u) VS.vzero := by
    rw [← VS.vadd_smul, F.zero_add, vs_vadd_zero]
  exact vs_vadd_left_cancel VS h

private theorem vs_vsmul_zero (a : K) : VS.vsmul a VS.vzero = VS.vzero := by
  have h : VS.vadd (VS.vsmul a VS.vzero) (VS.vsmul a VS.vzero) = VS.vadd (VS.vsmul a VS.vzero) VS.vzero := by
    rw [← VS.vsmul_add, VS.vzero_add, vs_vadd_zero]
  exact vs_vadd_left_cancel VS h

private theorem vs_neg_vsmul (a : K) (u : V) : VS.vsmul (F.neg a) u = VS.vneg (VS.vsmul a u) := by
  apply vs_vneg_unique VS
  rw [← VS.vadd_smul, of_add_right_neg, vs_zero_vsmul]

end VecAlgebra

section MetricAlgebraLemmas

variable {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V)

private theorem ip_zero_left (v : V) : A.ip A.vzero v = F.zero := by
  have h : F.add (A.ip A.vzero v) (A.ip A.vzero v) = F.add (A.ip A.vzero v) F.zero := by
    rw [← A.ip_add_left, A.vzero_add, of_add_zero]
  exact of_add_left_cancel F h

private theorem ip_neg_left (u v : V) : A.ip (A.vneg u) v = F.neg (A.ip u v) := by
  apply of_neg_unique F
  rw [← A.ip_add_left, vs_vadd_right_neg A.toVecSpace, ip_zero_left]

end MetricAlgebraLemmas

/-! ## Section 3: Part 1 Proof — Curvature Symmetries & Associator–Flatness Equivalence -/

private theorem metrizable_curv_eq_assoc {K V : Type} {F : OrderedField K}
    (A : MetricCommAlgebra F V) (hM : IsMetrizable A) (u v z w : V) :
    algCurv A u v z w = A.ip (algAssoc A u z v) w := by
  have h1 : A.ip (A.pmul u w) (A.pmul v z) = A.ip (A.pmul u (A.pmul z v)) w := by
    calc A.ip (A.pmul u w) (A.pmul v z)
        = A.ip (A.pmul w u) (A.pmul v z) := by rw [A.pmul_comm u w]
      _ = A.ip w (A.pmul u (A.pmul v z)) := hM w u (A.pmul v z)
      _ = A.ip (A.pmul u (A.pmul z v)) w := by rw [A.pmul_comm v z, A.ip_symm]
  have h2 : A.ip (A.pmul u z) (A.pmul v w) = A.ip (A.pmul (A.pmul u z) v) w :=
    (hM (A.pmul u z) v w).symm
  dsimp only [algCurv, algAssoc]
  rw [A.ip_add_left, ip_neg_left, F.add_comm (A.ip (A.pmul (A.pmul u z) v) w), h1, h2]

private theorem prove_part1 : Part1CurvatureAlgebra := by
  refine ⟨⟨QRat, ⟨qOrderedField⟩⟩, fun K V F A => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (1a) Skew-symmetry in (u, v)
    intro u v z w
    dsimp only [algCurv]
    rw [of_neg_add, of_neg_neg, F.add_comm]
    rw [A.ip_symm (A.pmul v z) (A.pmul u w), A.ip_symm (A.pmul v w) (A.pmul u z)]
  · -- (1b) Skew-symmetry in (z, w)
    intro u v z w
    dsimp only [algCurv]
    rw [of_neg_add, of_neg_neg, F.add_comm]
  · -- (1c) Pair-interchange symmetry
    intro u v z w
    dsimp only [algCurv]
    rw [A.pmul_comm z v, A.pmul_comm w u, A.ip_symm (A.pmul v z) (A.pmul u w)]
    rw [A.pmul_comm z u, A.pmul_comm w v]
  · -- (1d) First Bianchi identity
    intro u v z w
    dsimp only [algCurv]
    let t1 := A.ip (A.pmul u w) (A.pmul v z)
    let t2 := A.ip (A.pmul u z) (A.pmul v w)
    let t3 := A.ip (A.pmul v u) (A.pmul z w)
    have e1 : A.ip (A.pmul v w) (A.pmul z u) = t2 := by
      rw [A.pmul_comm z u, A.ip_symm]
    have e2 : A.ip (A.pmul z w) (A.pmul u v) = t3 := by
      rw [A.pmul_comm u v, A.ip_symm]
    have e3 : A.ip (A.pmul z v) (A.pmul u w) = t1 := by
      rw [A.pmul_comm z v, A.ip_symm]
    rw [e1, e2, e3]
    change F.add (F.add (F.add (F.neg t1) t2) (F.add (F.neg t2) t3)) (F.add (F.neg t3) t1) = F.zero
    calc F.add (F.add (F.add (F.neg t1) t2) (F.add (F.neg t2) t3)) (F.add (F.neg t3) t1)
        = F.add (F.add (F.neg t1) (F.add t2 (F.add (F.neg t2) t3))) (F.add (F.neg t3) t1) := by
            rw [F.add_assoc (F.neg t1) t2]
      _ = F.add (F.add (F.neg t1) t3) (F.add (F.neg t3) t1) := by
            rw [← F.add_assoc t2 (F.neg t2) t3, of_add_right_neg, F.zero_add]
      _ = F.add (F.neg t1) (F.add t3 (F.add (F.neg t3) t1)) := F.add_assoc _ _ _
      _ = F.add (F.neg t1) t1 := by
            rw [← F.add_assoc t3 (F.neg t3) t1, of_add_right_neg, F.zero_add]
      _ = F.zero := F.add_left_neg t1
  · -- (1e) Metrizable associator–curvature identity
    intro hM u v z w
    exact metrizable_curv_eq_assoc A hM u v z w
  · -- (1f) Flatness iff associativity
    intro hM
    constructor
    · intro hflat u z v
      have h0 : A.ip (algAssoc A u z v) (algAssoc A u z v) = F.zero := by
        rw [← metrizable_curv_eq_assoc A hM u v z (algAssoc A u z v)]
        exact hflat u v z (algAssoc A u z v)
      rcases Classical.em (algAssoc A u z v = A.vzero) with h | h
      · exact h
      · exact False.elim (of_pos_ne_zero F (A.ip_self_pos _ h) h0)
    · intro hassoc u v z w
      rw [metrizable_curv_eq_assoc A hM u v z w, hassoc u z v, ip_zero_left]
  · -- (1g) Metrizable sectional curvature
    intro hM u v
    exact metrizable_curv_eq_assoc A hM u v v u

/-! ## Section 4: Part 2 Proof — Lefschetz Decomposition & Spectral Non-Unitality -/

private theorem prove_part2 : Part2LefschetzAlgebra := by
  intro K H2 H4 F D
  have hdim_pos : F.lt F.zero (ofNat F D.dim) := of_ofNat_pos F D.dim (by have := D.hdim; omega)
  have hdim_ne : ofNat F D.dim ≠ F.zero := of_pos_ne_zero F hdim_pos
  have h2_ne : ofNat F 2 ≠ F.zero := of_ofNat_2_ne_zero F
  have hlam2_zero : D.lam2 D.VS2.vzero = F.zero := by
    have h : F.add (D.lam2 D.VS2.vzero) (D.lam2 D.VS2.vzero) = F.add (D.lam2 D.VS2.vzero) F.zero := by
      rw [← D.lam2_add, D.VS2.vzero_add, of_add_zero]
    exact of_add_left_cancel F h
  have hlam2_neg : ∀ u : H2, D.lam2 (D.VS2.vneg u) = F.neg (D.lam2 u) := fun u => by
    apply of_neg_unique F
    rw [← D.lam2_add, vs_vadd_right_neg D.VS2, hlam2_zero]
  have hMw_w : kahlerMul D D.omega D.omega = D.VS2.vsmul (ofNat F (D.dim - 1)) D.omega := by
    dsimp only [kahlerMul]
    rw [D.sl2_deg2 D.omega, D.sl2_deg0, ← D.VS2.vadd_smul, ← D.VS2.vsmul_mul]
    congr 1
    have hsum : F.add (ofNat F D.dim) (ofNat F (D.dim - 2)) =
        F.mul (ofNat F 2) (ofNat F (D.dim - 1)) := by
      have hnat : D.dim + (D.dim - 2) = (D.dim - 1) + (D.dim - 1) := by have := D.hdim; omega
      rw [← of_ofNat_add, hnat, of_ofNat_add, of_ofNat_2_eq, of_right_distrib, F.one_mul]
    rw [hsum, ← F.mul_assoc, of_inv_mul_cancel F h2_ne, F.one_mul]
  have hMw_p : ∀ u0 : H2, IsPrimitive D u0 →
      kahlerMul D D.omega u0 =
        D.VS2.vsmul (F.mul (F.inv (ofNat F 2)) (ofNat F (D.dim - 2))) u0 := by
    intro u0 hu0
    dsimp only [kahlerMul, IsPrimitive] at hu0 ⊢
    rw [D.sl2_deg2 u0, hu0, vs_zero_vsmul D.VS2, D.VS2.vzero_add, ← D.VS2.vsmul_mul]
  refine ⟨?_, hMw_w, hMw_p, ?_, ?_⟩
  · -- (2a) Unique Lefschetz decomposition
    intro u
    let a := F.mul (F.inv (ofNat F D.dim)) (D.lam2 u)
    let u0 := D.VS2.vadd u (D.VS2.vneg (D.VS2.vsmul a D.omega))
    have hprim : IsPrimitive D u0 := by
      dsimp only [IsPrimitive, u0, a]
      rw [D.lam2_add, hlam2_neg, D.lam2_smul, D.sl2_deg0]
      rw [F.mul_assoc, F.mul_comm (D.lam2 u), ← F.mul_assoc, of_inv_mul_cancel F hdim_ne, F.one_mul,
          of_add_right_neg]
    have hdecomp : u = D.VS2.vadd (D.VS2.vsmul a D.omega) u0 := by
      dsimp only [u0]
      rw [D.VS2.vadd_comm (D.VS2.vsmul a D.omega), D.VS2.vadd_assoc, D.VS2.vadd_left_neg, vs_vadd_zero D.VS2]
    refine ⟨hprim, hdecomp, fun b v0 hv0 hbv => ?_⟩
    have hb : b = a := by
      have hl := congrArg D.lam2 hbv
      rw [D.lam2_add, D.lam2_smul, D.sl2_deg0, hv0, of_add_zero] at hl
      have h2 := congrArg (F.mul (F.inv (ofNat F D.dim))) hl
      rw [F.mul_comm b (ofNat F D.dim), ← F.mul_assoc, of_inv_mul_cancel F hdim_ne, F.one_mul] at h2
      exact h2.symm
    refine ⟨hb, ?_⟩
    subst hb
    exact vs_vadd_left_cancel D.VS2 (hbv.symm.trans hdecomp)
  · -- (2d) Spectral-gap non-unitality for Kω
    intro ⟨u0, hu0, hu0ne⟩ c hid
    have hw := hid D.omega
    have hp := hid u0
    have hmul_smul : ∀ (s : K) (x y : H2), kahlerMul D (D.VS2.vsmul s x) y = D.VS2.vsmul s (kahlerMul D x y) := by
      intro s x y
      dsimp only [kahlerMul]
      rw [D.cup_smul_left, D.lam4_smul, ← D.VS2.vsmul_mul, F.mul_comm (F.inv (ofNat F 2)) s, D.VS2.vsmul_mul]
    rw [hmul_smul, hMw_w, ← D.VS2.vsmul_mul] at hw
    rw [hmul_smul, hMw_p u0 hu0, ← D.VS2.vsmul_mul] at hp
    have hc1 : F.mul c (ofNat F (D.dim - 1)) = F.one := by
      have hl := congrArg D.lam2 hw
      rw [D.lam2_smul, D.sl2_deg0] at hl
      have hl2 : F.mul (ofNat F D.dim) (F.mul c (ofNat F (D.dim - 1))) = F.mul (ofNat F D.dim) F.one := by
        rw [F.mul_comm (ofNat F D.dim), hl, of_mul_one]
      exact of_mul_left_cancel F hdim_ne hl2
    have hc2 : F.mul c (F.mul (F.inv (ofNat F 2)) (ofNat F (D.dim - 2))) = F.one := by
      let lam := F.mul c (F.mul (F.inv (ofNat F 2)) (ofNat F (D.dim - 2)))
      have hdiff : D.VS2.vsmul (F.add lam (F.neg F.one)) u0 = D.VS2.vzero := by
        rw [D.VS2.vadd_smul, vs_neg_vsmul D.VS2, D.VS2.vsmul_one, hp, vs_vadd_right_neg D.VS2]
      rcases F.lt_total (F.add lam (F.neg F.one)) F.zero with hlt | heq | hgt
      · have hne : F.add lam (F.neg F.one) ≠ F.zero := fun h => by rw [h] at hlt; exact F.lt_irrefl F.zero hlt
        have hu := congrArg (D.VS2.vsmul (F.inv (F.add lam (F.neg F.one)))) hdiff
        rw [← D.VS2.vsmul_mul, of_inv_mul_cancel F hne, D.VS2.vsmul_one, vs_vsmul_zero D.VS2] at hu
        exact False.elim (hu0ne hu)
      · have h1 := congrArg (F.add F.one) heq
        rw [F.add_comm F.one, F.add_assoc, F.add_left_neg, of_add_zero, of_add_zero] at h1
        exact h1
      · have hne : F.add lam (F.neg F.one) ≠ F.zero := of_pos_ne_zero F hgt
        have hu := congrArg (D.VS2.vsmul (F.inv (F.add lam (F.neg F.one)))) hdiff
        rw [← D.VS2.vsmul_mul, of_inv_mul_cancel F hne, D.VS2.vsmul_one, vs_vsmul_zero D.VS2] at hu
        exact False.elim (hu0ne hu)
    have hcdim2 : F.mul c (ofNat F (D.dim - 2)) = ofNat F 2 := by
      have h := congrArg (F.mul (ofNat F 2)) hc2
      rw [of_mul_one, ← F.mul_assoc (ofNat F 2) c, F.mul_comm (ofNat F 2) c, F.mul_assoc c,
          ← F.mul_assoc (ofNat F 2), F.mul_inv_cancel (ofNat F 2) h2_ne, F.one_mul] at h
      exact h
    have h2c : F.mul c (F.mul (ofNat F 2) (ofNat F (D.dim - 1))) = ofNat F 2 := by
      rw [← F.mul_assoc, F.mul_comm c (ofNat F 2), F.mul_assoc, hc1, of_mul_one]
    have hgap : F.mul (ofNat F 2) (ofNat F (D.dim - 1)) = F.add (ofNat F (D.dim - 2)) (ofNat F D.dim) := by
      have hnat : (D.dim - 1) + (D.dim - 1) = (D.dim - 2) + D.dim := by have := D.hdim; omega
      rw [of_ofNat_2_eq, of_right_distrib, F.one_mul, ← of_ofNat_add, hnat, of_ofNat_add]
    rw [hgap, F.left_distrib, hcdim2] at h2c
    have hczero : F.mul c (ofNat F D.dim) = F.zero :=
      of_add_left_cancel F (h2c.trans (of_add_zero F (ofNat F 2)).symm)
    have hc0 : c = F.zero := by
      have h := congrArg (fun x => F.mul x (F.inv (ofNat F D.dim))) hczero
      rw [F.mul_assoc, F.mul_inv_cancel _ hdim_ne, of_mul_one, of_zero_mul] at h
      exact h
    rw [hc0, of_zero_mul] at hc1
    exact of_pos_ne_zero F F.zero_lt_one hc1.symm
  · -- (2e) Rank-1 image obstruction
    intro himg ⟨u0, hu0, hu0ne⟩ ⟨e, he⟩
    rcases himg e u0 with ⟨c, hc⟩
    have hu0eq : u0 = D.VS2.vsmul c D.omega := (he u0).symm.trans hc
    have hl := congrArg D.lam2 hu0eq
    rw [hu0, D.lam2_smul, D.sl2_deg0] at hl
    have hc0 : c = F.zero := by
      have h := congrArg (fun x => F.mul x (F.inv (ofNat F D.dim))) hl.symm
      rw [F.mul_assoc, F.mul_inv_cancel _ hdim_ne, of_mul_one, of_zero_mul] at h
      exact h
    rw [hc0, vs_zero_vsmul D.VS2] at hu0eq
    exact hu0ne hu0eq

/-! ## Section 5: Part 3 Proof — Complete Classification for Kähler Surfaces ($n = 2$) -/

section SurfaceConstruction

variable {K : Type} (F : OrderedField K)

private def fieldVecSpace : VecSpace F K where
  vzero := F.zero
  vadd := F.add
  vneg := F.neg
  vsmul := F.mul
  vadd_assoc := F.add_assoc
  vadd_comm := F.add_comm
  vzero_add := F.zero_add
  vadd_left_neg := F.add_left_neg
  vsmul_one := F.one_mul
  vsmul_mul := F.mul_assoc
  vsmul_add := F.left_distrib
  vadd_smul := of_right_distrib F

private def surfaceVecSpace (k : Nat) : VecSpace F (SurfaceH2 K k) where
  vzero := (F.zero, fun _ => F.zero)
  vadd := fun u v => (F.add u.1 v.1, fun i => F.add (u.2 i) (v.2 i))
  vneg := fun u => (F.neg u.1, fun i => F.neg (u.2 i))
  vsmul := fun a u => (F.mul a u.1, fun i => F.mul a (u.2 i))
  vadd_assoc := fun _ _ _ => Prod.ext (F.add_assoc _ _ _) (funext fun _ => F.add_assoc _ _ _)
  vadd_comm := fun _ _ => Prod.ext (F.add_comm _ _) (funext fun _ => F.add_comm _ _)
  vzero_add := fun _ => Prod.ext (F.zero_add _) (funext fun _ => F.zero_add _)
  vadd_left_neg := fun _ => Prod.ext (F.add_left_neg _) (funext fun _ => F.add_left_neg _)
  vsmul_one := fun _ => Prod.ext (F.one_mul _) (funext fun _ => F.one_mul _)
  vsmul_mul := fun _ _ _ => Prod.ext (F.mul_assoc _ _ _) (funext fun _ => F.mul_assoc _ _ _)
  vsmul_add := fun _ _ _ => Prod.ext (F.left_distrib _ _ _) (funext fun _ => F.left_distrib _ _ _)
  vadd_smul := fun _ _ _ => Prod.ext (of_right_distrib F _ _ _) (funext fun _ => of_right_distrib F _ _ _)

private theorem finDot_comm {k : Nat} (x y : Fin k → K) : finDot F x y = finDot F y x :=
  ofFinSum_congr F (fun i => F.mul_comm (x i) (y i))

private theorem finDot_add_left {k : Nat} (x y z : Fin k → K) :
    finDot F (fun i => F.add (x i) (y i)) z = F.add (finDot F x z) (finDot F y z) := by
  dsimp only [finDot]
  rw [← ofFinSum_add]
  exact ofFinSum_congr F (fun i => of_right_distrib F (x i) (y i) (z i))

private theorem finDot_smul_left {k : Nat} (a : K) (x y : Fin k → K) :
    finDot F (fun i => F.mul a (x i)) y = F.mul a (finDot F x y) := by
  dsimp only [finDot]
  rw [← ofFinSum_smul]
  exact ofFinSum_congr F (fun i => F.mul_assoc a (x i) (y i))

private theorem finDot_zero_left {k : Nat} (y : Fin k → K) :
    finDot F (fun _ => F.zero) y = F.zero := by
  dsimp only [finDot]
  exact (ofFinSum_congr F (fun i => of_zero_mul F (y i))).trans (ofFinSum_zero F)

private def surfaceKahler (k : Nat) : KahlerH11Data F (SurfaceH2 K k) K where
  dim := 2
  hdim := Nat.le_refl 2
  VS2 := surfaceVecSpace F k
  VS4 := fieldVecSpace F
  cup := surfaceCup F
  cup_comm := fun u v => by dsimp only [surfaceCup]; rw [F.mul_comm u.1 v.1, finDot_comm]
  cup_add_left := fun u v w => by
    dsimp only [surfaceCup, surfaceVecSpace, fieldVecSpace]
    rw [of_right_distrib, finDot_add_left, of_neg_add]
    rw [F.add_assoc, ← F.add_assoc (F.mul v.1 w.1), F.add_comm (F.mul v.1 w.1), F.add_assoc, ← F.add_assoc]
  cup_smul_left := fun a u v => by
    dsimp only [surfaceCup, surfaceVecSpace, fieldVecSpace]
    rw [F.mul_assoc, finDot_smul_left, ← of_mul_neg, F.left_distrib]
  omega := (F.one, fun _ => F.zero)
  lam2 := fun u => F.mul (ofNat F 2) u.1
  lam2_add := fun u v => F.left_distrib (ofNat F 2) u.1 v.1
  lam2_smul := fun a u => by
    dsimp only [surfaceVecSpace]
    rw [← F.mul_assoc, F.mul_comm (ofNat F 2) a, F.mul_assoc]
  lam4 := fun c => (F.mul (ofNat F 2) c, fun _ => F.zero)
  lam4_add := fun x y => Prod.ext (F.left_distrib (ofNat F 2) x y) (funext fun _ => (F.zero_add F.zero).symm)
  lam4_smul := fun a x => Prod.ext
      (by dsimp only [fieldVecSpace, surfaceVecSpace]; rw [← F.mul_assoc, F.mul_comm (ofNat F 2) a, F.mul_assoc])
      (funext fun _ => (of_mul_zero F a).symm)
  sl2_deg0 := of_mul_one F (ofNat F 2)
  sl2_deg2 := fun u => by
    apply Prod.ext
    · dsimp only [surfaceCup, surfaceVecSpace]
      have h0 : ofNat F (2 - 2) = F.zero := rfl
      rw [h0, F.one_mul, finDot_zero_left, of_neg_zero, of_add_zero, of_zero_mul, of_mul_one, of_add_zero]
    · funext i
      dsimp only [surfaceCup, surfaceVecSpace]
      have h0 : ofNat F (2 - 2) = F.zero := rfl
      rw [h0, of_mul_zero, of_zero_mul, F.zero_add]

private theorem surfaceKahler_mul_eq (k : Nat) :
    kahlerMul (surfaceKahler F k) = surfaceMul F := by
  funext u v
  dsimp only [kahlerMul, surfaceKahler, surfaceVecSpace, surfaceMul]
  apply Prod.ext
  · rw [← F.mul_assoc, of_inv_mul_cancel F (of_ofNat_2_ne_zero F), F.one_mul]
  · funext _; exact of_mul_zero F _

private def surfaceMetricAlg (k : Nat) : MetricCommAlgebra F (SurfaceH2 K k) :=
  { surfaceVecSpace F k with
    ip := surfaceIP F
    pmul := surfaceMul F
    ip_symm := fun u v => by dsimp only [surfaceIP]; rw [F.mul_comm u.1 v.1, finDot_comm]
    ip_add_left := fun u v w => by
      dsimp only [surfaceIP, surfaceVecSpace]
      rw [of_right_distrib, finDot_add_left]
      rw [F.add_assoc, ← F.add_assoc (F.mul v.1 w.1), F.add_comm (F.mul v.1 w.1), F.add_assoc, ← F.add_assoc]
    ip_smul_left := fun a u v => by
      dsimp only [surfaceIP, surfaceVecSpace]
      rw [F.mul_assoc, finDot_smul_left, F.left_distrib]
    ip_self_pos := fun u hu => by
      dsimp only [surfaceIP, surfaceVecSpace] at hu ⊢
      have hdot_nn : F.lt F.zero (finDot F u.2 u.2) ∨ finDot F u.2 u.2 = F.zero :=
        ofFinSum_nonneg F (fun i => F.mul (u.2 i) (u.2 i))
          (fun i => by
            rcases F.lt_total (u.2 i) F.zero with h | h | h
            · exact Or.inl (of_sq_pos F (fun hc => by rw [hc] at h; exact F.lt_irrefl F.zero h))
            · rw [h, of_zero_mul]; exact Or.inr rfl
            · exact Or.inl (of_sq_pos F (of_pos_ne_zero F h)))
      rcases F.lt_total u.1 F.zero with h1 | h1 | h1
      · exact of_add_pos_of_nonneg F (of_sq_pos F (fun hc => by rw [hc] at h1; exact F.lt_irrefl F.zero h1)) hdot_nn
      · rw [h1, of_zero_mul, F.zero_add]
        have hex : ∃ i : Fin k, u.2 i ≠ F.zero := by
          rcases Classical.em (∃ i : Fin k, u.2 i ≠ F.zero) with h | h
          · exact h
          · exfalso
            apply hu
            apply Prod.ext h1
            funext i
            rcases Classical.em (u.2 i = F.zero) with hi | hi
            · exact hi
            · exact False.elim (h ⟨i, hi⟩)
        rcases hex with ⟨i, hi⟩
        exact ofFinSum_pos_of_pos F (fun j => F.mul (u.2 j) (u.2 j))
          (fun j => by
            rcases F.lt_total (u.2 j) F.zero with h | h | h
            · exact Or.inl (of_sq_pos F (fun hc => by rw [hc] at h; exact F.lt_irrefl F.zero h))
            · rw [h, of_zero_mul]; exact Or.inr rfl
            · exact Or.inl (of_sq_pos F (of_pos_ne_zero F h)))
          ⟨i, of_sq_pos F hi⟩
      · exact of_add_pos_of_nonneg F (of_sq_pos F (of_pos_ne_zero F h1)) hdot_nn
    pmul_comm := fun u v => by
      dsimp only [surfaceMul, surfaceCup]; rw [F.mul_comm u.1 v.1, finDot_comm]
    pmul_add_left := fun u v w => by
      dsimp only [surfaceMul, surfaceCup, surfaceVecSpace]
      apply Prod.ext
      · rw [of_right_distrib, finDot_add_left, of_neg_add]
        rw [F.add_assoc, ← F.add_assoc (F.mul v.1 w.1), F.add_comm (F.mul v.1 w.1), F.add_assoc, ← F.add_assoc]
      · funext _; exact (F.zero_add F.zero).symm
    pmul_smul_left := fun a u v => by
      dsimp only [surfaceMul, surfaceCup, surfaceVecSpace]
      apply Prod.ext
      · rw [F.mul_assoc, finDot_smul_left, ← of_mul_neg, F.left_distrib]
      · funext _; exact (of_mul_zero F a).symm }

private theorem finDot_basis_self {k : Nat} (hk : 1 ≤ k) :
    finDot F (surfacePrimBasis F ⟨0, hk⟩).2 (surfacePrimBasis F ⟨0, hk⟩).2 = F.one := by
  cases k with
  | zero => omega
  | succ m =>
    dsimp only [finDot, surfacePrimBasis, ofFinSum]
    rw [if_pos rfl, F.one_mul]
    have hrest : ofFinSum F (fun i : Fin m =>
        F.mul (if i.succ.1 = 0 then F.one else F.zero) (if i.succ.1 = 0 then F.one else F.zero)) = F.zero := by
      refine (ofFinSum_congr F (fun i => ?_)).trans (ofFinSum_zero F)
      have hne : i.succ.1 ≠ 0 := Nat.succ_ne_zero i.1
      rw [if_neg hne, of_zero_mul]
    rw [hrest, of_add_zero]

end SurfaceConstruction

private theorem prove_part3 : Part3SurfaceClassification := by
  intro K F k
  refine ⟨surfaceKahler F k, surfaceMetricAlg F k, rfl, rfl, rfl, rfl, rfl,
    (surfaceKahler_mul_eq F k).symm, rfl, ?_, ?_, ?_⟩
  · -- (3a) k = 0: associative, unital, metrizable, flat
    intro hk0
    subst hk0
    have hmul0 : ∀ u v : SurfaceH2 K 0, (surfaceMetricAlg F 0).pmul u v = (F.mul u.1 v.1, fun _ => F.zero) := by
      intro u v
      dsimp only [surfaceMetricAlg, surfaceMul, surfaceCup, finDot, ofFinSum]
      rw [of_neg_zero, of_add_zero]
    have hip0 : ∀ u v : SurfaceH2 K 0, (surfaceMetricAlg F 0).ip u v = F.mul u.1 v.1 := by
      intro u v
      dsimp only [surfaceMetricAlg, surfaceIP, finDot, ofFinSum]
      rw [of_add_zero]
    have hassoc : ∀ u v w, algAssoc (surfaceMetricAlg F 0) u v w = (surfaceMetricAlg F 0).vzero := by
      intro u v w
      dsimp only [algAssoc]
      rw [hmul0, hmul0, hmul0, hmul0]
      dsimp only [surfaceMetricAlg, surfaceVecSpace]
      apply Prod.ext
      · rw [F.mul_assoc, of_add_right_neg]
      · funext i; exact False.elim (Nat.not_lt_zero i.1 i.2)
    have hunital : ∀ u, (surfaceMetricAlg F 0).pmul (surfaceKahler F 0).omega u = u := by
      intro u
      rw [hmul0]
      dsimp only [surfaceKahler]
      apply Prod.ext
      · exact F.one_mul u.1
      · funext i; exact False.elim (Nat.not_lt_zero i.1 i.2)
    have hmet : IsMetrizable (surfaceMetricAlg F 0) := by
      intro u v w
      rw [hmul0, hmul0, hip0, hip0, F.mul_assoc]
    have hflat : ∀ u v z w, algCurv (surfaceMetricAlg F 0) u v z w = F.zero :=
      ((prove_part1.2 K (SurfaceH2 K 0) F (surfaceMetricAlg F 0)).2.2.2.2.2.1 hmet).mpr hassoc
    exact ⟨hassoc, hunital, hmet, hflat⟩
  · -- (3b) k ≥ 1: non-associative, non-unital, positive mixed curvature
    intro hk
    let e0 := surfacePrimBasis F ⟨0, hk⟩
    have he0_dot : finDot F e0.2 e0.2 = F.one := finDot_basis_self F hk
    have hwe0 : (surfaceMetricAlg F k).pmul (surfaceKahler F k).omega e0 = (F.zero, fun _ => F.zero) := by
      dsimp only [surfaceMetricAlg, surfaceKahler, surfaceMul, surfaceCup, e0, surfacePrimBasis]
      rw [of_mul_zero, finDot_zero_left, of_neg_zero, F.zero_add]
    have he0e0 : (surfaceMetricAlg F k).pmul e0 e0 = (F.neg F.one, fun _ => F.zero) := by
      dsimp only [surfaceMetricAlg, surfaceMul, surfaceCup]
      have hz : e0.1 = F.zero := rfl
      rw [hz, of_zero_mul, F.zero_add, he0_dot]
    have hww : (surfaceMetricAlg F k).pmul (surfaceKahler F k).omega (surfaceKahler F k).omega =
        (F.one, fun _ => F.zero) := by
      dsimp only [surfaceMetricAlg, surfaceKahler, surfaceMul, surfaceCup]
      rw [F.one_mul, finDot_zero_left, of_neg_zero, of_add_zero]
    refine ⟨?_, ?_, ?_⟩
    · -- Non-associativity: assoc ω e0 e0 = (1, 0) ≠ (0, 0)
      intro h0
      have h1 := congrArg Prod.fst h0
      dsimp only [algAssoc] at h1
      rw [hwe0, he0e0] at h1
      dsimp only [surfaceMetricAlg, surfaceKahler, surfaceMul, surfaceCup, surfaceVecSpace] at h1
      rw [of_zero_mul, finDot_zero_left, of_neg_zero, F.zero_add, F.one_mul,
          finDot_zero_left, of_neg_zero, of_add_zero, of_neg_neg, F.zero_add] at h1
      exact of_pos_ne_zero F F.zero_lt_one h1
    · -- Non-unitality via Part 2(2e)
      have h2e := (prove_part2 K (SurfaceH2 K k) K F (surfaceKahler F k)).2.2.2.2
      have himg : ∀ u v : SurfaceH2 K k, ∃ c : K,
          kahlerMul (surfaceKahler F k) u v = (surfaceKahler F k).VS2.vsmul c (surfaceKahler F k).omega := by
        intro u v
        rw [surfaceKahler_mul_eq]
        refine ⟨surfaceCup F u v, ?_⟩
        dsimp only [surfaceMul, surfaceKahler, surfaceVecSpace]
        apply Prod.ext
        · exact (of_mul_one F _).symm
        · funext _; exact (of_mul_zero F _).symm
      have he0_prim : IsPrimitive (surfaceKahler F k) e0 := by
        dsimp only [IsPrimitive, surfaceKahler, e0, surfacePrimBasis]
        exact of_mul_zero F (ofNat F 2)
      have he0_ne : e0 ≠ (surfaceKahler F k).VS2.vzero := by
        intro h
        have h1 := congrArg (fun x : SurfaceH2 K k => x.2 ⟨0, hk⟩) h
        dsimp only [e0, surfacePrimBasis, surfaceKahler, surfaceVecSpace] at h1
        rw [if_pos rfl] at h1
        exact of_pos_ne_zero F F.zero_lt_one h1
      intro ⟨e, he⟩
      apply h2e himg ⟨e0, he0_prim, he0_ne⟩
      refine ⟨e, fun u => ?_⟩
      rw [surfaceKahler_mul_eq]; exact he u
    · -- Mixed curvature R(ω, e0, e0, ω) = 1
      dsimp only [algCurv]
      rw [hww, he0e0, hwe0]
      have he0w : (surfaceMetricAlg F k).pmul e0 (surfaceKahler F k).omega = (F.zero, fun _ => F.zero) := by
        rw [(surfaceMetricAlg F k).pmul_comm]; exact hwe0
      rw [he0w]
      dsimp only [surfaceMetricAlg, surfaceIP]
      rw [F.one_mul, finDot_zero_left, of_add_zero, of_neg_neg, of_zero_mul, F.zero_add, of_add_zero]
  · -- (3c) Constant negative sectional curvature -1 on orthogonal primitive 2-planes
    intro u0 v0 hu0 hv0 horth
    have hu1 : u0.1 = F.zero := by
      dsimp only [IsPrimitive, surfaceKahler] at hu0
      have h := congrArg (F.mul (F.inv (ofNat F 2))) hu0
      rw [← F.mul_assoc, of_inv_mul_cancel F (of_ofNat_2_ne_zero F), F.one_mul, of_mul_zero] at h
      exact h
    have hv1 : v0.1 = F.zero := by
      dsimp only [IsPrimitive, surfaceKahler] at hv0
      have h := congrArg (F.mul (F.inv (ofNat F 2))) hv0
      rw [← F.mul_assoc, of_inv_mul_cancel F (of_ofNat_2_ne_zero F), F.one_mul, of_mul_zero] at h
      exact h
    have hdot_uv : finDot F u0.2 v0.2 = F.zero := by
      dsimp only [surfaceMetricAlg, surfaceIP] at horth
      rw [hu1, of_zero_mul, F.zero_add] at horth
      exact horth
    dsimp only [algCurv, surfaceMetricAlg, surfaceIP, surfaceMul, surfaceCup]
    simp only [hu1, hv1, of_zero_mul, F.zero_add, hdot_uv, finDot_comm F v0.2 u0.2,
               of_neg_zero, finDot_zero_left, of_add_zero, of_neg_mul_neg]

/-! ## Section 6: Part 4 Proof — Threefold Product $X = (\mathbb{CP}^1)^3$ & Varying Kähler Class -/

section ThreefoldConstruction

variable {K : Type} (F : OrderedField K)

private def threefoldVecSpace : VecSpace F (ThreefoldH K) where
  vzero := fun _ => F.zero
  vadd := fun u v i => F.add (u i) (v i)
  vneg := fun u i => F.neg (u i)
  vsmul := fun a u i => F.mul a (u i)
  vadd_assoc := fun _ _ _ => funext fun _ => F.add_assoc _ _ _
  vadd_comm := fun _ _ => funext fun _ => F.add_comm _ _
  vzero_add := fun _ => funext fun _ => F.zero_add _
  vadd_left_neg := fun _ => funext fun _ => F.add_left_neg _
  vsmul_one := fun _ => funext fun _ => F.one_mul _
  vsmul_mul := fun _ _ _ => funext fun _ => F.mul_assoc _ _ _
  vsmul_add := fun _ _ _ => funext fun _ => F.left_distrib _ _ _
  vadd_smul := fun _ _ _ => funext fun _ => of_right_distrib F _ _ _

private def threefoldLam2 (t x : ThreefoldH K) : K :=
  F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (x ⟨0, by decide⟩))
    (F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (x ⟨1, by decide⟩))
           (F.mul (F.inv (t ⟨2, by decide⟩)) (x ⟨2, by decide⟩)))

private def threefoldLam4 (t y : ThreefoldH K) : ThreefoldH K :=
  fun i =>
    match i.1 with
    | 0 => F.add (F.mul (F.inv (t ⟨2, by decide⟩)) (y ⟨1, by decide⟩))
                 (F.mul (F.inv (t ⟨1, by decide⟩)) (y ⟨2, by decide⟩))
    | 1 => F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (y ⟨2, by decide⟩))
                 (F.mul (F.inv (t ⟨2, by decide⟩)) (y ⟨0, by decide⟩))
    | _ => F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (y ⟨0, by decide⟩))
                 (F.mul (F.inv (t ⟨0, by decide⟩)) (y ⟨1, by decide⟩))

private theorem threefold_sl2_coord (t0 t1 t2 x0 x1 x2 : K)
    (ht0 : t0 ≠ F.zero) (ht1 : t1 ≠ F.zero) (ht2 : t2 ≠ F.zero) :
    F.add (F.mul (F.inv t2) (F.add (F.mul t2 x0) (F.mul t0 x2)))
          (F.mul (F.inv t1) (F.add (F.mul t0 x1) (F.mul t1 x0))) =
    F.add (F.mul (F.add (F.mul (F.inv t0) x0) (F.add (F.mul (F.inv t1) x1) (F.mul (F.inv t2) x2))) t0)
          (F.mul (ofNat F 1) x0) := by
  have h1 : F.mul (F.inv t2) (F.add (F.mul t2 x0) (F.mul t0 x2)) =
      F.add x0 (F.mul (F.mul (F.inv t2) x2) t0) := by
    rw [F.left_distrib, ← F.mul_assoc, of_inv_mul_cancel F ht2, F.one_mul]
    congr 1
    rw [F.mul_comm t0 x2, ← F.mul_assoc, F.mul_comm (F.mul (F.inv t2) x2) t0]
  have h2 : F.mul (F.inv t1) (F.add (F.mul t0 x1) (F.mul t1 x0)) =
      F.add (F.mul (F.mul (F.inv t1) x1) t0) x0 := by
    rw [F.left_distrib, ← F.mul_assoc (F.inv t1) t1, of_inv_mul_cancel F ht1, F.one_mul]
    congr 1
    rw [F.mul_comm t0 x1, ← F.mul_assoc, F.mul_comm (F.mul (F.inv t1) x1) t0]
  have h3 : F.mul (F.add (F.mul (F.inv t0) x0) (F.add (F.mul (F.inv t1) x1) (F.mul (F.inv t2) x2))) t0 =
      F.add x0 (F.add (F.mul (F.mul (F.inv t1) x1) t0) (F.mul (F.mul (F.inv t2) x2) t0)) := by
    rw [of_right_distrib, of_right_distrib]
    congr 1
    rw [F.mul_comm (F.mul (F.inv t0) x0) t0, ← F.mul_assoc, F.mul_inv_cancel t0 ht0, F.one_mul]
  have h4 : F.mul (ofNat F 1) x0 = x0 := by
    dsimp only [ofNat]; rw [F.zero_add, F.one_mul]
  rw [h1, h2, h3, h4]
  let a := F.mul (F.mul (F.inv t1) x1) t0
  let b := F.mul (F.mul (F.inv t2) x2) t0
  calc F.add (F.add x0 b) (F.add a x0)
      = F.add x0 (F.add b (F.add a x0)) := F.add_assoc _ _ _
    _ = F.add x0 (F.add (F.add a b) x0) := by
          rw [← F.add_assoc b a x0, F.add_comm b a]
    _ = F.add (F.add x0 (F.add a b)) x0 := (F.add_assoc _ _ _).symm

private theorem threefoldCup_0 (u v : ThreefoldH K) :
    threefoldCup F u v ⟨0, by decide⟩ =
      F.add (F.mul (u ⟨1, by decide⟩) (v ⟨2, by decide⟩)) (F.mul (u ⟨2, by decide⟩) (v ⟨1, by decide⟩)) := rfl

private theorem threefoldCup_1 (u v : ThreefoldH K) :
    threefoldCup F u v ⟨1, by decide⟩ =
      F.add (F.mul (u ⟨2, by decide⟩) (v ⟨0, by decide⟩)) (F.mul (u ⟨0, by decide⟩) (v ⟨2, by decide⟩)) := rfl

private theorem threefoldCup_2 (u v : ThreefoldH K) :
    threefoldCup F u v ⟨2, by decide⟩ =
      F.add (F.mul (u ⟨0, by decide⟩) (v ⟨1, by decide⟩)) (F.mul (u ⟨1, by decide⟩) (v ⟨0, by decide⟩)) := rfl

private theorem threefoldLam4_0 (t x : ThreefoldH K) :
    threefoldLam4 F t x ⟨0, by decide⟩ =
      F.add (F.mul (F.inv (t ⟨2, by decide⟩)) (x ⟨1, by decide⟩))
            (F.mul (F.inv (t ⟨1, by decide⟩)) (x ⟨2, by decide⟩)) := rfl

private theorem threefoldLam4_1 (t x : ThreefoldH K) :
    threefoldLam4 F t x ⟨1, by decide⟩ =
      F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (x ⟨2, by decide⟩))
            (F.mul (F.inv (t ⟨2, by decide⟩)) (x ⟨0, by decide⟩)) := rfl

private theorem threefoldLam4_2 (t x : ThreefoldH K) :
    threefoldLam4 F t x ⟨2, by decide⟩ =
      F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (x ⟨0, by decide⟩))
            (F.mul (F.inv (t ⟨0, by decide⟩)) (x ⟨1, by decide⟩)) := rfl

private def threefoldKahler (t : ThreefoldH K) (ht : ∀ i : Fin 3, F.lt F.zero (t i)) :
    KahlerH11Data F (ThreefoldH K) (ThreefoldH K) where
  dim := 3
  hdim := by decide
  VS2 := threefoldVecSpace F
  VS4 := threefoldVecSpace F
  cup := threefoldCup F
  cup_comm := fun u v => funext fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => rw [threefoldCup_0, threefoldCup_0, F.mul_comm (u ⟨1, by decide⟩), F.mul_comm (u ⟨2, by decide⟩), F.add_comm]
    | 1 => rw [threefoldCup_1, threefoldCup_1, F.mul_comm (u ⟨2, by decide⟩), F.mul_comm (u ⟨0, by decide⟩), F.add_comm]
    | 2 => rw [threefoldCup_2, threefoldCup_2, F.mul_comm (u ⟨0, by decide⟩), F.mul_comm (u ⟨1, by decide⟩), F.add_comm]
    | _ + 3 => omega
  cup_add_left := fun u v w => funext fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldCup_0, threefoldCup_0, threefoldCup_0, of_right_distrib, of_right_distrib]
      rw [F.add_assoc, ← F.add_assoc (F.mul (v _) (w _)), F.add_comm (F.mul (v _) (w _)), F.add_assoc, ← F.add_assoc]
    | 1 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldCup_1, threefoldCup_1, threefoldCup_1, of_right_distrib, of_right_distrib]
      rw [F.add_assoc, ← F.add_assoc (F.mul (v _) (w _)), F.add_comm (F.mul (v _) (w _)), F.add_assoc, ← F.add_assoc]
    | 2 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldCup_2, threefoldCup_2, threefoldCup_2, of_right_distrib, of_right_distrib]
      rw [F.add_assoc, ← F.add_assoc (F.mul (v _) (w _)), F.add_comm (F.mul (v _) (w _)), F.add_assoc, ← F.add_assoc]
    | _ + 3 => omega
  cup_smul_left := fun a u v => funext fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldCup_0, threefoldCup_0, F.mul_assoc, F.mul_assoc, F.left_distrib]
    | 1 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldCup_1, threefoldCup_1, F.mul_assoc, F.mul_assoc, F.left_distrib]
    | 2 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldCup_2, threefoldCup_2, F.mul_assoc, F.mul_assoc, F.left_distrib]
    | _ + 3 => omega
  omega := t
  lam2 := threefoldLam2 F t
  lam2_add := fun u v => by
    dsimp only [threefoldLam2, threefoldVecSpace]
    rw [F.left_distrib, F.left_distrib, F.left_distrib]
    let a0 := F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩)
    let b0 := F.mul (F.inv (t ⟨0, by decide⟩)) (v ⟨0, by decide⟩)
    let a1 := F.mul (F.inv (t ⟨1, by decide⟩)) (u ⟨1, by decide⟩)
    let b1 := F.mul (F.inv (t ⟨1, by decide⟩)) (v ⟨1, by decide⟩)
    let a2 := F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩)
    let b2 := F.mul (F.inv (t ⟨2, by decide⟩)) (v ⟨2, by decide⟩)
    have h12 : F.add (F.add a1 b1) (F.add a2 b2) = F.add (F.add a1 a2) (F.add b1 b2) := by
      rw [F.add_assoc, ← F.add_assoc b1 a2, F.add_comm b1 a2, F.add_assoc, ← F.add_assoc]
    rw [h12, F.add_assoc, ← F.add_assoc b0 (F.add a1 a2), F.add_comm b0 (F.add a1 a2), F.add_assoc, ← F.add_assoc]
  lam2_smul := fun a u => by
    dsimp only [threefoldLam2, threefoldVecSpace]
    rw [F.left_distrib, F.left_distrib]
    have hs : ∀ i : Fin 3, F.mul (F.inv (t i)) (F.mul a (u i)) = F.mul a (F.mul (F.inv (t i)) (u i)) := fun i => by
      rw [← F.mul_assoc, F.mul_comm (F.inv (t i)) a, F.mul_assoc]
    rw [hs ⟨0, by decide⟩, hs ⟨1, by decide⟩, hs ⟨2, by decide⟩]
  lam4 := threefoldLam4 F t
  lam4_add := fun x y => funext fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldLam4_0, threefoldLam4_0, threefoldLam4_0, F.left_distrib, F.left_distrib]
      rw [F.add_assoc, ← F.add_assoc (F.mul _ (y _)), F.add_comm (F.mul _ (y _)), F.add_assoc, ← F.add_assoc]
    | 1 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldLam4_1, threefoldLam4_1, threefoldLam4_1, F.left_distrib, F.left_distrib]
      rw [F.add_assoc, ← F.add_assoc (F.mul _ (y _)), F.add_comm (F.mul _ (y _)), F.add_assoc, ← F.add_assoc]
    | 2 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldLam4_2, threefoldLam4_2, threefoldLam4_2, F.left_distrib, F.left_distrib]
      rw [F.add_assoc, ← F.add_assoc (F.mul _ (y _)), F.add_comm (F.mul _ (y _)), F.add_assoc, ← F.add_assoc]
    | _ + 3 => omega
  lam4_smul := fun a x => funext fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldLam4_0, threefoldLam4_0, F.left_distrib]
      congr 1 <;> rw [← F.mul_assoc, F.mul_comm (F.inv _) a, F.mul_assoc]
    | 1 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldLam4_1, threefoldLam4_1, F.left_distrib]
      congr 1 <;> rw [← F.mul_assoc, F.mul_comm (F.inv _) a, F.mul_assoc]
    | 2 =>
      dsimp only [threefoldVecSpace]
      rw [threefoldLam4_2, threefoldLam4_2, F.left_distrib]
      congr 1 <;> rw [← F.mul_assoc, F.mul_comm (F.inv _) a, F.mul_assoc]
    | _ + 3 => omega
  sl2_deg0 := by
    dsimp only [threefoldLam2, ofNat]
    rw [of_inv_mul_cancel F (of_pos_ne_zero F (ht ⟨0, by decide⟩)),
        of_inv_mul_cancel F (of_pos_ne_zero F (ht ⟨1, by decide⟩)),
        of_inv_mul_cancel F (of_pos_ne_zero F (ht ⟨2, by decide⟩)),
        F.zero_add, F.add_assoc]
  sl2_deg2 := fun u => funext fun i => by
    have ht0 := of_pos_ne_zero F (ht ⟨0, by decide⟩)
    have ht1 := of_pos_ne_zero F (ht ⟨1, by decide⟩)
    have ht2 := of_pos_ne_zero F (ht ⟨2, by decide⟩)
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      dsimp only [threefoldLam4, threefoldCup, threefoldLam2, threefoldVecSpace]
      exact threefold_sl2_coord F (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) (t ⟨2, by decide⟩)
        (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) (u ⟨2, by decide⟩) ht0 ht1 ht2
    | 1 =>
      dsimp only [threefoldLam4, threefoldCup, threefoldLam2, threefoldVecSpace]
      have h := threefold_sl2_coord F (t ⟨1, by decide⟩) (t ⟨2, by decide⟩) (t ⟨0, by decide⟩)
        (u ⟨1, by decide⟩) (u ⟨2, by decide⟩) (u ⟨0, by decide⟩) ht1 ht2 ht0
      have hcyc : F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (u ⟨1, by decide⟩))
          (F.add (F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩))
                 (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩))) =
        F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩))
          (F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (u ⟨1, by decide⟩))
                 (F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩))) := by
        rw [F.add_comm _ (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩)), ← F.add_assoc,
            F.add_comm _ (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩)), F.add_assoc]
      rw [hcyc] at h
      exact h
    | 2 =>
      dsimp only [threefoldLam4, threefoldCup, threefoldLam2, threefoldVecSpace]
      have h := threefold_sl2_coord F (t ⟨2, by decide⟩) (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)
        (u ⟨2, by decide⟩) (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) ht2 ht0 ht1
      have hcyc : F.add (F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩))
          (F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩))
                 (F.mul (F.inv (t ⟨1, by decide⟩)) (u ⟨1, by decide⟩))) =
        F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩))
          (F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (u ⟨1, by decide⟩))
                 (F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩))) := by
        rw [F.add_comm (F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩)), F.add_assoc]
      rw [hcyc] at h
      exact h
    | _ + 3 => omega

private def threefoldMetricAlg (t : ThreefoldH K) (ht : ∀ i : Fin 3, F.lt F.zero (t i)) :
    MetricCommAlgebra F (ThreefoldH K) :=
  let D := threefoldKahler F t ht
  { threefoldVecSpace F with
    ip := threefoldIP F t
    pmul := kahlerMul D
    ip_symm := fun u v => by
      dsimp only [threefoldIP]
      exact ofFinSum_congr F (fun i => F.mul_comm _ _)
    ip_add_left := fun u v w => by
      dsimp only [threefoldIP, threefoldVecSpace]
      rw [← ofFinSum_add]
      exact ofFinSum_congr F (fun i => by rw [F.left_distrib, of_right_distrib])
    ip_smul_left := fun a u v => by
      dsimp only [threefoldIP, threefoldVecSpace]
      rw [← ofFinSum_smul]
      exact ofFinSum_congr F (fun i => by
        calc F.mul (F.mul (F.inv (t i)) (F.mul a (u i))) (F.mul (F.inv (t i)) (v i))
            = F.mul (F.mul a (F.mul (F.inv (t i)) (u i))) (F.mul (F.inv (t i)) (v i)) := by
                congr 1; rw [← F.mul_assoc, F.mul_comm (F.inv (t i)) a, F.mul_assoc]
          _ = F.mul a (F.mul (F.mul (F.inv (t i)) (u i)) (F.mul (F.inv (t i)) (v i))) := F.mul_assoc _ _ _)
    ip_self_pos := fun u hu => by
      dsimp only [threefoldIP, threefoldVecSpace] at hu ⊢
      have hex : ∃ i : Fin 3, u i ≠ F.zero := by
        rcases Classical.em (∃ i : Fin 3, u i ≠ F.zero) with h | h
        · exact h
        · exfalso; apply hu; funext i
          rcases Classical.em (u i = F.zero) with hi | hi
          · exact hi
          · exact False.elim (h ⟨i, hi⟩)
      rcases hex with ⟨i, hi⟩
      have hne : F.mul (F.inv (t i)) (u i) ≠ F.zero := by
        intro hc
        have h := congrArg (F.mul (t i)) hc
        rw [← F.mul_assoc, F.mul_inv_cancel _ (of_pos_ne_zero F (ht i)), F.one_mul, of_mul_zero] at h
        exact hi h
      exact ofFinSum_pos_of_pos F (fun j => F.mul (F.mul (F.inv (t j)) (u j)) (F.mul (F.inv (t j)) (u j)))
        (fun j => by
          rcases F.lt_total (F.mul (F.inv (t j)) (u j)) F.zero with h | h | h
          · exact Or.inl (of_sq_pos F (fun hc => by rw [hc] at h; exact F.lt_irrefl F.zero h))
          · rw [h, of_zero_mul]; exact Or.inr rfl
          · exact Or.inl (of_sq_pos F (of_pos_ne_zero F h)))
        ⟨i, of_sq_pos F hne⟩
    pmul_comm := fun u v => by dsimp only [kahlerMul]; rw [D.cup_comm]
    pmul_add_left := fun u v w => by
      change kahlerMul D (D.VS2.vadd u v) w = D.VS2.vadd (kahlerMul D u w) (kahlerMul D v w)
      dsimp only [kahlerMul]; rw [D.cup_add_left, D.lam4_add, D.VS2.vsmul_add]
    pmul_smul_left := fun a u v => by
      change kahlerMul D (D.VS2.vsmul a u) v = D.VS2.vsmul a (kahlerMul D u v)
      dsimp only [kahlerMul]
      rw [D.cup_smul_left, D.lam4_smul, ← D.VS2.vsmul_mul, F.mul_comm (F.inv (ofNat F 2)) a, D.VS2.vsmul_mul] }

private theorem threefold_ip_expand (t x y : ThreefoldH K) :
    threefoldIP F t x y =
      F.add (F.mul (F.mul (F.inv (t ⟨0, by decide⟩)) (x ⟨0, by decide⟩))
                   (F.mul (F.inv (t ⟨0, by decide⟩)) (y ⟨0, by decide⟩)))
        (F.add (F.mul (F.mul (F.inv (t ⟨1, by decide⟩)) (x ⟨1, by decide⟩))
                      (F.mul (F.inv (t ⟨1, by decide⟩)) (y ⟨1, by decide⟩)))
               (F.mul (F.mul (F.inv (t ⟨2, by decide⟩)) (x ⟨2, by decide⟩))
                      (F.mul (F.inv (t ⟨2, by decide⟩)) (y ⟨2, by decide⟩)))) := by
  change F.add (F.mul (F.mul (F.inv (t ⟨0, by decide⟩)) (x ⟨0, by decide⟩))
                      (F.mul (F.inv (t ⟨0, by decide⟩)) (y ⟨0, by decide⟩)))
    (F.add (F.mul (F.mul (F.inv (t ⟨1, by decide⟩)) (x ⟨1, by decide⟩))
                  (F.mul (F.inv (t ⟨1, by decide⟩)) (y ⟨1, by decide⟩)))
      (F.add (F.mul (F.mul (F.inv (t ⟨2, by decide⟩)) (x ⟨2, by decide⟩))
                    (F.mul (F.inv (t ⟨2, by decide⟩)) (y ⟨2, by decide⟩))) F.zero)) = _
  rw [of_add_zero]

end ThreefoldConstruction

private theorem prove_part4 : Part4ThreefoldProduct := by
  intro K F t ht
  have ht0 := of_pos_ne_zero F (ht ⟨0, by decide⟩)
  have ht1 := of_pos_ne_zero F (ht ⟨1, by decide⟩)
  have ht2 := of_pos_ne_zero F (ht ⟨2, by decide⟩)
  have h1pos : ∀ i : Fin 3, F.lt F.zero (threefoldUnitClass F i) := fun _ => F.zero_lt_one
  let D := threefoldKahler F t ht
  let A := threefoldMetricAlg F t ht
  let D1 := threefoldKahler F (threefoldUnitClass F) h1pos
  have hinv1 : F.inv F.one = F.one := by
    have h := F.mul_inv_cancel F.one (of_pos_ne_zero F F.zero_lt_one)
    rw [F.one_mul] at h; exact h
  have hhalf_pos : F.lt F.zero (F.inv (ofNat F 2)) := of_inv_pos F (of_ofNat_pos F 2 (by decide))
  have hhalf_ne : F.inv (ofNat F 2) ≠ F.zero := of_pos_ne_zero F hhalf_pos
  have h2_ne : ofNat F 2 ≠ F.zero := of_ofNat_2_ne_zero F
  refine ⟨D, A, D1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · -- (4a), (4b), (4c)
    let b0 : ThreefoldH K := fun i => if i.1 = 0 then t ⟨0, by decide⟩ else F.zero
    let b1 : ThreefoldH K := fun i => if i.1 = 1 then t ⟨1, by decide⟩ else F.zero
    have hb00 : A.pmul b0 b0 = fun _ => F.zero := funext fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 =>
        dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b0]
        simp only [if_true, if_neg (by decide : ¬ (1 : Nat) = 0), if_neg (by decide : ¬ (2 : Nat) = 0),
                   of_zero_mul, of_mul_zero, F.zero_add]
      | _ + 3 => omega
    have hb11 : A.pmul b1 b1 = fun _ => F.zero := funext fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 =>
        dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b1]
        simp only [if_true, if_neg (by decide : ¬ (0 : Nat) = 1), if_neg (by decide : ¬ (2 : Nat) = 1),
                   of_zero_mul, of_mul_zero, F.zero_add]
      | _ + 3 => omega
    have hb01 : A.pmul b0 b1 = fun i =>
        match i.1 with
        | 0 => F.mul (F.inv (ofNat F 2)) (t ⟨0, by decide⟩)
        | 1 => F.mul (F.inv (ofNat F 2)) (t ⟨1, by decide⟩)
        | _ => F.zero := funext fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b0, b1]
        simp only [if_true, if_neg (by decide : ¬ (1 : Nat) = 0), if_neg (by decide : ¬ (2 : Nat) = 0),
                   if_neg (by decide : ¬ (0 : Nat) = 1), if_neg (by decide : ¬ (2 : Nat) = 1),
                   of_mul_zero, F.zero_add, of_add_zero]
        rw [F.mul_comm (t ⟨0, by decide⟩) (t ⟨1, by decide⟩), ← F.mul_assoc (F.inv (t ⟨1, by decide⟩)),
            of_inv_mul_cancel F ht1, F.one_mul]
      | 1 =>
        dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b0, b1]
        simp only [if_true, if_neg (by decide : ¬ (1 : Nat) = 0), if_neg (by decide : ¬ (2 : Nat) = 0),
                   if_neg (by decide : ¬ (0 : Nat) = 1), if_neg (by decide : ¬ (2 : Nat) = 1),
                   of_zero_mul, of_mul_zero, F.zero_add, of_add_zero]
        rw [← F.mul_assoc (F.inv (t ⟨0, by decide⟩)), of_inv_mul_cancel F ht0, F.one_mul]
      | 2 =>
        dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b0, b1]
        simp only [if_true, if_neg (by decide : ¬ (1 : Nat) = 0), if_neg (by decide : ¬ (2 : Nat) = 0),
                   if_neg (by decide : ¬ (0 : Nat) = 1), if_neg (by decide : ¬ (2 : Nat) = 1),
                   of_zero_mul, of_mul_zero, F.zero_add]
      | _ + 3 => omega
    refine ⟨?_, ?_, ?_⟩
    · -- (4a) Non-associativity
      intro hassoc
      have h0 := congrArg (fun f : ThreefoldH K => f ⟨0, by decide⟩) hassoc
      dsimp only [algAssoc] at h0
      rw [hb01, hb11] at h0
      dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b0, b1] at h0
      simp only [if_true, if_neg (by decide : ¬ (0 : Nat) = 1), if_neg (by decide : ¬ (2 : Nat) = 1),
                 of_mul_zero, F.zero_add, of_add_zero, of_neg_zero] at h0
      rw [F.mul_comm (F.mul (F.inv (ofNat F 2)) (t ⟨0, by decide⟩)) (t ⟨1, by decide⟩),
          ← F.mul_assoc (F.inv (t ⟨1, by decide⟩)), of_inv_mul_cancel F ht1, F.one_mul] at h0
      have hpos : F.lt F.zero (F.mul (F.inv (ofNat F 2)) (F.mul (F.inv (ofNat F 2)) (t ⟨0, by decide⟩))) :=
        F.mul_pos _ _ hhalf_pos (F.mul_pos _ _ hhalf_pos (ht ⟨0, by decide⟩))
      exact of_pos_ne_zero F hpos h0
    · -- (4b) Non-unitality
      intro ⟨e, he⟩
      have hb0eq := he b0
      have h0 := congrArg (fun f : ThreefoldH K => f ⟨0, by decide⟩) hb0eq
      have h1 := congrArg (fun f : ThreefoldH K => f ⟨1, by decide⟩) hb0eq
      have h2 := congrArg (fun f : ThreefoldH K => f ⟨2, by decide⟩) hb0eq
      dsimp only [A, threefoldMetricAlg, kahlerMul, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, b0] at h0 h1 h2
      simp only [if_true, if_neg (by decide : ¬ (1 : Nat) = 0), if_neg (by decide : ¬ (2 : Nat) = 0),
                 of_mul_zero, F.zero_add, of_add_zero] at h0 h1 h2
      have he1 : e ⟨1, by decide⟩ = F.zero := by
        rw [F.mul_comm (F.inv (t ⟨0, by decide⟩)), F.mul_assoc,
            F.mul_inv_cancel _ ht0, of_mul_one] at h1
        exact of_mul_left_cancel F hhalf_ne (h1.trans (of_mul_zero F _).symm)
      have he2 : e ⟨2, by decide⟩ = F.zero := by
        rw [F.mul_comm (F.inv (t ⟨0, by decide⟩)), F.mul_assoc,
            F.mul_inv_cancel _ ht0, of_mul_one] at h2
        exact of_mul_left_cancel F hhalf_ne (h2.trans (of_mul_zero F _).symm)
      rw [he1, he2, of_zero_mul, of_mul_zero, of_mul_zero, F.zero_add, of_mul_zero] at h0
      exact ht0 h0.symm
    · -- (4c) Curvature R(b0, b1, b1, b0) = 1/2
      dsimp only [algCurv]
      have hb10 : A.pmul b1 b0 = A.pmul b0 b1 := A.pmul_comm b1 b0
      rw [hb00, hb11, hb10, hb01]
      dsimp only [A, threefoldMetricAlg]
      rw [threefold_ip_expand, threefold_ip_expand]
      simp only [of_mul_zero, F.zero_add, of_add_zero, of_neg_zero]
      have hc0 : F.mul (F.inv (t ⟨0, by decide⟩)) (F.mul (F.inv (ofNat F 2)) (t ⟨0, by decide⟩)) = F.inv (ofNat F 2) := by
        rw [← F.mul_assoc, F.mul_comm (F.inv (t ⟨0, by decide⟩)), F.mul_assoc, of_inv_mul_cancel F ht0, of_mul_one]
      have hc1 : F.mul (F.inv (t ⟨1, by decide⟩)) (F.mul (F.inv (ofNat F 2)) (t ⟨1, by decide⟩)) = F.inv (ofNat F 2) := by
        rw [← F.mul_assoc, F.mul_comm (F.inv (t ⟨1, by decide⟩)), F.mul_assoc, of_inv_mul_cancel F ht1, of_mul_one]
      rw [hc0, hc1, ← F.left_distrib, of_half_add_half, of_mul_one]
  · -- (4d) Diagonal rescaling isomorphism
    intro u v
    funext i
    have hcoord : ∀ (ta tb tc ua ub uc va vb vc : K),
        tb ≠ F.zero → tc ≠ F.zero →
        F.mul ta (F.mul (F.inv (ofNat F 2))
          (F.add (F.mul F.one (F.add (F.mul uc va) (F.mul ua vc)))
                 (F.mul F.one (F.add (F.mul ua vb) (F.mul ub va))))) =
        F.mul (F.inv (ofNat F 2))
          (F.add (F.mul (F.inv tc) (F.add (F.mul (F.mul tc uc) (F.mul ta va)) (F.mul (F.mul ta ua) (F.mul tc vc))))
                 (F.mul (F.inv tb) (F.add (F.mul (F.mul ta ua) (F.mul tb vb)) (F.mul (F.mul tb ub) (F.mul ta va))))) := by
      intro ta tb tc ua ub uc va vb vc htb htc
      rw [F.one_mul, F.one_mul, ← F.mul_assoc, F.mul_comm ta (F.inv (ofNat F 2)), F.mul_assoc]
      congr 1
      rw [F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
      congr 1
      · congr 1
        · rw [← F.mul_assoc (F.inv tc), ← F.mul_assoc (F.inv tc), of_inv_mul_cancel F htc, F.one_mul,
              ← F.mul_assoc uc ta, F.mul_comm uc ta, F.mul_assoc]
        · rw [F.mul_comm (F.mul ta ua) (F.mul tc vc), ← F.mul_assoc (F.inv tc), ← F.mul_assoc (F.inv tc),
              of_inv_mul_cancel F htc, F.one_mul, F.mul_comm vc (F.mul ta ua), ← F.mul_assoc ta ua vc,
              F.mul_assoc ta ua vc]
      · congr 1
        · rw [F.mul_comm (F.mul ta ua) (F.mul tb vb), ← F.mul_assoc (F.inv tb), ← F.mul_assoc (F.inv tb),
              of_inv_mul_cancel F htb, F.one_mul, F.mul_comm vb (F.mul ta ua), F.mul_assoc]
        · rw [← F.mul_assoc (F.inv tb), ← F.mul_assoc (F.inv tb), of_inv_mul_cancel F htb, F.one_mul,
              ← F.mul_assoc ub ta, F.mul_comm ub ta, F.mul_assoc]
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      dsimp only [threefoldRescale, kahlerMul, D1, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, threefoldUnitClass]
      rw [hinv1]
      exact hcoord (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) (t ⟨2, by decide⟩)
        (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) (u ⟨2, by decide⟩)
        (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩) ht1 ht2
    | 1 =>
      dsimp only [threefoldRescale, kahlerMul, D1, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, threefoldUnitClass]
      rw [hinv1]
      exact hcoord (t ⟨1, by decide⟩) (t ⟨2, by decide⟩) (t ⟨0, by decide⟩)
        (u ⟨1, by decide⟩) (u ⟨2, by decide⟩) (u ⟨0, by decide⟩)
        (v ⟨1, by decide⟩) (v ⟨2, by decide⟩) (v ⟨0, by decide⟩) ht2 ht0
    | 2 =>
      dsimp only [threefoldRescale, kahlerMul, D1, D, threefoldKahler, threefoldLam4, threefoldCup, threefoldVecSpace, threefoldUnitClass]
      rw [hinv1]
      exact hcoord (t ⟨2, by decide⟩) (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)
        (u ⟨2, by decide⟩) (u ⟨0, by decide⟩) (u ⟨1, by decide⟩)
        (v ⟨2, by decide⟩) (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) ht0 ht1
    | _ + 3 => omega
  · -- (4e) Kähler-class scaling λ⁻¹
    intro lam _ Dlam _ _ hcup hlam4 hsmul u v
    dsimp only [kahlerMul]
    rw [hcup, hlam4, hsmul, ← D.VS2.vsmul_mul, F.mul_comm (F.inv (ofNat F 2)) (F.inv lam), D.VS2.vsmul_mul]
    rfl
  · -- (4f) Flat orthogonal primitive 2-plane: R(p1, p2, p2, p1) = 0
    let p1 : ThreefoldH K := fun i =>
      match i.1 with
      | 0 => t ⟨0, by decide⟩
      | 1 => F.neg (t ⟨1, by decide⟩)
      | _ => F.zero
    let p2 : ThreefoldH K := fun i =>
      match i.1 with
      | 0 => t ⟨0, by decide⟩
      | 1 => t ⟨1, by decide⟩
      | _ => F.neg (F.mul (ofNat F 2) (t ⟨2, by decide⟩))
    have hp1_0 : p1 ⟨0, by decide⟩ = t ⟨0, by decide⟩ := rfl
    have hp1_1 : p1 ⟨1, by decide⟩ = F.neg (t ⟨1, by decide⟩) := rfl
    have hp1_2 : p1 ⟨2, by decide⟩ = F.zero := rfl
    have hp2_0 : p2 ⟨0, by decide⟩ = t ⟨0, by decide⟩ := rfl
    have hp2_1 : p2 ⟨1, by decide⟩ = t ⟨1, by decide⟩ := rfl
    have hp2_2 : p2 ⟨2, by decide⟩ = F.neg (F.mul (ofNat F 2) (t ⟨2, by decide⟩)) := rfl
    have hp1_prim : IsPrimitive D p1 := by
      dsimp only [IsPrimitive, D, threefoldKahler, threefoldLam2]
      rw [hp1_0, hp1_1, hp1_2, of_mul_neg, of_inv_mul_cancel F ht0, of_inv_mul_cancel F ht1,
          of_mul_zero, of_add_zero, of_add_right_neg]
    have hp2_prim : IsPrimitive D p2 := by
      dsimp only [IsPrimitive, D, threefoldKahler, threefoldLam2]
      rw [hp2_0, hp2_1, hp2_2, of_mul_neg, of_inv_mul_cancel F ht0, of_inv_mul_cancel F ht1,
          ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)), F.mul_comm (F.inv (t ⟨2, by decide⟩)) (ofNat F 2),
          F.mul_assoc (ofNat F 2), of_inv_mul_cancel F ht2, of_mul_one,
          ← F.add_assoc, ← of_ofNat_2_eq, of_add_right_neg]
    have horth : A.ip p1 p2 = F.zero := by
      dsimp only [A, threefoldMetricAlg]
      rw [threefold_ip_expand, hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2,
          of_mul_neg, of_inv_mul_cancel F ht0, of_inv_mul_cancel F ht1,
          F.one_mul, of_neg_mul, F.one_mul, of_mul_zero, of_zero_mul, of_add_zero, of_add_right_neg]
    let q11 : ThreefoldH K := fun i =>
      match i.1 with
      | 0 => F.neg (t ⟨0, by decide⟩)
      | 1 => F.neg (t ⟨1, by decide⟩)
      | _ => F.zero
    let q22 : ThreefoldH K := fun i =>
      match i.1 with
      | 0 => F.neg (t ⟨0, by decide⟩)
      | 1 => F.neg (t ⟨1, by decide⟩)
      | _ => F.neg (F.mul (ofNat F 4) (t ⟨2, by decide⟩))
    let q12 : ThreefoldH K := fun i =>
      match i.1 with
      | 0 => F.neg (t ⟨0, by decide⟩)
      | 1 => t ⟨1, by decide⟩
      | _ => F.zero
    have hp11 : A.pmul p1 p1 = q11 := funext fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p1 p1) ⟨0, by decide⟩) = F.neg (t ⟨0, by decide⟩)
        rw [threefoldLam4_0, threefoldCup_1, threefoldCup_2, hp1_0, hp1_1, hp1_2,
            of_zero_mul, of_mul_zero, F.zero_add, of_mul_zero, F.zero_add,
            of_mul_neg, of_neg_mul, F.mul_comm (t ⟨1, by decide⟩) (t ⟨0, by decide⟩),
            ← of_neg_add, of_mul_neg, F.left_distrib,
            F.mul_comm (t ⟨0, by decide⟩) (t ⟨1, by decide⟩), ← F.mul_assoc (F.inv (t ⟨1, by decide⟩)),
            of_inv_mul_cancel F ht1, F.one_mul, of_mul_neg, F.left_distrib, ← of_right_distrib,
            of_half_add_half, F.one_mul]
      | 1 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p1 p1) ⟨1, by decide⟩) = F.neg (t ⟨1, by decide⟩)
        rw [threefoldLam4_1, threefoldCup_2, threefoldCup_0, hp1_0, hp1_1, hp1_2,
            of_zero_mul, of_mul_zero, F.zero_add, of_mul_zero, of_add_zero,
            of_mul_neg, of_neg_mul, F.mul_comm (t ⟨1, by decide⟩) (t ⟨0, by decide⟩),
            ← of_neg_add, of_mul_neg, F.left_distrib,
            ← F.mul_assoc (F.inv (t ⟨0, by decide⟩)), of_inv_mul_cancel F ht0, F.one_mul,
            of_mul_neg, F.left_distrib, ← of_right_distrib, of_half_add_half, F.one_mul]
      | 2 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p1 p1) ⟨2, by decide⟩) = F.zero
        rw [threefoldLam4_2, threefoldCup_0, threefoldCup_1, hp1_0, hp1_1, hp1_2]
        simp only [of_zero_mul, of_mul_zero, F.zero_add]
      | _ + 3 => omega
    have hp22 : A.pmul p2 p2 = q22 := funext fun i => by
      have h4_eq : ofNat F 4 = F.add (ofNat F 2) (ofNat F 2) := by
        rw [← of_ofNat_add]
      have h2x : ∀ x : K, F.mul (ofNat F 2) x = F.add x x := fun x => by
        rw [of_ofNat_2_eq, of_right_distrib, F.one_mul]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p2 p2) ⟨0, by decide⟩) = F.neg (t ⟨0, by decide⟩)
        rw [threefoldLam4_0, threefoldCup_1, threefoldCup_2, hp2_0, hp2_1, hp2_2,
            of_neg_mul, of_mul_neg, F.mul_comm (t ⟨0, by decide⟩) (F.mul (ofNat F 2) (t ⟨2, by decide⟩)),
            ← of_neg_add, of_mul_neg, F.left_distrib (F.inv (t ⟨2, by decide⟩)),
            F.mul_assoc (ofNat F 2) (t ⟨2, by decide⟩), ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)) (ofNat F 2),
            F.mul_comm (F.inv (t ⟨2, by decide⟩)) (ofNat F 2), F.mul_assoc (ofNat F 2),
            ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)), of_inv_mul_cancel F ht2, F.one_mul]
        rw [F.mul_comm (t ⟨1, by decide⟩) (t ⟨0, by decide⟩), F.left_distrib (F.inv (t ⟨1, by decide⟩)),
            F.mul_comm (t ⟨0, by decide⟩) (t ⟨1, by decide⟩), ← F.mul_assoc (F.inv (t ⟨1, by decide⟩)),
            of_inv_mul_cancel F ht1, F.one_mul]
        rw [← F.left_distrib, h2x]
        have hcancel : F.add (F.neg (F.add (F.add (t ⟨0, by decide⟩) (t ⟨0, by decide⟩))
                                           (F.add (t ⟨0, by decide⟩) (t ⟨0, by decide⟩))))
                             (F.add (t ⟨0, by decide⟩) (t ⟨0, by decide⟩)) =
                       F.neg (F.add (t ⟨0, by decide⟩) (t ⟨0, by decide⟩)) := by
          rw [of_neg_add, F.add_assoc, F.add_left_neg, of_add_zero]
        rw [hcancel, of_mul_neg, F.left_distrib, ← of_right_distrib, of_half_add_half, F.one_mul]
      | 1 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p2 p2) ⟨1, by decide⟩) = F.neg (t ⟨1, by decide⟩)
        rw [threefoldLam4_1, threefoldCup_2, threefoldCup_0, hp2_0, hp2_1, hp2_2,
            of_neg_mul, of_mul_neg, F.mul_comm (t ⟨1, by decide⟩) (F.mul (ofNat F 2) (t ⟨2, by decide⟩)),
            ← of_neg_add, of_mul_neg, F.left_distrib (F.inv (t ⟨2, by decide⟩)),
            F.mul_assoc (ofNat F 2) (t ⟨2, by decide⟩), ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)) (ofNat F 2),
            F.mul_comm (F.inv (t ⟨2, by decide⟩)) (ofNat F 2), F.mul_assoc (ofNat F 2),
            ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)), of_inv_mul_cancel F ht2, F.one_mul]
        rw [F.mul_comm (t ⟨1, by decide⟩) (t ⟨0, by decide⟩), F.left_distrib (F.inv (t ⟨0, by decide⟩)),
            ← F.mul_assoc (F.inv (t ⟨0, by decide⟩)), of_inv_mul_cancel F ht0, F.one_mul]
        rw [← F.left_distrib, h2x]
        have hcancel : F.add (F.add (t ⟨1, by decide⟩) (t ⟨1, by decide⟩))
                             (F.neg (F.add (F.add (t ⟨1, by decide⟩) (t ⟨1, by decide⟩))
                                           (F.add (t ⟨1, by decide⟩) (t ⟨1, by decide⟩)))) =
                       F.neg (F.add (t ⟨1, by decide⟩) (t ⟨1, by decide⟩)) := by
          rw [of_neg_add, ← F.add_assoc, of_add_right_neg, F.zero_add]
        rw [hcancel, of_mul_neg, F.left_distrib, ← of_right_distrib, of_half_add_half, F.one_mul]
      | 2 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p2 p2) ⟨2, by decide⟩) = F.neg (F.mul (ofNat F 4) (t ⟨2, by decide⟩))
        rw [threefoldLam4_2, threefoldCup_0, threefoldCup_1, hp2_0, hp2_1, hp2_2,
            of_mul_neg, of_neg_mul, F.mul_comm (F.mul (ofNat F 2) (t ⟨2, by decide⟩)) (t ⟨1, by decide⟩),
            ← of_neg_add, of_mul_neg, F.left_distrib (F.inv (t ⟨1, by decide⟩)),
            ← F.mul_assoc (F.inv (t ⟨1, by decide⟩)), of_inv_mul_cancel F ht1, F.one_mul]
        rw [of_mul_neg, of_neg_mul, F.mul_comm (t ⟨0, by decide⟩) (F.mul (ofNat F 2) (t ⟨2, by decide⟩)),
            ← of_neg_add, of_mul_neg, F.left_distrib (F.inv (t ⟨0, by decide⟩)),
            F.mul_comm (F.mul (ofNat F 2) (t ⟨2, by decide⟩)) (t ⟨0, by decide⟩),
            ← F.mul_assoc (F.inv (t ⟨0, by decide⟩)), of_inv_mul_cancel F ht0, F.one_mul]
        rw [← of_neg_add, of_mul_neg]
        congr 1
        rw [F.left_distrib, F.left_distrib,
            ← F.mul_assoc (F.inv (ofNat F 2)) (ofNat F 2), of_inv_mul_cancel F h2_ne, F.one_mul]
        rw [h4_eq, of_right_distrib, of_ofNat_2_eq, of_right_distrib, F.one_mul]
      | _ + 3 => omega
    have hp12 : A.pmul p1 p2 = q12 := funext fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p1 p2) ⟨0, by decide⟩) = F.neg (t ⟨0, by decide⟩)
        rw [threefoldLam4_0, threefoldCup_1, threefoldCup_2, hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2,
            of_zero_mul, F.zero_add, of_mul_neg, of_neg_mul,
            F.mul_comm (t ⟨1, by decide⟩) (t ⟨0, by decide⟩), of_add_right_neg, of_mul_zero, of_add_zero,
            of_mul_neg, of_mul_neg, F.mul_comm (t ⟨0, by decide⟩) (F.mul (ofNat F 2) (t ⟨2, by decide⟩)),
            F.mul_assoc (ofNat F 2), ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)) (ofNat F 2),
            F.mul_comm (F.inv (t ⟨2, by decide⟩)) (ofNat F 2), F.mul_assoc (ofNat F 2),
            ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)), of_inv_mul_cancel F ht2, F.one_mul,
            ← F.mul_assoc (F.inv (ofNat F 2)) (ofNat F 2), of_inv_mul_cancel F h2_ne, F.one_mul]
      | 1 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p1 p2) ⟨1, by decide⟩) = t ⟨1, by decide⟩
        rw [threefoldLam4_1, threefoldCup_2, threefoldCup_0, hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2,
            of_zero_mul, of_add_zero, of_neg_mul, F.mul_comm (t ⟨1, by decide⟩) (t ⟨0, by decide⟩),
            of_add_right_neg, of_mul_zero, F.zero_add, of_neg_mul_neg,
            F.mul_comm (t ⟨1, by decide⟩) (F.mul (ofNat F 2) (t ⟨2, by decide⟩)),
            F.mul_assoc (ofNat F 2), ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)) (ofNat F 2),
            F.mul_comm (F.inv (t ⟨2, by decide⟩)) (ofNat F 2), F.mul_assoc (ofNat F 2),
            ← F.mul_assoc (F.inv (t ⟨2, by decide⟩)), of_inv_mul_cancel F ht2, F.one_mul,
            ← F.mul_assoc (F.inv (ofNat F 2)) (ofNat F 2), of_inv_mul_cancel F h2_ne, F.one_mul]
      | 2 =>
        change F.mul (F.inv (ofNat F 2)) (threefoldLam4 F t (threefoldCup F p1 p2) ⟨2, by decide⟩) = F.zero
        rw [threefoldLam4_2, threefoldCup_0, threefoldCup_1, hp1_0, hp1_1, hp1_2, hp2_0, hp2_1, hp2_2,
            of_zero_mul, of_add_zero, of_zero_mul, F.zero_add, of_neg_mul_neg, of_mul_neg,
            F.mul_comm (t ⟨0, by decide⟩) (F.mul (ofNat F 2) (t ⟨2, by decide⟩)),
            ← F.mul_assoc (F.inv (t ⟨1, by decide⟩)), of_inv_mul_cancel F ht1, F.one_mul,
            of_mul_neg, F.mul_comm (F.mul (ofNat F 2) (t ⟨2, by decide⟩)) (t ⟨0, by decide⟩),
            ← F.mul_assoc (F.inv (t ⟨0, by decide⟩)), of_inv_mul_cancel F ht0, F.one_mul,
            of_add_right_neg, of_mul_zero]
      | _ + 3 => omega
    have hq11_0 : q11 ⟨0, by decide⟩ = F.neg (t ⟨0, by decide⟩) := rfl
    have hq11_1 : q11 ⟨1, by decide⟩ = F.neg (t ⟨1, by decide⟩) := rfl
    have hq11_2 : q11 ⟨2, by decide⟩ = F.zero := rfl
    have hq22_0 : q22 ⟨0, by decide⟩ = F.neg (t ⟨0, by decide⟩) := rfl
    have hq22_1 : q22 ⟨1, by decide⟩ = F.neg (t ⟨1, by decide⟩) := rfl
    have hq22_2 : q22 ⟨2, by decide⟩ = F.neg (F.mul (ofNat F 4) (t ⟨2, by decide⟩)) := rfl
    have hq12_0 : q12 ⟨0, by decide⟩ = F.neg (t ⟨0, by decide⟩) := rfl
    have hq12_1 : q12 ⟨1, by decide⟩ = t ⟨1, by decide⟩ := rfl
    have hq12_2 : q12 ⟨2, by decide⟩ = F.zero := rfl
    refine ⟨hp1_prim, hp2_prim, horth, ?_⟩
    change algCurv A p1 p2 p2 p1 = F.zero
    dsimp only [algCurv]
    have hp21 : A.pmul p2 p1 = A.pmul p1 p2 := A.pmul_comm p2 p1
    rw [hp11, hp22, hp21, hp12]
    dsimp only [A, threefoldMetricAlg]
    rw [threefold_ip_expand, threefold_ip_expand,
        hq11_0, hq11_1, hq11_2, hq22_0, hq22_1, hq22_2, hq12_0, hq12_1, hq12_2]
    simp only [of_mul_neg, of_neg_mul, of_neg_neg, of_mul_zero, of_zero_mul, of_neg_zero, of_add_zero,
               of_inv_mul_cancel F ht0, of_inv_mul_cancel F ht1, F.one_mul, F.add_left_neg]

/-! ## Main Theorem (`mo-298471`) -/

theorem OMA.solution : type_of% @OMA.S_mo_298471.main :=
  ⟨prove_part1, prove_part2, prove_part3, prove_part4⟩
