import OMAStatements.S_mo_312272

open OMA.S_mo_312272

/-!
# Proof of `mo-312272`: Which Rings Are Cohomology Rings?

First-principles constructive proof in pure `Mathlib.Init` with zero `Classical.choice`
(axioms strictly `[propext, Quot.sound]`).
-/

namespace OMA.P_mo_312272

/-! ### Section 0: Field Arithmetic over `K : FieldChar0` & Constructive `Q : FieldChar0` -/

private theorem f_add_zero (K : FieldChar0) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_add_right_neg (K : FieldChar0) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem f_add_left_cancel (K : FieldChar0) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_mul_one (K : FieldChar0) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_mul_left_comm (K : FieldChar0) (a b c : K.Carrier) :
    K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

private theorem f_right_distrib (K : FieldChar0) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_mul_zero (K : FieldChar0) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, f_add_zero]
  exact f_add_left_cancel K h

private theorem f_zero_mul (K : FieldChar0) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_neg_eq_of_add_eq_zero (K : FieldChar0) {a b : K.Carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply f_add_left_cancel K (a := a)
  rw [h, f_add_right_neg]

private theorem f_neg_zero (K : FieldChar0) : K.neg K.zero = K.zero :=
  (f_neg_eq_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem f_neg_neg (K : FieldChar0) (a : K.Carrier) : K.neg (K.neg a) = a :=
  (f_neg_eq_of_add_eq_zero K (K.add_left_neg a)).symm

private theorem f_mul_neg (K : FieldChar0) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_neg_eq_of_add_eq_zero K
  rw [← K.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (K : FieldChar0) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_neg_add (K : FieldChar0) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply f_neg_eq_of_add_eq_zero K
  rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc (K.neg a),
      f_add_right_neg, f_add_zero, f_add_right_neg]

private theorem f_inv_mul_cancel (K : FieldChar0) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem f_two_ne_zero (K : FieldChar0) : K.add K.one K.one ≠ K.zero := by
  have h := K.char_zero 2 (by omega)
  dsimp [natCast] at h
  rw [K.zero_add] at h
  exact h

private theorem f_eq_zero_of_eq_neg (K : FieldChar0) {a : K.Carrier}
    (h : a = K.neg a) : a = K.zero := by
  have hsum : K.add a a = K.zero := by
    calc K.add a a = K.add a (K.neg a) := by rw [← h]
      _ = K.zero := f_add_right_neg K a
  have h2 : K.mul (K.add K.one K.one) a = K.zero := by
    rw [f_right_distrib, K.one_mul, hsum]
  have hinv := congrArg (K.mul (K.inv (K.add K.one K.one))) h2
  rw [← K.mul_assoc, f_inv_mul_cancel K (f_two_ne_zero K), K.one_mul, f_mul_zero] at hinv
  exact hinv

/-! #### Constructive `Q` via `Quot` on `Int × Nat` (zero `Classical.choice`) -/

private abbrev qRel (p q : Int × Nat) : Prop :=
  p.1 * ((q.2 : Int) + 1) = q.1 * ((p.2 : Int) + 1)

private def RatQ : Type := Quot qRel

private def qLift2 {β : Sort _} (f : Int × Nat → Int × Nat → β)
    (hr : ∀ a b₁ b₂, qRel b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, qRel a₁ a₂ → f a₁ b = f a₂ b) : RatQ → RatQ → β :=
  Quot.lift (fun a => Quot.lift (f a) (hr a)) (by
    intro a₁ a₂ ha
    funext y
    exact @Quot.ind _ qRel (fun y => Quot.lift (f a₁) (hr a₁) y = Quot.lift (f a₂) (hr a₂) y)
      (fun b => hl a₁ a₂ b ha) y)

private theorem qInd2 {P : RatQ → RatQ → Prop}
    (h : ∀ a b, P (Quot.mk qRel a) (Quot.mk qRel b)) (x y : RatQ) : P x y :=
  @Quot.ind _ qRel (fun x => P x y)
    (fun a => @Quot.ind _ qRel (fun y => P (Quot.mk qRel a) y) (fun b => h a b) y) x

private theorem qInd3 {P : RatQ → RatQ → RatQ → Prop}
    (h : ∀ a b c, P (Quot.mk qRel a) (Quot.mk qRel b) (Quot.mk qRel c)) (x y z : RatQ) : P x y z :=
  @Quot.ind _ qRel (fun x => P x y z)
    (fun a => @Quot.ind _ qRel (fun y => P (Quot.mk qRel a) y z)
      (fun b => @Quot.ind _ qRel (fun z => P (Quot.mk qRel a) (Quot.mk qRel b) z)
        (fun c => h a b c) z) y) x

private theorem qRel_sound {p q : Int × Nat} (h : qRel p q) :
    (Quot.mk qRel p : RatQ) = Quot.mk qRel q :=
  Quot.sound h

private theorem qRel_exact {p q : Int × Nat} (h : (Quot.mk qRel p : RatQ) = Quot.mk qRel q) :
    qRel p q := by
  let f : RatQ → Bool :=
    Quot.lift (fun r => decide (p.1 * ((r.2 : Int) + 1) = r.1 * ((p.2 : Int) + 1))) (by
      intro a b hab
      dsimp [qRel] at hab
      by_cases hpa : p.1 * ((a.2 : Int) + 1) = a.1 * ((p.2 : Int) + 1)
      · have hpb : p.1 * ((b.2 : Int) + 1) = b.1 * ((p.2 : Int) + 1) := by
          have ha_pos : (a.2 : Int) + 1 ≠ 0 := by omega
          have h1 : (p.1 * ((b.2 : Int) + 1)) * ((a.2 : Int) + 1) =
              (b.1 * ((p.2 : Int) + 1)) * ((a.2 : Int) + 1) := by
            calc (p.1 * ((b.2 : Int) + 1)) * ((a.2 : Int) + 1)
                = (p.1 * ((a.2 : Int) + 1)) * ((b.2 : Int) + 1) := by
                    rw [Int.mul_assoc, Int.mul_comm ((b.2 : Int) + 1), ← Int.mul_assoc]
              _ = (a.1 * ((p.2 : Int) + 1)) * ((b.2 : Int) + 1) := by rw [hpa]
              _ = (a.1 * ((b.2 : Int) + 1)) * ((p.2 : Int) + 1) := by
                    rw [Int.mul_assoc, Int.mul_comm ((p.2 : Int) + 1), ← Int.mul_assoc]
              _ = (b.1 * ((a.2 : Int) + 1)) * ((p.2 : Int) + 1) := by rw [hab]
              _ = (b.1 * ((p.2 : Int) + 1)) * ((a.2 : Int) + 1) := by
                    rw [Int.mul_assoc, Int.mul_comm ((a.2 : Int) + 1), ← Int.mul_assoc]
          exact Int.eq_of_mul_eq_mul_right ha_pos h1
        simp [hpa, hpb]
      · have hpb : ¬ (p.1 * ((b.2 : Int) + 1) = b.1 * ((p.2 : Int) + 1)) := by
          intro hpb
          apply hpa
          have hb_pos : (b.2 : Int) + 1 ≠ 0 := by omega
          have h1 : (p.1 * ((a.2 : Int) + 1)) * ((b.2 : Int) + 1) =
              (a.1 * ((p.2 : Int) + 1)) * ((b.2 : Int) + 1) := by
            calc (p.1 * ((a.2 : Int) + 1)) * ((b.2 : Int) + 1)
                = (p.1 * ((b.2 : Int) + 1)) * ((a.2 : Int) + 1) := by
                    rw [Int.mul_assoc, Int.mul_comm ((a.2 : Int) + 1), ← Int.mul_assoc]
              _ = (b.1 * ((p.2 : Int) + 1)) * ((a.2 : Int) + 1) := by rw [hpb]
              _ = (b.1 * ((a.2 : Int) + 1)) * ((p.2 : Int) + 1) := by
                    rw [Int.mul_assoc, Int.mul_comm ((p.2 : Int) + 1), ← Int.mul_assoc]
              _ = (a.1 * ((b.2 : Int) + 1)) * ((p.2 : Int) + 1) := by rw [← hab]
              _ = (a.1 * ((p.2 : Int) + 1)) * ((b.2 : Int) + 1) := by
                    rw [Int.mul_assoc, Int.mul_comm ((b.2 : Int) + 1), ← Int.mul_assoc]
          exact Int.eq_of_mul_eq_mul_right hb_pos h1
        simp [hpa, hpb])
  have hf : f (Quot.mk qRel p) = f (Quot.mk qRel q) := congrArg f h
  have hp : f (Quot.mk qRel p) = true := by dsimp [f]; simp
  rw [hp] at hf
  dsimp [f] at hf
  exact of_decide_eq_true hf.symm

private def qZero : RatQ := Quot.mk qRel (0, 0)
private def qOne : RatQ := Quot.mk qRel (1, 0)

private def qAddRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * ((q.2 : Int) + 1) + q.1 * ((p.2 : Int) + 1), (p.2 + 1) * (q.2 + 1) - 1)

private def qNegRaw (p : Int × Nat) : Int × Nat := (-p.1, p.2)

private def qMulRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * q.1, (p.2 + 1) * (q.2 + 1) - 1)

private def qInvRaw (p : Int × Nat) : Int × Nat :=
  if 0 < p.1 then ((p.2 : Int) + 1, p.1.toNat - 1)
  else if p.1 < 0 then (-((p.2 : Int) + 1), (-p.1).toNat - 1)
  else (0, 0)

private theorem qDen_prod (a b : Nat) :
    (((a + 1) * (b + 1) - 1 : Nat) : Int) + 1 = ((a : Int) + 1) * ((b : Int) + 1) := by
  have hpos : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  have h1 : (((a + 1) * (b + 1) - 1 : Nat) : Int) + 1 = (((a + 1) * (b + 1) : Nat) : Int) := by
    omega
  rw [h1]
  push_cast
  rfl

private def qAdd : RatQ → RatQ → RatQ :=
  qLift2 (fun p q => Quot.mk qRel (qAddRaw p q))
    (by
      intro a b₁ b₂ hb
      apply qRel_sound
      dsimp [qRel, qAddRaw] at hb ⊢
      rw [qDen_prod, qDen_prod, Int.add_mul (_ * _), Int.add_mul (_ * _)]
      have h1 : a.1 * ((b₁.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b₂.2 : Int) + 1)) =
          a.1 * ((b₂.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b₁.2 : Int) + 1)) := by
        rw [Int.mul_assoc, Int.mul_assoc,
            Int.mul_left_comm ((b₁.2 : Int) + 1) ((a.2 : Int) + 1),
            Int.mul_left_comm ((b₂.2 : Int) + 1) ((a.2 : Int) + 1),
            Int.mul_comm ((b₁.2 : Int) + 1) ((b₂.2 : Int) + 1)]
      have h2 : b₁.1 * ((a.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b₂.2 : Int) + 1)) =
          b₂.1 * ((a.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b₁.2 : Int) + 1)) := by
        calc b₁.1 * ((a.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b₂.2 : Int) + 1))
            = (b₁.1 * ((b₂.2 : Int) + 1)) * (((a.2 : Int) + 1) * ((a.2 : Int) + 1)) := by
                rw [Int.mul_assoc, Int.mul_comm ((a.2 : Int) + 1) ((b₂.2 : Int) + 1),
                    ← Int.mul_assoc, Int.mul_assoc b₁.1, Int.mul_left_comm ((a.2 : Int) + 1) ((b₂.2 : Int) + 1),
                    ← Int.mul_assoc]
          _ = (b₂.1 * ((b₁.2 : Int) + 1)) * (((a.2 : Int) + 1) * ((a.2 : Int) + 1)) := by rw [hb]
          _ = b₂.1 * ((a.2 : Int) + 1) * (((a.2 : Int) + 1) * ((b₁.2 : Int) + 1)) := by
                rw [Int.mul_assoc b₂.1, Int.mul_assoc b₂.1,
                    Int.mul_comm ((b₁.2 : Int) + 1) (((a.2 : Int) + 1) * ((a.2 : Int) + 1)),
                    Int.mul_assoc ((a.2 : Int) + 1), ← Int.mul_assoc b₂.1]
      rw [h1, h2])
    (by
      intro a₁ a₂ b ha
      apply qRel_sound
      dsimp [qRel, qAddRaw] at ha ⊢
      rw [qDen_prod, qDen_prod, Int.add_mul (_ * _), Int.add_mul (_ * _)]
      have h1 : a₁.1 * ((b.2 : Int) + 1) * (((a₂.2 : Int) + 1) * ((b.2 : Int) + 1)) =
          a₂.1 * ((b.2 : Int) + 1) * (((a₁.2 : Int) + 1) * ((b.2 : Int) + 1)) := by
        calc a₁.1 * ((b.2 : Int) + 1) * (((a₂.2 : Int) + 1) * ((b.2 : Int) + 1))
            = (a₁.1 * ((a₂.2 : Int) + 1)) * (((b.2 : Int) + 1) * ((b.2 : Int) + 1)) := by
                rw [Int.mul_assoc, Int.mul_left_comm ((b.2 : Int) + 1) ((a₂.2 : Int) + 1), ← Int.mul_assoc]
          _ = (a₂.1 * ((a₁.2 : Int) + 1)) * (((b.2 : Int) + 1) * ((b.2 : Int) + 1)) := by rw [ha]
          _ = a₂.1 * ((b.2 : Int) + 1) * (((a₁.2 : Int) + 1) * ((b.2 : Int) + 1)) := by
                rw [Int.mul_assoc a₂.1, Int.mul_assoc a₂.1,
                    Int.mul_left_comm ((a₁.2 : Int) + 1) ((b.2 : Int) + 1), ← Int.mul_assoc a₂.1]
      have h2 : b.1 * ((a₁.2 : Int) + 1) * (((a₂.2 : Int) + 1) * ((b.2 : Int) + 1)) =
          b.1 * ((a₂.2 : Int) + 1) * (((a₁.2 : Int) + 1) * ((b.2 : Int) + 1)) := by
        rw [Int.mul_assoc, Int.mul_assoc,
            Int.mul_left_comm ((a₁.2 : Int) + 1) ((a₂.2 : Int) + 1)]
      rw [h1, h2])

private def qNeg : RatQ → RatQ :=
  Quot.lift (fun p => Quot.mk qRel (qNegRaw p)) (by
    intro a b hab
    apply qRel_sound
    dsimp [qRel, qNegRaw] at hab ⊢
    rw [Int.neg_mul, Int.neg_mul, hab])

private def qMul : RatQ → RatQ → RatQ :=
  qLift2 (fun p q => Quot.mk qRel (qMulRaw p q))
    (by
      intro a b₁ b₂ hb
      apply qRel_sound
      dsimp [qRel, qMulRaw] at hb ⊢
      rw [qDen_prod, qDen_prod]
      calc a.1 * b₁.1 * (((a.2 : Int) + 1) * ((b₂.2 : Int) + 1))
          = (a.1 * ((a.2 : Int) + 1)) * (b₁.1 * ((b₂.2 : Int) + 1)) := by
              rw [Int.mul_assoc, Int.mul_left_comm b₁.1 ((a.2 : Int) + 1), ← Int.mul_assoc]
        _ = (a.1 * ((a.2 : Int) + 1)) * (b₂.1 * ((b₁.2 : Int) + 1)) := by rw [hb]
        _ = a.1 * b₂.1 * (((a.2 : Int) + 1) * ((b₁.2 : Int) + 1)) := by
              rw [Int.mul_assoc a.1, Int.mul_left_comm ((a.2 : Int) + 1) b₂.1, ← Int.mul_assoc a.1])
    (by
      intro a₁ a₂ b ha
      apply qRel_sound
      dsimp [qRel, qMulRaw] at ha ⊢
      rw [qDen_prod, qDen_prod]
      calc a₁.1 * b.1 * (((a₂.2 : Int) + 1) * ((b.2 : Int) + 1))
          = (a₁.1 * ((a₂.2 : Int) + 1)) * (b.1 * ((b.2 : Int) + 1)) := by
              rw [Int.mul_assoc, Int.mul_left_comm b.1 ((a₂.2 : Int) + 1), ← Int.mul_assoc]
        _ = (a₂.1 * ((a₁.2 : Int) + 1)) * (b.1 * ((b.2 : Int) + 1)) := by rw [ha]
        _ = a₂.1 * b.1 * (((a₁.2 : Int) + 1) * ((b.2 : Int) + 1)) := by
              rw [Int.mul_assoc a₂.1, Int.mul_left_comm ((a₁.2 : Int) + 1) b.1, ← Int.mul_assoc a₂.1])

private def qInv : RatQ → RatQ :=
  Quot.lift (fun p => Quot.mk qRel (qInvRaw p)) (by
    intro a b hab
    apply qRel_sound
    dsimp [qRel, qInvRaw] at hab ⊢
    by_cases ha_pos : 0 < a.1
    · have hb_pos : 0 < b.1 := by
        have h1 : 0 < a.1 * ((b.2 : Int) + 1) := Int.mul_pos ha_pos (by omega)
        rw [hab] at h1
        by_cases hb0 : b.1 ≤ 0
        · have hle : b.1 * ((a.2 : Int) + 1) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg hb0 (by omega)
          omega
        · omega
      simp only [ha_pos, hb_pos, ↓reduceIte]
      have ha1 : ((a.1.toNat - 1 : Nat) : Int) + 1 = a.1 := by omega
      have hb1 : ((b.1.toNat - 1 : Nat) : Int) + 1 = b.1 := by omega
      rw [ha1, hb1, Int.mul_comm ((a.2 : Int) + 1), Int.mul_comm ((b.2 : Int) + 1), hab]
    · by_cases ha_neg : a.1 < 0
      · have hb_neg : b.1 < 0 := by
          have h1 : a.1 * ((b.2 : Int) + 1) < 0 :=
            Int.mul_neg_of_neg_of_pos ha_neg (by omega)
          rw [hab] at h1
          by_cases hb0 : 0 ≤ b.1
          · have hge : 0 ≤ b.1 * ((a.2 : Int) + 1) := Int.mul_nonneg hb0 (by omega)
            omega
          · omega
        have hb_npos : ¬ (0 < b.1) := by omega
        simp only [ha_pos, ha_neg, hb_npos, hb_neg, ↓reduceIte]
        have ha1 : (((-a.1).toNat - 1 : Nat) : Int) + 1 = -a.1 := by omega
        have hb1 : (((-b.1).toNat - 1 : Nat) : Int) + 1 = -b.1 := by omega
        rw [ha1, hb1, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_comm ((a.2 : Int) + 1), Int.mul_comm ((b.2 : Int) + 1), hab]
      · have ha0 : a.1 = 0 := by omega
        have hb0 : b.1 = 0 := by
          rw [ha0, Int.zero_mul] at hab
          rcases Int.mul_eq_zero.mp hab.symm with h1 | h2
          · exact h1
          · omega
        simp [ha0, hb0])

private def qEqBool : RatQ → RatQ → Bool :=
  qLift2 (fun p q => decide (p.1 * ((q.2 : Int) + 1) = q.1 * ((p.2 : Int) + 1)))
    (by
      intro a b₁ b₂ hb
      dsimp [qRel] at hb ⊢
      have h1 : (Quot.mk qRel b₁ : RatQ) = Quot.mk qRel b₂ := qRel_sound hb
      by_cases h : (Quot.mk qRel a : RatQ) = Quot.mk qRel b₁
      · have h' : (Quot.mk qRel a : RatQ) = Quot.mk qRel b₂ := h.trans h1
        have e1 : a.1 * ((b₁.2 : Int) + 1) = b₁.1 * ((a.2 : Int) + 1) := qRel_exact h
        have e2 : a.1 * ((b₂.2 : Int) + 1) = b₂.1 * ((a.2 : Int) + 1) := qRel_exact h'
        simp [e1, e2]
      · have h' : (Quot.mk qRel a : RatQ) ≠ Quot.mk qRel b₂ := fun e => h (e.trans h1.symm)
        have ha1 : ¬ (a.1 * ((b₁.2 : Int) + 1) = b₁.1 * ((a.2 : Int) + 1)) := fun hr => h (qRel_sound hr)
        have ha2 : ¬ (a.1 * ((b₂.2 : Int) + 1) = b₂.1 * ((a.2 : Int) + 1)) := fun hr => h' (qRel_sound hr)
        simp [ha1, ha2])
    (by
      intro a₁ a₂ b ha
      have h1 : (Quot.mk qRel a₁ : RatQ) = Quot.mk qRel a₂ := qRel_sound ha
      by_cases h : (Quot.mk qRel a₁ : RatQ) = Quot.mk qRel b
      · have h' : (Quot.mk qRel a₂ : RatQ) = Quot.mk qRel b := h1.symm.trans h
        have e1 : a₁.1 * ((b.2 : Int) + 1) = b.1 * ((a₁.2 : Int) + 1) := qRel_exact h
        have e2 : a₂.1 * ((b.2 : Int) + 1) = b.1 * ((a₂.2 : Int) + 1) := qRel_exact h'
        simp [e1, e2]
      · have h' : (Quot.mk qRel a₂ : RatQ) ≠ Quot.mk qRel b := fun e => h (h1.trans e)
        have ha1 : ¬ qRel a₁ b := fun hr => h (qRel_sound hr)
        have ha2 : ¬ qRel a₂ b := fun hr => h' (qRel_sound hr)
        simp [ha1, ha2])

private def qDecEq : DecidableEq RatQ := fun x y =>
  if h : qEqBool x y = true then
    isTrue (qInd2 (P := fun x y => qEqBool x y = true → x = y)
      (fun p q hpq => qRel_sound (of_decide_eq_true hpq)) x y h)
  else
    isFalse (fun hxy => h (by
      subst hxy
      exact @Quot.ind _ qRel (fun x => qEqBool x x = true)
        (fun p => by dsimp [qEqBool, qLift2, qRel]; simp) x))

private def ratQField : FieldChar0 where
  Carrier := RatQ
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  decEq := qDecEq
  add_assoc := qInd3 (fun a b c => by
    dsimp [qAdd, qLift2]
    apply qRel_sound
    dsimp [qRel, qAddRaw]
    rw [qDen_prod, qDen_prod, qDen_prod, qDen_prod, qDen_prod]
    generalize ((a.2 : Int) + 1) = da
    generalize ((b.2 : Int) + 1) = db
    generalize ((c.2 : Int) + 1) = dc
    have hL : ((a.1 * db + b.1 * da) * dc + c.1 * (da * db)) * (da * (db * dc)) =
        a.1 * db * dc * (da * (db * dc)) +
        (b.1 * da * dc * (da * (db * dc)) + c.1 * (da * db) * (da * (db * dc))) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    have hR : (a.1 * (db * dc) + (b.1 * dc + c.1 * db) * da) * (da * db * dc) =
        a.1 * (db * dc) * (da * db * dc) +
        (b.1 * dc * da * (da * db * dc) + c.1 * db * da * (da * db * dc)) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul]
    change ((a.1 * db + b.1 * da) * dc + c.1 * (da * db)) * (da * (db * dc)) =
      (a.1 * (db * dc) + (b.1 * dc + c.1 * db) * da) * (da * db * dc)
    rw [hL, hR]
    have t1 : a.1 * db * dc * (da * (db * dc)) = a.1 * (db * dc) * (da * db * dc) := by
      rw [Int.mul_assoc a.1, Int.mul_assoc da]
    have t2 : b.1 * da * dc * (da * (db * dc)) = b.1 * dc * da * (da * db * dc) := by
      rw [Int.mul_assoc b.1 da, Int.mul_comm da dc, ← Int.mul_assoc b.1, Int.mul_assoc da]
    have t3 : c.1 * (da * db) * (da * (db * dc)) = c.1 * db * da * (da * db * dc) := by
      have h1 : c.1 * (da * db) = c.1 * db * da := by rw [Int.mul_comm da db, ← Int.mul_assoc]
      rw [h1, Int.mul_assoc da]
    rw [t1, t2, t3])
  add_comm := qInd2 (fun a b => by
    dsimp [qAdd, qLift2]
    apply qRel_sound
    dsimp [qRel, qAddRaw]
    rw [qDen_prod, qDen_prod, Int.add_comm (a.1 * _), Int.mul_comm ((b.2 : Int) + 1)])
  zero_add := fun x => @Quot.ind _ qRel (fun x => qAdd qZero x = x) (fun a => by
    dsimp [qZero, qAdd, qLift2]
    apply qRel_sound
    dsimp [qRel, qAddRaw]
    rw [qDen_prod]
    simp) x
  add_left_neg := fun x => @Quot.ind _ qRel (fun x => qAdd (qNeg x) x = qZero) (fun a => by
    dsimp [qZero, qAdd, qNeg, qLift2]
    apply qRel_sound
    dsimp [qRel, qAddRaw, qNegRaw]
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]) x
  mul_assoc := qInd3 (fun a b c => by
    dsimp [qMul, qLift2]
    apply qRel_sound
    dsimp [qRel, qMulRaw]
    rw [qDen_prod, qDen_prod, qDen_prod, qDen_prod, Int.mul_assoc a.1, Int.mul_assoc ((a.2 : Int) + 1)])
  mul_comm := qInd2 (fun a b => by
    dsimp [qMul, qLift2]
    apply qRel_sound
    dsimp [qRel, qMulRaw]
    rw [qDen_prod, qDen_prod, Int.mul_comm a.1 b.1, Int.mul_comm ((b.2 : Int) + 1)])
  one_mul := fun x => @Quot.ind _ qRel (fun x => qMul qOne x = x) (fun a => by
    dsimp [qOne, qMul, qLift2]
    apply qRel_sound
    dsimp [qRel, qMulRaw]
    rw [qDen_prod]
    simp) x
  left_distrib := qInd3 (fun a b c => by
    dsimp [qAdd, qMul, qLift2]
    apply qRel_sound
    dsimp [qRel, qAddRaw, qMulRaw]
    rw [qDen_prod, qDen_prod, qDen_prod, qDen_prod, qDen_prod]
    generalize ((a.2 : Int) + 1) = da
    generalize ((b.2 : Int) + 1) = db
    generalize ((c.2 : Int) + 1) = dc
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : a.1 * (b.1 * dc) * (da * db * (da * dc)) =
        a.1 * b.1 * (da * dc) * (da * (db * dc)) := by
      have hL : a.1 * (b.1 * dc) = (a.1 * b.1) * dc := (Int.mul_assoc a.1 b.1 dc).symm
      rw [hL, Int.mul_assoc (a.1 * b.1), Int.mul_assoc (a.1 * b.1)]
      congr 1
      calc dc * (da * db * (da * dc))
          = (da * dc) * (da * db * dc) := by
              rw [Int.mul_comm dc, Int.mul_assoc (da * db), Int.mul_comm (da * dc) dc,
                  ← Int.mul_assoc (da * db), Int.mul_comm (da * db * dc)]
        _ = (da * dc) * (da * (db * dc)) := by rw [Int.mul_assoc da db dc]
    have t2 : a.1 * (c.1 * db) * (da * db * (da * dc)) =
        a.1 * c.1 * (da * db) * (da * (db * dc)) := by
      have hL : a.1 * (c.1 * db) = (a.1 * c.1) * db := (Int.mul_assoc a.1 c.1 db).symm
      rw [hL, Int.mul_assoc (a.1 * c.1), Int.mul_assoc (a.1 * c.1)]
      congr 1
      calc db * (da * db * (da * dc))
          = (da * db) * (db * (da * dc)) := by rw [Int.mul_left_comm db]
        _ = (da * db) * (da * (db * dc)) := by rw [Int.mul_left_comm db da]
    rw [t1, t2])
  one_ne_zero := by
    intro h
    have hr := qRel_exact h
    dsimp [qRel] at hr
    omega
  mul_inv_cancel := fun x => @Quot.ind _ qRel (fun x => x ≠ qZero → qMul x (qInv x) = qOne) (fun a ha => by
    have ha0 : a.1 ≠ 0 := by
      intro h0
      apply ha
      apply qRel_sound
      dsimp [qRel]
      rw [h0]
      simp
    dsimp [qOne, qMul, qInv, qLift2]
    apply qRel_sound
    dsimp [qRel, qMulRaw, qInvRaw]
    by_cases hp : 0 < a.1
    · simp only [hp, ↓reduceIte]
      rw [qDen_prod]
      have ha1 : ((a.1.toNat - 1 : Nat) : Int) + 1 = a.1 := by omega
      rw [ha1]
      simp [Int.mul_comm]
    · have hn : a.1 < 0 := by omega
      simp only [hp, hn, ↓reduceIte]
      rw [qDen_prod]
      have ha1 : (((-a.1).toNat - 1 : Nat) : Int) + 1 = -a.1 := by omega
      rw [ha1, Int.mul_neg, Int.mul_neg, Int.mul_comm a.1]
      simp) x
  char_zero := by
    intro n hn
    have hcast : ∀ m : Nat, natCast qZero qOne qAdd m = Quot.mk qRel ((m : Int), 0) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
          dsimp [natCast]
          rw [ih]
          dsimp [qOne, qAdd, qLift2]
          apply qRel_sound
          dsimp [qRel, qAddRaw]
          omega
    rw [hcast n]
    intro h0
    have hr := qRel_exact h0
    dsimp [qRel] at hr
    omega

/-! ### Section 1: Finite Sums, Matrix Algebra, Dimension Bound & Skew-Symmetric Theorem -/

private theorem finSum_zero (K : FieldChar0) (n : Nat) :
    finSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp [finSum]
      rw [ih, K.zero_add]

private theorem finSum_congr (K : FieldChar0) {n : Nat} {f g : Fin n → K.Carrier}
    (h : ∀ i, f i = g i) : finSum K n f = finSum K n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem finSum_add (K : FieldChar0) {n : Nat} (f g : Fin n → K.Carrier) :
    finSum K n (fun i => K.add (f i) (g i)) = K.add (finSum K n f) (finSum K n g) := by
  induction n with
  | zero =>
      dsimp [finSum]
      rw [K.zero_add]
  | succ k ih =>
      dsimp [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rw [K.add_assoc, ← K.add_assoc (finSum K k (fun i => g i.castSucc)),
          K.add_comm (finSum K k (fun i => g i.castSucc)) (f (Fin.last k)),
          K.add_assoc (f (Fin.last k)), ← K.add_assoc]

private theorem finSum_mul_left (K : FieldChar0) {n : Nat} (c : K.Carrier) (f : Fin n → K.Carrier) :
    finSum K n (fun i => K.mul c (f i)) = K.mul c (finSum K n f) := by
  induction n with
  | zero =>
      dsimp [finSum]
      rw [f_mul_zero]
  | succ k ih =>
      dsimp [finSum]
      rw [ih (fun i => f i.castSucc), K.left_distrib]

private theorem finSum_mul_right (K : FieldChar0) {n : Nat} (f : Fin n → K.Carrier) (c : K.Carrier) :
    finSum K n (fun i => K.mul (f i) c) = K.mul (finSum K n f) c := by
  rw [finSum_congr K (fun i => K.mul_comm (f i) c), finSum_mul_left, K.mul_comm]

private theorem finSum_neg (K : FieldChar0) {n : Nat} (f : Fin n → K.Carrier) :
    finSum K n (fun i => K.neg (f i)) = K.neg (finSum K n f) := by
  induction n with
  | zero =>
      dsimp [finSum]
      exact (f_neg_zero K).symm
  | succ k ih =>
      dsimp [finSum]
      rw [ih (fun i => f i.castSucc), f_neg_add]

private theorem finSum_swap (K : FieldChar0) {m n : Nat} (f : Fin m → Fin n → K.Carrier) :
    finSum K m (fun i => finSum K n (fun j => f i j)) =
      finSum K n (fun j => finSum K m (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp [finSum]
      rw [finSum_zero]
  | succ k ih =>
      dsimp [finSum]
      rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_ite_eq (K : FieldChar0) {n : Nat} (j : Fin n) (f : Fin n → K.Carrier) :
    finSum K n (fun i => if i = j then f i else K.zero) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      dsimp [finSum]
      refine Fin.lastCases ?_ ?_ j
      · have hzero : finSum K k (fun i => if i.castSucc = Fin.last k then f i.castSucc else K.zero) =
            K.zero := by
          rw [finSum_congr K (g := fun _ => K.zero) (fun i => by
            have hne : i.castSucc ≠ Fin.last k := fun h => by have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
            simp [hne])]
          exact finSum_zero K k
        rw [hzero, K.zero_add]
        simp
      · intro j'
        have hlast : (if Fin.last k = j'.castSucc then f (Fin.last k) else K.zero) = K.zero := by
          have hne : Fin.last k ≠ j'.castSucc := fun h => by have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
          simp [hne]
        rw [hlast, f_add_zero]
        have hsub := ih j' (fun i => f i.castSucc)
        rw [← hsub]
        apply finSum_congr K
        intro i
        by_cases h : i = j'
        · subst h; simp
        · have h' : i.castSucc ≠ j'.castSucc := fun e => h (Fin.castSucc_inj.mp e)
          simp [h, h']

private theorem finSum_ite_eq_symm (K : FieldChar0) {n : Nat} (j : Fin n) (f : Fin n → K.Carrier) :
    finSum K n (fun i => if j = i then f i else K.zero) = f j := by
  rw [finSum_congr K (g := fun i => if i = j then f i else K.zero) (fun i => by by_cases h : j = i <;> simp [h, eq_comm])]
  exact finSum_ite_eq K j f

private theorem finSum_split_succ (K : FieldChar0) {n : Nat} (f : Fin (n + 1) → K.Carrier) :
    finSum K (n + 1) f = K.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum K n (fun i => f i.succ)) := by
  induction n with
  | zero =>
      dsimp [finSum]
      rw [K.zero_add, f_add_zero]
  | succ k ih =>
      dsimp [finSum]
      have h1 := ih (fun i => f i.castSucc)
      dsimp [finSum] at h1
      rw [h1, K.add_assoc]

private theorem finSum_update_add (K : FieldChar0) {n : Nat} (f : Fin n → K.Carrier)
    (k : Fin n) (val : K.Carrier) :
    finSum K n (fun i => if i = k then val else f i) =
      K.add (finSum K n f) (K.add val (K.neg (f k))) := by
  have hdiff : ∀ i : Fin n,
      (if i = k then val else f i) =
        K.add (f i) (if i = k then K.add val (K.neg (f k)) else K.zero) := by
    intro i
    by_cases h : i = k
    · subst h
      simp only [↓reduceIte]
      rw [K.add_comm (f i), K.add_assoc, K.add_left_neg, f_add_zero]
    · simp [h, f_add_zero]
  rw [finSum_congr K hdiff, finSum_add, finSum_ite_eq]

private theorem finSum_swap_two (K : FieldChar0) {n : Nat} (a b : Fin n) (f : Fin n → K.Carrier) :
    finSum K n (fun i => f (if i = a then b else if i = b then a else i)) = finSum K n f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_congr K
    intro i
    by_cases h : i = a <;> simp [h]
  · let g : Fin n → K.Carrier := fun i => if i = a then f b else f i
    have hstep1 : finSum K n (fun i => f (if i = a then b else if i = b then a else i)) =
        finSum K n (fun i => if i = b then f a else g i) := by
      apply finSum_congr K
      intro i
      by_cases hib : i = b
      · subst hib
        have hia : i ≠ a := Ne.symm hab
        simp [hia]
      · dsimp [g]
        by_cases hia : i = a <;> simp [hia, hib, hab]
    rw [hstep1, finSum_update_add K g b (f a)]
    have hgb : g b = f b := by dsimp [g]; simp [Ne.symm hab]
    have hg : finSum K n g = K.add (finSum K n f) (K.add (f b) (K.neg (f a))) :=
      finSum_update_add K f a (f b)
    rw [hgb, hg, K.add_assoc]
    have hcancel : K.add (K.add (f b) (K.neg (f a))) (K.add (f a) (K.neg (f b))) = K.zero := by
      rw [K.add_assoc, ← K.add_assoc (K.neg (f a)), K.add_left_neg, K.zero_add, f_add_right_neg]
    rw [hcancel, f_add_zero]

private theorem matMul_assoc (K : FieldChar0) {m k l n : Nat}
    (A : Fin m → Fin k → K.Carrier) (B : Fin k → Fin l → K.Carrier)
    (C : Fin l → Fin n → K.Carrier) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext i j
  dsimp [matMul]
  calc finSum K l (fun r => K.mul (finSum K k (fun s => K.mul (A i s) (B s r))) (C r j))
      = finSum K l (fun r => finSum K k (fun s => K.mul (K.mul (A i s) (B s r)) (C r j))) :=
          finSum_congr K (fun r => (finSum_mul_right K _ _).symm)
    _ = finSum K k (fun s => finSum K l (fun r => K.mul (K.mul (A i s) (B s r)) (C r j))) :=
          finSum_swap K _
    _ = finSum K k (fun s => finSum K l (fun r => K.mul (A i s) (K.mul (B s r) (C r j)))) :=
          finSum_congr K (fun s => finSum_congr K (fun r => K.mul_assoc _ _ _))
    _ = finSum K k (fun s => K.mul (A i s) (finSum K l (fun r => K.mul (B s r) (C r j)))) :=
          finSum_congr K (fun s => finSum_mul_left K _ _)

private theorem matVec_matMul (K : FieldChar0) {m k n : Nat}
    (A : Fin m → Fin k → K.Carrier) (B : Fin k → Fin n → K.Carrier) (v : Fin n → K.Carrier) :
    matVec K (matMul K A B) v = matVec K A (matVec K B v) := by
  funext i
  dsimp [matVec, matMul]
  calc finSum K n (fun j => K.mul (finSum K k (fun r => K.mul (A i r) (B r j))) (v j))
      = finSum K n (fun j => finSum K k (fun r => K.mul (K.mul (A i r) (B r j)) (v j))) :=
          finSum_congr K (fun j => (finSum_mul_right K _ _).symm)
    _ = finSum K k (fun r => finSum K n (fun j => K.mul (K.mul (A i r) (B r j)) (v j))) :=
          finSum_swap K _
    _ = finSum K k (fun r => finSum K n (fun j => K.mul (A i r) (K.mul (B r j) (v j)))) :=
          finSum_congr K (fun r => finSum_congr K (fun j => K.mul_assoc _ _ _))
    _ = finSum K k (fun r => K.mul (A i r) (finSum K n (fun j => K.mul (B r j) (v j)))) :=
          finSum_congr K (fun r => finSum_mul_left K _ _)

private theorem matVec_matId (K : FieldChar0) {n : Nat} (v : Fin n → K.Carrier) :
    matVec K (matId K n) v = v := by
  funext i
  dsimp [matVec, matId]
  have h : ∀ j : Fin n, K.mul (if i = j then K.one else K.zero) (v j) =
      if i = j then v j else K.zero := by
    intro j
    by_cases hij : i = j
    · simp [hij, K.one_mul]
    · simp [hij, f_zero_mul]
  rw [finSum_congr K h, finSum_ite_eq_symm]

private theorem matVec_vZero (K : FieldChar0) {m n : Nat} (A : Fin m → Fin n → K.Carrier) :
    matVec K A (vZero K n) = vZero K m := by
  funext i
  dsimp [matVec, vZero]
  rw [finSum_congr K (fun j => f_mul_zero K (A i j)), finSum_zero]

private theorem isInjective_of_left_inv (K : FieldChar0) {m n : Nat}
    {A : Fin m → Fin n → K.Carrier} {B : Fin n → Fin m → K.Carrier}
    (hBA : matMul K B A = matId K n) : IsInjectiveMat K A := by
  intro v hv
  have h1 : matVec K (matMul K B A) v = vZero K n := by
    rw [matVec_matMul, hv, matVec_vZero]
  rw [hBA, matVec_matId] at h1
  exact h1

private theorem isInjective_of_invertible (K : FieldChar0) {m n : Nat}
    {A : Fin m → Fin n → K.Carrier} (h : IsInvertible K A) : IsInjectiveMat K A := by
  rcases h with ⟨B, _, hBA⟩
  exact isInjective_of_left_inv K hBA

private theorem isInjective_of_comp (K : FieldChar0) {m k n : Nat}
    {C : Fin m → Fin k → K.Carrier} {A : Fin k → Fin n → K.Carrier}
    (hCA : IsInjectiveMat K (matMul K C A)) : IsInjectiveMat K A := by
  intro v hv
  apply hCA v
  rw [matVec_matMul, hv, matVec_vZero]

private theorem isInvertible_id (K : FieldChar0) (n : Nat) : IsInvertible K (matId K n) := by
  refine ⟨matId K n, ?_, ?_⟩ <;>
  · funext i j
    dsimp [matMul, matId]
    rw [finSum_congr K (g := fun r => if i = r then (if r = j then K.one else K.zero) else K.zero) (fun r => by by_cases h : i = r <;> simp [h, K.one_mul, f_zero_mul])]
    exact finSum_ite_eq_symm K i (fun r => if r = j then K.one else K.zero)

private theorem stdBasis_eq_of_val (K : FieldChar0) {n : Nat} (i j : Fin n) :
    stdBasis K i j = if i.val = j.val then K.one else K.zero := by
  dsimp [stdBasis]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl]
  · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    rw [if_neg h, if_neg hv]

private theorem matId_eq_of_val (K : FieldChar0) {n : Nat} (i j : Fin n) :
    matId K n i j = if i.val = j.val then K.one else K.zero := by
  dsimp [matId]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl]
  · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    rw [if_neg h, if_neg hv]

private theorem matVec_zero (K : FieldChar0) {m n : Nat} (M : Fin m → Fin n → K.Carrier) (i : Fin m) :
    matVec K M (fun _ => K.zero) i = K.zero := by
  dsimp [matVec]
  rw [finSum_congr K (g := fun _ => K.zero) (fun j => f_mul_zero K (M i j)), finSum_zero]

private theorem fin1_eq_zero {n : Nat} (hn : n = 1) (idx : Fin n) :
    idx = ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  subst hn; exact Fin.ext (by omega)

private theorem isInvertible_oneByOne (K : FieldChar0) (c : K.Carrier) (hc : c ≠ K.zero)
    (A : Fin 1 → Fin 1 → K.Carrier) (hA : ∀ i j, A i j = c) : IsInvertible K A := by
  refine ⟨fun _ _ => K.inv c, ?_, ?_⟩
  · funext i j
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; subst hj
    dsimp [matMul, matId, finSum]
    rw [hA, K.zero_add, K.mul_inv_cancel c hc]
  · funext i j
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; subst hj
    dsimp [matMul, matId, finSum]
    rw [hA, K.zero_add, f_inv_mul_cancel K hc]

private theorem isInvertible_zero (K : FieldChar0) (A : Fin 0 → Fin 0 → K.Carrier) :
    IsInvertible K A :=
  ⟨fun i => Fin.elim0 i, funext (fun i => Fin.elim0 i), funext (fun i => Fin.elim0 i)⟩

private theorem isInvertible_mul (K : FieldChar0) {m k n : Nat}
    {A : Fin m → Fin k → K.Carrier} {B : Fin k → Fin n → K.Carrier}
    (hA : IsInvertible K A) (hB : IsInvertible K B) : IsInvertible K (matMul K A B) := by
  rcases hA with ⟨A', hAA', hA'A⟩
  rcases hB with ⟨B', hBB', hB'B⟩
  have hId : ∀ {p q : Nat} (M : Fin p → Fin q → K.Carrier), matMul K (matId K p) M = M := by
    intro p q M
    funext i j
    dsimp [matMul, matId]
    rw [finSum_congr K (g := fun r => if i = r then M r j else K.zero) (fun r => by by_cases h : i = r <;> simp [h, K.one_mul, f_zero_mul])]
    exact finSum_ite_eq_symm K i (fun r => M r j)
  refine ⟨matMul K B' A', ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc K B B' A', hBB', hId, hAA']
  · rw [matMul_assoc, ← matMul_assoc K A' A B, hA'A, hId, hB'B]

/-- Constructive finite search for a nonzero coordinate in `Fin n → K.Carrier` (zero choice). -/
private theorem findNonzero (K : FieldChar0) :
    ∀ (n : Nat) (f : Fin n → K.Carrier),
      (∃ k : Fin n, f k ≠ K.zero) ∨ (∀ k : Fin n, f k = K.zero)
  | 0, _ => Or.inr (fun k => Fin.elim0 k)
  | n + 1, f => by
      let : DecidableEq K.Carrier := K.decEq
      by_cases hlast : f (Fin.last n) = K.zero
      · rcases findNonzero K n (fun i => f i.castSucc) with ⟨k, hk⟩ | hall
        · exact Or.inl ⟨k.castSucc, hk⟩
        · refine Or.inr (fun i => Fin.lastCases hlast hall i)
      · exact Or.inl ⟨Fin.last n, hlast⟩

/-- Constructive Dimension Inequality: any injective linear map `K^n → K^m` satisfies `n ≤ m`. -/
private theorem dim_le_of_injective (K : FieldChar0) :
    ∀ (m n : Nat) (A : Fin m → Fin n → K.Carrier), IsInjectiveMat K A → n ≤ m
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, n + 1, A, hA => by
      have h0 : matVec K A (stdBasis K (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) = vZero K 0 := by
        funext i
        exact Fin.elim0 i
      have hv := hA _ h0
      have h00 := congrFun hv ⟨0, Nat.zero_lt_succ n⟩
      simp only [stdBasis, vZero, ↓reduceIte] at h00
      exact False.elim (K.one_ne_zero h00)
  | m + 1, 0, _, _ => Nat.zero_le (m + 1)
  | m + 1, n + 1, A, hA => by
      let r : Fin (n + 1) → K.Carrier := A (Fin.last m)
      rcases findNonzero K (n + 1) r with ⟨k, hk⟩ | hall
      · let σ : Fin (n + 1) → Fin (n + 1) :=
          fun j => if j = k then Fin.last n else if j = Fin.last n then k else j
        have hσ_inv : ∀ j, σ (σ j) = j := by
          intro j
          dsimp [σ]
          by_cases h1 : j = k
          · subst h1
            by_cases hkn : j = Fin.last n <;> simp [hkn]
          · by_cases h2 : j = Fin.last n
            · subst h2; simp [h1]
            · simp [h1, h2]
        let A1 : Fin (m + 1) → Fin (n + 1) → K.Carrier := fun i j => A i (σ j)
        have hA1_inj : IsInjectiveMat K A1 := by
          intro v hv
          have hAv : matVec K A (fun j => v (σ j)) = vZero K (m + 1) := by
            funext i
            dsimp [matVec]
            have hsw := finSum_swap_two K k (Fin.last n) (fun j => K.mul (A i j) (v (σ j)))
            rw [← hsw]
            have hcongr : finSum K (n + 1) (fun j => K.mul (A i (σ j)) (v (σ (σ j)))) =
                matVec K A1 v i := by
              dsimp [matVec, A1]
              exact finSum_congr K (fun j => by rw [hσ_inv j])
            rw [hcongr, hv]
          have h0 := hA _ hAv
          funext j
          have hj := congrFun h0 (σ j)
          rw [hσ_inv j] at hj
          exact hj
        let piv := A1 (Fin.last m) (Fin.last n)
        have hpiv : piv ≠ K.zero := by
          dsimp [piv, A1, σ]
          by_cases hkn : k = Fin.last n
          · subst hkn; simp only [↓reduceIte]; exact hk
          · simp only [Ne.symm hkn, ↓reduceIte]; exact hk
        let lift : (Fin n → K.Carrier) → Fin (n + 1) → K.Carrier :=
          fun w j => Fin.lastCases
            (K.neg (K.mul (K.inv piv) (finSum K n (fun t => K.mul (A1 (Fin.last m) t.castSucc) (w t)))))
            w j
        let B : Fin m → Fin n → K.Carrier := fun i t =>
          K.add (A1 i.castSucc t.castSucc)
            (K.neg (K.mul (A1 i.castSucc (Fin.last n)) (K.mul (K.inv piv) (A1 (Fin.last m) t.castSucc))))
        have hB_vec : ∀ w i, matVec K B w i = matVec K A1 (lift w) i.castSucc := by
          intro w i
          dsimp [matVec, B, lift, finSum]
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [finSum_congr K (fun t => f_right_distrib K _ _ _), finSum_add]
          apply congrArg (K.add _)
          rw [finSum_congr K (fun t => by
            rw [f_neg_mul, K.mul_assoc (A1 i.castSucc (Fin.last n)), K.mul_assoc (K.inv piv)])]
          rw [finSum_neg, finSum_mul_left, finSum_mul_left, f_mul_neg]
        have hB_inj : IsInjectiveMat K B := by
          intro w hw
          have hlift : matVec K A1 (lift w) = vZero K (m + 1) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · dsimp [matVec, lift, finSum, vZero]
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              rw [f_mul_neg, ← K.mul_assoc, K.mul_inv_cancel piv hpiv, K.one_mul, f_add_right_neg]
            · intro i'
              rw [← hB_vec w i', hw]
              rfl
          have hv0 := hA1_inj (lift w) hlift
          funext t
          have ht := congrFun hv0 t.castSucc
          dsimp [lift] at ht
          simp only [Fin.lastCases_castSucc] at ht
          exact ht
        have hle := dim_le_of_injective K m n B hB_inj
        omega
      · let A' : Fin m → Fin (n + 1) → K.Carrier := fun i j => A i.castSucc j
        have hA'_inj : IsInjectiveMat K A' := by
          intro v hv
          apply hA v
          funext i
          refine Fin.lastCases ?_ ?_ i
          · dsimp [matVec, vZero]
            rw [finSum_congr K (fun j => by
              change K.mul (r j) (v j) = K.zero
              rw [hall j, f_zero_mul]), finSum_zero]
          · intro i'
            exact congrFun hv i'
        have hle := dim_le_of_injective K m (n + 1) A' hA'_inj
        omega

/-- Constructive Skew-Symmetric Injective Matrix Theorem (via Schur complement reduction). -/
private theorem skew_injective_even_aux (K : FieldChar0) :
    ∀ (bound : Nat) (n : Nat), n ≤ bound →
      ∀ (S : Fin n → Fin n → K.Carrier),
        (∀ i j, S j i = K.neg (S i j)) → IsInjectiveMat K S → n % 2 = 0
  | _, 0, _, _, _, _ => rfl
  | _, 1, _, S, hskew, hinj => by
      have h00 : S ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = K.zero :=
        f_eq_zero_of_eq_neg K (hskew _ _)
      have hvec : matVec K S (stdBasis K (⟨0, Nat.zero_lt_one⟩ : Fin 1)) = vZero K 1 := by
        funext i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi
        dsimp [matVec, finSum, vZero]
        rw [K.zero_add]
        change K.mul (S ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) _ = K.zero
        rw [h00, f_zero_mul]
      have h1 := congrFun (hinj _ hvec) ⟨0, Nat.zero_lt_one⟩
      simp only [stdBasis, vZero, ↓reduceIte] at h1
      exact False.elim (K.one_ne_zero h1)
  | 0, n + 2, hle, _, _, _ => by omega
  | bound + 1, n + 2, hle, S, hskew, hinj => by
      let i0 : Fin (n + 2) := ⟨0, by omega⟩
      let i1 : Fin (n + 2) := ⟨1, by omega⟩
      rcases findNonzero K (n + 2) (fun j => S i0 j) with ⟨k, hk⟩ | hall
      · have hk0 : k ≠ i0 := by
          intro hki
          subst hki
          exact hk (f_eq_zero_of_eq_neg K (hskew i0 i0))
        let σ : Fin (n + 2) → Fin (n + 2) :=
          fun j => if j = i1 then k else if j = k then i1 else j
        have hσ_inv : ∀ j, σ (σ j) = j := by
          intro j
          dsimp [σ]
          by_cases h1 : j = i1
          · subst h1
            by_cases hk1 : i1 = k <;> simp [hk1]
          · by_cases h2 : j = k
            · subst h2; simp [h1]
            · simp [h1, h2]
        have hσ0 : σ i0 = i0 := by
          dsimp [σ]
          have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
          simp [h01, Ne.symm hk0]
        have hσ1 : σ i1 = k := if_pos rfl
        let S1 : Fin (n + 2) → Fin (n + 2) → K.Carrier := fun i j => S (σ i) (σ j)
        have hS1_skew : ∀ i j, S1 j i = K.neg (S1 i j) := fun i j => hskew (σ i) (σ j)
        have hS1_inj : IsInjectiveMat K S1 := by
          intro v hv
          have hSv : matVec K S (fun j => v (σ j)) = vZero K (n + 2) := by
            funext i
            dsimp [matVec]
            have hsw := finSum_swap_two K i1 k (fun j => K.mul (S i j) (v (σ j)))
            rw [← hsw]
            have hcongr : finSum K (n + 2) (fun j => K.mul (S i (σ j)) (v (σ (σ j)))) =
                matVec K S1 v (σ i) := by
              dsimp [matVec, S1]
              rw [hσ_inv i]
              exact finSum_congr K (fun j => by rw [hσ_inv j])
            change finSum K (n + 2) (fun j => K.mul (S i (σ j)) (v (σ (σ j)))) = K.zero
            rw [hcongr, hv]
            rfl
          have h0 := hinj _ hSv
          funext j
          have hj := congrFun h0 (σ j)
          rw [hσ_inv j] at hj
          exact hj
        let a := S1 i0 i1
        have ha : a ≠ K.zero := by dsimp [a, S1]; rw [hσ0, hσ1]; exact hk
        have hS1_00 : S1 i0 i0 = K.zero := f_eq_zero_of_eq_neg K (hS1_skew i0 i0)
        have hS1_11 : S1 i1 i1 = K.zero := f_eq_zero_of_eq_neg K (hS1_skew i1 i1)
        have hS1_10 : S1 i1 i0 = K.neg a := hS1_skew i0 i1
        let S' : Fin n → Fin n → K.Carrier := fun i j =>
          K.add (S1 i.succ.succ j.succ.succ)
            (K.mul (K.inv a)
              (K.add (K.mul (S1 i.succ.succ i0) (S1 i1 j.succ.succ))
                     (K.neg (K.mul (S1 i.succ.succ i1) (S1 i0 j.succ.succ)))))
        have hS'_skew : ∀ i j, S' j i = K.neg (S' i j) := by
          intro i j
          dsimp [S']
          rw [hS1_skew i.succ.succ j.succ.succ,
              hS1_skew i0 j.succ.succ, hS1_skew i.succ.succ i1,
              hS1_skew i1 j.succ.succ, hS1_skew i.succ.succ i0]
          rw [f_neg_mul, f_mul_neg, f_neg_neg, f_neg_mul, f_mul_neg, f_neg_neg]
          rw [K.mul_comm (S1 i0 j.succ.succ) (S1 i.succ.succ i1),
              K.mul_comm (S1 i1 j.succ.succ) (S1 i.succ.succ i0)]
          rw [f_neg_add (K := K) (S1 i.succ.succ j.succ.succ)]
          congr 1
          rw [← f_mul_neg (K := K) (K.inv a)]
          congr 1
          rw [f_neg_add, f_neg_neg, K.add_comm]
        have hS'_inj : IsInjectiveMat K S' := by
          intro w hw
          let v0 := K.mul (K.inv a) (finSum K n (fun j => K.mul (S1 i1 j.succ.succ) (w j)))
          let v1 := K.neg (K.mul (K.inv a) (finSum K n (fun j => K.mul (S1 i0 j.succ.succ) (w j))))
          let v : Fin (n + 2) → K.Carrier := fun idx =>
            Fin.cases v0 (fun idx1 => Fin.cases v1 w idx1) idx
          have hv_ss : ∀ j : Fin n, v j.succ.succ = w j := fun _ => rfl
          have hsplit : ∀ r : Fin (n + 2),
              matVec K S1 v r =
                K.add (K.mul (S1 r i0) v0)
                  (K.add (K.mul (S1 r i1) v1)
                    (finSum K n (fun j => K.mul (S1 r j.succ.succ) (w j)))) := by
            intro r
            dsimp [matVec]
            rw [finSum_split_succ, finSum_split_succ]
            rfl
          have hS1v : matVec K S1 v = vZero K (n + 2) := by
            funext r
            rw [hsplit r]
            refine Fin.cases ?_ (fun r1 => Fin.cases ?_ ?_ r1) r
            · change K.add (K.mul (S1 i0 i0) v0)
                (K.add (K.mul (S1 i0 i1) v1)
                  (finSum K n (fun j => K.mul (S1 i0 j.succ.succ) (w j)))) = K.zero
              rw [hS1_00, f_zero_mul, K.zero_add]
              dsimp [v1, a]
              rw [f_mul_neg, ← K.mul_assoc, K.mul_inv_cancel a ha, K.one_mul, K.add_left_neg]
            · change K.add (K.mul (S1 i1 i0) v0)
                (K.add (K.mul (S1 i1 i1) v1)
                  (finSum K n (fun j => K.mul (S1 i1 j.succ.succ) (w j)))) = K.zero
              rw [hS1_11, f_zero_mul, K.zero_add, hS1_10]
              dsimp [v0]
              rw [f_neg_mul, ← K.mul_assoc, K.mul_inv_cancel a ha, K.one_mul, K.add_left_neg]
            · intro r'
              have hrow : matVec K S' w r' = K.zero := congrFun hw r'
              change _ = K.zero
              rw [← hrow]
              have hS'_exp : matVec K S' w r' =
                  K.add (finSum K n (fun j => K.mul (S1 r'.succ.succ j.succ.succ) (w j)))
                    (K.add
                      (finSum K n (fun j => K.mul (K.mul (K.inv a) (K.mul (S1 r'.succ.succ i0) (S1 i1 j.succ.succ))) (w j)))
                      (finSum K n (fun j => K.neg (K.mul (K.mul (K.inv a) (K.mul (S1 r'.succ.succ i1) (S1 i0 j.succ.succ))) (w j))))) := by
                dsimp [matVec, S']
                rw [finSum_congr K (fun j => by
                  rw [f_right_distrib, K.left_distrib, f_right_distrib, f_mul_neg, f_neg_mul])]
                rw [finSum_add, finSum_add]
              rw [hS'_exp]
              dsimp [v0, v1]
              have hterm0 : K.mul (S1 r'.succ.succ i0)
                  (K.mul (K.inv a) (finSum K n (fun j => K.mul (S1 i1 j.succ.succ) (w j)))) =
                  finSum K n (fun j => K.mul (K.mul (K.inv a) (K.mul (S1 r'.succ.succ i0) (S1 i1 j.succ.succ))) (w j)) := by
                rw [← finSum_mul_left, ← finSum_mul_left]
                apply finSum_congr K
                intro j
                rw [f_mul_left_comm K (S1 r'.succ.succ i0) (K.inv a), K.mul_assoc, K.mul_assoc]
              have hterm1 : K.mul (S1 r'.succ.succ i1)
                  (K.neg (K.mul (K.inv a) (finSum K n (fun j => K.mul (S1 i0 j.succ.succ) (w j))))) =
                  finSum K n (fun j => K.neg (K.mul (K.mul (K.inv a) (K.mul (S1 r'.succ.succ i1) (S1 i0 j.succ.succ))) (w j))) := by
                rw [f_mul_neg, ← finSum_mul_left, ← finSum_mul_left, ← finSum_neg]
                apply finSum_congr K
                intro j
                congr 1
                rw [f_mul_left_comm K (S1 r'.succ.succ i1) (K.inv a), K.mul_assoc, K.mul_assoc]
              rw [hterm0, hterm1, K.add_comm (finSum K n (fun j => K.mul (S1 r'.succ.succ j.succ.succ) (w j))),
                  ← K.add_assoc]
          have hv0 := hS1_inj v hS1v
          funext j
          have hj := congrFun hv0 j.succ.succ
          rw [hv_ss j] at hj
          exact hj
        have heven : n % 2 = 0 := skew_injective_even_aux K bound n (by omega) S' hS'_skew hS'_inj
        omega
      · have hvec : matVec K S (stdBasis K i0) = vZero K (n + 2) := by
          funext i
          dsimp [matVec, stdBasis, vZero]
          rw [finSum_congr K (g := fun j => if i0 = j then S i j else K.zero) (fun j => by
            by_cases h : i0 = j
            · subst h; simp [f_mul_one]
            · simp [h, f_mul_zero])]
          rw [finSum_ite_eq_symm]
          rw [hskew i0 i, hall i, f_neg_zero]
        have h1 := congrFun (hinj _ hvec) i0
        simp only [stdBasis, vZero, ↓reduceIte] at h1
        exact False.elim (K.one_ne_zero h1)

private theorem part1_skew_even (K : FieldChar0) (n : Nat) (S : Fin n → Fin n → K.Carrier)
    (hskew : ∀ i j, S j i = K.neg (S i j)) (hinj : IsInjectiveMat K S) : n % 2 = 0 :=
  skew_injective_even_aux K n n (Nat.le_refl n) S hskew hinj

/-! ### Section 2: Universal Weil Cohomology Criteria (Part 1) -/

private theorem castVec_rfl {K : FieldChar0} {n : Nat} (h : n = n) (v : Fin n → K.Carrier) :
    castVec h v = v := rfl

private theorem part1_odd_sq_zero (K : FieldChar0) (dim : Nat → Nat)
    (A : GradedCommAlg K dim) (i : Nat) (hodd : i % 2 = 1) (x : Fin (dim i) → K.Carrier) :
    A.mul i i x x = vZero K (dim (i + i)) := by
  have hcomm := A.mul_graded_comm i i x x
  rw [castVec_rfl] at hcomm
  have hodd2 : (i * i) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have hsign : signK K (i * i) = K.neg K.one := by
    dsimp [signK]
    rw [hodd2]
    rfl
  rw [hsign] at hcomm
  funext r
  have hr := congrFun hcomm r
  dsimp [vSmul, vZero] at hr ⊢
  rw [f_neg_mul, K.one_mul] at hr
  exact f_eq_zero_of_eq_neg K hr

private theorem alg_mul_finSum_left (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    (i j : Nat) (y : Fin (dim j) → K.Carrier) :
    ∀ (m : Nat) (f : Fin m → Fin (dim i) → K.Carrier) (r : Fin (dim (i + j))),
      A.mul i j (fun a => finSum K m (fun s => f s a)) y r =
        finSum K m (fun s => A.mul i j (f s) y r)
  | 0, _, r => by
      have hz : (fun _ : Fin (dim i) => K.zero) = vSmul K K.zero (vZero K (dim i)) := by
        funext _; dsimp [vSmul, vZero]; rw [f_mul_zero]
      dsimp [finSum]
      rw [hz, A.mul_smul_left]
      dsimp [vSmul]
      exact f_zero_mul K _
  | m + 1, f, r => by
      dsimp [finSum]
      have hadd : (fun a => K.add (finSum K m (fun s => f s.castSucc a)) (f (Fin.last m) a)) =
          vAdd K (fun a => finSum K m (fun s => f s.castSucc a)) (f (Fin.last m)) := rfl
      rw [hadd, A.mul_add_left]
      dsimp [vAdd]
      rw [alg_mul_finSum_left K A i j y m (fun s => f s.castSucc) r]

private theorem alg_mul_finSum_right (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    (i j : Nat) (x : Fin (dim i) → K.Carrier) :
    ∀ (m : Nat) (f : Fin m → Fin (dim j) → K.Carrier) (r : Fin (dim (i + j))),
      A.mul i j x (fun a => finSum K m (fun s => f s a)) r =
        finSum K m (fun s => A.mul i j x (f s) r)
  | 0, _, r => by
      have hz : (fun _ : Fin (dim j) => K.zero) = vSmul K K.zero (vZero K (dim j)) := by
        funext _; dsimp [vSmul, vZero]; rw [f_mul_zero]
      dsimp [finSum]
      rw [hz, A.mul_smul_right]
      dsimp [vSmul]
      exact f_zero_mul K _
  | m + 1, f, r => by
      dsimp [finSum]
      have hadd : (fun a => K.add (finSum K m (fun s => f s.castSucc a)) (f (Fin.last m) a)) =
          vAdd K (fun a => finSum K m (fun s => f s.castSucc a)) (f (Fin.last m)) := rfl
      rw [hadd, A.mul_add_right]
      dsimp [vAdd]
      rw [alg_mul_finSum_right K A i j x m (fun s => f s.castSucc) r]

private theorem vec_expand (K : FieldChar0) {n : Nat} (v : Fin n → K.Carrier) :
    v = fun a => finSum K n (fun c => vSmul K (v c) (stdBasis K c) a) := by
  funext a
  dsimp [vSmul, stdBasis]
  rw [finSum_congr K (g := fun c => if c = a then v c else K.zero) (fun c => by
    by_cases h : c = a
    · subst h; simp [f_mul_one]
    · simp [h, f_mul_zero])]
  exact (finSum_ite_eq K a v).symm

private theorem alg_mul_basis_right (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    (i j : Nat) (x : Fin (dim i) → K.Carrier) (y : Fin (dim j) → K.Carrier) (r : Fin (dim (i + j))) :
    A.mul i j x y r =
      finSum K (dim j) (fun c => K.mul (A.mul i j x (stdBasis K c) r) (y c)) := by
  have hy := vec_expand K y
  conv => lhs; arg 5; rw [hy]
  rw [alg_mul_finSum_right K A i j x (dim j) (fun c => vSmul K (y c) (stdBasis K c)) r]
  apply finSum_congr K
  intro c
  rw [A.mul_smul_right]
  dsimp [vSmul]
  exact K.mul_comm _ _

private theorem alg_mul_basis_left (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    (i j : Nat) (x : Fin (dim i) → K.Carrier) (y : Fin (dim j) → K.Carrier) (r : Fin (dim (i + j))) :
    A.mul i j x y r =
      finSum K (dim i) (fun c => K.mul (A.mul i j (stdBasis K c) y r) (x c)) := by
  have hx := vec_expand K x
  conv => lhs; arg 4; rw [hx]
  rw [alg_mul_finSum_left K A i j y (dim i) (fun c => vSmul K (x c) (stdBasis K c)) r]
  apply finSum_congr K
  intro c
  rw [A.mul_smul_left]
  dsimp [vSmul]
  exact K.mul_comm _ _

private theorem alg_mul_cast_right (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    {i j₁ j₂ : Nat} (hj : j₁ = j₂) (x : Fin (dim i) → K.Carrier)
    (y : Fin (dim j₁) → K.Carrier) :
    A.mul i j₂ x (castVec (congrArg dim hj) y) =
      castVec (congrArg dim (congrArg (i + ·) hj)) (A.mul i j₁ x y) := by
  subst hj
  rfl

private theorem powL_succ_comm (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    (L : Fin (dim 2) → K.Carrier) (k : Nat) :
    castVec (congrArg dim (by omega : 2 + 2 * k = 2 * (k + 1))) (A.mul 2 (2 * k) L (powL K A L k)) =
      powL K A L (k + 1) := by
  dsimp [powL]
  have hcomm := A.mul_graded_comm 2 (2 * k) L (powL K A L k)
  have heven : (2 * (2 * k)) % 2 = 0 := by omega
  have hsign : signK K (2 * (2 * k)) = K.one := by dsimp [signK]; rw [heven]; rfl
  rw [hsign] at hcomm
  have hsmul : vSmul K K.one (A.mul (2 * k) 2 (powL K A L k) L) =
      A.mul (2 * k) 2 (powL K A L k) L := by
    funext r; dsimp [vSmul]; exact K.one_mul _
  rw [hsmul] at hcomm
  exact hcomm

private theorem part1_weil_criteria (K : FieldChar0) (d : Nat) (dim : Nat → Nat)
    (A : GradedCommAlg K dim) (hPD : PoincareDuality K A d) (hHL : HardLefschetz K A d) :
    (∀ i, i ≤ 2 * d → dim i = dim (2 * d - i)) ∧
    (∀ i, i + 1 ≤ d → dim i ≤ dim (i + 2)) ∧
    (∀ i, i % 2 = 1 → dim i % 2 = 0) := by
  rcases hPD with ⟨_, htop, hgt, hpd⟩
  rcases hHL with ⟨L, hlef⟩
  -- 1. Betti symmetry
  have hsym : ∀ i, i ≤ 2 * d → dim i = dim (2 * d - i) := by
    intro i hi
    rcases hpd i hi with ⟨B, hAB, hBA⟩
    have hle1 : dim (2 * d - i) ≤ dim i :=
      dim_le_of_injective K (dim i) (dim (2 * d - i)) _ (isInjective_of_left_inv K hBA)
    have hle2 : dim i ≤ dim (2 * d - i) :=
      dim_le_of_injective K (dim (2 * d - i)) (dim i) B (isInjective_of_left_inv K hAB)
    omega
  -- 2. Betti unimodality
  have huni : ∀ i, i + 1 ≤ d → dim i ≤ dim (i + 2) := by
    intro i hi
    let k := d - i - 1
    have hk : d - i = k + 1 := by omega
    let mulL : Fin (dim (i + 2)) → Fin (dim i) → K.Carrier :=
      fun s c => A.mul i 2 (stdBasis K c) L s
    let mulRem : Fin (dim (2 * d - i)) → Fin (dim (i + 2)) → K.Carrier :=
      fun r s =>
        castVec (congrArg dim (by omega : (i + 2) + 2 * k = 2 * d - i))
          (A.mul (i + 2) (2 * k) (stdBasis K s) (powL K A L k)) r
    have hfactor : matMul K mulRem mulL = lefschetzMatrix K A d L i (by omega) := by
      funext r c
      dsimp [matMul, mulRem, mulL, lefschetzMatrix, castVec]
      have h1 := (alg_mul_basis_left K A (i + 2) (2 * k)
        (A.mul i 2 (stdBasis K c) L) (powL K A L k)
        (r.cast (congrArg dim (by omega : (i + 2) + 2 * k = 2 * d - i)).symm)).symm
      rw [h1]
      have hassoc := congrFun (A.mul_assoc i 2 (2 * k) (stdBasis K c) L (powL K A L k))
        (r.cast (congrArg dim (by omega : i + (2 + 2 * k) = 2 * d - i)).symm)
      dsimp [castVec] at hassoc
      rw [hassoc]
      have hpow : castVec (congrArg dim (by omega : 2 + 2 * k = 2 * (d - i)))
          (A.mul 2 (2 * k) L (powL K A L k)) = powL K A L (d - i) := by
        have hgen : ∀ m : Nat, ∀ hm : m = k + 1,
            castVec (congrArg dim (by omega : 2 + 2 * k = 2 * m))
              (A.mul 2 (2 * k) L (powL K A L k)) = powL K A L m := by
          intro m hm; subst hm; exact powL_succ_comm K A L k
        exact hgen (d - i) hk
      have hcast := congrFun (alg_mul_cast_right K A (by omega : 2 + 2 * k = 2 * (d - i))
        (stdBasis K c) (A.mul 2 (2 * k) L (powL K A L k)))
        (r.cast (congrArg dim (by omega : i + 2 * (d - i) = 2 * d - i)).symm)
      rw [hpow] at hcast
      dsimp [castVec] at hcast
      rw [hcast]
    have hinj_comp : IsInjectiveMat K (matMul K mulRem mulL) := by
      rw [hfactor]
      exact isInjective_of_invertible K (hlef i (by omega))
    exact dim_le_of_injective K (dim (i + 2)) (dim i) mulL (isInjective_of_comp K hinj_comp)
  -- 3. Evenness of all odd Betti numbers
  have hodd_le : ∀ i, i ≤ d → i % 2 = 1 → dim i % 2 = 0 := by
    intro i hi hodd
    let S : Fin (dim i) → Fin (dim i) → K.Carrier :=
      matMul K (pdMatrix K A d htop i (by omega)) (lefschetzMatrix K A d L i hi)
    have hS_inj : IsInjectiveMat K S :=
      isInjective_of_invertible K (isInvertible_mul K (hpd i (by omega)) (hlef i hi))
    have hS_entry : ∀ a b : Fin (dim i),
        S a b =
          castVec (Eq.trans (congrArg dim (by omega : (i + i) + 2 * (d - i) = 2 * d)) htop)
            (A.mul (i + i) (2 * (d - i)) (A.mul i i (stdBasis K a) (stdBasis K b)) (powL K A L (d - i)))
            ⟨0, Nat.zero_lt_one⟩ := by
      intro a b
      dsimp [S, matMul, pdMatrix, lefschetzMatrix, castVec]
      have h1 := (alg_mul_basis_right K A i (2 * d - i) (stdBasis K a)
        (castVec (congrArg dim (by omega : i + 2 * (d - i) = 2 * d - i))
          (A.mul i (2 * (d - i)) (stdBasis K b) (powL K A L (d - i))))
        ((0 : Fin 1).cast
          (Eq.trans (congrArg dim (Nat.add_sub_of_le (by omega : i ≤ 2 * d))) htop).symm)).symm
      dsimp [castVec] at h1
      rw [h1]
      rw [alg_mul_cast_right K A (by omega : i + 2 * (d - i) = 2 * d - i)]
      dsimp [castVec]
      have hassoc := congrFun (A.mul_assoc i i (2 * (d - i))
        (stdBasis K a) (stdBasis K b) (powL K A L (d - i)))
        ((⟨0, Nat.zero_lt_one⟩ : Fin 1).cast
          (Eq.trans (congrArg dim (by omega : i + (i + 2 * (d - i)) = 2 * d)) htop).symm)
      dsimp [castVec] at hassoc
      rw [← hassoc]
    have hS_skew : ∀ a b : Fin (dim i), S b a = K.neg (S a b) := by
      intro a b
      rw [hS_entry b a, hS_entry a b]
      have hcomm := A.mul_graded_comm i i (stdBasis K b) (stdBasis K a)
      rw [castVec_rfl] at hcomm
      have hodd2 : (i * i) % 2 = 1 := by rw [Nat.mul_mod, hodd]
      have hsign : signK K (i * i) = K.neg K.one := by dsimp [signK]; rw [hodd2]; rfl
      rw [hsign] at hcomm
      rw [hcomm, A.mul_smul_left]
      dsimp [castVec, vSmul]
      rw [f_neg_mul, K.one_mul]
    exact part1_skew_even K (dim i) S hS_skew hS_inj
  have hodd : ∀ i, i % 2 = 1 → dim i % 2 = 0 := by
    intro i hi_odd
    by_cases h1 : i ≤ d
    · exact hodd_le i h1 hi_odd
    · by_cases h2 : i ≤ 2 * d
      · rw [hsym i h2]
        exact hodd_le (2 * d - i) (by omega) (by omega)
      · rw [hgt i (by omega)]
  exact ⟨hsym, huni, hodd⟩

/-! ### Section 3: Counterexample Poincare Duality Algebras (Part 2) -/

private def hopfAlg (K : FieldChar0) : GradedCommAlg K hopfDim where
  unit := fun _ => K.one
  mul := hopfMul K
  mul_add_left := by
    intro i j x₁ x₂ y
    funext idx
    match i, j with
    | 0, _ => simp only [hopfMul, vAdd]; exact f_right_distrib K _ _ _
    | 1, 0 => simp only [hopfMul, vAdd]; exact f_right_distrib K _ _ _
    | 1, 3 => simp only [hopfMul, vAdd]; exact f_right_distrib K _ _ _
    | 3, 0 => simp only [hopfMul, vAdd]; exact f_right_distrib K _ _ _
    | 3, 1 => simp only [hopfMul, vAdd]; rw [f_right_distrib, f_neg_add]
    | 4, 0 => simp only [hopfMul, vAdd]; exact f_right_distrib K _ _ _
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, _ | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [hopfMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_left := by
    intro i j c x y
    funext idx
    match i, j with
    | 0, _ => simp only [hopfMul, vSmul]; exact K.mul_assoc _ _ _
    | 1, 0 => simp only [hopfMul, vSmul]; exact K.mul_assoc _ _ _
    | 1, 3 => simp only [hopfMul, vSmul]; exact K.mul_assoc _ _ _
    | 3, 0 => simp only [hopfMul, vSmul]; exact K.mul_assoc _ _ _
    | 3, 1 => simp only [hopfMul, vSmul]; rw [K.mul_assoc, f_mul_neg]
    | 4, 0 => simp only [hopfMul, vSmul]; exact K.mul_assoc _ _ _
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, _ | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [hopfMul, vSmul]; exact (f_mul_zero K c).symm
  mul_add_right := by
    intro i j x y₁ y₂
    funext idx
    match i, j with
    | 0, _ => simp only [hopfMul, vAdd]; exact K.left_distrib _ _ _
    | 1, 0 => simp only [hopfMul, vAdd]; exact K.left_distrib _ _ _
    | 1, 3 => simp only [hopfMul, vAdd]; exact K.left_distrib _ _ _
    | 3, 0 => simp only [hopfMul, vAdd]; exact K.left_distrib _ _ _
    | 3, 1 => simp only [hopfMul, vAdd]; rw [K.left_distrib, f_neg_add]
    | 4, 0 => simp only [hopfMul, vAdd]; exact K.left_distrib _ _ _
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, _ | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [hopfMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_right := by
    intro i j c x y
    funext idx
    match i, j with
    | 0, _ => simp only [hopfMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 1, 0 => simp only [hopfMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 1, 3 => simp only [hopfMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 3, 0 => simp only [hopfMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 3, 1 => simp only [hopfMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc, f_mul_neg]
    | 4, 0 => simp only [hopfMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, _ | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [hopfMul, vSmul]; exact (f_mul_zero K c).symm
  mul_assoc := by
    intro i j k x y z
    funext idx
    by_cases hsum : i + (j + k) ≤ 4
    · match i with
      | 0 =>
          match j with
          | 0 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
          | 1 =>
              match k with
              | 0 | 3 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
              | 1 | 2 => simp only [hopfMul, castVec, f_mul_zero]
              | _ + 4 => omega
          | 2 =>
              match k with
              | 0 | 1 | 2 => simp only [hopfMul, castVec, f_mul_zero]
              | _ + 3 => omega
          | 3 =>
              match k with
              | 0 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => simp only [hopfMul, castVec]; rw [f_mul_neg]; exact congrArg K.neg (K.mul_assoc _ _ _)
              | _ + 2 => omega
          | 4 =>
              match k with
              | 0 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
              | _ + 1 => omega
          | _ + 5 => omega
      | 1 =>
          match j with
          | 0 =>
              match k with
              | 0 | 3 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
              | 1 | 2 => simp only [hopfMul, castVec]
              | _ + 4 => omega
          | 1 =>
              match k with
              | 0 | 1 | 2 => simp only [hopfMul, castVec, f_mul_zero]
              | _ + 3 => omega
          | 2 =>
              match k with
              | 0 | 1 => simp only [hopfMul, castVec, f_zero_mul, f_mul_zero, f_neg_zero]
              | _ + 2 => omega
          | 3 =>
              match k with
              | 0 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
              | _ + 1 => omega
          | _ + 4 => omega
      | 2 =>
          match j with
          | 0 | 1 | 2 =>
              match k with
              | 0 | 1 | 2 => simp only [hopfMul, castVec, f_zero_mul, f_neg_zero]
              | _ + 3 => omega
          | _ + 3 => omega
      | 3 =>
          match j with
          | 0 =>
              match k with
              | 0 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => simp only [hopfMul, castVec]; exact congrArg K.neg (K.mul_assoc _ _ _)
              | _ + 2 => omega
          | 1 =>
              match k with
              | 0 => simp only [hopfMul, castVec]; rw [f_neg_mul]; exact congrArg K.neg (K.mul_assoc _ _ _)
              | _ + 1 => omega
          | _ + 2 => omega
      | 4 =>
          match j, k with
          | 0, 0 => simp only [hopfMul, castVec]; exact K.mul_assoc _ _ _
          | _ + 1, _ | _, _ + 1 => omega
      | _ + 5 => omega
    · have hz : hopfDim (i + (j + k)) = 0 := by
        match h : i + (j + k) with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact Fin.elim0 (idx.cast hz)
  mul_graded_comm := by
    intro i j x y
    funext idx
    by_cases hsum : j + i ≤ 4
    · match i with
      | 0 =>
          match j with
          | 0 | 1 | 3 | 4 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [hopfMul, castVec, vSmul, signK, ↓reduceIte]
              rw [K.one_mul]; exact K.mul_comm _ _
          | 2 => exact Fin.elim0 idx
          | _ + 5 => omega
      | 1 =>
          match j with
          | 0 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [hopfMul, castVec, vSmul, signK, ↓reduceIte]
              rw [K.one_mul]; exact K.mul_comm _ _
          | 1 => exact Fin.elim0 idx
          | 2 => simp only [hopfMul, castVec, vSmul, f_mul_zero]
          | 3 =>
              simp only [hopfMul, castVec, vSmul, signK]
              change K.mul _ _ = K.mul (K.neg K.one) (K.neg _)
              rw [f_neg_mul, K.one_mul, f_neg_neg, K.mul_comm]
          | _ + 4 => omega
      | 2 =>
          match j with
          | 0 => exact Fin.elim0 idx
          | 1 | 2 => simp only [hopfMul, castVec, vSmul, f_mul_zero]
          | _ + 3 => omega
      | 3 =>
          match j with
          | 0 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [hopfMul, castVec, vSmul, signK, ↓reduceIte]
              rw [K.one_mul]; exact K.mul_comm _ _
          | 1 =>
              simp only [hopfMul, castVec, vSmul, signK]
              change K.neg (K.mul _ _) = K.mul (K.neg K.one) _
              rw [f_neg_mul, K.one_mul, K.mul_comm]
          | _ + 2 => omega
      | 4 =>
          match j with
          | 0 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [hopfMul, castVec, vSmul, signK, ↓reduceIte]
              rw [K.one_mul]; exact K.mul_comm _ _
          | _ + 1 => omega
      | _ + 5 => omega
    · have hz : hopfDim (j + i) = 0 := by
        match h : j + i with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact Fin.elim0 (idx.cast hz)
  mul_one_left := by
    intro j y
    funext idx
    simp only [hopfMul, castVec]
    exact K.one_mul _
  mul_one_right := by
    intro i x
    funext idx
    match i with
    | 0 | 1 | 3 | 4 =>
        have hidx := fin1_eq_zero rfl idx; subst hidx
        simp only [hopfMul, castVec]; exact f_mul_one K _
    | 2 | _ + 5 => exact Fin.elim0 idx

private theorem part2_hopf (K : FieldChar0) :
    ∃ A : GradedCommAlg K hopfDim, A.mul = hopfMul K ∧
      PoincareDuality K A 2 ∧ ¬ HardLefschetz K A 2 := by
  refine ⟨hopfAlg K, rfl, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => omega
      | _ + 5 => rfl
    · intro i hi
      match i with
      | 0 =>
          exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hopfAlg, hopfMul, castVec]; erw [stdBasis_eq_of_val]; simp only [↓reduceIte, K.one_mul])
      | 1 =>
          exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hopfAlg, hopfMul, castVec]; erw [stdBasis_eq_of_val]; simp only [↓reduceIte, K.one_mul])
      | 2 => exact isInvertible_zero K _
      | 3 =>
          have hneg1 : K.neg K.one ≠ K.zero := by
            intro h
            have := congrArg K.neg h
            rw [f_neg_neg, f_neg_zero] at this
            exact K.one_ne_zero this
          exact isInvertible_oneByOne K (K.neg K.one) hneg1 _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hopfAlg, hopfMul, castVec]; erw [stdBasis_eq_of_val]; simp only [↓reduceIte, K.one_mul])
      | 4 =>
          exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hopfAlg, hopfMul, castVec]; erw [stdBasis_eq_of_val]; simp only [Fin.val_cast, ↓reduceIte, K.one_mul])
      | _ + 5 => omega
  · intro hHL
    have hcrit := part1_weil_criteria K 2 hopfDim (hopfAlg K) (by
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
      · intro i hi
        match i with
        | 0 | 1 | 4 =>
            exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
              match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hopfAlg, hopfMul, castVec]; erw [stdBasis_eq_of_val]; simp only [Fin.val_cast, ↓reduceIte, K.one_mul])
        | 2 => exact isInvertible_zero K _
        | 3 =>
            have hneg1 : K.neg K.one ≠ K.zero := by
              intro h; have := congrArg K.neg h; rw [f_neg_neg, f_neg_zero] at this; exact K.one_ne_zero this
            exact isInvertible_oneByOne K (K.neg K.one) hneg1 _ (fun a b => by
              match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hopfAlg, hopfMul, castVec]; erw [stdBasis_eq_of_val]; simp only [↓reduceIte, K.one_mul])
        | _ + 5 => omega) hHL
    have h1 := hcrit.2.2 1 rfl
    simp only [hopfDim] at h1
    omega

private def nlAlg (K : FieldChar0) : GradedCommAlg K nlDim where
  unit := fun _ => K.one
  mul := nlMul K
  mul_add_left := by
    intro i j x₁ x₂ y
    funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 | 2, 2 | 3, 0 | 4, 0 =>
        simp only [nlMul, vAdd]; exact f_right_distrib K _ _ _
    | 1, 3 =>
        simp only [nlMul, vAdd]
        rw [f_right_distrib, f_right_distrib, K.add_assoc, ← K.add_assoc (K.mul (x₂ _) _),
            K.add_comm (K.mul (x₂ _) _) (K.mul (x₁ _) _), K.add_assoc (K.mul (x₁ _) _), ← K.add_assoc]
    | 3, 1 =>
        simp only [nlMul, vAdd]
        rw [f_right_distrib, f_right_distrib, K.add_assoc, ← K.add_assoc (K.mul (x₂ _) _),
            K.add_comm (K.mul (x₂ _) _) (K.mul (x₁ _) _), K.add_assoc (K.mul (x₁ _) _),
            ← K.add_assoc, f_neg_add]
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5
    | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [nlMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_left := by
    intro i j c x y
    funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 | 2, 2 | 3, 0 | 4, 0 =>
        simp only [nlMul, vSmul]; exact K.mul_assoc _ _ _
    | 1, 3 =>
        simp only [nlMul, vSmul]; rw [K.mul_assoc, K.mul_assoc, K.left_distrib]
    | 3, 1 =>
        simp only [nlMul, vSmul]; rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, f_mul_neg]
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5
    | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [nlMul, vSmul]; exact (f_mul_zero K c).symm
  mul_add_right := by
    intro i j x y₁ y₂
    funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 | 2, 2 | 3, 0 | 4, 0 =>
        simp only [nlMul, vAdd]; exact K.left_distrib _ _ _
    | 1, 3 =>
        simp only [nlMul, vAdd]
        rw [K.left_distrib, K.left_distrib, K.add_assoc, ← K.add_assoc (K.mul _ (y₂ _)),
            K.add_comm (K.mul _ (y₂ _)) (K.mul _ (y₁ _)), K.add_assoc (K.mul _ (y₁ _)), ← K.add_assoc]
    | 3, 1 =>
        simp only [nlMul, vAdd]
        rw [K.left_distrib, K.left_distrib, K.add_assoc, ← K.add_assoc (K.mul _ (y₂ _)),
            K.add_comm (K.mul _ (y₂ _)) (K.mul _ (y₁ _)), K.add_assoc (K.mul _ (y₁ _)),
            ← K.add_assoc, f_neg_add]
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5
    | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [nlMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_right := by
    intro i j c x y
    funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 | 2, 2 | 3, 0 | 4, 0 =>
        simp only [nlMul, vSmul]; rw [f_mul_left_comm]
    | 1, 3 =>
        simp only [nlMul, vSmul]
        rw [f_mul_left_comm K (x ⟨0, _⟩), f_mul_left_comm K (x ⟨1, _⟩), K.left_distrib]
    | 3, 1 =>
        simp only [nlMul, vSmul]
        rw [f_mul_left_comm K (x ⟨0, _⟩), f_mul_left_comm K (x ⟨1, _⟩), ← K.left_distrib, f_mul_neg]
    | 1, 1 | 1, 2 | 1, 4 | 1, _ + 5
    | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5
    | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, _ + 1 | _ + 5, _ => simp only [nlMul, vSmul]; exact (f_mul_zero K c).symm
  mul_assoc := by
    intro i j k x y z
    funext idx
    by_cases hsum : i + (j + k) ≤ 4
    · match i with
      | 0 =>
          match j with
          | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
          | 1 =>
              match k with
              | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | 3 =>
                  simp only [nlMul, castVec]
                  rw [K.left_distrib, K.mul_assoc, K.mul_assoc]; rfl
              | 1 | 2 => simp only [nlMul, castVec, f_mul_zero]
              | _ + 4 => omega
          | 2 =>
              match k with
              | 0 | 2 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => simp only [nlMul, castVec, f_mul_zero]
              | _ + 3 => omega
          | 3 =>
              match k with
              | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | 1 =>
                  simp only [nlMul, castVec]
                  rw [f_mul_neg, K.left_distrib, K.mul_assoc, K.mul_assoc]; rfl
              | _ + 2 => omega
          | 4 =>
              match k with
              | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | _ + 1 => omega
          | _ + 5 => omega
      | 1 =>
          match j with
          | 0 =>
              match k with
              | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | 3 => simp only [nlMul, castVec]; rw [K.mul_assoc, K.mul_assoc]; rfl
              | 1 | 2 => simp only [nlMul, castVec]
              | _ + 4 => omega
          | 1 =>
              match k with
              | 0 | 1 | 2 => simp only [nlMul, castVec, f_zero_mul, f_mul_zero, K.zero_add]
              | _ + 3 => omega
          | 2 =>
              match k with
              | 0 | 1 => simp only [nlMul, castVec, f_zero_mul, f_mul_zero, K.zero_add, f_neg_zero]
              | _ + 2 => omega
          | 3 =>
              match k with
              | 0 => simp only [nlMul, castVec]; rw [f_right_distrib, K.mul_assoc, K.mul_assoc]
              | _ + 1 => omega
          | _ + 4 => omega
      | 2 =>
          match j with
          | 0 =>
              match k with
              | 0 | 2 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => simp only [nlMul, castVec]
              | _ + 3 => omega
          | 1 =>
              match k with
              | 0 | 1 => simp only [nlMul, castVec, f_zero_mul, f_mul_zero, K.zero_add, f_neg_zero]
              | _ + 2 => omega
          | 2 =>
              match k with
              | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | _ + 1 => omega
          | _ + 3 => omega
      | 3 =>
          match j with
          | 0 =>
              match k with
              | 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => simp only [nlMul, castVec]; rw [K.mul_assoc, K.mul_assoc]; rfl
              | _ + 2 => omega
          | 1 =>
              match k with
              | 0 => simp only [nlMul, castVec]; rw [f_neg_mul, f_right_distrib, K.mul_assoc, K.mul_assoc]
              | _ + 1 => omega
          | _ + 2 => omega
      | 4 =>
          match j, k with
          | 0, 0 => simp only [nlMul, castVec]; exact K.mul_assoc _ _ _
          | _ + 1, _ | _, _ + 1 => omega
      | _ + 5 => omega
    · have hz : nlDim (i + (j + k)) = 0 := by
        match h : i + (j + k) with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact Fin.elim0 (idx.cast hz)
  mul_graded_comm := by
    intro i j x y
    funext idx
    by_cases hsum : j + i ≤ 4
    · match i with
      | 0 =>
          match j with
          | 0 | 2 | 4 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [nlMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 1 | 3 =>
              simp only [nlMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | _ + 5 => omega
      | 1 =>
          match j with
          | 0 => simp only [nlMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 1 | 2 => simp only [nlMul, castVec, vSmul, f_mul_zero]
          | 3 =>
              simp only [nlMul, castVec, vSmul, signK]
              change K.add _ _ = K.mul (K.neg K.one) (K.neg (K.add _ _))
              rw [f_neg_mul, K.one_mul, f_neg_neg, K.mul_comm (x ⟨0, _⟩), K.mul_comm (x ⟨1, _⟩)]
          | _ + 4 => omega
      | 2 =>
          match j with
          | 0 | 2 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [nlMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 1 => simp only [nlMul, castVec, vSmul, f_mul_zero]
          | _ + 3 => omega
      | 3 =>
          match j with
          | 0 => simp only [nlMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 1 =>
              simp only [nlMul, castVec, vSmul, signK]
              change K.neg (K.add _ _) = K.mul (K.neg K.one) (K.add _ _)
              rw [f_neg_mul, K.one_mul, K.mul_comm (x ⟨0, _⟩), K.mul_comm (x ⟨1, _⟩)]
          | _ + 2 => omega
      | 4 =>
          match j with
          | 0 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [nlMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | _ + 1 => omega
      | _ + 5 => omega
    · have hz : nlDim (j + i) = 0 := by
        match h : j + i with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact Fin.elim0 (idx.cast hz)
  mul_one_left := by
    intro j y; funext idx; simp only [nlMul, castVec]; exact K.one_mul _
  mul_one_right := by
    intro i x; funext idx
    match i with
    | 0 | 2 | 4 =>
        have hidx := fin1_eq_zero rfl idx; subst hidx
        simp only [nlMul, castVec]; exact f_mul_one K _
    | 1 | 3 => simp only [nlMul, castVec]; exact f_mul_one K _
    | _ + 5 => exact Fin.elim0 idx

private theorem part2_non_lefschetz (K : FieldChar0) :
    ∃ A : GradedCommAlg K nlDim, A.mul = nlMul K ∧
      PoincareDuality K A 2 ∧
      (∀ i, i % 2 = 1 → nlDim i % 2 = 0) ∧
      (∀ i, i + 1 ≤ 2 → nlDim i ≤ nlDim (i + 2)) ∧
      ¬ HardLefschetz K A 2 := by
  refine ⟨nlAlg K, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
    · intro i hi
      match i with
      | 0 | 2 | 4 =>
          exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, nlAlg, nlMul, castVec]; erw [stdBasis_eq_of_val]; simp only [Fin.val_cast, ↓reduceIte, K.one_mul])
      | 1 =>
          have hEq : pdMatrix K (nlAlg K) 2 rfl 1 hi = matId K 2 := by
            funext (a : Fin 2) (b : Fin 2)
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
                simp only [pdMatrix, nlAlg, nlMul, matId_eq_of_val, castVec]
                repeat erw [stdBasis_eq_of_val]
                simp only [Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte,
                           K.one_mul, f_zero_mul, f_mul_zero, K.zero_add, f_add_zero]
          rw [hEq]
          exact isInvertible_id K 2
      | 3 =>
          have hEq : pdMatrix K (nlAlg K) 2 rfl 3 hi =
              fun a b => if a.val = b.val then K.neg K.one else K.zero := by
            funext (a : Fin 2) (b : Fin 2)
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
                simp only [pdMatrix, nlAlg, nlMul, castVec]
                repeat erw [stdBasis_eq_of_val]
                simp only [Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte,
                           K.one_mul, f_zero_mul, f_mul_zero, K.zero_add, f_add_zero, f_neg_zero]
          rw [hEq]
          refine ⟨fun a b => if a.val = b.val then K.neg K.one else K.zero, ?_, ?_⟩ <;>
          · funext (a : Fin 2) (b : Fin 2)
            change finSum K 2 _ = matId K 2 a b
            dsimp [finSum]
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
                simp [matId, Fin.ext_iff, f_neg_mul, f_mul_neg, f_neg_neg, f_neg_zero, K.one_mul, f_zero_mul, f_mul_zero, K.zero_add, f_add_zero]
      | _ + 5 => omega
  · intro i hi
    match i with
    | 0 | 2 | 4 => omega
    | 1 | 3 => rfl
    | _ + 5 => rfl
  · intro i hi
    match i with
    | 0 | 1 => decide
    | _ + 2 => omega
  · intro hHL
    rcases hHL with ⟨L, hlef⟩
    rcases hlef 1 (by omega) with ⟨B, hAB, _⟩
    have h00 := congrFun (congrFun hAB ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp [matMul, matId, lefschetzMatrix, nlAlg, nlMul, castVec, finSum] at h00
    simp only [f_zero_mul] at h00
    rw [finSum_zero] at h00; exact K.one_ne_zero h00.symm

/-! ### Section 4: Realizable Weil Cohomology Families (`P^d` and `C_g`, Part 3) -/

private def projAlg (K : FieldChar0) (d : Nat) : GradedCommAlg K (projDim d) where
  unit := fun _ => K.one
  mul := projMul K d
  mul_add_left := by
    intro i j x₁ x₂ y; funext idx
    simp only [projMul, vAdd]
    split
    · split
      · exact f_right_distrib K _ _ _
      · exact (K.zero_add K.zero).symm
    · exact (K.zero_add K.zero).symm
  mul_smul_left := by
    intro i j c x y; funext idx
    simp only [projMul, vSmul]
    split
    · split
      · exact K.mul_assoc _ _ _
      · exact (f_mul_zero K c).symm
    · exact (f_mul_zero K c).symm
  mul_add_right := by
    intro i j x y₁ y₂; funext idx
    simp only [projMul, vAdd]
    split
    · split
      · exact K.left_distrib _ _ _
      · exact (K.zero_add K.zero).symm
    · exact (K.zero_add K.zero).symm
  mul_smul_right := by
    intro i j c x y; funext idx
    simp only [projMul, vSmul]
    split
    · split
      · rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
      · exact (f_mul_zero K c).symm
    · exact (f_mul_zero K c).symm
  mul_assoc := by
    intro i j k x y z; funext idx
    have hijk : (i + (j + k)) % 2 = 0 ∧ i + (j + k) ≤ 2 * d := by
      have hlt := idx.isLt
      dsimp [projDim] at hlt
      by_cases h : (i + (j + k)) % 2 = 0 ∧ i + (j + k) ≤ 2 * d
      · exact h
      · simp [h] at hlt
    simp only [projMul, castVec]
    by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · by_cases hj : j % 2 = 0 ∧ j ≤ 2 * d
      · by_cases hk : k % 2 = 0 ∧ k ≤ 2 * d
        · have hij : (i + j) % 2 = 0 ∧ i + j ≤ 2 * d := ⟨by omega, by omega⟩
          have hjk : (j + k) % 2 = 0 ∧ j + k ≤ 2 * d := ⟨by omega, by omega⟩
          simp [hi, hj, hk, hij, hjk]
          exact K.mul_assoc _ _ _
        · simp only [hi, hj, hk, ↓reduceDIte]
          split <;> simp [f_mul_zero]
      · simp only [hi, hj, ↓reduceDIte]
        split
        · split <;> simp [f_mul_zero, f_zero_mul]
        · split <;> simp [f_mul_zero]
    · simp only [hi, ↓reduceDIte]
      split
      · split <;> simp [f_zero_mul]
      · rfl
  mul_graded_comm := by
    intro i j x y; funext idx
    simp only [projMul, castVec, vSmul]
    by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · by_cases hj : j % 2 = 0 ∧ j ≤ 2 * d
      · simp only [hi, hj, and_self, ↓reduceDIte]
        have heven : (i * j) % 2 = 0 := by rw [Nat.mul_mod, hi.1]; simp
        have hsign : signK K (i * j) = K.one := by dsimp [signK]; rw [heven]; rfl
        rw [hsign, K.one_mul, K.mul_comm]
      · simp [hi, hj, f_mul_zero]
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j % 2 = 0 ∧ j ≤ 2 * d
      · simp [hj, f_mul_zero]
      · simp [hj, f_mul_zero]
  mul_one_left := by
    intro j y; funext idx
    have hj : j % 2 = 0 ∧ j ≤ 2 * d := by
      have hlt := idx.isLt
      dsimp [projDim] at hlt
      by_cases h : j % 2 = 0 ∧ j ≤ 2 * d
      · exact h
      · simp [h] at hlt
    have h0 : 0 % 2 = 0 ∧ 0 ≤ 2 * d := ⟨rfl, Nat.zero_le _⟩
    simp only [projMul, castVec]
    simp only [h0, hj, and_self, ↓reduceDIte]
    rw [K.one_mul]
    congr 1
    apply Fin.ext
    have hlt := idx.isLt
    dsimp [projDim] at hlt
    simp only [hj, and_self, ↓reduceIte] at hlt
    change 0 = idx.val; omega
  mul_one_right := by
    intro i x; funext idx
    have hi : i % 2 = 0 ∧ i ≤ 2 * d := by
      have hlt := idx.isLt
      dsimp [projDim] at hlt
      by_cases h : i % 2 = 0 ∧ i ≤ 2 * d
      · exact h
      · simp [h] at hlt
    have h0 : 0 % 2 = 0 ∧ 0 ≤ 2 * d := ⟨rfl, Nat.zero_le _⟩
    simp only [projMul, castVec]
    simp only [hi, h0, and_self, ↓reduceDIte]
    rw [f_mul_one]
    congr 1
    apply Fin.ext
    have hlt := idx.isLt
    dsimp [projDim] at hlt
    simp only [hi, and_self, ↓reduceIte] at hlt
    change 0 = idx.val; omega

private theorem projAlg_powL (K : FieldChar0) (d : Nat) (k : Nat) (hk : k ≤ d) :
    powL K (projAlg K d) (fun _ => K.one) k = fun _ => K.one := by
  induction k with
  | zero => rfl
  | succ m ih =>
      dsimp [powL]
      rw [ih (by omega)]
      funext idx
      dsimp [projAlg, projMul]
      have h1 : (2 * m) % 2 = 0 ∧ 2 * m ≤ 2 * d := ⟨by omega, by omega⟩
      have h2 : 2 % 2 = 0 ∧ 2 ≤ 2 * d := ⟨rfl, by omega⟩
      simp [h1, h2, K.one_mul]

private theorem part3_proj (K : FieldChar0) (d : Nat) :
    ∃ A : GradedCommAlg K (projDim d), A.mul = projMul K d ∧
      PoincareDuality K A d ∧ HardLefschetz K A d := by
  refine ⟨projAlg K d, rfl, ?_, ?_⟩
  · have hdim0 : projDim d 0 = 1 := by simp [projDim]
    have htop : projDim d (2 * d) = 1 := by simp [projDim]
    refine ⟨hdim0, htop, ?_, ?_⟩
    · intro i hi
      dsimp [projDim]
      have hnot : ¬ (i % 2 = 0 ∧ i ≤ 2 * d) := by omega
      simp [hnot]
    · intro i hi
      by_cases heven : i % 2 = 0
      · have h1 : i % 2 = 0 ∧ i ≤ 2 * d := ⟨heven, hi⟩
        have h2 : (2 * d - i) % 2 = 0 ∧ 2 * d - i ≤ 2 * d := ⟨by omega, by omega⟩
        have hd1 : projDim d i = 1 := by dsimp [projDim]; simp [h1]
        have hd2 : projDim d (2 * d - i) = 1 := by dsimp [projDim]; simp [h2]
        refine ⟨fun _ _ => K.one, ?_, ?_⟩
        · funext a b
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
          have hb : b = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst ha; subst hb
          dsimp [matMul, matId, pdMatrix, projAlg, projMul, stdBasis, castVec]
          have hsum : ∀ (m : Nat) (hm : m = 1) (f : Fin m → K.Carrier),
              finSum K m f = f ⟨0, by omega⟩ := by
            intro m hm f; subst hm; dsimp [finSum]; exact K.zero_add _
          rw [hsum (projDim d (2 * d - i)) hd2]
          simp [h1, h2, K.one_mul]
        · funext a b
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
          have hb : b = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst ha; subst hb
          dsimp [matMul, matId, pdMatrix, projAlg, projMul, stdBasis, castVec]
          have hsum : ∀ (m : Nat) (hm : m = 1) (f : Fin m → K.Carrier),
              finSum K m f = f ⟨0, by omega⟩ := by
            intro m hm f; subst hm; dsimp [finSum]; exact K.zero_add _
          rw [hsum (projDim d i) hd1]
          simp [h1, h2, K.one_mul]
      · have hd1 : projDim d i = 0 := by dsimp [projDim]; simp [heven]
        have hd2 : projDim d (2 * d - i) = 0 := by
          dsimp [projDim]
          have hodd : ¬ (2 * d - i) % 2 = 0 := by omega
          simp [hodd]
        refine ⟨fun a => False.elim (by have := a.isLt; omega), ?_, ?_⟩
        · funext a; exact False.elim (by have := a.isLt; omega)
        · funext a; exact False.elim (by have := a.isLt; omega)
  · refine ⟨fun _ => K.one, ?_⟩
    intro i hi
    by_cases heven : i % 2 = 0
    · have h1 : i % 2 = 0 ∧ i ≤ 2 * d := ⟨heven, by omega⟩
      have h2 : (2 * (d - i)) % 2 = 0 ∧ 2 * (d - i) ≤ 2 * d := ⟨by omega, by omega⟩
      have h3 : (2 * d - i) % 2 = 0 ∧ 2 * d - i ≤ 2 * d := ⟨by omega, by omega⟩
      have hd1 : projDim d i = 1 := by dsimp [projDim]; simp [h1]
      have hd3 : projDim d (2 * d - i) = 1 := by dsimp [projDim]; simp [h3]
      refine ⟨fun _ _ => K.one, ?_, ?_⟩
      · funext a b
        have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hb : b = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst ha; subst hb
        dsimp [matMul, matId, lefschetzMatrix]
        rw [projAlg_powL K d (d - i) (by omega)]
        have hsum : ∀ (m : Nat) (hm : m = 1) (f : Fin m → K.Carrier),
            finSum K m f = f ⟨0, by omega⟩ := by
          intro m hm f; subst hm; dsimp [finSum]; exact K.zero_add _
        rw [hsum (projDim d i) hd1]
        dsimp [projAlg, projMul, stdBasis, castVec]
        simp [h1, h2, K.one_mul]
      · funext a b
        have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hb : b = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst ha; subst hb
        dsimp [matMul, matId, lefschetzMatrix]
        rw [projAlg_powL K d (d - i) (by omega)]
        have hsum : ∀ (m : Nat) (hm : m = 1) (f : Fin m → K.Carrier),
            finSum K m f = f ⟨0, by omega⟩ := by
          intro m hm f; subst hm; dsimp [finSum]; exact K.zero_add _
        rw [hsum (projDim d (2 * d - i)) hd3]
        dsimp [projAlg, projMul, stdBasis, castVec]
        simp [h1, h2, K.one_mul]
    · have hd1 : projDim d i = 0 := by dsimp [projDim]; simp [heven]
      have hd3 : projDim d (2 * d - i) = 0 := by
        dsimp [projDim]
        have hodd : ¬ (2 * d - i) % 2 = 0 := by omega
        simp [hodd]
      refine ⟨fun a => False.elim (by have := a.isLt; omega), ?_, ?_⟩
      · funext a; exact False.elim (by have := a.isLt; omega)
      · funext a; exact False.elim (by have := a.isLt; omega)

private def curveAlg (K : FieldChar0) (g : Nat) : GradedCommAlg K (curveDim g) where
  unit := fun _ => K.one
  mul := curveMul K g
  mul_add_left := by
    intro i j x₁ x₂ y; funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 => simp only [curveMul, vAdd]; exact f_right_distrib K _ _ _
    | 1, 1 =>
        simp only [curveMul, vAdd]
        rw [← finSum_add]
        apply finSum_congr K
        intro r
        rw [f_right_distrib, f_right_distrib, f_neg_add, K.add_assoc,
            ← K.add_assoc (K.mul (x₂ _) _), K.add_comm (K.mul (x₂ _) _) (K.neg (K.mul (x₁ _) _)),
            K.add_assoc (K.neg (K.mul (x₁ _) _)), ← K.add_assoc]
    | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => simp only [curveMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_left := by
    intro i j c x y; funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 => simp only [curveMul, vSmul]; exact K.mul_assoc _ _ _
    | 1, 1 =>
        simp only [curveMul, vSmul]
        rw [← finSum_mul_left]
        apply finSum_congr K
        intro r
        rw [K.left_distrib, K.mul_assoc, f_mul_neg, K.mul_assoc]
    | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => simp only [curveMul, vSmul]; exact (f_mul_zero K c).symm
  mul_add_right := by
    intro i j x y₁ y₂; funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 => simp only [curveMul, vAdd]; exact K.left_distrib _ _ _
    | 1, 1 =>
        simp only [curveMul, vAdd]
        rw [← finSum_add]
        apply finSum_congr K
        intro r
        rw [K.left_distrib, K.left_distrib, f_neg_add, K.add_assoc,
            ← K.add_assoc (K.mul _ (y₂ _)), K.add_comm (K.mul _ (y₂ _)) (K.neg (K.mul _ (y₁ _))),
            K.add_assoc (K.neg (K.mul _ (y₁ _))), ← K.add_assoc]
    | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => simp only [curveMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_right := by
    intro i j c x y; funext idx
    match i, j with
    | 0, _ | 1, 0 | 2, 0 =>
        simp only [curveMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 1, 1 =>
        simp only [curveMul, vSmul]
        rw [← finSum_mul_left]
        apply finSum_congr K
        intro r
        rw [K.left_distrib, f_mul_neg, f_mul_left_comm K (x ⟨2 * r.val, _⟩),
            f_mul_left_comm K (x ⟨2 * r.val + 1, _⟩)]
    | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => simp only [curveMul, vSmul]; exact (f_mul_zero K c).symm
  mul_assoc := by
    intro i j k x y z; funext idx
    match i, j, k with
    | 0, 0, _ | 0, 1, 0 | 0, 2, 0 | 1, 0, 0 | 2, 0, 0 =>
        simp only [curveMul, castVec]; exact K.mul_assoc _ _ _
    | 0, 1, 1 =>
        simp only [curveMul, castVec, Fin.cast_mk]
        rw [← finSum_mul_left]
        apply finSum_congr K
        intro r
        rw [K.left_distrib, f_mul_neg, K.mul_assoc, K.mul_assoc]
    | 1, 0, 1 =>
        simp only [curveMul, castVec, Fin.cast_mk]
        apply finSum_congr K
        intro r
        rw [K.mul_assoc, K.mul_assoc]
    | 1, 1, 0 =>
        simp only [curveMul, castVec]
        rw [← finSum_mul_right]
        apply finSum_congr K
        intro r
        rw [f_right_distrib, f_neg_mul, K.mul_assoc, K.mul_assoc]
    | 0, 1, _ + 2 | 0, 2, _ + 1 | 0, _ + 3, _ =>
        simp only [curveMul, castVec]; rw [f_mul_zero]
    | 1, 0, n + 2 => exact Fin.elim0 (idx.cast (by
        have h : 1 + (0 + (n + 2)) = n + 3 := by omega
        rw [h]; rfl))
    | 1, 1, n + 1 => exact Fin.elim0 (idx.cast (by
        have h : 1 + (1 + (n + 1)) = n + 3 := by omega
        rw [h]; rfl))
    | 1, n + 2, m => exact Fin.elim0 (idx.cast (by
        have h : 1 + (n + 2 + m) = (n + m) + 3 := by omega
        rw [h]; rfl))
    | 2, 0, n + 1 => exact Fin.elim0 (idx.cast (by
        have h : 2 + (0 + (n + 1)) = n + 3 := by omega
        rw [h]; rfl))
    | 2, n + 1, m => exact Fin.elim0 (idx.cast (by
        have h : 2 + (n + 1 + m) = (n + m) + 3 := by omega
        rw [h]; rfl))
    | n + 3, a, b => exact Fin.elim0 (idx.cast (by
        have h : n + 3 + (a + b) = (n + a + b) + 3 := by omega
        rw [h]; rfl))
  mul_graded_comm := by
    intro i j x y; funext idx
    match i, j with
    | 0, 0 | 0, 2 | 2, 0 =>
        have hidx := fin1_eq_zero rfl idx
        subst hidx
        simp only [curveMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
    | 0, 1 | 1, 0 =>
        simp only [curveMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
    | 1, 1 =>
        simp only [curveMul, castVec, vSmul, signK]
        change finSum K g _ = K.mul (K.neg K.one) (finSum K g _)
        rw [f_neg_mul, K.one_mul, ← finSum_neg]
        apply finSum_congr K
        intro r
        rw [f_neg_add, f_neg_neg, K.add_comm, K.mul_comm (x ⟨2 * r.val, _⟩), K.mul_comm (x ⟨2 * r.val + 1, _⟩)]
    | 0, n + 3 => exact Fin.elim0 (idx.cast (by show curveDim g (n + 3) = 0; rfl))
    | n + 3, 0 => exact Fin.elim0 (idx.cast (by show curveDim g (n + 3) = 0; rfl))
    | 1, n + 2 => exact Fin.elim0 (idx.cast (by
        have h : n + 2 + 1 = n + 3 := by omega
        rw [h]; rfl))
    | 2, n + 1 => exact Fin.elim0 (idx.cast (by
        have h : n + 1 + 2 = n + 3 := by omega
        rw [h]; rfl))
    | n + 3, m + 1 => exact Fin.elim0 (idx.cast (by
        have h : m + 1 + (n + 3) = (m + n + 1) + 3 := by omega
        rw [h]; rfl))
  mul_one_left := by
    intro j y; funext idx; simp only [curveMul, castVec]; exact K.one_mul _
  mul_one_right := by
    intro i x; funext idx
    match i with
    | 0 | 2 =>
        have hidx := fin1_eq_zero rfl idx
        subst hidx
        simp only [curveMul, castVec]; exact f_mul_one K _
    | 1 => simp only [curveMul, castVec]; exact f_mul_one K _
    | _ + 3 => exact Fin.elim0 idx

private theorem part3_curve (K : FieldChar0) (g : Nat) :
    ∃ A : GradedCommAlg K (curveDim g), A.mul = curveMul K g ∧
      PoincareDuality K A 1 ∧ HardLefschetz K A 1 := by
  refine ⟨curveAlg K g, rfl, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 | 1 | 2 => omega | _ + 3 => rfl
    · intro i hi
      match i with
      | 0 | 2 =>
          exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, curveAlg, curveMul, castVec]; erw [stdBasis_eq_of_val]; simp only [Fin.val_cast, ↓reduceIte, K.one_mul])
      | 1 =>
          -- Symplectic matrix J_{2g} has J_{2g}^2 = -I_{2g}, so inverse is -J_{2g}
          let J : Fin (2 * g) → Fin (2 * g) → K.Carrier := fun a b =>
            if a.val % 2 = 0 ∧ b.val = a.val + 1 then K.one
            else if a.val % 2 = 1 ∧ a.val = b.val + 1 then K.neg K.one
            else K.zero
          have hpd_eq : pdMatrix K (curveAlg K g) 1 rfl 1 hi = J := by
            funext (a : Fin (2 * g)) (b : Fin (2 * g))
            dsimp [pdMatrix, curveAlg, curveMul, stdBasis, castVec, J]
            have hterm : ∀ r : Fin g,
                K.add (K.mul (if a = ⟨2 * r.val, by omega⟩ then K.one else K.zero)
                             (if b = ⟨2 * r.val + 1, by omega⟩ then K.one else K.zero))
                      (K.neg (K.mul (if a = ⟨2 * r.val + 1, by omega⟩ then K.one else K.zero)
                                    (if b = ⟨2 * r.val, by omega⟩ then K.one else K.zero))) =
                  if r = ⟨a.val / 2, by omega⟩ then
                    (if a.val % 2 = 0 ∧ b.val = a.val + 1 then K.one
                     else if a.val % 2 = 1 ∧ a.val = b.val + 1 then K.neg K.one
                     else K.zero)
                  else K.zero := by
              intro r
              by_cases hr : r = ⟨a.val / 2, by omega⟩
              · subst hr
                rw [if_pos rfl]
                by_cases hae : a.val % 2 = 0
                · have ha0 : a = ⟨2 * (a.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
                  have ha1 : a ≠ ⟨2 * (a.val / 2) + 1, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [if_pos ha0, if_neg ha1, f_zero_mul, f_neg_zero, f_add_zero, K.one_mul]
                  by_cases hb : b.val = a.val + 1
                  · have hb1 : b = ⟨2 * (a.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [if_pos hb1, if_pos ⟨hae, hb⟩]
                  · have hb1 : b ≠ ⟨2 * (a.val / 2) + 1, by omega⟩ := by
                      intro h; apply hb; have := congrArg Fin.val h; dsimp at this; omega
                    have hnot1 : ¬ (a.val % 2 = 0 ∧ b.val = a.val + 1) := fun h => hb h.2
                    have hnot2 : ¬ (a.val % 2 = 1 ∧ a.val = b.val + 1) := fun h => by omega
                    rw [if_neg hb1, if_neg hnot1, if_neg hnot2]
                · have hao : a.val % 2 = 1 := by omega
                  have ha0 : a ≠ ⟨2 * (a.val / 2), by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  have ha1 : a = ⟨2 * (a.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [if_neg ha0, if_pos ha1, f_zero_mul, K.zero_add, K.one_mul]
                  have hnot1 : ¬ (a.val % 2 = 0 ∧ b.val = a.val + 1) := fun h => hae h.1
                  rw [if_neg hnot1]
                  by_cases hb : a.val = b.val + 1
                  · have hb0 : b = ⟨2 * (a.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [if_pos hb0, if_pos ⟨hao, hb⟩]
                  · have hb0 : b ≠ ⟨2 * (a.val / 2), by omega⟩ := by
                      intro h; apply hb; have := congrArg Fin.val h; dsimp at this; omega
                    have hnot2 : ¬ (a.val % 2 = 1 ∧ a.val = b.val + 1) := fun h => hb h.2
                    rw [if_neg hb0, if_neg hnot2, f_neg_zero]
              · have hrval : r.val ≠ a.val / 2 := fun h => hr (Fin.ext h)
                have ha0 : a ≠ ⟨2 * r.val, by omega⟩ := by
                  intro h; apply hrval; have := congrArg Fin.val h; dsimp at this; omega
                have ha1 : a ≠ ⟨2 * r.val + 1, by omega⟩ := by
                  intro h; apply hrval; have := congrArg Fin.val h; dsimp at this; omega
                rw [if_neg ha0, if_neg ha1, if_neg hr, f_zero_mul, f_zero_mul, f_neg_zero, K.zero_add]
            change finSum K g (fun r =>
              K.add (K.mul (if a = ⟨2 * r.val, by omega⟩ then K.one else K.zero)
                           (if b = ⟨2 * r.val + 1, by omega⟩ then K.one else K.zero))
                    (K.neg (K.mul (if a = ⟨2 * r.val + 1, by omega⟩ then K.one else K.zero)
                                  (if b = ⟨2 * r.val, by omega⟩ then K.one else K.zero)))) = _
            rw [finSum_congr K hterm, finSum_ite_eq]
          rw [hpd_eq]
          let Jinv : Fin (2 * g) → Fin (2 * g) → K.Carrier := fun a b => K.neg (J a b)
          have hJJ : ∀ a b : Fin (2 * g),
              finSum K (2 * g) (fun r => K.mul (J a r) (J r b)) =
                if a = b then K.neg K.one else K.zero := by
            intro a b
            by_cases hae : a.val % 2 = 0
            · let mate : Fin (2 * g) := ⟨a.val + 1, by omega⟩
              have hcon : ∀ r : Fin (2 * g), K.mul (J a r) (J r b) =
                  if r = mate then (if a = b then K.neg K.one else K.zero) else K.zero := by
                intro r
                by_cases hrm : r = mate
                · subst hrm
                  dsimp [J, mate]
                  have hm_odd : (a.val + 1) % 2 = 1 := by omega
                  have hm_ne : ¬ ((a.val + 1) % 2 = 0) := by omega
                  rw [if_pos ⟨hae, rfl⟩, if_neg (fun h => hm_ne h.1), K.one_mul]
                  by_cases hab : a = b
                  · subst hab; rw [if_pos ⟨hm_odd, rfl⟩, if_pos rfl, if_pos rfl]
                  · have hne : a.val + 1 ≠ b.val + 1 := fun h => hab (Fin.ext (by omega))
                    rw [if_neg (fun h => hne h.2), if_pos rfl, if_neg hab]
                · have hne1 : r.val ≠ a.val + 1 := fun h => hrm (Fin.ext h)
                  have hne2 : ¬ (a.val % 2 = 1) := by omega
                  dsimp [J]
                  rw [if_neg (fun h => hne1 h.2), if_neg (fun h => hne2 h.1), f_zero_mul, if_neg hrm]
              rw [finSum_congr K hcon, finSum_ite_eq]
            · have hao : a.val % 2 = 1 := by omega
              let mate : Fin (2 * g) := ⟨a.val - 1, by omega⟩
              have hcon : ∀ r : Fin (2 * g), K.mul (J a r) (J r b) =
                  if r = mate then (if a = b then K.neg K.one else K.zero) else K.zero := by
                intro r
                by_cases hrm : r = mate
                · subst hrm
                  dsimp [J, mate]
                  have hm_even : (a.val - 1) % 2 = 0 := by omega
                  have ha_eq : a.val = (a.val - 1) + 1 := by omega
                  rw [if_neg (fun h => hae h.1), if_pos ⟨hao, ha_eq⟩, f_neg_mul, K.one_mul]
                  by_cases hab : a = b
                  · subst hab; rw [if_pos ⟨hm_even, ha_eq⟩, if_pos rfl, if_pos rfl]
                  · have hne : b.val ≠ a.val - 1 + 1 := fun h => hab (Fin.ext (by omega))
                    have hne2 : ¬ ((a.val - 1) % 2 = 1) := by omega
                    rw [if_neg (fun h => hne h.2), if_neg (fun h => hne2 h.1), f_neg_zero, if_pos rfl, if_neg hab]
                · have hne1 : a.val ≠ r.val + 1 := fun h => hrm (Fin.ext (by dsimp [mate]; omega))
                  dsimp [J]
                  rw [if_neg (fun h => hae h.1), if_neg (fun h => hne1 h.2), f_zero_mul, if_neg hrm]
              rw [finSum_congr K hcon, finSum_ite_eq]
          refine ⟨Jinv, ?_, ?_⟩
          · funext (a : Fin (2 * g)) (b : Fin (2 * g))
            change finSum K (2 * g) (fun r => K.mul (J a r) (K.neg (J r b))) = matId K (2 * g) a b
            rw [finSum_congr K (fun r => f_mul_neg K _ _), finSum_neg, hJJ a b]
            dsimp [matId]
            by_cases hab : a = b <;> simp [hab, f_neg_neg, f_neg_zero]
          · funext (a : Fin (2 * g)) (b : Fin (2 * g))
            change finSum K (2 * g) (fun r => K.mul (K.neg (J a r)) (J r b)) = matId K (2 * g) a b
            rw [finSum_congr K (fun r => f_neg_mul K _ _), finSum_neg, hJJ a b]
            dsimp [matId]
            by_cases hab : a = b <;> simp [hab, f_neg_neg, f_neg_zero]
      | _ + 3 => omega
  · refine ⟨fun _ => K.one, ?_⟩
    intro i hi
    match i with
    | 0 =>
        exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
          match a, b with
          | ⟨0, _⟩, ⟨0, _⟩ =>
              dsimp [lefschetzMatrix, powL, curveAlg]
              simp only [curveMul, castVec]; erw [stdBasis_eq_of_val]; simp only [Fin.val_zero, ↓reduceIte, K.one_mul])
    | 1 =>
        have hEq : lefschetzMatrix K (curveAlg K g) 1 (fun _ => K.one) 1 hi = matId K (2 * g) := by
          funext (r : Fin (2 * g)) (c : Fin (2 * g))
          dsimp [lefschetzMatrix, powL, curveAlg]
          simp only [curveMul, matId_eq_of_val, castVec]
          erw [stdBasis_eq_of_val]
          change K.mul (if c.val = r.val then K.one else K.zero) K.one = if r.val = c.val then K.one else K.zero
          by_cases hrc : r.val = c.val
          · rw [if_pos hrc.symm, if_pos hrc, f_mul_one]
          · have hcr : c.val ≠ r.val := Ne.symm hrc
            rw [if_neg hcr, if_neg hrc, f_zero_mul]
        rw [hEq]
        exact isInvertible_id K (2 * g)
    | _ + 2 => omega

/-! ### Section 5: Hirzebruch Surfaces `F_n` (Part 4) -/

private def hirzAlg (K : FieldChar0) (n : Nat) : GradedCommAlg K hirzDim where
  unit := fun _ => K.one
  mul := hirzMul K n
  mul_add_left := by
    intro i j x₁ x₂ y; funext idx
    match i, j with
    | 0, _ | 2, 0 | 4, 0 => simp only [hirzMul, vAdd]; exact f_right_distrib K _ _ _
    | 2, 2 =>
        simp only [hirzMul, vAdd]
        rw [f_right_distrib, f_right_distrib, f_right_distrib, K.left_distrib, f_neg_add]
        -- Regroup the 6 terms
        let a1 := K.mul (x₁ ⟨0, by decide⟩) (y ⟨1, by decide⟩)
        let a2 := K.mul (x₂ ⟨0, by decide⟩) (y ⟨1, by decide⟩)
        let b1 := K.mul (x₁ ⟨1, by decide⟩) (y ⟨0, by decide⟩)
        let b2 := K.mul (x₂ ⟨1, by decide⟩) (y ⟨0, by decide⟩)
        let c1 := K.neg (K.mul (natCast K.zero K.one K.add n) (K.mul (x₁ ⟨1, by decide⟩) (y ⟨1, by decide⟩)))
        let c2 := K.neg (K.mul (natCast K.zero K.one K.add n) (K.mul (x₂ ⟨1, by decide⟩) (y ⟨1, by decide⟩)))
        change K.add (K.add (K.add a1 a2) (K.add b1 b2)) (K.add c1 c2) =
          K.add (K.add (K.add a1 b1) c1) (K.add (K.add a2 b2) c2)
        have h1 : K.add (K.add a1 a2) (K.add b1 b2) = K.add (K.add a1 b1) (K.add a2 b2) := by
          rw [K.add_assoc a1 a2, ← K.add_assoc a2 b1, K.add_comm a2 b1, K.add_assoc b1 a2, ← K.add_assoc]
        rw [h1, K.add_assoc (K.add a1 b1), ← K.add_assoc (K.add a2 b2) c1,
            K.add_comm (K.add a2 b2) c1, K.add_assoc c1 (K.add a2 b2), ← K.add_assoc]
    | 1, _ | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5 | 3, _ | 4, _ + 1 | _ + 5, _ =>
        simp only [hirzMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_left := by
    intro i j c x y; funext idx
    match i, j with
    | 0, _ | 2, 0 | 4, 0 => simp only [hirzMul, vSmul]; exact K.mul_assoc _ _ _
    | 2, 2 =>
        simp only [hirzMul, vSmul]
        rw [K.mul_assoc, K.mul_assoc, K.mul_assoc,
            ← K.mul_assoc (natCast K.zero K.one K.add n) c,
            K.mul_comm (natCast K.zero K.one K.add n) c, K.mul_assoc c,
            K.left_distrib, K.left_distrib, f_mul_neg]
    | 1, _ | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5 | 3, _ | 4, _ + 1 | _ + 5, _ =>
        simp only [hirzMul, vSmul]; exact (f_mul_zero K c).symm
  mul_add_right := by
    intro i j x y₁ y₂; funext idx
    match i, j with
    | 0, _ | 2, 0 | 4, 0 => simp only [hirzMul, vAdd]; exact K.left_distrib _ _ _
    | 2, 2 =>
        simp only [hirzMul, vAdd]
        rw [K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib, f_neg_add]
        let a1 := K.mul (x ⟨0, by decide⟩) (y₁ ⟨1, by decide⟩)
        let a2 := K.mul (x ⟨0, by decide⟩) (y₂ ⟨1, by decide⟩)
        let b1 := K.mul (x ⟨1, by decide⟩) (y₁ ⟨0, by decide⟩)
        let b2 := K.mul (x ⟨1, by decide⟩) (y₂ ⟨0, by decide⟩)
        let c1 := K.neg (K.mul (natCast K.zero K.one K.add n) (K.mul (x ⟨1, by decide⟩) (y₁ ⟨1, by decide⟩)))
        let c2 := K.neg (K.mul (natCast K.zero K.one K.add n) (K.mul (x ⟨1, by decide⟩) (y₂ ⟨1, by decide⟩)))
        change K.add (K.add (K.add a1 a2) (K.add b1 b2)) (K.add c1 c2) =
          K.add (K.add (K.add a1 b1) c1) (K.add (K.add a2 b2) c2)
        have h1 : K.add (K.add a1 a2) (K.add b1 b2) = K.add (K.add a1 b1) (K.add a2 b2) := by
          rw [K.add_assoc a1 a2, ← K.add_assoc a2 b1, K.add_comm a2 b1, K.add_assoc b1 a2, ← K.add_assoc]
        rw [h1, K.add_assoc (K.add a1 b1), ← K.add_assoc (K.add a2 b2) c1,
            K.add_comm (K.add a2 b2) c1, K.add_assoc c1 (K.add a2 b2), ← K.add_assoc]
    | 1, _ | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5 | 3, _ | 4, _ + 1 | _ + 5, _ =>
        simp only [hirzMul, vAdd]; exact (K.zero_add K.zero).symm
  mul_smul_right := by
    intro i j c x y; funext idx
    match i, j with
    | 0, _ | 2, 0 | 4, 0 =>
        simp only [hirzMul, vSmul]; rw [← K.mul_assoc, K.mul_comm (x _) c, K.mul_assoc]
    | 2, 2 =>
        simp only [hirzMul, vSmul]
        rw [← K.mul_assoc (x _), K.mul_comm (x _) c, K.mul_assoc c,
            ← K.mul_assoc (x _), K.mul_comm (x _) c, K.mul_assoc c,
            ← K.mul_assoc (x _), K.mul_comm (x _) c, K.mul_assoc c,
            ← K.mul_assoc (natCast K.zero K.one K.add n) c,
            K.mul_comm (natCast K.zero K.one K.add n) c, K.mul_assoc c,
            K.left_distrib, K.left_distrib, f_mul_neg]
    | 1, _ | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5 | 3, _ | 4, _ + 1 | _ + 5, _ =>
        simp only [hirzMul, vSmul]; exact (f_mul_zero K c).symm
  mul_assoc := by
    intro i j k x y z; funext idx
    by_cases hsum : i + (j + k) ≤ 4
    · match i with
      | 0 =>
          match j with
          | 0 => simp only [hirzMul, castVec]; exact K.mul_assoc _ _ _
          | 1 =>
              match k with
              | 0 | 2 => exact Fin.elim0 idx
              | 1 | 3 => simp only [hirzMul, castVec, f_mul_zero]
              | _ + 4 => omega
          | 2 =>
              match k with
              | 0 => simp only [hirzMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => exact Fin.elim0 idx
              | 2 =>
                  simp only [hirzMul, castVec]
                  rw [K.left_distrib, K.left_distrib, f_mul_neg, K.mul_assoc, K.mul_assoc, K.mul_assoc,
                      f_mul_left_comm K (x ⟨0, Nat.zero_lt_one⟩) (natCast K.zero K.one K.add n)]
                  rfl
              | _ + 3 => omega
          | 3 =>
              match k with
              | 0 => exact Fin.elim0 idx
              | 1 => simp only [hirzMul, castVec, f_mul_zero]
              | _ + 2 => omega
          | 4 =>
              match k with
              | 0 => simp only [hirzMul, castVec]; exact K.mul_assoc _ _ _
              | _ + 1 => omega
          | _ + 5 => omega
      | 1 =>
          match j with
          | 0 =>
              match k with
              | 0 | 2 => exact Fin.elim0 idx
              | 1 | 3 => simp only [hirzMul, castVec]
              | _ + 4 => omega
          | 1 =>
              match k with
              | 0 | 2 => simp only [hirzMul, castVec, f_zero_mul, f_mul_zero, f_neg_zero, K.zero_add]
              | 1 => exact Fin.elim0 idx
              | _ + 3 => omega
          | 2 =>
              match k with
              | 0 => exact Fin.elim0 idx
              | 1 => simp only [hirzMul, castVec]
              | _ + 2 => omega
          | 3 =>
              match k with
              | 0 => simp only [hirzMul, castVec, f_zero_mul]
              | _ + 1 => omega
          | _ + 4 => omega
      | 2 =>
          match j with
          | 0 =>
              match k with
              | 0 => simp only [hirzMul, castVec]; exact K.mul_assoc _ _ _
              | 1 => exact Fin.elim0 idx
              | 2 => simp only [hirzMul, castVec]; rw [K.mul_assoc, K.mul_assoc, K.mul_assoc]; rfl
              | _ + 3 => omega
          | 1 =>
              match k with
              | 0 => exact Fin.elim0 idx
              | 1 => simp only [hirzMul, castVec, f_mul_zero, f_neg_zero, K.zero_add]
              | _ + 2 => omega
          | 2 =>
              match k with
              | 0 =>
                  simp only [hirzMul, castVec]
                  rw [f_right_distrib, f_right_distrib, f_neg_mul,
                      K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc]
              | _ + 1 => omega
          | _ + 3 => omega
      | 3 =>
          match j with
          | 0 =>
              match k with
              | 0 => exact Fin.elim0 idx
              | 1 => simp only [hirzMul, castVec]
              | _ + 2 => omega
          | 1 =>
              match k with
              | 0 => simp only [hirzMul, castVec, f_zero_mul]
              | _ + 1 => omega
          | _ + 2 => omega
      | 4 =>
          match j, k with
          | 0, 0 => simp only [hirzMul, castVec]; exact K.mul_assoc _ _ _
          | _ + 1, _ | _, _ + 1 => omega
      | _ + 5 => omega
    · have hz : hirzDim (i + (j + k)) = 0 := by
        match h : i + (j + k) with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact Fin.elim0 (idx.cast hz)
  mul_graded_comm := by
    intro i j x y; funext idx
    by_cases hsum : j + i ≤ 4
    · match i with
      | 0 =>
          match j with
          | 0 | 4 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [hirzMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 2 => simp only [hirzMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 1 | 3 => exact Fin.elim0 idx
          | _ + 5 => omega
      | 1 =>
          match j with
          | 0 | 2 => exact Fin.elim0 idx
          | 1 | 3 => simp only [hirzMul, castVec, vSmul, f_mul_zero]
          | _ + 4 => omega
      | 2 =>
          match j with
          | 0 => simp only [hirzMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | 1 => exact Fin.elim0 idx
          | 2 =>
              simp only [hirzMul, castVec, vSmul, signK, ↓reduceIte]
              rw [K.one_mul, K.mul_comm (x ⟨0, _⟩) (y ⟨1, _⟩), K.mul_comm (x ⟨1, _⟩) (y ⟨0, _⟩),
                  K.mul_comm (x ⟨1, _⟩) (y ⟨1, _⟩), K.add_comm (K.mul (y ⟨1, _⟩) (x ⟨0, _⟩))]
          | _ + 3 => omega
      | 3 =>
          match j with
          | 0 => exact Fin.elim0 idx
          | 1 => simp only [hirzMul, castVec, vSmul, f_mul_zero]
          | _ + 2 => omega
      | 4 =>
          match j with
          | 0 =>
              have hidx := fin1_eq_zero rfl idx; subst hidx
              simp only [hirzMul, castVec, vSmul, signK, ↓reduceIte]; rw [K.one_mul]; exact K.mul_comm _ _
          | _ + 1 => omega
      | _ + 5 => omega
    · have hz : hirzDim (j + i) = 0 := by
        match h : j + i with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact Fin.elim0 (idx.cast hz)
  mul_one_left := by
    intro j y; funext idx; simp only [hirzMul, castVec]; exact K.one_mul _
  mul_one_right := by
    intro i x; funext idx
    match i with
    | 0 | 4 =>
        have hidx := fin1_eq_zero rfl idx
        subst hidx
        simp only [hirzMul, castVec]; exact f_mul_one K _
    | 2 => simp only [hirzMul, castVec]; exact f_mul_one K _
    | 1 | 3 | _ + 5 => exact Fin.elim0 idx

private theorem hirzDim_eq_zero {k : Nat} (h : k = 1 ∨ k = 3 ∨ k ≥ 5) : hirzDim k = 0 := by
  match k with
  | 0 | 2 | 4 => omega
  | 1 | 3 | _ + 5 => rfl

private theorem part4_hirz_family (K : FieldChar0) :
    ∃ F : Nat → GradedCommAlg K hirzDim,
      ∀ n : Nat, (F n).mul = hirzMul K n ∧
        PoincareDuality K (F n) 2 ∧ HardLefschetz K (F n) 2 ∧
        GradedAlgIso K (F n) (F 0) := by
  refine ⟨fun n => hirzAlg K n, ?_⟩
  intro n
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- Poincare duality for F_n
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
    · intro i hi
      match i with
      | 0 | 4 =>
          exact isInvertible_oneByOne K K.one K.one_ne_zero _ (fun a b => by
            match a, b with | ⟨0, _⟩, ⟨0, _⟩ => simp only [pdMatrix, hirzAlg, hirzMul, castVec]; erw [stdBasis_eq_of_val]; simp only [Fin.val_cast, ↓reduceIte, K.one_mul])
      | 1 | 3 => exact isInvertible_zero K _
      | 2 =>
          -- Pairing matrix [[0, 1], [1, -n]] has inverse [[n, 1], [1, 0]]
          let nK := natCast K.zero K.one K.add n
          let Qinv : Fin 2 → Fin 2 → K.Carrier := fun a b =>
            if a.val = 0 ∧ b.val = 0 then nK
            else if a.val = 0 ∧ b.val = 1 then K.one
            else if a.val = 1 ∧ b.val = 0 then K.one
            else K.zero
          refine ⟨Qinv, ?_, ?_⟩ <;>
          · funext (a : Fin 2) (b : Fin 2)
            change finSum K 2 _ = matId K 2 a b
            dsimp [finSum]
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
                simp only [matId_eq_of_val, pdMatrix, hirzAlg, hirzMul, castVec, Qinv, nK]
                repeat erw [stdBasis_eq_of_val]
                simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero, and_true, and_false, ↓reduceIte,
                           K.one_mul, f_mul_one, f_zero_mul, f_mul_zero, K.zero_add, f_add_zero,
                           f_neg_zero, f_mul_neg, f_add_right_neg]
      | _ + 5 => omega
  · -- Hard Lefschetz for F_n with L = (n + 1) e_0 + e_1, L^2 = (n + 2) omega
    let n1 := natCast K.zero K.one K.add (n + 1)
    let L : Fin 2 → K.Carrier := fun idx => if idx.val = 0 then n1 else K.one
    refine ⟨L, ?_⟩
    intro i hi
    match i with
    | 0 =>
        have hn2 : natCast K.zero K.one K.add (n + 2) ≠ K.zero := K.char_zero (n + 2) (by omega)
        have hL2 : ∀ a b : Fin 1,
            lefschetzMatrix K (hirzAlg K n) 2 L 0 hi a b = natCast K.zero K.one K.add (n + 2) := by
          intro a b
          match a, b with
          | ⟨0, _⟩, ⟨0, _⟩ =>
              let nK := natCast K.zero K.one K.add n
              change K.mul K.one (K.add (K.add (K.mul (K.mul K.one (K.add nK K.one)) K.one)
                                               (K.mul (K.mul K.one K.one) (K.add nK K.one)))
                                        (K.neg (K.mul nK (K.mul (K.mul K.one K.one) K.one)))) =
                K.add (K.add nK K.one) K.one
              rw [K.one_mul, K.one_mul, K.one_mul, f_mul_one, K.one_mul, f_mul_one, f_mul_one]
              have hstep : K.add (K.add nK K.one) (K.neg nK) = K.one := by
                rw [K.add_comm nK K.one, K.add_assoc K.one nK (K.neg nK), f_add_right_neg, f_add_zero]
              rw [K.add_assoc (K.add nK K.one) (K.add nK K.one) (K.neg nK), hstep]
        exact isInvertible_oneByOne K (natCast K.zero K.one K.add (n + 2)) hn2 _ hL2
    | 1 => exact isInvertible_zero K _
    | 2 =>
        have hEq : lefschetzMatrix K (hirzAlg K n) 2 L 2 hi = matId K 2 := by
          funext (r : Fin 2) (c : Fin 2)
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
              dsimp [lefschetzMatrix, powL, hirzAlg]
              simp only [hirzMul, matId_eq_of_val, castVec]
              erw [stdBasis_eq_of_val]
              dsimp only [Fin.cast]
              simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, f_mul_one]
        rw [hEq]
        exact isInvertible_id K 2
    | _ + 3 => omega
  · -- GradedAlgIso K (hirzAlg K n) (hirzAlg K 0)
    let half := K.inv (K.add K.one K.one)
    let nK := natCast K.zero K.one K.add n
    let hn := K.mul half nK
    have h2hn : K.add hn hn = nK := by
      dsimp [hn, half]
      have h2 : K.add (K.inv (K.add K.one K.one)) (K.inv (K.add K.one K.one)) = K.one := by
        rw [← K.one_mul (K.inv (K.add K.one K.one)), ← f_right_distrib,
            K.mul_inv_cancel _ (f_two_ne_zero K)]
      rw [← f_right_distrib, h2, K.one_mul]
    let f2 : Fin 2 → Fin 2 → K.Carrier := fun r c =>
      if r.val = 0 ∧ c.val = 0 then K.one
      else if r.val = 0 ∧ c.val = 1 then K.neg hn
      else if r.val = 1 ∧ c.val = 1 then K.one
      else K.zero
    let f2inv : Fin 2 → Fin 2 → K.Carrier := fun r c =>
      if r.val = 0 ∧ c.val = 0 then K.one
      else if r.val = 0 ∧ c.val = 1 then hn
      else if r.val = 1 ∧ c.val = 1 then K.one
      else K.zero
    let f : (i : Nat) → Fin (hirzDim i) → Fin (hirzDim i) → K.Carrier := fun i =>
      match i with
      | 2 => f2
      | i => matId K (hirzDim i)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      match i with
      | 0 | 1 | 3 | 4 | _ + 5 => exact isInvertible_id K _
      | 2 =>
          change IsInvertible K f2
          refine ⟨f2inv, ?_, ?_⟩ <;>
          · funext (a : Fin 2) (b : Fin 2)
            change finSum K 2 _ = matId K 2 a b
            dsimp [finSum]
            match a, b with
            | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
                simp only [f2, f2inv, matId_eq_of_val,
                           Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero, and_true, and_false, ↓reduceIte,
                           K.one_mul, f_mul_one, f_zero_mul, f_mul_zero, K.zero_add, f_add_zero,
                           K.add_left_neg, f_add_right_neg]
    · exact matVec_matId K _
    · intro i j x y
      have hf2_vec : ∀ (v : Fin 2 → K.Carrier) (h0 : 0 < 2) (h1 : 1 < 2),
          matVec K f2 v ⟨0, h0⟩ = K.add (v ⟨0, h0⟩) (K.neg (K.mul hn (v ⟨1, h1⟩))) ∧
          matVec K f2 v ⟨1, h1⟩ = v ⟨1, h1⟩ := by
        intro v h0 h1
        constructor
        · dsimp [matVec, f2, finSum]
          simp [K.zero_add, K.one_mul, f_neg_mul]
        · dsimp [matVec, f2, finSum]
          simp [K.zero_add, f_zero_mul, K.one_mul]
      match i, j with
      | 0, 0 =>
          change matVec K (matId K (hirzDim 0)) (hirzMul K n 0 0 x y) =
            hirzMul K 0 0 0 (matVec K (matId K (hirzDim 0)) x) (matVec K (matId K (hirzDim 0)) y)
          rw [matVec_matId, matVec_matId, matVec_matId]; rfl
      | 0, 4 =>
          change matVec K (matId K (hirzDim 4)) (hirzMul K n 0 4 x y) =
            hirzMul K 0 0 4 (matVec K (matId K (hirzDim 0)) x) (matVec K (matId K (hirzDim 4)) y)
          rw [matVec_matId, matVec_matId, matVec_matId]; rfl
      | 4, 0 =>
          change matVec K (matId K (hirzDim 4)) (hirzMul K n 4 0 x y) =
            hirzMul K 0 4 0 (matVec K (matId K (hirzDim 4)) x) (matVec K (matId K (hirzDim 0)) y)
          rw [matVec_matId, matVec_matId, matVec_matId]; rfl
      | 0, 2 =>
          funext idx
          change matVec K f2 (hirzMul K n 0 2 x y) idx = hirzMul K 0 0 2 (matVec K (matId K (hirzDim 0)) x) (matVec K f2 y) idx
          rw [matVec_matId]
          simp only [hirzMul]
          match idx with
          | ⟨0, h0⟩ =>
              have hv := hf2_vec y h0 (by decide)
              have hv2 := hf2_vec (fun k => K.mul (x ⟨0, Nat.zero_lt_one⟩) (y k)) h0 (by decide)
              change matVec K f2 (fun k => K.mul (x ⟨0, Nat.zero_lt_one⟩) (y k)) ⟨0, h0⟩ =
                K.mul (x ⟨0, Nat.zero_lt_one⟩) (matVec K f2 y ⟨0, h0⟩)
              rw [hv2.1, hv.1, K.left_distrib, f_mul_neg,
                  ← K.mul_assoc hn, K.mul_comm hn (x _), K.mul_assoc (x _)]
          | ⟨1, h1⟩ =>
              have hv := hf2_vec y (by decide) h1
              have hv2 := hf2_vec (fun k => K.mul (x ⟨0, Nat.zero_lt_one⟩) (y k)) (by decide) h1
              change matVec K f2 (fun k => K.mul (x ⟨0, Nat.zero_lt_one⟩) (y k)) ⟨1, h1⟩ =
                K.mul (x ⟨0, Nat.zero_lt_one⟩) (matVec K f2 y ⟨1, h1⟩)
              rw [hv2.2, hv.2]
      | 2, 0 =>
          funext idx
          change matVec K f2 (hirzMul K n 2 0 x y) idx = hirzMul K 0 2 0 (matVec K f2 x) (matVec K (matId K (hirzDim 0)) y) idx
          rw [matVec_matId]
          simp only [hirzMul]
          match idx with
          | ⟨0, h0⟩ =>
              have hv := hf2_vec x h0 (by decide)
              have hv2 := hf2_vec (fun k => K.mul (x k) (y ⟨0, Nat.zero_lt_one⟩)) h0 (by decide)
              change matVec K f2 (fun k => K.mul (x k) (y ⟨0, Nat.zero_lt_one⟩)) ⟨0, h0⟩ =
                K.mul (matVec K f2 x ⟨0, h0⟩) (y ⟨0, Nat.zero_lt_one⟩)
              rw [hv2.1, hv.1, f_right_distrib, f_neg_mul, K.mul_assoc hn]
          | ⟨1, h1⟩ =>
              have hv := hf2_vec x (by decide) h1
              have hv2 := hf2_vec (fun k => K.mul (x k) (y ⟨0, Nat.zero_lt_one⟩)) (by decide) h1
              change matVec K f2 (fun k => K.mul (x k) (y ⟨0, Nat.zero_lt_one⟩)) ⟨1, h1⟩ =
                K.mul (matVec K f2 x ⟨1, h1⟩) (y ⟨0, Nat.zero_lt_one⟩)
              rw [hv2.2, hv.2]
      | 2, 2 =>
          funext idx
          change matVec K (matId K (hirzDim 4)) (hirzMul K n 2 2 x y) idx = hirzMul K 0 2 2 (matVec K f2 x) (matVec K f2 y) idx
          rw [matVec_matId]
          simp only [hirzMul, natCast]
          have hx := hf2_vec x (by decide) (by decide)
          have hy := hf2_vec y (by decide) (by decide)
          change K.add (K.add (K.mul (x ⟨0, by decide⟩) (y ⟨1, by decide⟩))
                              (K.mul (x ⟨1, by decide⟩) (y ⟨0, by decide⟩)))
                       (K.neg (K.mul nK (K.mul (x ⟨1, by decide⟩) (y ⟨1, by decide⟩)))) =
            K.add (K.add (K.mul (matVec K f2 x ⟨0, by decide⟩) (matVec K f2 y ⟨1, by decide⟩))
                         (K.mul (matVec K f2 x ⟨1, by decide⟩) (matVec K f2 y ⟨0, by decide⟩)))
                  (K.neg (K.mul K.zero (K.mul (matVec K f2 x ⟨1, by decide⟩) (matVec K f2 y ⟨1, by decide⟩))))
          rw [hx.1, hx.2, hy.1, hy.2, f_zero_mul, f_neg_zero, f_add_zero]
          rw [f_right_distrib, K.left_distrib, f_neg_mul, f_mul_neg]
          let x0 := x ⟨0, by decide⟩
          let x1 := x ⟨1, by decide⟩
          let y0 := y ⟨0, by decide⟩
          let y1 := y ⟨1, by decide⟩
          have hm1 : K.mul (K.mul hn x1) y1 = K.mul hn (K.mul x1 y1) := K.mul_assoc hn x1 y1
          have hm2 : K.mul x1 (K.mul hn y1) = K.mul hn (K.mul x1 y1) := by
            rw [← K.mul_assoc, K.mul_comm x1 hn, K.mul_assoc]
          change K.add (K.add (K.mul x0 y1) (K.mul x1 y0)) (K.neg (K.mul nK (K.mul x1 y1))) =
            K.add (K.add (K.mul x0 y1) (K.neg (K.mul (K.mul hn x1) y1)))
                  (K.add (K.mul x1 y0) (K.neg (K.mul x1 (K.mul hn y1))))
          rw [hm1, hm2, ← h2hn, f_right_distrib, f_neg_add]
          rw [K.add_assoc (K.mul x0 y1), K.add_assoc (K.mul x0 y1),
              ← K.add_assoc (K.neg (K.mul hn (K.mul x1 y1))) (K.mul x1 y0),
              K.add_comm (K.neg (K.mul hn (K.mul x1 y1))) (K.mul x1 y0),
              K.add_assoc (K.mul x1 y0)]
      | 1, _ | 3, _ =>
          funext idx
          simp only [hirzAlg, hirzMul]
          exact matVec_zero K _ idx
      | 0, 1 | 0, 3 | 0, _ + 5
      | 2, 1 | 2, 3 | 2, 4 | 2, _ + 5
      | 4, _ + 1 | _ + 5, _ =>
          funext idx
          exact Fin.elim0 (idx.cast (hirzDim_eq_zero (by omega)))

private theorem part4_int_even (m : Nat) :
    ∃ a b c d : Int, a * d - b * c = 1 ∧
      ∀ x y : Int, hirzIntForm (2 * m) (a * x + b * y) (c * x + d * y) = hirzIntForm 0 x y := by
  refine ⟨1, (m : Int), 0, 1, by omega, ?_⟩
  intro x y
  dsimp [hirzIntForm]
  rw [Int.one_mul, Int.zero_mul, Int.zero_add, Int.one_mul]
  have h1 : 2 * (x + (m : Int) * y) * y = 2 * x * y + (2 * (m : Int)) * (y * y) := by
    rw [Int.mul_add, Int.add_mul, ← Int.mul_assoc 2 (m : Int) y, Int.mul_assoc (2 * (m : Int)) y y]
  rw [h1]
  omega

private theorem part4_int_odd (m : Nat) :
    ¬ ∃ a b c d : Int,
      ∀ x y : Int, hirzIntForm 0 (a * x + b * y) (c * x + d * y) = hirzIntForm (2 * m + 1) x y := by
  rintro ⟨a, b, c, d, h⟩
  have h01 := h 0 1
  dsimp [hirzIntForm] at h01
  simp only [Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one, Int.zero_sub, Int.sub_zero] at h01
  have heven : (2 * b * d) % 2 = 0 := by
    rw [Int.mul_assoc]
    omega
  rw [h01] at heven
  omega

end OMA.P_mo_312272

theorem OMA.solution : type_of% @OMA.S_mo_312272.main :=
  ⟨⟨⟨OMA.P_mo_312272.ratQField⟩,
    OMA.P_mo_312272.part1_odd_sq_zero,
    OMA.P_mo_312272.part1_skew_even,
    OMA.P_mo_312272.part1_weil_criteria⟩,
   ⟨OMA.P_mo_312272.part2_hopf,
    OMA.P_mo_312272.part2_non_lefschetz⟩,
   ⟨OMA.P_mo_312272.part3_proj,
    OMA.P_mo_312272.part3_curve⟩,
   ⟨OMA.P_mo_312272.part4_hirz_family,
    OMA.P_mo_312272.part4_int_even,
    OMA.P_mo_312272.part4_int_odd⟩⟩
