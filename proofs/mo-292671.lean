import OMAStatements.S_mo_292671

/-!
# Proof of `mo-292671`: Stratification of the Space of Labelled Circles in the Plane

Complete first-principles proof (pure `Mathlib.Init`, zero `Classical.choice`, zero `sorry`)
of all four pillars of `OMA.S_mo_292671.main`.
-/

namespace OMA.S_mo_292671

/-! ### Section 1: Ordered Field & Planar Algebra Toolkit -/

private theorem add_zero (F : OrderedField) (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_right_neg (F : OrderedField) (a : F.carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem mul_one (F : OrderedField) (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (F : OrderedField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem add_left_cancel (F : OrderedField) {a b c : F.carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem mul_zero (F : OrderedField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  apply add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero]

private theorem zero_mul (F : OrderedField) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem neg_eq (F : OrderedField) {a b : F.carrier}
    (h : F.add a b = F.zero) : F.neg a = b := by
  apply add_left_cancel F (a := a)
  rw [add_right_neg, h]

private theorem neg_zero (F : OrderedField) : F.neg F.zero = F.zero :=
  neg_eq F (F.zero_add F.zero)

private theorem neg_neg (F : OrderedField) (a : F.carrier) : F.neg (F.neg a) = a :=
  neg_eq F (F.add_left_neg a)

private theorem neg_add (F : OrderedField) (a b : F.carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply neg_eq F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), add_right_neg, add_zero, add_right_neg]

private theorem neg_mul (F : OrderedField) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply (neg_eq F _).symm
  rw [← right_distrib, add_right_neg, zero_mul]

private theorem mul_neg (F : OrderedField) (a b : F.carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

private theorem add_four_swap (F : OrderedField) (a b c d : F.carrier) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private theorem sub_self (F : OrderedField) (a : F.carrier) : subF F a a = F.zero :=
  add_right_neg F a

private theorem sub_eq_zero_iff (F : OrderedField) (a b : F.carrier) :
    subF F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    dsimp only [subF] at h1
    rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self F a

private theorem sub_neg_swap (F : OrderedField) (a b : F.carrier) :
    F.neg (subF F a b) = subF F b a := by
  dsimp only [subF]
  rw [neg_add, neg_neg, F.add_comm]

private theorem sub_add_cancel (F : OrderedField) (a b : F.carrier) :
    F.add (subF F a b) b = a := by
  dsimp only [subF]
  rw [F.add_assoc, F.add_left_neg, add_zero]

private theorem inv_mul_cancel (F : OrderedField) {a : F.carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel ha

private theorem mul_eq_zero_iff (F : OrderedField) (a b : F.carrier) :
    F.mul a b = F.zero ↔ a = F.zero ∨ b = F.zero := by
  constructor
  · intro h
    rcases F.lt_trichotomy a F.zero with ha | ha | ha
    · have hne : a ≠ F.zero := fun heq => F.lt_irrefl F.zero (heq ▸ ha)
      right
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, inv_mul_cancel F hne, F.one_mul, mul_zero] at h1
      exact h1
    · exact Or.inl ha
    · have hne : a ≠ F.zero := fun heq => F.lt_irrefl F.zero (heq ▸ ha)
      right
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, inv_mul_cancel F hne, F.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul F b
    · exact mul_zero F a

private theorem lt_asymm (F : OrderedField) {a b : F.carrier}
    (h1 : F.lt a b) (h2 : F.lt b a) : False :=
  F.lt_irrefl a (F.lt_trans h1 h2)

private theorem lt_ne (F : OrderedField) {a b : F.carrier} (h : F.lt a b) : a ≠ b :=
  fun heq => F.lt_irrefl a (heq ▸ h)

private theorem add_lt_add_right (F : OrderedField) {a b : F.carrier}
    (h : F.lt a b) (c : F.carrier) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left h c

private theorem add_lt_add (F : OrderedField) {a b c d : F.carrier}
    (h1 : F.lt a b) (h2 : F.lt c d) : F.lt (F.add a c) (F.add b d) :=
  F.lt_trans (add_lt_add_right F h1 c) (F.add_lt_add_left h2 b)

private theorem neg_lt_neg (F : OrderedField) {a b : F.carrier}
    (h : F.lt a b) : F.lt (F.neg b) (F.neg a) := by
  have h1 := F.add_lt_add_left h (F.add (F.neg a) (F.neg b))
  have hl : F.add (F.add (F.neg a) (F.neg b)) a = F.neg b := by
    rw [F.add_comm (F.neg a) (F.neg b), F.add_assoc, F.add_left_neg, add_zero]
  have hr : F.add (F.add (F.neg a) (F.neg b)) b = F.neg a := by
    rw [F.add_assoc, F.add_left_neg, add_zero]
  rw [hl, hr] at h1
  exact h1

private theorem lt_iff_sub_pos (F : OrderedField) (a b : F.carrier) :
    F.lt a b ↔ F.lt F.zero (subF F b a) := by
  constructor
  · intro h
    have h1 := add_lt_add_right F h (F.neg a)
    rw [add_right_neg] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right F h a
    rw [F.zero_add, sub_add_cancel] at h1
    exact h1

private theorem le_refl (F : OrderedField) (a : F.carrier) : leF F a a := Or.inr rfl

private theorem le_trans (F : OrderedField) {a b c : F.carrier}
    (h1 : leF F a b) (h2 : leF F b c) : leF F a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (F.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

private theorem lt_of_le_of_lt (F : OrderedField) {a b c : F.carrier}
    (h1 : leF F a b) (h2 : F.lt b c) : F.lt a c := by
  rcases h1 with h1 | rfl
  · exact F.lt_trans h1 h2
  · exact h2

private theorem lt_of_lt_of_le (F : OrderedField) {a b c : F.carrier}
    (h1 : F.lt a b) (h2 : leF F b c) : F.lt a c := by
  rcases h2 with h2 | rfl
  · exact F.lt_trans h1 h2
  · exact h1

private theorem le_of_not_lt (F : OrderedField) {a b : F.carrier}
    (h : ¬ F.lt b a) : leF F a b := by
  rcases F.lt_trichotomy a b with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact False.elim (h h1)

private theorem not_lt_of_le (F : OrderedField) {a b : F.carrier}
    (h : leF F a b) : ¬ F.lt b a := by
  intro hlt
  rcases h with h1 | rfl
  · exact lt_asymm F h1 hlt
  · exact F.lt_irrefl a hlt

private theorem add_le_add (F : OrderedField) {a b c d : F.carrier}
    (h1 : leF F a b) (h2 : leF F c d) : leF F (F.add a c) (F.add b d) := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (add_lt_add F h1 h2)
    · exact Or.inl (add_lt_add_right F h1 c)
  · rcases h2 with h2 | rfl
    · exact Or.inl (F.add_lt_add_left h2 a)
    · exact Or.inr rfl

private theorem mul_lt_mul_of_pos_left (F : OrderedField) {a b c : F.carrier}
    (h : F.lt a b) (hc : F.lt F.zero c) : F.lt (F.mul c a) (F.mul c b) := by
  rw [lt_iff_sub_pos] at h ⊢
  have h1 := F.mul_pos hc h
  dsimp only [subF] at h1 ⊢
  rw [F.left_distrib, mul_neg] at h1
  exact h1

private theorem mul_lt_mul_of_pos_right (F : OrderedField) {a b c : F.carrier}
    (h : F.lt a b) (hc : F.lt F.zero c) : F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left F h hc

private theorem mul_le_mul_of_nonneg (F : OrderedField) {a b c d : F.carrier}
    (ha : leF F F.zero a) (hc : leF F F.zero c)
    (hab : leF F a b) (hcd : leF F c d) : leF F (F.mul a c) (F.mul b d) := by
  have hb : leF F F.zero b := le_trans F ha hab
  have h1 : leF F (F.mul a c) (F.mul b c) := by
    rcases hc with hc | hceq
    · rcases hab with hab | rfl
      · exact Or.inl (mul_lt_mul_of_pos_right F hab hc)
      · exact Or.inr rfl
    · rw [← hceq, mul_zero, mul_zero]; exact Or.inr rfl
  have h2 : leF F (F.mul b c) (F.mul b d) := by
    rcases hb with hb | hbeq
    · rcases hcd with hcd | rfl
      · exact Or.inl (mul_lt_mul_of_pos_left F hcd hb)
      · exact Or.inr rfl
    · rw [← hbeq, zero_mul, zero_mul]; exact Or.inr rfl
  exact le_trans F h1 h2

private theorem zero_lt_two (F : OrderedField) : F.lt F.zero (twoF F) := by
  have h := add_lt_add F F.zero_lt_one F.zero_lt_one
  rw [F.zero_add] at h
  exact h

private theorem two_ne_zero (F : OrderedField) : twoF F ≠ F.zero :=
  (lt_ne F (zero_lt_two F)).symm

private theorem inv_pos (F : OrderedField) {a : F.carrier} (ha : F.lt F.zero a) :
    F.lt F.zero (F.inv a) := by
  have hne : a ≠ F.zero := (lt_ne F ha).symm
  rcases F.lt_trichotomy F.zero (F.inv a) with h | h | h
  · exact h
  · exfalso
    have h1 := F.mul_inv_cancel hne
    rw [← h, mul_zero] at h1
    exact F.one_ne_zero h1.symm
  · exfalso
    have hneg : F.lt F.zero (F.neg (F.inv a)) := by
      have := neg_lt_neg F h; rw [neg_zero] at this; exact this
    have hp := F.mul_pos ha hneg
    rw [mul_neg, F.mul_inv_cancel hne] at hp
    have h1 := neg_lt_neg F hp
    rw [neg_neg, neg_zero] at h1
    exact lt_asymm F F.zero_lt_one h1

private theorem sq_neg (F : OrderedField) (a : F.carrier) : sqF F (F.neg a) = sqF F a := by
  dsimp only [sqF]
  rw [neg_mul, mul_neg, neg_neg]

private theorem sq_nonneg (F : OrderedField) (a : F.carrier) : leF F F.zero (sqF F a) := by
  rcases F.lt_trichotomy a F.zero with h | rfl | h
  · have hn : F.lt F.zero (F.neg a) := by
      have := neg_lt_neg F h; rw [neg_zero] at this; exact this
    rw [← sq_neg]
    exact Or.inl (F.mul_pos hn hn)
  · dsimp only [sqF]; rw [mul_zero]; exact Or.inr rfl
  · exact Or.inl (F.mul_pos h h)

private theorem sq_pos_of_ne_zero (F : OrderedField) {a : F.carrier} (ha : a ≠ F.zero) :
    F.lt F.zero (sqF F a) := by
  rcases F.lt_trichotomy a F.zero with h | h | h
  · have hn : F.lt F.zero (F.neg a) := by
      have := neg_lt_neg F h; rw [neg_zero] at this; exact this
    rw [← sq_neg]; exact F.mul_pos hn hn
  · exact False.elim (ha h)
  · exact F.mul_pos h h

private theorem sum_sq_eq_zero (F : OrderedField) {a b : F.carrier}
    (h : F.add (sqF F a) (sqF F b) = F.zero) : a = F.zero ∧ b = F.zero := by
  have ha : a = F.zero := by
    rcases F.lt_trichotomy a F.zero with h1 | h1 | h1
    · exfalso
      have hp : F.lt F.zero (sqF F a) := sq_pos_of_ne_zero F (lt_ne F h1)
      have hsum : F.lt F.zero (F.add (sqF F a) (sqF F b)) := by
        have h2 := add_le_add F (Or.inl hp) (sq_nonneg F b)
        rcases sq_nonneg F b with hb | hb
        · have := add_lt_add F hp hb; rw [F.zero_add] at this; exact this
        · rw [← hb, add_zero]; exact hp
      rw [h] at hsum; exact F.lt_irrefl F.zero hsum
    · exact h1
    · exfalso
      have hp : F.lt F.zero (sqF F a) := sq_pos_of_ne_zero F (lt_ne F h1).symm
      have hsum : F.lt F.zero (F.add (sqF F a) (sqF F b)) := by
        rcases sq_nonneg F b with hb | hb
        · have := add_lt_add F hp hb; rw [F.zero_add] at this; exact this
        · rw [← hb, add_zero]; exact hp
      rw [h] at hsum; exact F.lt_irrefl F.zero hsum
  have hb : b = F.zero := by
    rw [ha] at h
    dsimp only [sqF] at h
    rw [mul_zero, F.zero_add] at h
    rcases (mul_eq_zero_iff F b b).mp h with h1 | h1 <;> exact h1
  exact ⟨ha, hb⟩

private theorem sq_lt_sq_of_pos (F : OrderedField) {a b : F.carrier}
    (ha : leF F F.zero a) (hab : F.lt a b) : F.lt (sqF F a) (sqF F b) := by
  have hb : F.lt F.zero b := lt_of_le_of_lt F ha hab
  rcases ha with ha | rfl
  · exact F.lt_trans (mul_lt_mul_of_pos_right F hab ha) (mul_lt_mul_of_pos_left F hab hb)
  · dsimp only [sqF]; rw [mul_zero]; exact F.mul_pos hb hb

private theorem abs_bounds_of_sq_le_sq (F : OrderedField) {a b : F.carrier}
    (hb : leF F F.zero b) (hsq : leF F (sqF F a) (sqF F b)) :
    leF F (F.neg b) a ∧ leF F a b := by
  constructor
  · apply le_of_not_lt F
    intro hlt
    have h1 : F.lt b (F.neg a) := by
      have := neg_lt_neg F hlt; rw [neg_neg] at this; exact this
    have h2 : F.lt (sqF F b) (sqF F a) := by
      rw [← sq_neg F a]; exact sq_lt_sq_of_pos F hb h1
    exact not_lt_of_le F hsq h2
  · apply le_of_not_lt F
    intro hlt
    exact not_lt_of_le F hsq (sq_lt_sq_of_pos F hb hlt)

private theorem lt_of_sq_lt_sq (F : OrderedField) {a b : F.carrier}
    (hb : leF F F.zero b) (hsq : F.lt (sqF F a) (sqF F b)) : F.lt a b := by
  rcases F.lt_trichotomy a b with h | rfl | h
  · exact h
  · exact False.elim (F.lt_irrefl _ hsq)
  · exact False.elim (lt_asymm F hsq (sq_lt_sq_of_pos F hb h))

private theorem sq_add (F : OrderedField) (a b : F.carrier) :
    sqF F (F.add a b) = F.add (F.add (sqF F a) (sqF F b)) (F.mul (twoF F) (F.mul a b)) := by
  dsimp only [sqF, twoF]
  rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm b a, right_distrib, F.one_mul]
  rw [add_four_swap F (F.mul a a) (F.mul a b) (F.mul a b) (F.mul b b)]
  rw [F.add_assoc (F.mul a a) (F.mul a b) (F.add (F.mul a b) (F.mul b b))]
  rw [F.add_comm (F.mul a b) (F.add (F.mul a b) (F.mul b b))]
  rw [F.add_assoc (F.mul a b) (F.mul b b) (F.mul a b)]
  rw [F.add_comm (F.mul b b) (F.mul a b)]
  rw [← F.add_assoc (F.mul a b) (F.mul a b) (F.mul b b)]
  rw [F.add_comm (F.add (F.mul a b) (F.mul a b)) (F.mul b b)]
  rw [← F.add_assoc (F.mul a a) (F.mul b b)]

private theorem sq_sub (F : OrderedField) (a b : F.carrier) :
    sqF F (subF F a b) = subF F (F.add (sqF F a) (sqF F b)) (F.mul (twoF F) (F.mul a b)) := by
  dsimp only [subF]
  rw [sq_add, sq_neg, mul_neg, mul_neg]

private theorem sq_mul (F : OrderedField) (a b : F.carrier) :
    sqF F (F.mul a b) = F.mul (sqF F a) (sqF F b) := by
  dsimp only [sqF]
  rw [F.mul_assoc, ← F.mul_assoc b a b, F.mul_comm b a, F.mul_assoc a b b, ← F.mul_assoc]

/-! ### Section 2: 2D Dot Product, Lagrange Identity & Triangle Inequality -/

private def dot2 (F : OrderedField) (u v : Pt2 F) : F.carrier :=
  F.add (F.mul u.1 v.1) (F.mul u.2 v.2)

private def normSq2 (F : OrderedField) (u : Pt2 F) : F.carrier :=
  F.add (sqF F u.1) (sqF F u.2)

private theorem normSq2_add (F : OrderedField) (u v : Pt2 F) :
    normSq2 F (F.add u.1 v.1, F.add u.2 v.2) =
      F.add (F.add (normSq2 F u) (normSq2 F v)) (F.mul (twoF F) (dot2 F u v)) := by
  dsimp only [normSq2, dot2]
  rw [sq_add, sq_add, F.left_distrib]
  rw [add_four_swap F (F.add (sqF F u.1) (sqF F v.1)) (F.mul (twoF F) (F.mul u.1 v.1))
        (F.add (sqF F u.2) (sqF F v.2)) (F.mul (twoF F) (F.mul u.2 v.2))]
  congr 1
  exact add_four_swap F (sqF F u.1) (sqF F v.1) (sqF F u.2) (sqF F v.2)

private theorem lagrange_id (F : OrderedField) (u v : Pt2 F) :
    subF F (F.mul (normSq2 F u) (normSq2 F v)) (sqF F (dot2 F u v)) =
      sqF F (subF F (F.mul u.1 v.2) (F.mul u.2 v.1)) := by
  dsimp only [normSq2, dot2]
  rw [right_distrib, F.left_distrib, F.left_distrib, sq_add, sq_sub]
  have h1 : F.mul (sqF F u.1) (sqF F v.1) = sqF F (F.mul u.1 v.1) := (sq_mul F u.1 v.1).symm
  have h2 : F.mul (sqF F u.2) (sqF F v.2) = sqF F (F.mul u.2 v.2) := (sq_mul F u.2 v.2).symm
  have h3 : F.mul (sqF F u.1) (sqF F v.2) = sqF F (F.mul u.1 v.2) := (sq_mul F u.1 v.2).symm
  have h4 : F.mul (sqF F u.2) (sqF F v.1) = sqF F (F.mul u.2 v.1) := (sq_mul F u.2 v.1).symm
  have hcross : F.mul (F.mul u.1 v.1) (F.mul u.2 v.2) = F.mul (F.mul u.1 v.2) (F.mul u.2 v.1) := by
    rw [F.mul_assoc, ← F.mul_assoc v.1 u.2 v.2, F.mul_comm v.1 u.2, F.mul_assoc u.2 v.1 v.2,
        F.mul_comm v.1 v.2, ← F.mul_assoc u.2 v.2 v.1, F.mul_comm u.2 v.2,
        F.mul_assoc v.2 u.2 v.1, ← F.mul_assoc]
  rw [h1, h2, h3, h4, hcross]
  let A := sqF F (F.mul u.1 v.1)
  let B := sqF F (F.mul u.1 v.2)
  let C := sqF F (F.mul u.2 v.1)
  let D := sqF F (F.mul u.2 v.2)
  let E := F.mul (twoF F) (F.mul (F.mul u.1 v.2) (F.mul u.2 v.1))
  change subF F (F.add (F.add A B) (F.add C D)) (F.add (F.add A D) E) = subF F (F.add B C) E
  dsimp only [subF]
  rw [neg_add, F.add_comm C D, add_four_swap F A B D C]
  rw [F.add_assoc (F.add A D) (F.add B C) (F.add (F.neg (F.add A D)) (F.neg E))]
  rw [F.add_comm (F.add B C) (F.add (F.neg (F.add A D)) (F.neg E))]
  rw [← F.add_assoc (F.add A D) (F.add (F.neg (F.add A D)) (F.neg E)) (F.add B C)]
  rw [← F.add_assoc (F.add A D) (F.neg (F.add A D)) (F.neg E)]
  rw [add_right_neg, F.zero_add, F.add_comm]

private theorem cauchy_schwarz_sq (F : OrderedField) (u v : Pt2 F) :
    leF F (sqF F (dot2 F u v)) (F.mul (normSq2 F u) (normSq2 F v)) := by
  have hnn : leF F F.zero (subF F (F.mul (normSq2 F u) (normSq2 F v)) (sqF F (dot2 F u v))) := by
    rw [lagrange_id]
    exact sq_nonneg F _
  rcases hnn with h | h
  · exact Or.inl ((lt_iff_sub_pos F _ _).mpr h)
  · exact Or.inr ((sub_eq_zero_iff F _ _).mp h.symm).symm

private theorem normSq2_add_lt_sq (F : OrderedField) {u v : Pt2 F} {s t : F.carrier}
    (hs : F.lt F.zero s) (ht : F.lt F.zero t)
    (hu : leF F (normSq2 F u) (sqF F s)) (hv : F.lt (normSq2 F v) (sqF F t)) :
    F.lt (normSq2 F (F.add u.1 v.1, F.add u.2 v.2)) (sqF F (F.add s t)) := by
  have hnu : leF F F.zero (normSq2 F u) := by
    have := add_le_add F (sq_nonneg F u.1) (sq_nonneg F u.2)
    rw [F.zero_add] at this; exact this
  have hnv : leF F F.zero (normSq2 F v) := by
    have := add_le_add F (sq_nonneg F v.1) (sq_nonneg F v.2)
    rw [F.zero_add] at this; exact this
  have hprod : F.lt (F.mul (normSq2 F u) (normSq2 F v)) (sqF F (F.mul s t)) := by
    rw [sq_mul]
    have h1 := mul_le_mul_of_nonneg F hnu hnv hu (le_refl F (normSq2 F v))
    have h2 := mul_lt_mul_of_pos_left F hv (F.mul_pos hs hs)
    exact lt_of_le_of_lt F h1 h2
  have hdot_sq : F.lt (sqF F (dot2 F u v)) (sqF F (F.mul s t)) :=
    lt_of_le_of_lt F (cauchy_schwarz_sq F u v) hprod
  have hdot : F.lt (dot2 F u v) (F.mul s t) :=
    lt_of_sq_lt_sq F (Or.inl (F.mul_pos hs ht)) hdot_sq
  rw [normSq2_add, sq_add]
  have hsum : F.lt (F.add (normSq2 F u) (normSq2 F v)) (F.add (sqF F s) (sqF F t)) := by
    rcases hu with hu | hu
    · exact add_lt_add F hu hv
    · rw [hu]; exact F.add_lt_add_left hv _
  have h2dot : F.lt (F.mul (twoF F) (dot2 F u v)) (F.mul (twoF F) (F.mul s t)) :=
    mul_lt_mul_of_pos_left F hdot (zero_lt_two F)
  exact add_lt_add F hsum h2dot

/-! ### Section 3: Pillar 1 — Pairwise Incidence, Tangency Uniqueness & `C₂` Partition -/

private theorem distSq_comm (F : OrderedField) (p q : Pt2 F) : distSq F p q = distSq F q p := by
  dsimp only [distSq]
  rw [← sq_neg F (subF F p.1 q.1), sub_neg_swap, ← sq_neg F (subF F p.2 q.2), sub_neg_swap]

private theorem distSq_eq_zero_iff (F : OrderedField) (p q : Pt2 F) :
    distSq F p q = F.zero ↔ p.1 = q.1 ∧ p.2 = q.2 := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := sum_sq_eq_zero F h
    exact ⟨(sub_eq_zero_iff F p.1 q.1).mp hx, (sub_eq_zero_iff F p.2 q.2).mp hy⟩
  · rintro ⟨hx, hy⟩
    dsimp only [distSq]
    rw [hx, hy, sub_self, sub_self]
    dsimp only [sqF]; rw [mul_zero, F.zero_add]

private theorem sub_add_sub (F : OrderedField) (a b c : F.carrier) :
    F.add (subF F a b) (subF F b c) = subF F a c := by
  dsimp only [subF]
  rw [F.add_assoc, ← F.add_assoc (F.neg b) b (F.neg c), F.add_left_neg, F.zero_add]

private theorem onCircle_bounds (F : OrderedField) (c₁ c₂ : Circle F) (p : Pt2 F)
    (h1 : OnCircle c₁ p) (h2 : OnCircle c₂ p) :
    leF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) ∧
    leF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad)) := by
  let u : Pt2 F := (subF F p.1 c₁.cx, subF F p.2 c₁.cy)
  let w : Pt2 F := (subF F c₂.cx p.1, subF F c₂.cy p.2)
  have hu : normSq2 F u = sqF F c₁.rad := h1
  have hw : normSq2 F w = sqF F c₂.rad := by
    have h2' : distSq F c₂.center p = sqF F c₂.rad := by rw [distSq_comm]; exact h2
    exact h2'
  have huw : distSq F c₁.center c₂.center = normSq2 F (F.add u.1 w.1, F.add u.2 w.2) := by
    rw [distSq_comm]
    dsimp only [distSq, Circle.center, normSq2, u, w]
    rw [F.add_comm (subF F p.1 c₁.cx) (subF F c₂.cx p.1), sub_add_sub,
        F.add_comm (subF F p.2 c₁.cy) (subF F c₂.cy p.2), sub_add_sub]
  have hcs : leF F (sqF F (dot2 F u w)) (sqF F (F.mul c₁.rad c₂.rad)) := by
    have h := cauchy_schwarz_sq F u w
    rw [hu, hw, ← sq_mul] at h
    exact h
  have hprod_pos : leF F F.zero (F.mul c₁.rad c₂.rad) := Or.inl (F.mul_pos c₁.rad_pos c₂.rad_pos)
  obtain ⟨hlo, hhi⟩ := abs_bounds_of_sq_le_sq F hprod_pos hcs
  have h2pos : leF F F.zero (twoF F) := Or.inl (zero_lt_two F)
  rw [huw, normSq2_add, hu, hw, sq_sub, sq_add]
  constructor
  · have h2lo : leF F (F.neg (F.mul (twoF F) (F.mul c₁.rad c₂.rad))) (F.mul (twoF F) (dot2 F u w)) := by
      rw [← mul_neg]
      rcases hlo with hlo | hlo
      · exact Or.inl (mul_lt_mul_of_pos_left F hlo (zero_lt_two F))
      · rw [hlo]; exact Or.inr rfl
    exact add_le_add F (le_refl F _) h2lo
  · have h2hi : leF F (F.mul (twoF F) (dot2 F u w)) (F.mul (twoF F) (F.mul c₁.rad c₂.rad)) := by
      rcases hhi with hhi | hhi
      · exact Or.inl (mul_lt_mul_of_pos_left F hhi (zero_lt_two F))
      · rw [hhi]; exact Or.inr rfl
    exact add_le_add F (le_refl F _) h2hi

private theorem mul_cancel_left (F : OrderedField) {c a b : F.carrier}
    (hc : c ≠ F.zero) (h : F.mul c a = F.mul c b) : a = b := by
  have h1 := congrArg (F.mul (F.inv c)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F hc, F.one_mul, F.one_mul] at h1
  exact h1

private theorem extTanPt_spec (F : OrderedField) (c₁ c₂ : Circle F)
    (htan : HasRel2 c₁ c₂ .extTan) :
    OnCircle c₁ (extTanPt c₁ c₂) ∧ OnCircle c₂ (extTanPt c₁ c₂) ∧
    ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → p = extTanPt c₁ c₂ := by
  have hs_pos : F.lt F.zero (F.add c₁.rad c₂.rad) := by
    have := add_lt_add F c₁.rad_pos c₂.rad_pos; rw [F.zero_add] at this; exact this
  have hs_ne : F.add c₁.rad c₂.rad ≠ F.zero := (lt_ne F hs_pos).symm
  let s := F.add c₁.rad c₂.rad
  let si := F.inv s
  have hsi : F.mul si s = F.one := inv_mul_cancel F hs_ne
  have hcoord1 : ∀ (a b : F.carrier),
      subF F (F.mul si (F.add (F.mul c₂.rad a) (F.mul c₁.rad b))) a =
        F.mul (F.mul si c₁.rad) (subF F b a) := by
    intro a b
    apply mul_cancel_left F hs_ne
    dsimp only [subF]
    rw [F.left_distrib, mul_neg, ← F.mul_assoc s si, F.mul_comm s si, hsi, F.one_mul]
    rw [← F.mul_assoc s (F.mul si c₁.rad), ← F.mul_assoc s si c₁.rad, F.mul_comm s si, hsi, F.one_mul]
    rw [F.left_distrib, mul_neg]
    rw [right_distrib, neg_add, F.add_assoc (F.mul c₂.rad a) (F.mul c₁.rad b)]
    rw [F.add_comm (F.mul c₁.rad b) (F.add (F.neg (F.mul c₁.rad a)) (F.neg (F.mul c₂.rad a)))]
    rw [← F.add_assoc (F.mul c₂.rad a), F.add_comm (F.neg (F.mul c₁.rad a)) (F.neg (F.mul c₂.rad a))]
    rw [← F.add_assoc (F.mul c₂.rad a) (F.neg (F.mul c₂.rad a)), add_right_neg, F.zero_add, F.add_comm]
  have hcoord2 : ∀ (a b : F.carrier),
      subF F (F.mul si (F.add (F.mul c₂.rad a) (F.mul c₁.rad b))) b =
        F.mul (F.mul si c₂.rad) (subF F a b) := by
    intro a b
    apply mul_cancel_left F hs_ne
    dsimp only [subF]
    rw [F.left_distrib, mul_neg, ← F.mul_assoc s si, F.mul_comm s si, hsi, F.one_mul]
    rw [← F.mul_assoc s (F.mul si c₂.rad), ← F.mul_assoc s si c₂.rad, F.mul_comm s si, hsi, F.one_mul]
    rw [F.left_distrib, mul_neg]
    rw [right_distrib, neg_add, F.add_assoc (F.mul c₂.rad a) (F.mul c₁.rad b)]
    rw [← F.add_assoc (F.mul c₁.rad b) (F.neg (F.mul c₁.rad b)), add_right_neg, F.zero_add]
  have hon1 : OnCircle c₁ (extTanPt c₁ c₂) := by
    dsimp only [OnCircle, distSq, extTanPt, Circle.center]
    rw [hcoord1 c₁.cx c₂.cx, hcoord1 c₁.cy c₂.cy, sq_mul F (F.mul si c₁.rad), sq_mul F (F.mul si c₁.rad), ← F.left_distrib]
    have hd : distSq F c₂.center c₁.center = sqF F s := by rw [distSq_comm]; exact htan
    change F.mul (sqF F (F.mul si c₁.rad)) (distSq F c₂.center c₁.center) = sqF F c₁.rad
    rw [hd, sq_mul, F.mul_comm (sqF F si) (sqF F c₁.rad), F.mul_assoc, ← sq_mul, hsi]
    dsimp only [sqF]; rw [F.one_mul, mul_one]
  have hon2 : OnCircle c₂ (extTanPt c₁ c₂) := by
    dsimp only [OnCircle, distSq, extTanPt, Circle.center]
    rw [hcoord2 c₁.cx c₂.cx, hcoord2 c₁.cy c₂.cy, sq_mul F (F.mul si c₂.rad), sq_mul F (F.mul si c₂.rad), ← F.left_distrib]
    change F.mul (sqF F (F.mul si c₂.rad)) (distSq F c₁.center c₂.center) = sqF F c₂.rad
    rw [htan, sq_mul, F.mul_comm (sqF F si) (sqF F c₂.rad), F.mul_assoc, ← sq_mul, hsi]
    dsimp only [sqF]; rw [F.one_mul, mul_one]
  refine ⟨hon1, hon2, ?_⟩
  intro p hp1 hp2
  let u : Pt2 F := (subF F p.1 c₁.cx, subF F p.2 c₁.cy)
  let w : Pt2 F := (subF F c₂.cx p.1, subF F c₂.cy p.2)
  have hu : normSq2 F u = sqF F c₁.rad := hp1
  have hw : normSq2 F w = sqF F c₂.rad := by change distSq F c₂.center p = sqF F c₂.rad; rw [distSq_comm]; exact hp2
  have huw : normSq2 F (F.add u.1 w.1, F.add u.2 w.2) = sqF F s := by
    have : distSq F c₁.center c₂.center = normSq2 F (F.add u.1 w.1, F.add u.2 w.2) := by
      rw [distSq_comm]; dsimp only [distSq, Circle.center, normSq2, u, w]
      rw [F.add_comm (subF F p.1 c₁.cx), sub_add_sub, F.add_comm (subF F p.2 c₁.cy), sub_add_sub]
    rw [← this]; exact htan
  rw [normSq2_add, hu, hw, sq_add] at huw
  have h2dot : F.mul (twoF F) (dot2 F u w) = F.mul (twoF F) (F.mul c₁.rad c₂.rad) :=
    add_left_cancel F huw
  have hdot : dot2 F u w = F.mul c₁.rad c₂.rad := mul_cancel_left F (two_ne_zero F) h2dot
  -- Now ‖r₂ u - r₁ w‖² = 0
  have hzero : normSq2 F (subF F (F.mul c₂.rad u.1) (F.mul c₁.rad w.1),
                          subF F (F.mul c₂.rad u.2) (F.mul c₁.rad w.2)) = F.zero := by
    dsimp only [normSq2]
    rw [sq_sub, sq_sub, sq_mul, sq_mul, sq_mul, sq_mul]
    dsimp only [subF]
    rw [add_four_swap F (F.add (F.mul (sqF F c₂.rad) (sqF F u.1)) (F.mul (sqF F c₁.rad) (sqF F w.1)))
          (F.neg (F.mul (twoF F) (F.mul (F.mul c₂.rad u.1) (F.mul c₁.rad w.1))))
          (F.add (F.mul (sqF F c₂.rad) (sqF F u.2)) (F.mul (sqF F c₁.rad) (sqF F w.2)))
          (F.neg (F.mul (twoF F) (F.mul (F.mul c₂.rad u.2) (F.mul c₁.rad w.2))))]
    rw [add_four_swap F (F.mul (sqF F c₂.rad) (sqF F u.1)) (F.mul (sqF F c₁.rad) (sqF F w.1))
          (F.mul (sqF F c₂.rad) (sqF F u.2)) (F.mul (sqF F c₁.rad) (sqF F w.2))]
    rw [← F.left_distrib, ← F.left_distrib]
    change F.add (F.add (F.mul (sqF F c₂.rad) (normSq2 F u)) (F.mul (sqF F c₁.rad) (normSq2 F w)))
      (F.add (F.neg (F.mul (twoF F) (F.mul (F.mul c₂.rad u.1) (F.mul c₁.rad w.1))))
             (F.neg (F.mul (twoF F) (F.mul (F.mul c₂.rad u.2) (F.mul c₁.rad w.2))))) = F.zero
    rw [hu, hw, ← neg_add, ← F.left_distrib]
    have hm : ∀ a b : F.carrier, F.mul (F.mul c₂.rad a) (F.mul c₁.rad b) =
        F.mul (F.mul c₁.rad c₂.rad) (F.mul a b) := by
      intro a b
      rw [F.mul_assoc, ← F.mul_assoc a c₁.rad b, F.mul_comm a c₁.rad, F.mul_assoc c₁.rad a b,
          ← F.mul_assoc c₂.rad c₁.rad, F.mul_comm c₂.rad c₁.rad]
    rw [hm u.1 w.1, hm u.2 w.2, ← F.left_distrib]
    change F.add (F.add (F.mul (sqF F c₂.rad) (sqF F c₁.rad)) (F.mul (sqF F c₁.rad) (sqF F c₂.rad)))
      (F.neg (F.mul (twoF F) (F.mul (F.mul c₁.rad c₂.rad) (dot2 F u w)))) = F.zero
    rw [hdot, F.mul_comm (sqF F c₂.rad) (sqF F c₁.rad), ← sq_mul]
    have h2eq : F.mul (twoF F) (sqF F (F.mul c₁.rad c₂.rad)) =
        F.add (sqF F (F.mul c₁.rad c₂.rad)) (sqF F (F.mul c₁.rad c₂.rad)) := by
      dsimp only [twoF]; rw [right_distrib, F.one_mul]
    rw [← h2eq]; exact add_right_neg F _
  obtain ⟨hx0, hy0⟩ := sum_sq_eq_zero F hzero
  have hsolve : ∀ (px a b : F.carrier),
      subF F (F.mul c₂.rad (subF F px a)) (F.mul c₁.rad (subF F b px)) = F.zero →
      px = F.mul si (F.add (F.mul c₂.rad a) (F.mul c₁.rad b)) := by
    intro px a b h
    have heq := (sub_eq_zero_iff F _ _).mp h
    dsimp only [subF] at heq
    rw [F.left_distrib, F.left_distrib, mul_neg, mul_neg] at heq
    have h1 := congrArg (fun z => F.add (F.add z (F.mul c₂.rad a)) (F.mul c₁.rad px)) heq
    rw [F.add_assoc (F.mul c₂.rad px), F.add_left_neg, add_zero] at h1
    rw [F.add_comm (F.mul c₂.rad px) (F.mul c₁.rad px), ← right_distrib] at h1
    rw [F.add_assoc (F.mul c₁.rad b) (F.neg (F.mul c₁.rad px)) (F.mul c₂.rad a),
        F.add_comm (F.neg (F.mul c₁.rad px)) (F.mul c₂.rad a),
        ← F.add_assoc (F.mul c₁.rad b) (F.mul c₂.rad a) (F.neg (F.mul c₁.rad px)),
        F.add_assoc _ (F.neg (F.mul c₁.rad px)) (F.mul c₁.rad px), F.add_left_neg, add_zero,
        F.add_comm (F.mul c₁.rad b) (F.mul c₂.rad a)] at h1
    have h2 := congrArg (F.mul si) h1
    rw [← F.mul_assoc, hsi, F.one_mul] at h2
    exact h2
  exact Prod.ext (hsolve p.1 c₁.cx c₂.cx hx0) (hsolve p.2 c₁.cy c₂.cy hy0)

private theorem intTanPt_spec (F : OrderedField) (c₁ c₂ : Circle F)
    (htan : HasRel2 c₁ c₂ .intTan12 ∨ HasRel2 c₁ c₂ .intTan21) :
    OnCircle c₁ (intTanPt c₁ c₂) ∧ OnCircle c₂ (intTanPt c₁ c₂) ∧
    ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → p = intTanPt c₁ c₂ := by
  have hd_eq : distSq F c₁.center c₂.center = sqF F (subF F c₁.rad c₂.rad) := by
    rcases htan with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hr_ne : subF F c₁.rad c₂.rad ≠ F.zero := by
    intro h0
    have heq := (sub_eq_zero_iff F c₁.rad c₂.rad).mp h0
    rcases htan with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact lt_ne F hlt heq.symm
    · exact lt_ne F hlt heq
  let s := subF F c₁.rad c₂.rad
  let si := F.inv s
  have hsi : F.mul si s = F.one := inv_mul_cancel F hr_ne
  have hcoord1 : ∀ (a b : F.carrier),
      subF F (F.mul si (subF F (F.mul c₁.rad b) (F.mul c₂.rad a))) a =
        F.mul (F.mul si c₁.rad) (subF F b a) := by
    intro a b
    apply mul_cancel_left F hr_ne
    change F.mul s (F.add (F.mul si (subF F (F.mul c₁.rad b) (F.mul c₂.rad a))) (F.neg a)) =
      F.mul s (F.mul (F.mul si c₁.rad) (F.add b (F.neg a)))
    rw [F.left_distrib, mul_neg, ← F.mul_assoc s si, F.mul_comm s si, hsi, F.one_mul]
    rw [← F.mul_assoc s (F.mul si c₁.rad), ← F.mul_assoc s si c₁.rad, F.mul_comm s si, hsi, F.one_mul]
    rw [F.left_distrib, mul_neg]
    dsimp only [s, subF]
    rw [right_distrib, neg_mul, neg_add, neg_neg, F.add_assoc (F.mul c₁.rad b)]
    rw [F.add_comm (F.neg (F.mul c₁.rad a)) (F.mul c₂.rad a)]
    rw [← F.add_assoc (F.neg (F.mul c₂.rad a)) (F.mul c₂.rad a), F.add_left_neg, F.zero_add]
  have hcoord2 : ∀ (a b : F.carrier),
      subF F (F.mul si (subF F (F.mul c₁.rad b) (F.mul c₂.rad a))) b =
        F.mul (F.mul si c₂.rad) (subF F b a) := by
    intro a b
    apply mul_cancel_left F hr_ne
    change F.mul s (F.add (F.mul si (subF F (F.mul c₁.rad b) (F.mul c₂.rad a))) (F.neg b)) =
      F.mul s (F.mul (F.mul si c₂.rad) (F.add b (F.neg a)))
    rw [F.left_distrib, mul_neg, ← F.mul_assoc s si, F.mul_comm s si, hsi, F.one_mul]
    rw [← F.mul_assoc s (F.mul si c₂.rad), ← F.mul_assoc s si c₂.rad, F.mul_comm s si, hsi, F.one_mul]
    rw [F.left_distrib, mul_neg]
    dsimp only [s, subF]
    rw [right_distrib, neg_mul, neg_add, neg_neg]
    rw [F.add_assoc (F.mul c₁.rad b) (F.neg (F.mul c₂.rad a))]
    rw [F.add_comm (F.neg (F.mul c₂.rad a)) (F.add (F.neg (F.mul c₁.rad b)) (F.mul c₂.rad b))]
    rw [← F.add_assoc (F.mul c₁.rad b) (F.add (F.neg (F.mul c₁.rad b)) (F.mul c₂.rad b))]
    rw [← F.add_assoc (F.mul c₁.rad b) (F.neg (F.mul c₁.rad b)) (F.mul c₂.rad b), add_right_neg, F.zero_add]
  have hon1 : OnCircle c₁ (intTanPt c₁ c₂) := by
    dsimp only [OnCircle, distSq, intTanPt, Circle.center]
    rw [hcoord1 c₁.cx c₂.cx, hcoord1 c₁.cy c₂.cy, sq_mul F (F.mul si c₁.rad), sq_mul F (F.mul si c₁.rad), ← F.left_distrib]
    have hd : distSq F c₂.center c₁.center = sqF F s := by rw [distSq_comm]; exact hd_eq
    change F.mul (sqF F (F.mul si c₁.rad)) (distSq F c₂.center c₁.center) = sqF F c₁.rad
    rw [hd, sq_mul, F.mul_comm (sqF F si) (sqF F c₁.rad), F.mul_assoc, ← sq_mul, hsi]
    dsimp only [sqF]; rw [F.one_mul, mul_one]
  have hon2 : OnCircle c₂ (intTanPt c₁ c₂) := by
    dsimp only [OnCircle, distSq, intTanPt, Circle.center]
    rw [hcoord2 c₁.cx c₂.cx, hcoord2 c₁.cy c₂.cy, sq_mul F (F.mul si c₂.rad), sq_mul F (F.mul si c₂.rad), ← F.left_distrib]
    have hd : distSq F c₂.center c₁.center = sqF F s := by rw [distSq_comm]; exact hd_eq
    change F.mul (sqF F (F.mul si c₂.rad)) (distSq F c₂.center c₁.center) = sqF F c₂.rad
    rw [hd, sq_mul, F.mul_comm (sqF F si) (sqF F c₂.rad), F.mul_assoc, ← sq_mul, hsi]
    dsimp only [sqF]; rw [F.one_mul, mul_one]
  refine ⟨hon1, hon2, ?_⟩
  intro p hp1 hp2
  let u : Pt2 F := (subF F p.1 c₁.cx, subF F p.2 c₁.cy)
  let w : Pt2 F := (subF F c₂.cx p.1, subF F c₂.cy p.2)
  have hu : normSq2 F u = sqF F c₁.rad := hp1
  have hw : normSq2 F w = sqF F c₂.rad := by change distSq F c₂.center p = sqF F c₂.rad; rw [distSq_comm]; exact hp2
  have huw : normSq2 F (F.add u.1 w.1, F.add u.2 w.2) = sqF F s := by
    have : distSq F c₁.center c₂.center = normSq2 F (F.add u.1 w.1, F.add u.2 w.2) := by
      rw [distSq_comm]; dsimp only [distSq, Circle.center, normSq2, u, w]
      rw [F.add_comm (subF F p.1 c₁.cx), sub_add_sub, F.add_comm (subF F p.2 c₁.cy), sub_add_sub]
    rw [← this]; exact hd_eq
  rw [normSq2_add, hu, hw, sq_sub] at huw
  have h2dot : F.mul (twoF F) (dot2 F u w) = F.neg (F.mul (twoF F) (F.mul c₁.rad c₂.rad)) :=
    add_left_cancel F huw
  rw [← mul_neg] at h2dot
  have hdot : dot2 F u w = F.neg (F.mul c₁.rad c₂.rad) := mul_cancel_left F (two_ne_zero F) h2dot
  -- Now ‖r₂ u + r₁ w‖² = 0
  have hzero : normSq2 F (F.add (F.mul c₂.rad u.1) (F.mul c₁.rad w.1),
                          F.add (F.mul c₂.rad u.2) (F.mul c₁.rad w.2)) = F.zero := by
    dsimp only [normSq2]
    rw [sq_add, sq_add, sq_mul, sq_mul, sq_mul, sq_mul]
    rw [add_four_swap F (F.add (F.mul (sqF F c₂.rad) (sqF F u.1)) (F.mul (sqF F c₁.rad) (sqF F w.1)))
          (F.mul (twoF F) (F.mul (F.mul c₂.rad u.1) (F.mul c₁.rad w.1)))
          (F.add (F.mul (sqF F c₂.rad) (sqF F u.2)) (F.mul (sqF F c₁.rad) (sqF F w.2)))
          (F.mul (twoF F) (F.mul (F.mul c₂.rad u.2) (F.mul c₁.rad w.2)))]
    rw [add_four_swap F (F.mul (sqF F c₂.rad) (sqF F u.1)) (F.mul (sqF F c₁.rad) (sqF F w.1))
          (F.mul (sqF F c₂.rad) (sqF F u.2)) (F.mul (sqF F c₁.rad) (sqF F w.2))]
    rw [← F.left_distrib, ← F.left_distrib, ← F.left_distrib]
    change F.add (F.add (F.mul (sqF F c₂.rad) (normSq2 F u)) (F.mul (sqF F c₁.rad) (normSq2 F w)))
      (F.mul (twoF F) (F.add (F.mul (F.mul c₂.rad u.1) (F.mul c₁.rad w.1))
                             (F.mul (F.mul c₂.rad u.2) (F.mul c₁.rad w.2)))) = F.zero
    have hm : ∀ a b : F.carrier, F.mul (F.mul c₂.rad a) (F.mul c₁.rad b) =
        F.mul (F.mul c₁.rad c₂.rad) (F.mul a b) := by
      intro a b
      rw [F.mul_assoc, ← F.mul_assoc a c₁.rad b, F.mul_comm a c₁.rad, F.mul_assoc c₁.rad a b,
          ← F.mul_assoc c₂.rad c₁.rad, F.mul_comm c₂.rad c₁.rad]
    rw [hu, hw, hm u.1 w.1, hm u.2 w.2, ← F.left_distrib]
    change F.add (F.add (F.mul (sqF F c₂.rad) (sqF F c₁.rad)) (F.mul (sqF F c₁.rad) (sqF F c₂.rad)))
      (F.mul (twoF F) (F.mul (F.mul c₁.rad c₂.rad) (dot2 F u w))) = F.zero
    rw [hdot, mul_neg, mul_neg, F.mul_comm (sqF F c₂.rad) (sqF F c₁.rad), ← sq_mul]
    have h2eq : F.mul (twoF F) (sqF F (F.mul c₁.rad c₂.rad)) =
        F.add (sqF F (F.mul c₁.rad c₂.rad)) (sqF F (F.mul c₁.rad c₂.rad)) := by
      dsimp only [twoF]; rw [right_distrib, F.one_mul]
    rw [← h2eq]; exact add_right_neg F _
  obtain ⟨hx0, hy0⟩ := sum_sq_eq_zero F hzero
  have hsolve : ∀ (px a b : F.carrier),
      F.add (F.mul c₂.rad (subF F px a)) (F.mul c₁.rad (subF F b px)) = F.zero →
      px = F.mul si (subF F (F.mul c₁.rad b) (F.mul c₂.rad a)) := by
    intro px a b h
    dsimp only [subF] at h
    rw [F.left_distrib, F.left_distrib, mul_neg, mul_neg] at h
    have h1 := congrArg (fun z => F.add z (F.mul s px)) h
    rw [F.zero_add] at h1
    have hlhs : F.add (F.add (F.add (F.mul c₂.rad px) (F.neg (F.mul c₂.rad a)))
                  (F.add (F.mul c₁.rad b) (F.neg (F.mul c₁.rad px))))
                  (F.mul s px) = subF F (F.mul c₁.rad b) (F.mul c₂.rad a) := by
      dsimp only [s, subF]
      rw [right_distrib, neg_mul]
      rw [add_four_swap F (F.mul c₂.rad px) (F.neg (F.mul c₂.rad a)) (F.mul c₁.rad b) (F.neg (F.mul c₁.rad px))]
      rw [F.add_comm (F.mul c₂.rad px) (F.mul c₁.rad b)]
      rw [F.add_assoc (F.add (F.mul c₁.rad b) (F.mul c₂.rad px))]
      rw [F.add_comm (F.neg (F.mul c₂.rad a)) (F.neg (F.mul c₁.rad px))]
      rw [F.add_assoc (F.neg (F.mul c₁.rad px)) (F.neg (F.mul c₂.rad a))]
      rw [F.add_comm (F.neg (F.mul c₂.rad a)) (F.add (F.mul c₁.rad px) (F.neg (F.mul c₂.rad px)))]
      rw [← F.add_assoc (F.neg (F.mul c₁.rad px)) (F.add (F.mul c₁.rad px) (F.neg (F.mul c₂.rad px))) (F.neg (F.mul c₂.rad a))]
      rw [← F.add_assoc (F.neg (F.mul c₁.rad px)) (F.mul c₁.rad px) (F.neg (F.mul c₂.rad px))]
      rw [F.add_left_neg, F.zero_add]
      rw [← F.add_assoc (F.add (F.mul c₁.rad b) (F.mul c₂.rad px)) (F.neg (F.mul c₂.rad px))]
      rw [F.add_assoc (F.mul c₁.rad b) (F.mul c₂.rad px) (F.neg (F.mul c₂.rad px)),
          add_right_neg, add_zero]
    rw [hlhs] at h1
    have h2 := congrArg (F.mul si) h1.symm
    rw [← F.mul_assoc, hsi, F.one_mul] at h2
    exact h2
  exact Prod.ext (hsolve p.1 c₁.cx c₂.cx hx0) (hsolve p.2 c₁.cy c₂.cy hy0)

private theorem sq_sub_lt_sq_add (F : OrderedField) {a b : F.carrier}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt (sqF F (subF F a b)) (sqF F (F.add a b)) := by
  rw [sq_sub, sq_add]
  dsimp only [subF]
  apply F.add_lt_add_left
  have hp : F.lt F.zero (F.mul (twoF F) (F.mul a b)) := F.mul_pos (zero_lt_two F) (F.mul_pos ha hb)
  have hn : F.lt (F.neg (F.mul (twoF F) (F.mul a b))) F.zero := by
    have := neg_lt_neg F hp; rw [neg_zero] at this; exact this
  exact F.lt_trans hn hp

private theorem c2_partition (F : OrderedField) (c₁ c₂ : Circle F) :
    ∃ r : Rel2, HasRel2 c₁ c₂ r ∧ ∀ r' : Rel2, HasRel2 c₁ c₂ r' → r' = r := by
  have hgap : F.lt (sqF F (subF F c₁.rad c₂.rad)) (sqF F (F.add c₁.rad c₂.rad)) :=
    sq_sub_lt_sq_add F c₁.rad_pos c₂.rad_pos
  have hd_nonneg : leF F F.zero (distSq F c₁.center c₂.center) := by
    have := add_le_add F (sq_nonneg F (subF F c₁.cx c₂.cx)) (sq_nonneg F (subF F c₁.cy c₂.cy))
    rw [F.zero_add] at this; exact this
  have hsp_pos : F.lt F.zero (sqF F (F.add c₁.rad c₂.rad)) := by
    have hs := add_lt_add F c₁.rad_pos c₂.rad_pos
    rw [F.zero_add] at hs
    exact F.mul_pos hs hs
  -- Encode each Rel2 by its unique trichotomy code (0:<, 1:=, 2:>) on (d² vs (r₁+r₂)², d² vs (r₁-r₂)², r₁ vs r₂)
  have hcode : ∀ (r : Rel2), HasRel2 c₁ c₂ r →
      (match r with
       | .extDisj => F.lt (sqF F (F.add c₁.rad c₂.rad)) (distSq F c₁.center c₂.center)
       | .extTan => distSq F c₁.center c₂.center = sqF F (F.add c₁.rad c₂.rad)
       | _ => F.lt (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))) ∧
      (match r with
       | .extDisj | .extTan | .transverse => F.lt (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center)
       | .intTan12 | .intTan21 | .coinc => distSq F c₁.center c₂.center = sqF F (subF F c₁.rad c₂.rad)
       | .nested12 | .nested21 => F.lt (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))) ∧
      (match r with
       | .nested12 | .intTan12 => F.lt c₂.rad c₁.rad
       | .nested21 | .intTan21 => F.lt c₁.rad c₂.rad
       | .coinc => c₁.rad = c₂.rad
       | _ => True) := by
    intro r hr
    cases r
    · exact ⟨hr, F.lt_trans hgap hr, trivial⟩
    · exact ⟨hr.2, hr.1, trivial⟩
    · exact ⟨F.lt_trans hr.2 hgap, hr.2, hr.1⟩
    · exact ⟨F.lt_trans hr.2 hgap, hr.2, hr.1⟩
    · exact ⟨hr, hr ▸ hgap, trivial⟩
    · exact ⟨hr.2 ▸ hgap, hr.2, hr.1⟩
    · exact ⟨hr.2 ▸ hgap, hr.2, hr.1⟩
    · obtain ⟨hx, hy, hrad⟩ := hr
      have hd0 : distSq F c₁.center c₂.center = F.zero := (distSq_eq_zero_iff F _ _).mpr ⟨hx, hy⟩
      have hs0 : sqF F (subF F c₁.rad c₂.rad) = F.zero := by
        rw [hrad, sub_self]; dsimp only [sqF]; exact mul_zero F F.zero
      exact ⟨hd0 ▸ hsp_pos, hd0.trans hs0.symm, hrad⟩
  have huniq : ∀ r₁ r₂ : Rel2, HasRel2 c₁ c₂ r₁ → HasRel2 c₁ c₂ r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2
    obtain ⟨a1, b1, c1⟩ := hcode r₁ h1
    obtain ⟨a2, b2, c2⟩ := hcode r₂ h2
    cases r₁ <;> cases r₂ <;> first
      | rfl
      | exact False.elim (lt_asymm F a1 a2)
      | exact False.elim (F.lt_irrefl _ (a1 ▸ a2))
      | exact False.elim (F.lt_irrefl _ (a2 ▸ a1))
      | exact False.elim (lt_asymm F b1 b2)
      | exact False.elim (F.lt_irrefl _ (b1 ▸ b2))
      | exact False.elim (F.lt_irrefl _ (b2 ▸ b1))
      | exact False.elim (lt_asymm F c1 c2)
      | exact False.elim (F.lt_irrefl _ (c1 ▸ c2))
      | exact False.elim (F.lt_irrefl _ (c2 ▸ c1))
  -- Existence via trichotomy
  rcases F.lt_trichotomy (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad)) with hlt | heq | hgt
  · rcases F.lt_trichotomy (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad)) with hlt2 | heq2 | hgt2
    · rcases F.lt_trichotomy c₁.rad c₂.rad with hr1 | hr2 | hr3
      · exact ⟨.nested21, ⟨hr1, hlt2⟩, fun r' hr' => huniq r' .nested21 hr' ⟨hr1, hlt2⟩⟩
      · exfalso
        rw [hr2, sub_self] at hlt2
        dsimp only [sqF] at hlt2; rw [mul_zero] at hlt2
        exact not_lt_of_le F hd_nonneg hlt2
      · exact ⟨.nested12, ⟨hr3, hlt2⟩, fun r' hr' => huniq r' .nested12 hr' ⟨hr3, hlt2⟩⟩
    · rcases F.lt_trichotomy c₁.rad c₂.rad with hr1 | hr2 | hr3
      · exact ⟨.intTan21, ⟨hr1, heq2⟩, fun r' hr' => huniq r' .intTan21 hr' ⟨hr1, heq2⟩⟩
      · have hd0 : distSq F c₁.center c₂.center = F.zero := by
          rw [heq2, hr2, sub_self]; dsimp only [sqF]; exact mul_zero F F.zero
        obtain ⟨hx, hy⟩ := (distSq_eq_zero_iff F _ _).mp hd0
        exact ⟨.coinc, ⟨hx, hy, hr2⟩, fun r' hr' => huniq r' .coinc hr' ⟨hx, hy, hr2⟩⟩
      · exact ⟨.intTan12, ⟨hr3, heq2⟩, fun r' hr' => huniq r' .intTan12 hr' ⟨hr3, heq2⟩⟩
    · exact ⟨.transverse, ⟨hgt2, hlt⟩, fun r' hr' => huniq r' .transverse hr' ⟨hgt2, hlt⟩⟩
  · exact ⟨.extTan, heq, fun r' hr' => huniq r' .extTan hr' heq⟩
  · exact ⟨.extDisj, hgt, fun r' hr' => huniq r' .extDisj hr' hgt⟩

private theorem tanDisc_ne_zero_iff (F : OrderedField) (c₁ c₂ : Circle F) :
    (tanDisc c₁ c₂ ≠ F.zero) ↔
      (HasRel2 c₁ c₂ .extDisj ∨ HasRel2 c₁ c₂ .transverse ∨
       HasRel2 c₁ c₂ .nested12 ∨ HasRel2 c₁ c₂ .nested21) := by
  obtain ⟨r, hr, huniq⟩ := c2_partition F c₁ c₂
  have hzero : tanDisc c₁ c₂ = F.zero ↔
      distSq F c₁.center c₂.center = sqF F (F.add c₁.rad c₂.rad) ∨
      distSq F c₁.center c₂.center = sqF F (subF F c₁.rad c₂.rad) := by
    dsimp only [tanDisc]
    rw [mul_eq_zero_iff, sub_eq_zero_iff, sub_eq_zero_iff]
  constructor
  · intro hne
    cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))
    · exact False.elim (hne (hzero.mpr (Or.inl hr)))
    · exact False.elim (hne (hzero.mpr (Or.inr hr.2)))
    · exact False.elim (hne (hzero.mpr (Or.inr hr.2)))
    · exfalso
      obtain ⟨hx, hy, hrad⟩ := hr
      have hd0 : distSq F c₁.center c₂.center = F.zero := (distSq_eq_zero_iff F _ _).mpr ⟨hx, hy⟩
      have hsq0 : sqF F (subF F c₁.rad c₂.rad) = F.zero := by
        rw [hrad, sub_self]; dsimp only [sqF]; exact mul_zero F F.zero
      exact hne (hzero.mpr (Or.inr (hd0.trans hsq0.symm)))
  · intro hreg heq
    have hgap := sq_sub_lt_sq_add F c₁.rad_pos c₂.rad_pos
    rcases hzero.mp heq with h1 | h2
    · rcases hreg with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · dsimp only [HasRel2] at h; rw [h1] at h; exact F.lt_irrefl _ h
      · rw [h1] at h; exact F.lt_irrefl _ h
      · rw [h1] at h; exact lt_asymm F hgap h
      · rw [h1] at h; exact lt_asymm F hgap h
    · rcases hreg with h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · dsimp only [HasRel2] at h; rw [h2] at h; exact lt_asymm F hgap h
      · rw [h2] at h; exact F.lt_irrefl _ h
      · rw [h2] at h; exact F.lt_irrefl _ h
      · rw [h2] at h; exact F.lt_irrefl _ h

private theorem prove_pillar1 : Pillar1PairwiseTangencyAndC2Partition := by
  intro F c₁ c₂
  exact ⟨onCircle_bounds F c₁ c₂, extTanPt_spec F c₁ c₂, intTanPt_spec F c₁ c₂,
         c2_partition F c₁ c₂, tanDisc_ne_zero_iff F c₁ c₂⟩

/-! ### Section 4: Pillar 2 — Radical Axis, Radical Center & Triple Intersections -/

private theorem radical_axis_id (F : OrderedField) (c₁ c₂ : Circle F) (p : Pt2 F) :
    subF F (circlePower c₁ p) (circlePower c₂ p) = radicalAxisFun c₁ c₂ p := by
  dsimp only [circlePower, distSq, Circle.center, radicalAxisFun, radicalRHS]
  rw [sq_sub, sq_sub, sq_sub, sq_sub]
  dsimp only [subF]
  -- Expand -(A + B) and -(-x) cleanly
  have h1d : ∀ (x a b : F.carrier),
      F.add (F.add (F.add (sqF F x) (sqF F a)) (F.neg (F.mul (twoF F) (F.mul x a))))
            (F.neg (F.add (F.add (sqF F x) (sqF F b)) (F.neg (F.mul (twoF F) (F.mul x b))))) =
      F.add (F.mul (twoF F) (F.mul (F.add b (F.neg a)) x)) (F.add (sqF F a) (F.neg (sqF F b))) := by
    intro x a b
    rw [neg_add, neg_add, neg_neg]
    rw [right_distrib, neg_mul, F.left_distrib, mul_neg, F.mul_comm b x, F.mul_comm a x]
    let X := sqF F x
    let A := sqF F a
    let B := sqF F b
    let U := F.mul (twoF F) (F.mul x a)
    let V := F.mul (twoF F) (F.mul x b)
    change F.add (F.add (F.add X A) (F.neg U)) (F.add (F.add (F.neg X) (F.neg B)) V) =
      F.add (F.add V (F.neg U)) (F.add A (F.neg B))
    rw [add_four_swap F (F.add X A) (F.neg U) (F.add (F.neg X) (F.neg B)) V]
    rw [F.add_comm (F.neg U) V]
    have hcancel : F.add (F.add X A) (F.add (F.neg X) (F.neg B)) = F.add A (F.neg B) := by
      rw [add_four_swap F X A (F.neg X) (F.neg B), add_right_neg, F.zero_add]
    rw [hcancel, F.add_comm]
  -- Regroup x-part, y-part, and r-part
  let Px1 := F.add (F.add (sqF F p.1) (sqF F c₁.cx)) (F.neg (F.mul (twoF F) (F.mul p.1 c₁.cx)))
  let Py1 := F.add (F.add (sqF F p.2) (sqF F c₁.cy)) (F.neg (F.mul (twoF F) (F.mul p.2 c₁.cy)))
  let Px2 := F.add (F.add (sqF F p.1) (sqF F c₂.cx)) (F.neg (F.mul (twoF F) (F.mul p.1 c₂.cx)))
  let Py2 := F.add (F.add (sqF F p.2) (sqF F c₂.cy)) (F.neg (F.mul (twoF F) (F.mul p.2 c₂.cy)))
  let R1 := sqF F c₁.rad
  let R2 := sqF F c₂.rad
  have hL : F.add (F.add (F.add Px1 Py1) (F.neg R1))
                  (F.add (F.add (F.neg Px2) (F.neg Py2)) R2) =
            F.add (F.add (F.add Px1 (F.neg Px2)) (F.add Py1 (F.neg Py2)))
                  (F.add R2 (F.neg R1)) := by
    rw [add_four_swap F (F.add Px1 Py1) (F.neg R1) (F.add (F.neg Px2) (F.neg Py2)) R2]
    rw [add_four_swap F Px1 Py1 (F.neg Px2) (F.neg Py2), F.add_comm (F.neg R1) R2]
  rw [F.left_distrib]
  change F.add (F.add (F.add Px1 Py1) (F.neg R1)) (F.neg (F.add (F.add Px2 Py2) (F.neg R2))) = _
  rw [neg_add F (F.add Px2 Py2) (F.neg R2), neg_add F Px2 Py2, neg_neg F R2]
  rw [hL]
  have hx := h1d p.1 c₁.cx c₂.cx
  have hy := h1d p.2 c₁.cy c₂.cy
  rw [hx, hy]
  let Tx := F.mul (twoF F) (F.mul (F.add c₂.cx (F.neg c₁.cx)) p.1)
  let Ty := F.mul (twoF F) (F.mul (F.add c₂.cy (F.neg c₁.cy)) p.2)
  let Ax := sqF F c₁.cx
  let Bx := sqF F c₂.cx
  let Ay := sqF F c₁.cy
  let By := sqF F c₂.cy
  change F.add (F.add (F.add Tx (F.add Ax (F.neg Bx))) (F.add Ty (F.add Ay (F.neg By)))) (F.add R2 (F.neg R1)) =
    F.add (F.add Tx Ty) (F.neg (F.add (F.add (F.add Bx By) (F.neg R2)) (F.neg (F.add (F.add Ax Ay) (F.neg R1)))))
  rw [neg_add F (F.add (F.add Bx By) (F.neg R2)), neg_neg, neg_add F (F.add Bx By), neg_add F Bx By, neg_neg]
  rw [add_four_swap F Tx (F.add Ax (F.neg Bx)) Ty (F.add Ay (F.neg By))]
  rw [F.add_assoc (F.add Tx Ty)]
  congr 1
  rw [add_four_swap F Ax (F.neg Bx) Ay (F.neg By)]
  rw [F.add_comm (F.add Ax Ay) (F.add (F.neg Bx) (F.neg By))]
  rw [add_four_swap F (F.add (F.neg Bx) (F.neg By)) (F.add Ax Ay) R2 (F.neg R1)]

private theorem cramer2_solve (F : OrderedField)
    (a1 b1 k1 a2 b2 k2 : F.carrier)
    (hD : subF F (F.mul a1 b2) (F.mul a2 b1) ≠ F.zero) :
    let invD := F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))
    let x := F.mul invD (subF F (F.mul k1 b2) (F.mul k2 b1))
    let y := F.mul invD (subF F (F.mul a1 k2) (F.mul a2 k1))
    (F.add (F.mul a1 x) (F.mul b1 y) = k1) ∧
    (F.add (F.mul a2 x) (F.mul b2 y) = k2) ∧
    (∀ x' y' : F.carrier,
      F.add (F.mul a1 x') (F.mul b1 y') = k1 →
      F.add (F.mul a2 x') (F.mul b2 y') = k2 →
      x' = x ∧ y' = y) := by
  let D := subF F (F.mul a1 b2) (F.mul a2 b1)
  let invD := F.inv D
  have hinv : F.mul invD D = F.one := inv_mul_cancel F hD
  have hDinv : F.mul D invD = F.one := F.mul_inv_cancel hD
  have hlin1 : F.add (F.mul a1 (subF F (F.mul k1 b2) (F.mul k2 b1)))
                     (F.mul b1 (subF F (F.mul a1 k2) (F.mul a2 k1))) = F.mul D k1 := by
    dsimp only [D, subF]
    rw [F.left_distrib, F.left_distrib, right_distrib, mul_neg, mul_neg, neg_mul]
    have hm1 : F.mul a1 (F.mul k1 b2) = F.mul (F.mul a1 b2) k1 := by
      rw [F.mul_comm k1 b2, ← F.mul_assoc]
    have hm2 : F.mul a1 (F.mul k2 b1) = F.mul b1 (F.mul a1 k2) := by
      rw [F.mul_comm k2 b1, ← F.mul_assoc, F.mul_comm a1 b1, F.mul_assoc]
    have hm3 : F.mul b1 (F.mul a2 k1) = F.mul (F.mul a2 b1) k1 := by
      rw [← F.mul_assoc, F.mul_comm b1 a2]
    rw [hm1, hm2, hm3]
    rw [F.add_assoc (F.mul (F.mul a1 b2) k1),
        ← F.add_assoc (F.neg (F.mul b1 (F.mul a1 k2))) (F.mul b1 (F.mul a1 k2)),
        F.add_left_neg, F.zero_add]
  have hlin2 : F.add (F.mul a2 (subF F (F.mul k1 b2) (F.mul k2 b1)))
                     (F.mul b2 (subF F (F.mul a1 k2) (F.mul a2 k1))) = F.mul D k2 := by
    dsimp only [D, subF]
    rw [F.left_distrib, F.left_distrib, right_distrib, mul_neg, mul_neg, neg_mul]
    have hm1 : F.mul a2 (F.mul k1 b2) = F.mul b2 (F.mul a2 k1) := by
      rw [F.mul_comm k1 b2, ← F.mul_assoc, F.mul_comm a2 b2, F.mul_assoc]
    have hm2 : F.mul a2 (F.mul k2 b1) = F.mul (F.mul a2 b1) k2 := by
      rw [F.mul_comm k2 b1, ← F.mul_assoc]
    have hm3 : F.mul b2 (F.mul a1 k2) = F.mul (F.mul a1 b2) k2 := by
      rw [← F.mul_assoc, F.mul_comm b2 a1]
    rw [hm1, hm2, hm3]
    rw [F.add_comm (F.mul b2 (F.mul a2 k1)) (F.neg (F.mul (F.mul a2 b1) k2)),
        F.add_assoc (F.neg (F.mul (F.mul a2 b1) k2)),
        F.add_comm (F.mul (F.mul a1 b2) k2) (F.neg (F.mul b2 (F.mul a2 k1))),
        ← F.add_assoc (F.mul b2 (F.mul a2 k1)) (F.neg (F.mul b2 (F.mul a2 k1))),
        add_right_neg, F.zero_add, F.add_comm]
  have hsol1 : F.add (F.mul a1 (F.mul invD (subF F (F.mul k1 b2) (F.mul k2 b1))))
                     (F.mul b1 (F.mul invD (subF F (F.mul a1 k2) (F.mul a2 k1)))) = k1 := by
    rw [← F.mul_assoc a1 invD, F.mul_comm a1 invD, F.mul_assoc invD a1,
        ← F.mul_assoc b1 invD, F.mul_comm b1 invD, F.mul_assoc invD b1,
        ← F.left_distrib, hlin1, ← F.mul_assoc, hinv, F.one_mul]
  have hsol2 : F.add (F.mul a2 (F.mul invD (subF F (F.mul k1 b2) (F.mul k2 b1))))
                     (F.mul b2 (F.mul invD (subF F (F.mul a1 k2) (F.mul a2 k1)))) = k2 := by
    rw [← F.mul_assoc a2 invD, F.mul_comm a2 invD, F.mul_assoc invD a2,
        ← F.mul_assoc b2 invD, F.mul_comm b2 invD, F.mul_assoc invD b2,
        ← F.left_distrib, hlin2, ← F.mul_assoc, hinv, F.one_mul]
  refine ⟨hsol1, hsol2, ?_⟩
  intro x' y' hx' hy'
  have hDx : F.mul D x' = subF F (F.mul k1 b2) (F.mul k2 b1) := by
    rw [← hx', ← hy']
    dsimp only [D, subF]
    rw [right_distrib, right_distrib, right_distrib, neg_mul, neg_add]
    have h1 : F.mul (F.mul a1 x') b2 = F.mul (F.mul a1 b2) x' := by
      rw [F.mul_assoc, F.mul_comm x' b2, ← F.mul_assoc]
    have h2 : F.mul (F.mul b1 y') b2 = F.mul (F.mul b2 y') b1 := by
      rw [F.mul_assoc, F.mul_comm y' b2, ← F.mul_assoc, F.mul_comm b1 b2, F.mul_assoc,
          F.mul_comm b1 y', ← F.mul_assoc]
    have h3 : F.mul (F.mul a2 x') b1 = F.mul (F.mul a2 b1) x' := by
      rw [F.mul_assoc, F.mul_comm x' b1, ← F.mul_assoc]
    rw [h1, h2, h3, F.add_assoc (F.mul (F.mul a1 b2) x'),
        F.add_comm (F.neg (F.mul (F.mul a2 b1) x')) (F.neg (F.mul (F.mul b2 y') b1)),
        ← F.add_assoc (F.mul (F.mul b2 y') b1) (F.neg (F.mul (F.mul b2 y') b1)),
        add_right_neg, F.zero_add]
  have hDy : F.mul D y' = subF F (F.mul a1 k2) (F.mul a2 k1) := by
    rw [← hx', ← hy']
    dsimp only [D, subF]
    rw [F.left_distrib, F.left_distrib, right_distrib, neg_mul, neg_add]
    have h1 : F.mul a1 (F.mul a2 x') = F.mul a2 (F.mul a1 x') := by
      rw [← F.mul_assoc, F.mul_comm a1 a2, F.mul_assoc]
    have h2 : F.mul a1 (F.mul b2 y') = F.mul (F.mul a1 b2) y' := (F.mul_assoc a1 b2 y').symm
    have h3 : F.mul a2 (F.mul b1 y') = F.mul (F.mul a2 b1) y' := (F.mul_assoc a2 b1 y').symm
    rw [h1, h2, h3, F.add_comm (F.mul a2 (F.mul a1 x')) (F.mul (F.mul a1 b2) y'),
        F.add_assoc (F.mul (F.mul a1 b2) y'),
        ← F.add_assoc (F.mul a2 (F.mul a1 x')) (F.neg (F.mul a2 (F.mul a1 x'))),
        add_right_neg, F.zero_add]
  constructor
  · have := congrArg (F.mul invD) hDx; rw [← F.mul_assoc, hinv, F.one_mul] at this; exact this
  · have := congrArg (F.mul invD) hDy; rw [← F.mul_assoc, hinv, F.one_mul] at this; exact this

private theorem prove_pillar2 : Pillar2RadicalCenterAndTripleLocus := by
  intro F c₁ c₂ c₃
  refine ⟨radical_axis_id F c₁ c₂, ?_⟩
  intro hdet
  let a1 := F.mul (twoF F) (subF F c₂.cx c₁.cx)
  let b1 := F.mul (twoF F) (subF F c₂.cy c₁.cy)
  let k1 := radicalRHS c₁ c₂
  let a2 := F.mul (twoF F) (subF F c₃.cx c₁.cx)
  let b2 := F.mul (twoF F) (subF F c₃.cy c₁.cy)
  let k2 := radicalRHS c₁ c₃
  have hD_eq : subF F (F.mul a1 b2) (F.mul a2 b1) =
      F.mul (sqF F (twoF F)) (centerDet c₁ c₂ c₃) := by
    have h22 : ∀ x y : F.carrier,
        F.mul (F.mul (twoF F) x) (F.mul (twoF F) y) = F.mul (F.mul (twoF F) (twoF F)) (F.mul x y) := by
      intro x y
      rw [F.mul_assoc, ← F.mul_assoc x (twoF F) y, F.mul_comm x (twoF F),
          F.mul_assoc (twoF F) x y, ← F.mul_assoc]
    dsimp only [a1, b1, a2, b2, centerDet, subF, sqF]
    rw [h22, h22, ← mul_neg, ← F.left_distrib]
  have hD_ne : subF F (F.mul a1 b2) (F.mul a2 b1) ≠ F.zero := by
    rw [hD_eq]
    intro h0
    rcases (mul_eq_zero_iff F _ _).mp h0 with h4 | hdet0
    · rcases (mul_eq_zero_iff F _ _).mp h4 with h2 | h2 <;> exact two_ne_zero F h2
    · exact hdet hdet0
  obtain ⟨hR1, hR2, hRuniq⟩ := cramer2_solve F a1 b1 k1 a2 b2 k2 hD_ne
  let R := radicalCenter c₁ c₂ c₃
  have hax12 : radicalAxisFun c₁ c₂ R = F.zero := by
    dsimp only [radicalAxisFun]
    rw [F.left_distrib, ← F.mul_assoc, ← F.mul_assoc]
    exact (sub_eq_zero_iff F _ _).mpr hR1
  have hax13 : radicalAxisFun c₁ c₃ R = F.zero := by
    dsimp only [radicalAxisFun]
    rw [F.left_distrib, ← F.mul_assoc, ← F.mul_assoc]
    exact (sub_eq_zero_iff F _ _).mpr hR2
  have hpow12 : circlePower c₁ R = circlePower c₂ R := by
    have h := radical_axis_id F c₁ c₂ R
    rw [hax12] at h
    exact (sub_eq_zero_iff F _ _).mp h
  have hpow13 : circlePower c₁ R = circlePower c₃ R := by
    have h := radical_axis_id F c₁ c₃ R
    rw [hax13] at h
    exact (sub_eq_zero_iff F _ _).mp h
  have huniq : ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → OnCircle c₃ p → p = R := by
    intro p hp1 hp2 hp3
    have hcp1 : circlePower c₁ p = F.zero := (sub_eq_zero_iff F _ _).mpr hp1
    have hcp2 : circlePower c₂ p = F.zero := (sub_eq_zero_iff F _ _).mpr hp2
    have hcp3 : circlePower c₃ p = F.zero := (sub_eq_zero_iff F _ _).mpr hp3
    have hl1 : F.add (F.mul a1 p.1) (F.mul b1 p.2) = k1 := by
      have h := radical_axis_id F c₁ c₂ p
      rw [hcp1, hcp2, sub_self] at h
      dsimp only [radicalAxisFun] at h
      rw [F.left_distrib, ← F.mul_assoc, ← F.mul_assoc] at h
      exact (sub_eq_zero_iff F _ _).mp h.symm
    have hl2 : F.add (F.mul a2 p.1) (F.mul b2 p.2) = k2 := by
      have h := radical_axis_id F c₁ c₃ p
      rw [hcp1, hcp3, sub_self] at h
      dsimp only [radicalAxisFun] at h
      rw [F.left_distrib, ← F.mul_assoc, ← F.mul_assoc] at h
      exact (sub_eq_zero_iff F _ _).mp h.symm
    obtain ⟨hx, hy⟩ := hRuniq p.1 p.2 hl1 hl2
    exact Prod.ext hx hy
  refine ⟨hpow12, hpow13, ?_, huniq⟩
  constructor
  · rintro ⟨p, hp1, hp2, hp3⟩
    have hpR := huniq p hp1 hp2 hp3
    change circlePower c₁ R = F.zero
    rw [← hpR]
    exact (sub_eq_zero_iff F _ _).mpr hp1
  · intro hpow0
    refine ⟨R, (sub_eq_zero_iff F _ _).mp hpow0,
      (sub_eq_zero_iff F _ _).mp (hpow12.symm.trans hpow0),
      (sub_eq_zero_iff F _ _).mp (hpow13.symm.trans hpow0)⟩

/-! ### Section 5: Pillar 3 — Similarity Invariance, Cyclographic Light Cone & Open-Ball Stability -/

private theorem sim_distSq (F : OrderedField) (S : PlaneSimilarity F) (p q : Pt2 F) :
    distSq F (S.actPt p) (S.actPt q) = F.mul (sqF F S.scale) (distSq F p q) := by
  dsimp only [distSq, PlaneSimilarity.actPt]
  have hsub_add : ∀ a b t : F.carrier, subF F (F.add a t) (F.add b t) = subF F a b := by
    intro a b t
    dsimp only [subF]
    rw [neg_add, F.add_assoc a t, F.add_comm (F.neg b) (F.neg t),
        ← F.add_assoc t (F.neg t), add_right_neg, F.zero_add]
  have hlin : ∀ c0 c1 : F.carrier,
      subF F (F.mul S.scale (F.add (F.mul c0 p.1) (F.mul c1 p.2)))
             (F.mul S.scale (F.add (F.mul c0 q.1) (F.mul c1 q.2))) =
      F.mul S.scale (F.add (F.mul c0 (subF F p.1 q.1)) (F.mul c1 (subF F p.2 q.2))) := by
    intro c0 c1
    dsimp only [subF]
    rw [← mul_neg, ← F.left_distrib]
    congr 1
    rw [neg_add, add_four_swap F (F.mul c0 p.1) (F.mul c1 p.2) (F.neg (F.mul c0 q.1)) (F.neg (F.mul c1 q.2)),
        ← mul_neg, ← mul_neg, ← F.left_distrib, ← F.left_distrib]
  rw [hsub_add, hsub_add, hlin S.m00 S.m01, hlin S.m10 S.m11, sq_mul, sq_mul, ← F.left_distrib]
  congr 1
  let dx := subF F p.1 q.1
  let dy := subF F p.2 q.2
  rw [sq_add, sq_add, sq_mul, sq_mul, sq_mul, sq_mul]
  rw [add_four_swap F (F.add (F.mul (sqF F S.m00) (sqF F dx)) (F.mul (sqF F S.m01) (sqF F dy)))
        (F.mul (twoF F) (F.mul (F.mul S.m00 dx) (F.mul S.m01 dy)))
        (F.add (F.mul (sqF F S.m10) (sqF F dx)) (F.mul (sqF F S.m11) (sqF F dy)))
        (F.mul (twoF F) (F.mul (F.mul S.m10 dx) (F.mul S.m11 dy)))]
  rw [add_four_swap F (F.mul (sqF F S.m00) (sqF F dx)) (F.mul (sqF F S.m01) (sqF F dy))
        (F.mul (sqF F S.m10) (sqF F dx)) (F.mul (sqF F S.m11) (sqF F dy))]
  rw [← right_distrib, ← right_distrib, S.col0_norm, S.col1_norm, F.one_mul, F.one_mul]
  have hm : ∀ a b : F.carrier, F.mul (F.mul a dx) (F.mul b dy) =
      F.mul (F.mul a b) (F.mul dx dy) := by
    intro a b
    rw [F.mul_assoc, ← F.mul_assoc dx b dy, F.mul_comm dx b, F.mul_assoc b dx dy, ← F.mul_assoc]
  rw [hm S.m00 S.m01, hm S.m10 S.m11, ← F.left_distrib, ← right_distrib, S.cols_orth,
      zero_mul, mul_zero, add_zero]

private theorem sim_preserves_rel2 (F : OrderedField) (S : PlaneSimilarity F)
    (c₁ c₂ : Circle F) (r : Rel2) :
    HasRel2 (S.actCircle c₁) (S.actCircle c₂) r ↔ HasRel2 c₁ c₂ r := by
  have hs_pos : F.lt F.zero S.scale := S.scale_pos
  have hs2_pos : F.lt F.zero (sqF F S.scale) := F.mul_pos hs_pos hs_pos
  have hs_ne : S.scale ≠ F.zero := (lt_ne F hs_pos).symm
  have hs2_ne : sqF F S.scale ≠ F.zero := (lt_ne F hs2_pos).symm
  have hd : distSq F (S.actCircle c₁).center (S.actCircle c₂).center =
      F.mul (sqF F S.scale) (distSq F c₁.center c₂.center) := sim_distSq F S c₁.center c₂.center
  have hadd : sqF F (F.add (S.actCircle c₁).rad (S.actCircle c₂).rad) =
      F.mul (sqF F S.scale) (sqF F (F.add c₁.rad c₂.rad)) := by
    dsimp only [PlaneSimilarity.actCircle]; rw [← F.left_distrib, sq_mul]
  have hsub : sqF F (subF F (S.actCircle c₁).rad (S.actCircle c₂).rad) =
      F.mul (sqF F S.scale) (sqF F (subF F c₁.rad c₂.rad)) := by
    dsimp only [PlaneSimilarity.actCircle, subF]; rw [← mul_neg, ← F.left_distrib, sq_mul]
  have hlt_scale : ∀ {c a b : F.carrier}, F.lt F.zero c →
      (F.lt (F.mul c a) (F.mul c b) ↔ F.lt a b) := by
    intro c a b hc
    constructor
    · intro h
      have h1 := mul_lt_mul_of_pos_left F h (inv_pos F hc)
      rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F (lt_ne F hc).symm,
          F.one_mul, F.one_mul] at h1
      exact h1
    · intro h; exact mul_lt_mul_of_pos_left F h hc
  cases r
  · dsimp only [HasRel2]; rw [hd, hadd]; exact hlt_scale hs2_pos
  · dsimp only [HasRel2]; rw [hd, hadd, hsub]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hlt_scale hs2_pos).mp h1, (hlt_scale hs2_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hlt_scale hs2_pos).mpr h1, (hlt_scale hs2_pos).mpr h2⟩⟩
  · dsimp only [HasRel2]; rw [hd, hsub]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mp h1, (hlt_scale hs2_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mpr h1, (hlt_scale hs2_pos).mpr h2⟩⟩
  · dsimp only [HasRel2]; rw [hd, hsub]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mp h1, (hlt_scale hs2_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mpr h1, (hlt_scale hs2_pos).mpr h2⟩⟩
  · dsimp only [HasRel2]; rw [hd, hadd]
    exact ⟨mul_cancel_left F hs2_ne, fun h => congrArg (F.mul (sqF F S.scale)) h⟩
  · dsimp only [HasRel2]; rw [hd, hsub]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mp h1, mul_cancel_left F hs2_ne h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mpr h1, congrArg (F.mul (sqF F S.scale)) h2⟩⟩
  · dsimp only [HasRel2]; rw [hd, hsub]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mp h1, mul_cancel_left F hs2_ne h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hlt_scale hs_pos).mpr h1, congrArg (F.mul (sqF F S.scale)) h2⟩⟩
  · dsimp only [HasRel2]
    constructor
    · rintro ⟨hx, hy, hr⟩
      have hd0 : distSq F (S.actCircle c₁).center (S.actCircle c₂).center = F.zero :=
        (distSq_eq_zero_iff F _ _).mpr ⟨hx, hy⟩
      rw [hd] at hd0
      have hd0' : distSq F c₁.center c₂.center = F.zero := by
        rcases (mul_eq_zero_iff F _ _).mp hd0 with h | h
        · exact False.elim (hs2_ne h)
        · exact h
      obtain ⟨hx', hy'⟩ := (distSq_eq_zero_iff F _ _).mp hd0'
      exact ⟨hx', hy', mul_cancel_left F hs_ne hr⟩
    · rintro ⟨hx, hy, hr⟩
      refine ⟨?_, ?_, congrArg (F.mul S.scale) hr⟩
      · dsimp only [PlaneSimilarity.actCircle, PlaneSimilarity.actPt, Circle.center]; rw [hx, hy]
      · dsimp only [PlaneSimilarity.actCircle, PlaneSimilarity.actPt, Circle.center]; rw [hx, hy]

private theorem cyclographic_light_cone (F : OrderedField) (c₁ c₂ : Circle F) :
    cyclographicNormSq c₁ c₂ = F.zero ↔
      (HasRel2 c₁ c₂ .intTan12 ∨ HasRel2 c₁ c₂ .intTan21 ∨ HasRel2 c₁ c₂ .coinc) := by
  dsimp only [cyclographicNormSq]
  rw [sub_eq_zero_iff]
  constructor
  · intro heq
    rcases F.lt_trichotomy c₁.rad c₂.rad with hr1 | hr2 | hr3
    · exact Or.inr (Or.inl ⟨hr1, heq⟩)
    · have hd0 : distSq F c₁.center c₂.center = F.zero := by
        rw [heq, hr2, sub_self]; dsimp only [sqF]; exact mul_zero F F.zero
      obtain ⟨hx, hy⟩ := (distSq_eq_zero_iff F _ _).mp hd0
      exact Or.inr (Or.inr ⟨hx, hy, hr2⟩)
    · exact Or.inl ⟨hr3, heq⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hx, hy, hr⟩)
    · exact h
    · exact h
    · rw [(distSq_eq_zero_iff F _ _).mpr ⟨hx, hy⟩, hr, sub_self]
      dsimp only [sqF]; exact (mul_zero F F.zero).symm

-- Open-ball stability helpers (zero Classical.choice)

private theorem min_pos (F : OrderedField) {a b : F.carrier}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    ∃ c : F.carrier, F.lt F.zero c ∧ leF F c a ∧ leF F c b := by
  rcases F.lt_trichotomy a b with h | rfl | h
  · exact ⟨a, ha, le_refl F a, Or.inl h⟩
  · exact ⟨a, ha, le_refl F a, le_refl F a⟩
  · exact ⟨b, hb, Or.inl h, le_refl F b⟩

private theorem abs_lt_sq_add_one (F : OrderedField) (u : F.carrier) :
    F.lt (F.neg (F.add (sqF F u) F.one)) u ∧ F.lt u (F.add (sqF F u) F.one) := by
  have h1 : leF F F.zero (sqF F (subF F u F.one)) := sq_nonneg F _
  have h2 : leF F F.zero (sqF F (F.add u F.one)) := sq_nonneg F _
  have hu_hi : F.lt u (F.add (sqF F u) F.one) := by
    rw [sq_sub] at h1
    dsimp only [sqF] at h1
    rw [F.one_mul, mul_one] at h1
    -- 0 ≤ u² + 1 - 2u, so 2u ≤ u² + 1, and u² + 1 > 0, so 2u < 2(u² + 1)
    have hle : leF F (F.mul (twoF F) u) (F.add (sqF F u) F.one) := by
      rcases h1 with h1 | h1
      · exact Or.inl ((lt_iff_sub_pos F _ _).mpr h1)
      · exact Or.inr ((sub_eq_zero_iff F _ _).mp h1.symm).symm
    have hpos : F.lt F.zero (F.add (sqF F u) F.one) := by
      rcases sq_nonneg F u with hs | hs
      · have := add_lt_add F hs F.zero_lt_one; rw [F.zero_add] at this; exact this
      · rw [← hs, F.zero_add]; exact F.zero_lt_one
    have hlt2 : F.lt (F.mul (twoF F) u) (F.mul (twoF F) (F.add (sqF F u) F.one)) := by
      have h2g : F.lt (F.add (sqF F u) F.one) (F.mul (twoF F) (F.add (sqF F u) F.one)) := by
        dsimp only [twoF]; rw [right_distrib, F.one_mul]
        have := F.add_lt_add_left hpos (F.add (sqF F u) F.one)
        rw [add_zero] at this; exact this
      exact lt_of_le_of_lt F hle h2g
    have := mul_lt_mul_of_pos_left F hlt2 (inv_pos F (zero_lt_two F))
    rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F (two_ne_zero F), F.one_mul, F.one_mul] at this
    exact this
  have hu_lo : F.lt (F.neg (F.add (sqF F u) F.one)) u := by
    rw [sq_add] at h2
    have hsq1 : sqF F F.one = F.one := F.one_mul F.one
    rw [hsq1, mul_one] at h2
    have hle : leF F (F.neg (F.add (sqF F u) F.one)) (F.mul (twoF F) u) := by
      have := add_le_add F h2 (le_refl F (F.neg (F.add (sqF F u) F.one)))
      rw [F.zero_add, F.add_comm (F.add (sqF F u) F.one), F.add_assoc, add_right_neg, add_zero] at this
      exact this
    have hpos : F.lt F.zero (F.add (sqF F u) F.one) := by
      rcases sq_nonneg F u with hs | hs
      · have := add_lt_add F hs F.zero_lt_one; rw [F.zero_add] at this; exact this
      · rw [← hs, F.zero_add]; exact F.zero_lt_one
    have hlt2 : F.lt (F.mul (twoF F) (F.neg (F.add (sqF F u) F.one))) (F.mul (twoF F) u) := by
      have h2l : F.lt (F.mul (twoF F) (F.neg (F.add (sqF F u) F.one))) (F.neg (F.add (sqF F u) F.one)) := by
        dsimp only [twoF]; rw [right_distrib, F.one_mul]
        have hnp : F.lt (F.neg (F.add (sqF F u) F.one)) F.zero := by
          have := neg_lt_neg F hpos; rw [neg_zero] at this; exact this
        have := F.add_lt_add_left hnp (F.neg (F.add (sqF F u) F.one))
        rw [add_zero] at this; exact this
      exact lt_of_lt_of_le F h2l hle
    have := mul_lt_mul_of_pos_left F hlt2 (inv_pos F (zero_lt_two F))
    rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F (two_ne_zero F), F.one_mul, F.one_mul] at this
    exact this
  exact ⟨hu_lo, hu_hi⟩

private theorem sq_perturb_bound (F : OrderedField) (u v delta : F.carrier)
    (hdelta_pos : F.lt F.zero delta) (hdelta_le1 : leF F delta F.one)
    (hlo : F.lt (F.neg delta) (subF F v u)) (hhi : F.lt (subF F v u) delta) :
    let B := F.add (F.mul (twoF F) (F.add (sqF F u) F.one)) F.one
    F.lt (F.neg (F.mul delta B)) (subF F (sqF F v) (sqF F u)) ∧
    F.lt (subF F (sqF F v) (sqF F u)) (F.mul delta B) := by
  let d := subF F v u
  let B := F.add (F.mul (twoF F) (F.add (sqF F u) F.one)) F.one
  have hv : v = F.add u d := by rw [F.add_comm]; exact (sub_add_cancel F v u).symm
  have hdiff : subF F (sqF F v) (sqF F u) = F.mul d (F.add (F.mul (twoF F) u) d) := by
    rw [hv, sq_add]
    dsimp only [subF, sqF]
    rw [F.left_distrib, F.mul_comm d (F.mul (twoF F) u), F.mul_assoc (twoF F) u d]
    rw [F.add_assoc (F.mul u u) (F.mul d d), F.add_comm (F.mul d d),
        F.add_assoc (F.mul u u), F.add_comm (F.add (F.mul (twoF F) (F.mul u d)) (F.mul d d)) (F.neg (F.mul u u)),
        ← F.add_assoc (F.mul u u) (F.neg (F.mul u u)), add_right_neg, F.zero_add]
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt_sq_add_one F u
  have h2u_hi : F.lt (F.mul (twoF F) u) (F.mul (twoF F) (F.add (sqF F u) F.one)) :=
    mul_lt_mul_of_pos_left F hu_hi (zero_lt_two F)
  have h2u_lo : F.lt (F.neg (F.mul (twoF F) (F.add (sqF F u) F.one))) (F.mul (twoF F) u) := by
    rw [← mul_neg]; exact mul_lt_mul_of_pos_left F hu_lo (zero_lt_two F)
  have hd_hi1 : F.lt d F.one := lt_of_lt_of_le F hhi hdelta_le1
  have hd_lo1 : F.lt (F.neg F.one) d := by
    have h1 : leF F (F.neg F.one) (F.neg delta) := by
      rcases hdelta_le1 with h | rfl
      · exact Or.inl (neg_lt_neg F h)
      · exact Or.inr rfl
    exact lt_of_le_of_lt F h1 hlo
  have hsum_hi : F.lt (F.add (F.mul (twoF F) u) d) B := add_lt_add F h2u_hi hd_hi1
  have hsum_lo : F.lt (F.neg B) (F.add (F.mul (twoF F) u) d) := by
    dsimp only [B]; rw [neg_add]; exact add_lt_add F h2u_lo hd_lo1
  have hB_pos : F.lt F.zero B := by
    have h1 : F.lt F.zero (F.add (sqF F u) F.one) := by
      rcases sq_nonneg F u with hs | hs
      · have := add_lt_add F hs F.zero_lt_one; rw [F.zero_add] at this; exact this
      · rw [← hs, F.zero_add]; exact F.zero_lt_one
    have := add_lt_add F (F.mul_pos (zero_lt_two F) h1) F.zero_lt_one
    rw [F.zero_add] at this; exact this
  -- Now |d| < delta and |w| < B => |d * w| < delta * B
  let w := F.add (F.mul (twoF F) u) d
  rw [hdiff]
  have hprod_bound : F.lt (F.neg (F.mul delta B)) (F.mul d w) ∧
      F.lt (F.mul d w) (F.mul delta B) := by
    rcases F.lt_trichotomy d F.zero with hd_neg | hd0 | hd_pos
    · have hnd_pos : F.lt F.zero (F.neg d) := by
        have := neg_lt_neg F hd_neg; rw [neg_zero] at this; exact this
      have hnd_lt : F.lt (F.neg d) delta := by
        have := neg_lt_neg F hlo; rw [neg_neg] at this; exact this
      constructor
      · have h1 : F.lt (F.mul (F.neg d) w) (F.mul (F.neg d) B) := mul_lt_mul_of_pos_left F hsum_hi hnd_pos
        have h2 : F.lt (F.mul (F.neg d) B) (F.mul delta B) := mul_lt_mul_of_pos_right F hnd_lt hB_pos
        have h3 := neg_lt_neg F (F.lt_trans h1 h2)
        rw [neg_mul, neg_neg] at h3; exact h3
      · have hnw_lt : F.lt (F.neg w) B := by
          have := neg_lt_neg F hsum_lo; rw [neg_neg] at this; exact this
        have ha1 : F.lt (F.mul (F.neg d) (F.neg w)) (F.mul (F.neg d) B) :=
          mul_lt_mul_of_pos_left F hnw_lt hnd_pos
        have ha2 : F.lt (F.mul (F.neg d) B) (F.mul delta B) :=
          mul_lt_mul_of_pos_right F hnd_lt hB_pos
        rw [neg_mul, mul_neg, neg_neg] at ha1
        exact F.lt_trans ha1 ha2
    · rw [hd0, zero_mul]
      have hp := F.mul_pos hdelta_pos hB_pos
      have hn : F.lt (F.neg (F.mul delta B)) F.zero := by
        have := neg_lt_neg F hp; rw [neg_zero] at this; exact this
      exact ⟨hn, hp⟩
    · constructor
      · have hnw_lt : F.lt (F.neg w) B := by
          have := neg_lt_neg F hsum_lo; rw [neg_neg] at this; exact this
        have h1 : F.lt (F.mul d (F.neg w)) (F.mul d B) := mul_lt_mul_of_pos_left F hnw_lt hd_pos
        have h2 : F.lt (F.mul d B) (F.mul delta B) := mul_lt_mul_of_pos_right F hhi hB_pos
        have h3 := neg_lt_neg F (F.lt_trans h1 h2)
        rw [mul_neg, neg_neg] at h3; exact h3
      · have h1 : F.lt (F.mul d w) (F.mul d B) := mul_lt_mul_of_pos_left F hsum_hi hd_pos
        have h2 : F.lt (F.mul d B) (F.mul delta B) := mul_lt_mul_of_pos_right F hhi hB_pos
        exact F.lt_trans h1 h2
  exact hprod_bound

private theorem circleNear_mono (F : OrderedField) {e1 e2 : F.carrier}
    (hle : leF F e1 e2) {c c' : Circle F} (h : CircleNear e1 c c') : CircleNear e2 c c' := by
  have hneg : leF F (F.neg e2) (F.neg e1) := by
    rcases hle with hlt | rfl
    · exact Or.inl (neg_lt_neg F hlt)
    · exact Or.inr rfl
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨lt_of_le_of_lt F hneg h1, lt_of_lt_of_le F h2 hle,
         lt_of_le_of_lt F hneg h3, lt_of_lt_of_le F h4 hle,
         lt_of_le_of_lt F hneg h5, lt_of_lt_of_le F h6 hle⟩

private theorem pair_regular_stable (F : OrderedField) (c₁ c₂ : Circle F)
    (htan : tanDisc c₁ c₂ ≠ F.zero) :
    ∃ eps : F.carrier, F.lt F.zero eps ∧
      ∀ c₁' c₂' : Circle F, CircleNear eps c₁ c₁' → CircleNear eps c₂ c₂' →
        ∀ r : Rel2, HasRel2 c₁ c₂ r → HasRel2 c₁' c₂' r := by
  have hB_pos : ∀ u : F.carrier, F.lt F.zero (F.add (F.mul (twoF F) (F.add (sqF F u) F.one)) F.one) := by
    intro u
    have h1 : F.lt F.zero (F.add (sqF F u) F.one) := by
      rcases sq_nonneg F u with hs | hs
      · have := add_lt_add F hs F.zero_lt_one; rw [F.zero_add] at this; exact this
      · rw [← hs, F.zero_add]; exact F.zero_lt_one
    have := add_lt_add F (F.mul_pos (zero_lt_two F) h1) F.zero_lt_one
    rw [F.zero_add] at this; exact this

  -- Concrete perturbation of (x1-x2)² + (y1-y2)² and (r1±r2)² under CircleNear eps
  have hsub_near : ∀ (eps a1 a1' a2 a2' : F.carrier),
      F.lt (F.neg eps) (subF F a1' a1) → F.lt (subF F a1' a1) eps →
      F.lt (F.neg eps) (subF F a2' a2) → F.lt (subF F a2' a2) eps →
      F.lt (F.neg (F.mul (twoF F) eps)) (subF F (subF F a1' a2') (subF F a1 a2)) ∧
      F.lt (subF F (subF F a1' a2') (subF F a1 a2)) (F.mul (twoF F) eps) := by
    intro eps a1 a1' a2 a2' h1l h1h h2l h2h
    have heq : subF F (subF F a1' a2') (subF F a1 a2) =
        F.add (subF F a1' a1) (F.neg (subF F a2' a2)) := by
      dsimp only [subF]
      rw [neg_add, neg_neg, add_four_swap F a1' (F.neg a2') (F.neg a1) a2,
          F.add_comm (F.neg a2') a2, neg_add, neg_neg, F.add_comm (F.neg a2') a2]
    rw [heq]
    have h2l' : F.lt (F.neg eps) (F.neg (subF F a2' a2)) := neg_lt_neg F h2h
    have h2h' : F.lt (F.neg (subF F a2' a2)) eps := by
      have := neg_lt_neg F h2l; rw [neg_neg] at this; exact this
    have h2e : F.mul (twoF F) eps = F.add eps eps := by dsimp only [twoF]; rw [right_distrib, F.one_mul]
    rw [h2e, neg_add]
    exact ⟨add_lt_add F h1l h2l', add_lt_add F h1h h2h'⟩
  have hadd_near : ∀ (eps a1 a1' a2 a2' : F.carrier),
      F.lt (F.neg eps) (subF F a1' a1) → F.lt (subF F a1' a1) eps →
      F.lt (F.neg eps) (subF F a2' a2) → F.lt (subF F a2' a2) eps →
      F.lt (F.neg (F.mul (twoF F) eps)) (subF F (F.add a1' a2') (F.add a1 a2)) ∧
      F.lt (subF F (F.add a1' a2') (F.add a1 a2)) (F.mul (twoF F) eps) := by
    intro eps a1 a1' a2 a2' h1l h1h h2l h2h
    have heq : subF F (F.add a1' a2') (F.add a1 a2) =
        F.add (subF F a1' a1) (subF F a2' a2) := by
      dsimp only [subF]
      rw [neg_add, add_four_swap F a1' a2' (F.neg a1) (F.neg a2)]
    rw [heq]
    have h2e : F.mul (twoF F) eps = F.add eps eps := by dsimp only [twoF]; rw [right_distrib, F.one_mul]
    rw [h2e, neg_add]
    exact ⟨add_lt_add F h1l h2l, add_lt_add F h1h h2h⟩
  -- Unified bound for any strict inequality between distSq and (r1+r2)² or (r1-r2)²
  let Bx := F.add (F.mul (twoF F) (F.add (sqF F (subF F c₁.cx c₂.cx)) F.one)) F.one
  let By := F.add (F.mul (twoF F) (F.add (sqF F (subF F c₁.cy c₂.cy)) F.one)) F.one
  let Badd := F.add (F.mul (twoF F) (F.add (sqF F (F.add c₁.rad c₂.rad)) F.one)) F.one
  let Bsub := F.add (F.mul (twoF F) (F.add (sqF F (subF F c₁.rad c₂.rad)) F.one)) F.one
  let K := F.add (F.add Bx By) (F.add Badd Bsub)
  have hBx : F.lt F.zero Bx := hB_pos _
  have hBy : F.lt F.zero By := hB_pos _
  have hBadd : F.lt F.zero Badd := hB_pos _
  have hBsub : F.lt F.zero Bsub := hB_pos _
  have hK_pos : F.lt F.zero K := by
    have h1 := add_lt_add F hBx hBy; rw [F.zero_add] at h1
    have h2 := add_lt_add F hBadd hBsub; rw [F.zero_add] at h2
    have h3 := add_lt_add F h1 h2; rw [F.zero_add] at h3; exact h3
  have hK_gt_add : F.lt (F.add (F.add Bx By) Badd) K := by
    dsimp only [K]
    rw [← F.add_assoc (F.add Bx By) Badd Bsub]
    have := F.add_lt_add_left hBsub (F.add (F.add Bx By) Badd); rw [add_zero] at this; exact this
  have hK_gt_sub : F.lt (F.add (F.add Bx By) Bsub) K := by
    dsimp only [K]
    rw [F.add_comm Badd Bsub, ← F.add_assoc (F.add Bx By) Bsub Badd]
    have := F.add_lt_add_left hBadd (F.add (F.add Bx By) Bsub); rw [add_zero] at this; exact this
  -- Given gap > 0, choose eps = min(1/2, gap / (2 K))
  have hchoose : ∀ gap : F.carrier, F.lt F.zero gap →
      ∃ eps : F.carrier, F.lt F.zero eps ∧
        leF F (F.mul (twoF F) eps) F.one ∧
        F.lt (F.mul (F.mul (twoF F) eps) K) gap := by
    intro gap hgap
    let e1 := F.inv (twoF F)
    have he1_pos : F.lt F.zero e1 := inv_pos F (zero_lt_two F)
    let e2 := F.mul gap (F.inv (F.mul (twoF F) (F.mul (twoF F) K)))
    have h4K_pos : F.lt F.zero (F.mul (twoF F) (F.mul (twoF F) K)) :=
      F.mul_pos (zero_lt_two F) (F.mul_pos (zero_lt_two F) hK_pos)
    have he2_pos : F.lt F.zero e2 := F.mul_pos hgap (inv_pos F h4K_pos)
    obtain ⟨eps, heps_pos, he1, he2⟩ := min_pos F he1_pos he2_pos
    refine ⟨eps, heps_pos, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg F (Or.inl (zero_lt_two F)) (Or.inl heps_pos) (le_refl F _) he1
      rw [F.mul_inv_cancel (two_ne_zero F)] at h; exact h
    · have h1 := mul_le_mul_of_nonneg F (Or.inl (zero_lt_two F)) (Or.inl heps_pos) (le_refl F _) he2
      have h2 := mul_le_mul_of_nonneg F (Or.inl (F.mul_pos (zero_lt_two F) heps_pos)) (Or.inl hK_pos) h1 (le_refl F K)
      have hval : F.mul (F.mul (twoF F) e2) K = F.mul gap (F.inv (twoF F)) := by
        dsimp only [e2]
        have h4K_ne := (lt_ne F h4K_pos).symm
        apply mul_cancel_left F (two_ne_zero F)
        have hlhs : F.mul (twoF F) (F.mul (F.mul (twoF F) (F.mul gap (F.inv (F.mul (twoF F) (F.mul (twoF F) K))))) K) =
            F.mul gap (F.mul (F.mul (twoF F) (F.mul (twoF F) K)) (F.inv (F.mul (twoF F) (F.mul (twoF F) K)))) := by
          rw [F.mul_comm (F.mul (twoF F) (F.mul gap _)) K]
          rw [← F.mul_assoc (twoF F) K]
          rw [F.mul_comm (F.mul (twoF F) K) (F.mul (twoF F) _)]
          rw [F.mul_assoc (twoF F) (F.mul gap _) (F.mul (twoF F) K)]
          rw [F.mul_comm (F.mul gap _) (F.mul (twoF F) K)]
          rw [← F.mul_assoc (twoF F) (F.mul (twoF F) K)]
          rw [F.mul_comm (F.mul (twoF F) (F.mul (twoF F) K)) (F.mul gap _)]
          rw [F.mul_assoc gap (F.inv _) (F.mul (twoF F) (F.mul (twoF F) K))]
          rw [F.mul_comm (F.inv _) (F.mul (twoF F) (F.mul (twoF F) K))]
        have hrhs : F.mul (twoF F) (F.mul gap (F.inv (twoF F))) = gap := by
          rw [F.mul_comm gap (F.inv (twoF F)), ← F.mul_assoc, F.mul_inv_cancel (two_ne_zero F), F.one_mul]
        rw [hlhs, F.mul_inv_cancel h4K_ne, mul_one, hrhs]
      rw [hval] at h2
      have hhalf : F.lt (F.mul gap (F.inv (twoF F))) gap := by
        have h12 : F.lt (F.inv (twoF F)) F.one := by
          have := mul_lt_mul_of_pos_left F (by
            have h := F.add_lt_add_left F.zero_lt_one F.one; rw [add_zero] at h; exact h : F.lt F.one (twoF F))
            (inv_pos F (zero_lt_two F))
          rw [mul_one, inv_mul_cancel F (two_ne_zero F)] at this; exact this
        have := mul_lt_mul_of_pos_left F h12 hgap
        rw [mul_one] at this; exact this
      exact lt_of_le_of_lt F h2 hhalf
  -- Perturbation of distSq - sq(r1+r2) and distSq - sq(r1-r2)
  have hpert_add : ∀ (eps : F.carrier) (c1' c2' : Circle F),
      F.lt F.zero eps → leF F (F.mul (twoF F) eps) F.one →
      CircleNear eps c₁ c1' → CircleNear eps c₂ c2' →
      let d1 := subF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))
      let d2 := subF F (distSq F c1'.center c2'.center) (sqF F (F.add c1'.rad c2'.rad))
      F.lt (F.neg (F.mul (F.mul (twoF F) eps) K)) (subF F d2 d1) ∧
      F.lt (subF F d2 d1) (F.mul (F.mul (twoF F) eps) K) := by
    intro eps c1' c2' heps h2le h1 h2
    rcases h1 with ⟨hx1l, hx1h, hy1l, hy1h, hr1l, hr1h⟩
    rcases h2 with ⟨hx2l, hx2h, hy2l, hy2h, hr2l, hr2h⟩
    have h2pos := F.mul_pos (zero_lt_two F) heps
    obtain ⟨hxl, hxh⟩ := hsub_near eps _ _ _ _ hx1l hx1h hx2l hx2h
    obtain ⟨hyl, hyh⟩ := hsub_near eps _ _ _ _ hy1l hy1h hy2l hy2h
    obtain ⟨hrl, hrh⟩ := hadd_near eps _ _ _ _ hr1l hr1h hr2l hr2h
    obtain ⟨hsxl, hsxh⟩ := sq_perturb_bound F _ _ _ h2pos h2le hxl hxh
    obtain ⟨hsyl, hsyh⟩ := sq_perturb_bound F _ _ _ h2pos h2le hyl hyh
    obtain ⟨hsrl, hsrh⟩ := sq_perturb_bound F _ _ _ h2pos h2le hrl hrh
    have hsplit : subF F (subF F (distSq F c1'.center c2'.center) (sqF F (F.add c1'.rad c2'.rad)))
                         (subF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))) =
        F.add (F.add (subF F (sqF F (subF F c1'.cx c2'.cx)) (sqF F (subF F c₁.cx c₂.cx)))
                     (subF F (sqF F (subF F c1'.cy c2'.cy)) (sqF F (subF F c₁.cy c₂.cy))))
              (F.neg (subF F (sqF F (F.add c1'.rad c2'.rad)) (sqF F (F.add c₁.rad c₂.rad)))) := by
      dsimp only [distSq, Circle.center, subF]
      rw [neg_add, neg_add, neg_neg, neg_add, neg_neg]
      rw [add_four_swap F (F.add (sqF F (F.add c1'.cx (F.neg c2'.cx))) (sqF F (F.add c1'.cy (F.neg c2'.cy))))
            (F.neg (sqF F (F.add c1'.rad c2'.rad)))
            (F.add (F.neg (sqF F (F.add c₁.cx (F.neg c₂.cx)))) (F.neg (sqF F (F.add c₁.cy (F.neg c₂.cy)))))
            (sqF F (F.add c₁.rad c₂.rad))]
      rw [add_four_swap F (sqF F (F.add c1'.cx (F.neg c2'.cx))) (sqF F (F.add c1'.cy (F.neg c2'.cy)))
            (F.neg (sqF F (F.add c₁.cx (F.neg c₂.cx)))) (F.neg (sqF F (F.add c₁.cy (F.neg c₂.cy))))]
    dsimp only
    rw [hsplit]
    have hnr_hi : F.lt (F.neg (subF F (sqF F (F.add c1'.rad c2'.rad)) (sqF F (F.add c₁.rad c₂.rad))))
        (F.mul (F.mul (twoF F) eps) Badd) := by
      have := neg_lt_neg F hsrl; rw [neg_neg] at this; exact this
    have hnr_lo : F.lt (F.neg (F.mul (F.mul (twoF F) eps) Badd))
        (F.neg (subF F (sqF F (F.add c1'.rad c2'.rad)) (sqF F (F.add c₁.rad c₂.rad)))) :=
      neg_lt_neg F hsrh
    have hK_mul : F.lt (F.mul (F.mul (twoF F) eps) (F.add (F.add Bx By) Badd))
        (F.mul (F.mul (twoF F) eps) K) := mul_lt_mul_of_pos_left F hK_gt_add h2pos
    constructor
    · have hsum := add_lt_add F (add_lt_add F hsxl hsyl) hnr_lo
      rw [← neg_add, ← neg_add, ← F.left_distrib, ← F.left_distrib] at hsum
      exact F.lt_trans (neg_lt_neg F hK_mul) hsum
    · have hsum := add_lt_add F (add_lt_add F hsxh hsyh) hnr_hi
      rw [← F.left_distrib, ← F.left_distrib] at hsum
      exact F.lt_trans hsum hK_mul
  have hpert_sub : ∀ (eps : F.carrier) (c1' c2' : Circle F),
      F.lt F.zero eps → leF F (F.mul (twoF F) eps) F.one →
      CircleNear eps c₁ c1' → CircleNear eps c₂ c2' →
      let d1 := subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))
      let d2 := subF F (distSq F c1'.center c2'.center) (sqF F (subF F c1'.rad c2'.rad))
      F.lt (F.neg (F.mul (F.mul (twoF F) eps) K)) (subF F d2 d1) ∧
      F.lt (subF F d2 d1) (F.mul (F.mul (twoF F) eps) K) := by
    intro eps c1' c2' heps h2le h1 h2
    rcases h1 with ⟨hx1l, hx1h, hy1l, hy1h, hr1l, hr1h⟩
    rcases h2 with ⟨hx2l, hx2h, hy2l, hy2h, hr2l, hr2h⟩
    have h2pos := F.mul_pos (zero_lt_two F) heps
    obtain ⟨hxl, hxh⟩ := hsub_near eps _ _ _ _ hx1l hx1h hx2l hx2h
    obtain ⟨hyl, hyh⟩ := hsub_near eps _ _ _ _ hy1l hy1h hy2l hy2h
    obtain ⟨hrl, hrh⟩ := hsub_near eps _ _ _ _ hr1l hr1h hr2l hr2h
    obtain ⟨hsxl, hsxh⟩ := sq_perturb_bound F _ _ _ h2pos h2le hxl hxh
    obtain ⟨hsyl, hsyh⟩ := sq_perturb_bound F _ _ _ h2pos h2le hyl hyh
    obtain ⟨hsrl, hsrh⟩ := sq_perturb_bound F _ _ _ h2pos h2le hrl hrh
    have hsplit : subF F (subF F (distSq F c1'.center c2'.center) (sqF F (subF F c1'.rad c2'.rad)))
                         (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))) =
        F.add (F.add (subF F (sqF F (subF F c1'.cx c2'.cx)) (sqF F (subF F c₁.cx c₂.cx)))
                     (subF F (sqF F (subF F c1'.cy c2'.cy)) (sqF F (subF F c₁.cy c₂.cy))))
              (F.neg (subF F (sqF F (subF F c1'.rad c2'.rad)) (sqF F (subF F c₁.rad c₂.rad)))) := by
      dsimp only [distSq, Circle.center, subF]
      rw [neg_add, neg_add, neg_neg, neg_add, neg_neg]
      rw [add_four_swap F (F.add (sqF F (F.add c1'.cx (F.neg c2'.cx))) (sqF F (F.add c1'.cy (F.neg c2'.cy))))
            (F.neg (sqF F (F.add c1'.rad (F.neg c2'.rad))))
            (F.add (F.neg (sqF F (F.add c₁.cx (F.neg c₂.cx)))) (F.neg (sqF F (F.add c₁.cy (F.neg c₂.cy)))))
            (sqF F (F.add c₁.rad (F.neg c₂.rad)))]
      rw [add_four_swap F (sqF F (F.add c1'.cx (F.neg c2'.cx))) (sqF F (F.add c1'.cy (F.neg c2'.cy)))
            (F.neg (sqF F (F.add c₁.cx (F.neg c₂.cx)))) (F.neg (sqF F (F.add c₁.cy (F.neg c₂.cy))))]
    dsimp only
    rw [hsplit]
    have hnr_hi : F.lt (F.neg (subF F (sqF F (subF F c1'.rad c2'.rad)) (sqF F (subF F c₁.rad c₂.rad))))
        (F.mul (F.mul (twoF F) eps) Bsub) := by
      have := neg_lt_neg F hsrl; rw [neg_neg] at this; exact this
    have hnr_lo : F.lt (F.neg (F.mul (F.mul (twoF F) eps) Bsub))
        (F.neg (subF F (sqF F (subF F c1'.rad c2'.rad)) (sqF F (subF F c₁.rad c₂.rad)))) :=
      neg_lt_neg F hsrh
    have hK_mul : F.lt (F.mul (F.mul (twoF F) eps) (F.add (F.add Bx By) Bsub))
        (F.mul (F.mul (twoF F) eps) K) := mul_lt_mul_of_pos_left F hK_gt_sub h2pos
    constructor
    · have hsum := add_lt_add F (add_lt_add F hsxl hsyl) hnr_lo
      rw [← neg_add, ← neg_add, ← F.left_distrib, ← F.left_distrib] at hsum
      exact F.lt_trans (neg_lt_neg F hK_mul) hsum
    · have hsum := add_lt_add F (add_lt_add F hsxh hsyh) hnr_hi
      rw [← F.left_distrib, ← F.left_distrib] at hsum
      exact F.lt_trans hsum hK_mul
  obtain ⟨r0, hr0, huniq⟩ := c2_partition F c₁ c₂
  have hreg := (tanDisc_ne_zero_iff F c₁ c₂).mp htan
  rcases hreg with hext | htr | hn12 | hn21
  · -- extDisj
    have hgap : F.lt F.zero (subF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))) :=
      (lt_iff_sub_pos F _ _).mp hext
    obtain ⟨eps, heps, h2le, hKlt⟩ := hchoose _ hgap
    refine ⟨eps, heps, fun c1' c2' h1 h2 r hr => ?_⟩
    have hr_eq : r = .extDisj := (huniq r hr).trans (huniq .extDisj hext).symm
    subst hr_eq
    obtain ⟨hlo, _⟩ := hpert_add eps c1' c2' heps h2le h1 h2
    have hpos : F.lt F.zero (subF F (distSq F c1'.center c2'.center) (sqF F (F.add c1'.rad c2'.rad))) := by
      -- Simply: d2 = (d2 - d1) + d1 > -d1 + d1 = 0
      have hsub_gt := F.lt_trans (neg_lt_neg F hKlt) hlo
      have h2' := add_lt_add_right F hsub_gt (subF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad)))
      rw [F.add_left_neg, sub_add_cancel] at h2'
      exact h2'
    exact (lt_iff_sub_pos F _ _).mpr hpos
  · -- transverse
    have hgap1 : F.lt F.zero (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))) :=
      (lt_iff_sub_pos F _ _).mp htr.1
    have hgap2 : F.lt F.zero (subF F (sqF F (F.add c₁.rad c₂.rad)) (distSq F c₁.center c₂.center)) :=
      (lt_iff_sub_pos F _ _).mp htr.2
    obtain ⟨g, hg, hg1, hg2⟩ := min_pos F hgap1 hgap2
    obtain ⟨eps, heps, h2le, hKlt⟩ := hchoose g hg
    refine ⟨eps, heps, fun c1' c2' h1 h2 r hr => ?_⟩
    have hr_eq : r = .transverse := (huniq r hr).trans (huniq .transverse htr).symm
    subst hr_eq
    obtain ⟨hlo1, _⟩ := hpert_sub eps c1' c2' heps h2le h1 h2
    obtain ⟨_, hhi2⟩ := hpert_add eps c1' c2' heps h2le h1 h2
    constructor
    · have hsub_gt := F.lt_trans (neg_lt_neg F (lt_of_lt_of_le F hKlt hg1)) hlo1
      have h2' := add_lt_add_right F hsub_gt (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad)))
      rw [F.add_left_neg, sub_add_cancel] at h2'
      exact (lt_iff_sub_pos F _ _).mpr h2'
    · have hlt2 := F.lt_trans hhi2 (lt_of_lt_of_le F hKlt hg2)
      have h2' := add_lt_add_right F hlt2 (subF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad)))
      rw [sub_add_cancel] at h2'
      have hzero : F.add (subF F (sqF F (F.add c₁.rad c₂.rad)) (distSq F c₁.center c₂.center))
                         (subF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))) = F.zero := by
        rw [← sub_neg_swap, F.add_left_neg]
      rw [hzero] at h2'
      have h3 := neg_lt_neg F h2'
      rw [neg_zero, sub_neg_swap] at h3
      exact (lt_iff_sub_pos F _ _).mpr h3
  · -- nested12
    have hgap1 : F.lt F.zero (subF F c₁.rad c₂.rad) := (lt_iff_sub_pos F _ _).mp hn12.1
    have hgap2 : F.lt F.zero (subF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center)) :=
      (lt_iff_sub_pos F _ _).mp hn12.2
    obtain ⟨eps1, heps1, h2le1, hKlt1⟩ := hchoose _ hgap2
    let eps2 := F.mul (subF F c₁.rad c₂.rad) (F.inv (twoF F))
    have heps2 : F.lt F.zero eps2 := F.mul_pos hgap1 (inv_pos F (zero_lt_two F))
    obtain ⟨eps, heps, hle1, hle2⟩ := min_pos F heps1 heps2
    have h2le : leF F (F.mul (twoF F) eps) F.one :=
      le_trans F (mul_le_mul_of_nonneg F (Or.inl (zero_lt_two F)) (Or.inl heps) (le_refl F _) hle1) h2le1
    refine ⟨eps, heps, fun c1' c2' h1 h2 r hr => ?_⟩
    have hr_eq : r = .nested12 := (huniq r hr).trans (huniq .nested12 hn12).symm
    subst hr_eq
    have h1' := circleNear_mono F hle1 h1
    have h2' := circleNear_mono F hle1 h2
    obtain ⟨_, hhi⟩ := hpert_sub eps1 c1' c2' heps1 h2le1 h1' h2'
    constructor
    · rcases h1 with ⟨_, _, _, _, hr1l, hr1h⟩
      rcases h2 with ⟨_, _, _, _, hr2l, hr2h⟩
      have hdiff_gt : F.lt (F.neg (F.mul (twoF F) eps)) (subF F (subF F c1'.rad c2'.rad) (subF F c₁.rad c₂.rad)) :=
        (hsub_near eps _ _ _ _ hr1l hr1h hr2l hr2h).1
      have h2eps_le : leF F (F.mul (twoF F) eps) (subF F c₁.rad c₂.rad) := by
        have h := mul_le_mul_of_nonneg F (Or.inl (zero_lt_two F)) (Or.inl heps) (le_refl F _) hle2
        dsimp only [eps2] at h
        rw [F.mul_comm (subF F c₁.rad c₂.rad) (F.inv (twoF F)), ← F.mul_assoc,
            F.mul_inv_cancel (two_ne_zero F), F.one_mul] at h
        exact h
      have hneg_le : leF F (F.neg (subF F c₁.rad c₂.rad)) (F.neg (F.mul (twoF F) eps)) := by
        rcases h2eps_le with h | h
        · exact Or.inl (neg_lt_neg F h)
        · rw [h]; exact Or.inr rfl
      have h3 := add_lt_add_right F (lt_of_le_of_lt F hneg_le hdiff_gt) (subF F c₁.rad c₂.rad)
      rw [F.add_left_neg, sub_add_cancel] at h3
      exact (lt_iff_sub_pos F _ _).mpr h3
    · have hlt := F.lt_trans hhi hKlt1
      have h3 := add_lt_add_right F hlt (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad)))
      rw [sub_add_cancel] at h3
      have hzero : F.add (subF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center))
                         (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))) = F.zero := by
        rw [← sub_neg_swap, F.add_left_neg]
      rw [hzero] at h3
      have h4 := neg_lt_neg F h3
      rw [neg_zero, sub_neg_swap] at h4
      exact (lt_iff_sub_pos F _ _).mpr h4
  · -- nested21
    have hgap1 : F.lt F.zero (subF F c₂.rad c₁.rad) := (lt_iff_sub_pos F _ _).mp hn21.1
    have hgap2 : F.lt F.zero (subF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center)) :=
      (lt_iff_sub_pos F _ _).mp hn21.2
    obtain ⟨eps1, heps1, h2le1, hKlt1⟩ := hchoose _ hgap2
    let eps2 := F.mul (subF F c₂.rad c₁.rad) (F.inv (twoF F))
    have heps2 : F.lt F.zero eps2 := F.mul_pos hgap1 (inv_pos F (zero_lt_two F))
    obtain ⟨eps, heps, hle1, hle2⟩ := min_pos F heps1 heps2
    refine ⟨eps, heps, fun c1' c2' h1 h2 r hr => ?_⟩
    have hr_eq : r = .nested21 := (huniq r hr).trans (huniq .nested21 hn21).symm
    subst hr_eq
    have h1' := circleNear_mono F hle1 h1
    have h2' := circleNear_mono F hle1 h2
    obtain ⟨_, hhi⟩ := hpert_sub eps1 c1' c2' heps1 h2le1 h1' h2'
    constructor
    · have hdiff_gt : F.lt (F.neg (F.mul (twoF F) eps)) (subF F (subF F c2'.rad c1'.rad) (subF F c₂.rad c₁.rad)) := by
        have h := hsub_near eps _ _ _ _ h2.2.2.2.2.1 h2.2.2.2.2.2 h1.2.2.2.2.1 h1.2.2.2.2.2
        exact h.1
      have h2eps_le : leF F (F.mul (twoF F) eps) (subF F c₂.rad c₁.rad) := by
        have h := mul_le_mul_of_nonneg F (Or.inl (zero_lt_two F)) (Or.inl heps) (le_refl F _) hle2
        dsimp only [eps2] at h
        rw [F.mul_comm (subF F c₂.rad c₁.rad) (F.inv (twoF F)), ← F.mul_assoc,
            F.mul_inv_cancel (two_ne_zero F), F.one_mul] at h
        exact h
      have hneg_le : leF F (F.neg (subF F c₂.rad c₁.rad)) (F.neg (F.mul (twoF F) eps)) := by
        rcases h2eps_le with h | h
        · exact Or.inl (neg_lt_neg F h)
        · rw [h]; exact Or.inr rfl
      have h3 := add_lt_add_right F (lt_of_le_of_lt F hneg_le hdiff_gt) (subF F c₂.rad c₁.rad)
      rw [F.add_left_neg, sub_add_cancel] at h3
      exact (lt_iff_sub_pos F _ _).mpr h3
    · have hlt := F.lt_trans hhi hKlt1
      have h3 := add_lt_add_right F hlt (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad)))
      rw [sub_add_cancel] at h3
      have hzero : F.add (subF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center))
                         (subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))) = F.zero := by
        rw [← sub_neg_swap, F.add_left_neg]
      rw [hzero] at h3
      have h4 := neg_lt_neg F h3
      rw [neg_zero, sub_neg_swap] at h4
      exact (lt_iff_sub_pos F _ _).mpr h4

private theorem fin_min_eps (F : OrderedField) :
    ∀ {m : Nat} (P : Fin m → F.carrier → Prop),
      (∀ i : Fin m, ∃ e : F.carrier, F.lt F.zero e ∧ P i e) →
      (∀ i : Fin m, ∀ e1 e2 : F.carrier, F.lt F.zero e1 → leF F e1 e2 → P i e2 → P i e1) →
      ∃ e : F.carrier, F.lt F.zero e ∧ ∀ i : Fin m, P i e
  | 0, _, _, _ => ⟨F.one, F.zero_lt_one, fun i => Fin.elim0 i⟩
  | k + 1, P, hex, hmono => by
    obtain ⟨e0, he0, hp0⟩ := hex ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨e1, he1, hp1⟩ := fin_min_eps F (fun i : Fin k => P i.succ)
      (fun i => hex i.succ) (fun i => hmono i.succ)
    obtain ⟨e, he, hle0, hle1⟩ := min_pos F he0 he1
    refine ⟨e, he, fun i => ?_⟩
    cases i with | mk val hlt =>
    cases val with
    | zero => exact hmono ⟨0, Nat.zero_lt_succ k⟩ e e0 he hle0 hp0
    | succ v => exact hmono ⟨v + 1, hlt⟩ e e1 he hle1 (hp1 ⟨v, Nat.lt_of_succ_lt_succ hlt⟩)

private theorem regular_open_ball (F : OrderedField) (n : Nat) (C : Fin n → Circle F)
    (hreg : IsRegularConfig C) :
    ∃ eps : F.carrier, F.lt F.zero eps ∧
      ∀ C' : Fin n → Circle F,
        (∀ i : Fin n, CircleNear eps (C i) (C' i)) →
        ∀ (i j : Fin n) (r : Rel2), i ≠ j → HasRel2 (C i) (C j) r → HasRel2 (C' i) (C' j) r := by
  let P : Fin n → F.carrier → Prop := fun i eps =>
    ∀ (j : Fin n) (c1' c2' : Circle F), i ≠ j →
      CircleNear eps (C i) c1' → CircleNear eps (C j) c2' →
      ∀ r : Rel2, HasRel2 (C i) (C j) r → HasRel2 c1' c2' r
  have hex_i : ∀ i : Fin n, ∃ e : F.carrier, F.lt F.zero e ∧ P i e := by
    intro i
    let Q : Fin n → F.carrier → Prop := fun j eps =>
      ∀ (c1' c2' : Circle F), i ≠ j →
        CircleNear eps (C i) c1' → CircleNear eps (C j) c2' →
        ∀ r : Rel2, HasRel2 (C i) (C j) r → HasRel2 c1' c2' r
    apply fin_min_eps F Q
    · intro j
      if hij : i = j then
        exact ⟨F.one, F.zero_lt_one, fun _ _ hne => False.elim (hne hij)⟩
      else
        obtain ⟨e, he, hstab⟩ := pair_regular_stable F (C i) (C j) (hreg.1 i j hij)
        exact ⟨e, he, fun c1' c2' _ h1 h2 r hr => hstab c1' c2' h1 h2 r hr⟩
    · intro j e1 e2 _ hle hQ c1' c2' hne h1 h2 r hr
      exact hQ c1' c2' hne (circleNear_mono F hle h1) (circleNear_mono F hle h2) r hr
  have hmono_i : ∀ i : Fin n, ∀ e1 e2 : F.carrier, F.lt F.zero e1 → leF F e1 e2 → P i e2 → P i e1 := by
    intro i e1 e2 _ hle hP j c1' c2' hne h1 h2 r hr
    exact hP j c1' c2' hne (circleNear_mono F hle h1) (circleNear_mono F hle h2) r hr
  obtain ⟨eps, heps, hall⟩ := fin_min_eps F P hex_i hmono_i
  exact ⟨eps, heps, fun C' hnear i j r hne hr => hall i j (C' i) (C' j) hne (hnear i) (hnear j) r hr⟩

private theorem prove_pillar3 : Pillar3SymmetryCyclographicAndStability := by
  refine ⟨?_, cyclographic_light_cone, regular_open_ball⟩
  intro F S c₁ c₂ c₃
  refine ⟨sim_preserves_rel2 F S c₁ c₂, ?_⟩
  rintro ⟨p, hp1, hp2, hp3⟩
  refine ⟨S.actPt p, ?_, ?_, ?_⟩
  · change distSq F (S.actPt p) (S.actPt c₁.center) = sqF F (F.mul S.scale c₁.rad)
    rw [sim_distSq, sq_mul, hp1]
  · change distSq F (S.actPt p) (S.actPt c₂.center) = sqF F (F.mul S.scale c₂.rad)
    rw [sim_distSq, sq_mul, hp2]
  · change distSq F (S.actPt p) (S.actPt c₃.center) = sqF F (F.mul S.scale c₃.rad)
    rw [sim_distSq, sq_mul, hp3]

/-! ### Section 6: Pillar 4 — Laminar Forests, Exact `C₂`/`C₃` Enumeration & Wall Crossing -/

private theorem nested_trans (F : OrderedField) {c₁ c₂ c₃ : Circle F}
    (h12 : HasRel2 c₁ c₂ .nested12) (h23 : HasRel2 c₂ c₃ .nested12) :
    HasRel2 c₁ c₃ .nested12 := by
  refine ⟨F.lt_trans h23.1 h12.1, ?_⟩
  let u : Pt2 F := (subF F c₁.cx c₂.cx, subF F c₁.cy c₂.cy)
  let v : Pt2 F := (subF F c₂.cx c₃.cx, subF F c₂.cy c₃.cy)
  have hs : F.lt F.zero (subF F c₁.rad c₂.rad) := (lt_iff_sub_pos F _ _).mp h12.1
  have ht : F.lt F.zero (subF F c₂.rad c₃.rad) := (lt_iff_sub_pos F _ _).mp h23.1
  have hlt := normSq2_add_lt_sq F (u := u) (v := v) hs ht (Or.inl h12.2) h23.2
  have huv : normSq2 F (F.add u.1 v.1, F.add u.2 v.2) = distSq F c₁.center c₃.center := by
    dsimp only [normSq2, distSq, Circle.center, u, v]
    rw [sub_add_sub, sub_add_sub]
  have hrad : F.add (subF F c₁.rad c₂.rad) (subF F c₂.rad c₃.rad) = subF F c₁.rad c₃.rad :=
    sub_add_sub F c₁.rad c₂.rad c₃.rad
  rw [huv, hrad] at hlt
  exact hlt

private theorem nested_extDisj_compat (F : OrderedField) {c₁ c₂ c₃ : Circle F}
    (h12 : HasRel2 c₁ c₂ .extDisj) (h23 : HasRel2 c₂ c₃ .nested12) :
    HasRel2 c₁ c₃ .extDisj := by
  rcases F.lt_trichotomy (sqF F (F.add c₁.rad c₃.rad)) (distSq F c₁.center c₃.center) with h | h | h
  · exact h
  · exfalso
    let u : Pt2 F := (subF F c₁.cx c₃.cx, subF F c₁.cy c₃.cy)
    let v : Pt2 F := (subF F c₃.cx c₂.cx, subF F c₃.cy c₂.cy)
    have hs : F.lt F.zero (F.add c₁.rad c₃.rad) := by
      have := add_lt_add F c₁.rad_pos c₃.rad_pos; rw [F.zero_add] at this; exact this
    have ht : F.lt F.zero (subF F c₂.rad c₃.rad) := (lt_iff_sub_pos F _ _).mp h23.1
    have hv : F.lt (normSq2 F v) (sqF F (subF F c₂.rad c₃.rad)) := by
      have : normSq2 F v = distSq F c₂.center c₃.center := by rw [distSq_comm]; rfl
      rw [this]; exact h23.2
    have hlt := normSq2_add_lt_sq F (u := u) (v := v) hs ht (Or.inr h.symm) hv
    have huv : normSq2 F (F.add u.1 v.1, F.add u.2 v.2) = distSq F c₁.center c₂.center := by
      dsimp only [normSq2, distSq, Circle.center, u, v]; rw [sub_add_sub, sub_add_sub]
    have hrad : F.add (F.add c₁.rad c₃.rad) (subF F c₂.rad c₃.rad) = F.add c₁.rad c₂.rad := by
      dsimp only [subF]
      rw [F.add_assoc c₁.rad c₃.rad, F.add_comm c₂.rad (F.neg c₃.rad),
          ← F.add_assoc c₃.rad (F.neg c₃.rad), add_right_neg, F.zero_add]
    rw [huv, hrad] at hlt
    exact lt_asymm F h12 hlt
  · exfalso
    let u : Pt2 F := (subF F c₁.cx c₃.cx, subF F c₁.cy c₃.cy)
    let v : Pt2 F := (subF F c₃.cx c₂.cx, subF F c₃.cy c₂.cy)
    have hs : F.lt F.zero (F.add c₁.rad c₃.rad) := by
      have := add_lt_add F c₁.rad_pos c₃.rad_pos; rw [F.zero_add] at this; exact this
    have ht : F.lt F.zero (subF F c₂.rad c₃.rad) := (lt_iff_sub_pos F _ _).mp h23.1
    have hv : F.lt (normSq2 F v) (sqF F (subF F c₂.rad c₃.rad)) := by
      have : normSq2 F v = distSq F c₂.center c₃.center := by rw [distSq_comm]; rfl
      rw [this]; exact h23.2
    have hlt := normSq2_add_lt_sq F (u := u) (v := v) hs ht (Or.inl h) hv
    have huv : normSq2 F (F.add u.1 v.1, F.add u.2 v.2) = distSq F c₁.center c₂.center := by
      dsimp only [normSq2, distSq, Circle.center, u, v]; rw [sub_add_sub, sub_add_sub]
    have hrad : F.add (F.add c₁.rad c₃.rad) (subF F c₂.rad c₃.rad) = F.add c₁.rad c₂.rad := by
      dsimp only [subF]
      rw [F.add_assoc c₁.rad c₃.rad, F.add_comm c₂.rad (F.neg c₃.rad),
          ← F.add_assoc c₃.rad (F.neg c₃.rad), add_right_neg, F.zero_add]
    rw [huv, hrad] at hlt
    exact lt_asymm F h12 hlt

private theorem disjoint_is_laminar (F : OrderedField) (n : Nat) (C : Fin n → Circle F)
    (hdisj : IsPairwiseDisjoint C) :
    IsLaminarForest (fun i j => HasRel2 (C i) (C j) .nested12) := by
  refine ⟨fun i hi => F.lt_irrefl _ hi.1,
          fun i j k hij hjk => nested_trans F hij hjk, ?_⟩
  intro i j k hik hjk hij
  rcases hdisj i j hij with hext | hn12 | hn21
  · exfalso
    have hdisj_ik := nested_extDisj_compat F hext hjk
    have hgap := sq_sub_lt_sq_add F (C i).rad_pos (C k).rad_pos
    exact lt_asymm F (F.lt_trans hgap hdisj_ik) hik.2
  · exact Or.inl hn12
  · right
    refine ⟨hn21.1, ?_⟩
    rw [distSq_comm, ← sq_neg F (subF F (C j).rad (C i).rad), sub_neg_swap]
    exact hn21.2

-- Concrete ℚ circle helper
private theorem intCast_lt_iff (a b : Int) : ((a : Rat) < (b : Rat)) ↔ a < b := by
  rw [Rat.lt_iff]
  change a * (1 : Nat) < b * (1 : Nat) ↔ a < b
  simp

private theorem subF_rat_intCast (a b : Int) :
    subF ratOF (a : Rat) (b : Rat) = ((a - b : Int) : Rat) := by
  change (a : Rat) + (-(b : Rat)) = ((a - b : Int) : Rat)
  rw [← Rat.intCast_neg, ← Rat.intCast_add, Int.sub_eq_add_neg]

private theorem twoF_rat_intCast : twoF ratOF = ((2 : Int) : Rat) := by
  change (1 : Rat) + (1 : Rat) = ((2 : Int) : Rat)
  rw [← Rat.intCast_one, ← Rat.intCast_add]
  rfl

private structure IntCircle where
  x : Int
  y : Int
  r : Int
  hr : (0 : Int) < r

private def IntCircle.toRat (c : IntCircle) : Circle ratOF :=
  ⟨(c.x : Rat), (c.y : Rat), (c.r : Rat), (intCast_lt_iff 0 c.r).mpr c.hr⟩

private def forest16 (a : Fin 16) (i j : Fin 3) : Bool :=
  match a.val with
  | 0  => false
  | 1  => i.val == 0 && j.val == 1
  | 2  => i.val == 0 && j.val == 2
  | 3  => i.val == 1 && j.val == 0
  | 4  => i.val == 1 && j.val == 2
  | 5  => i.val == 2 && j.val == 0
  | 6  => i.val == 2 && j.val == 1
  | 7  => i.val == 0 && (j.val == 1 || j.val == 2)
  | 8  => i.val == 1 && (j.val == 0 || j.val == 2)
  | 9  => i.val == 2 && (j.val == 0 || j.val == 1)
  | 10 => (i.val == 0 && j.val == 1) || (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 2)
  | 11 => (i.val == 0 && j.val == 1) || (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 1)
  | 12 => (i.val == 1 && j.val == 0) || (i.val == 1 && j.val == 2) || (i.val == 0 && j.val == 2)
  | 13 => (i.val == 1 && j.val == 0) || (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 0)
  | 14 => (i.val == 2 && j.val == 0) || (i.val == 2 && j.val == 1) || (i.val == 0 && j.val == 1)
  | _  => (i.val == 2 && j.val == 0) || (i.val == 2 && j.val == 1) || (i.val == 1 && j.val == 0)

-- Explicit C₃(ℚ) realization for each of the 16 laminar nesting forests
private def realizeForest16Int (a : Fin 16) (i : Fin 3) : IntCircle :=
  let c0 : IntCircle := ⟨0, 0, 1, by decide⟩
  let c10 : IntCircle := ⟨10, 0, 1, by decide⟩
  let c20 : IntCircle := ⟨20, 0, 1, by decide⟩
  let cBig : IntCircle := ⟨0, 0, 3, by decide⟩
  let cHuge : IntCircle := ⟨0, 0, 5, by decide⟩
  let cStar : IntCircle := ⟨0, 0, 10, by decide⟩
  let cL : IntCircle := ⟨-3, 0, 1, by decide⟩
  let cR : IntCircle := ⟨3, 0, 1, by decide⟩
  match a.val, i.val with
  | 0, 0 => c0 | 0, 1 => c10 | 0, _ => c20
  | 1, 0 => cBig | 1, 1 => c0 | 1, _ => c10
  | 2, 0 => cBig | 2, 1 => c10 | 2, _ => c0
  | 3, 0 => c0 | 3, 1 => cBig | 3, _ => c10
  | 4, 0 => c10 | 4, 1 => cBig | 4, _ => c0
  | 5, 0 => c0 | 5, 1 => c10 | 5, _ => cBig
  | 6, 0 => c10 | 6, 1 => c0 | 6, _ => cBig
  | 7, 0 => cStar | 7, 1 => cL | 7, _ => cR
  | 8, 0 => cL | 8, 1 => cStar | 8, _ => cR
  | 9, 0 => cL | 9, 1 => cR | 9, _ => cStar
  | 10, 0 => cHuge | 10, 1 => cBig | 10, _ => c0
  | 11, 0 => cHuge | 11, 1 => c0 | 11, _ => cBig
  | 12, 0 => cBig | 12, 1 => cHuge | 12, _ => c0
  | 13, 0 => c0 | 13, 1 => cHuge | 13, _ => cBig
  | 14, 0 => cBig | 14, 1 => c0 | 14, _ => cHuge
  | _, 0 => c0 | _, 1 => cBig | _, _ => cHuge

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private def mkF3 (b01 b02 b10 b12 b20 b21 : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 => b01
  | 0, 2 => b02
  | 1, 0 => b10
  | 1, 2 => b12
  | 2, 0 => b20
  | 2, 1 => b21
  | _, _ => false

private def isBoolLam3Check (f : Fin 3 → Fin 3 → Bool) : Bool :=
  (List.finRange 3).all (fun i => !f i i) &&
  (List.finRange 3).all (fun i => (List.finRange 3).all (fun j => (List.finRange 3).all (fun k =>
    !(f i j && f j k) || f i k))) &&
  (List.finRange 3).all (fun i => (List.finRange 3).all (fun j => (List.finRange 3).all (fun k =>
    !(f i k && f j k && (i != j)) || (f i j || f j i))))

private theorem forest16_exhaustive_aux :
    ∀ b01 b02 b10 b12 b20 b21 : Bool,
      isBoolLam3Check (mkF3 b01 b02 b10 b12 b20 b21) = true →
      ∃ a : Fin 16, ∀ i j : Fin 3, mkF3 b01 b02 b10 b12 b20 b21 i j = forest16 a i j := by
  decide

private theorem forest16_exhaustive (f : Fin 3 → Fin 3 → Bool) (hf : IsBoolLaminar3 f) :
    ∃ a : Fin 16, ∀ i j : Fin 3, f i j = forest16 a i j := by
  obtain ⟨hirr, htr, hlam⟩ := hf
  let g := mkF3
    (f ⟨0, by decide⟩ ⟨1, by decide⟩) (f ⟨0, by decide⟩ ⟨2, by decide⟩)
    (f ⟨1, by decide⟩ ⟨0, by decide⟩) (f ⟨1, by decide⟩ ⟨2, by decide⟩)
    (f ⟨2, by decide⟩ ⟨0, by decide⟩) (f ⟨2, by decide⟩ ⟨1, by decide⟩)
  have hfg : ∀ i j : Fin 3, f i j = g i j := by
    apply fin3_cases <;> apply fin3_cases
    · exact hirr ⟨0, by decide⟩
    · rfl
    · rfl
    · rfl
    · exact hirr ⟨1, by decide⟩
    · rfl
    · rfl
    · rfl
    · exact hirr ⟨2, by decide⟩
  have hg_check : isBoolLam3Check g = true := by
    have h1 : ∀ i : Fin 3, (!g i i) = true := by
      intro i; rw [← hfg i i, hirr i]; rfl
    have h2 : ∀ i j k : Fin 3, (!(g i j && g j k) || g i k) = true := by
      intro i j k
      rw [← hfg i j, ← hfg j k, ← hfg i k]
      cases hij : f i j <;> cases hjk : f j k
      · rfl
      · rfl
      · rfl
      · rw [htr i j k hij hjk]; rfl
    have h3 : ∀ i j k : Fin 3, (!(g i k && g j k && (i != j)) || (g i j || g j i)) = true := by
      intro i j k
      rw [← hfg i k, ← hfg j k, ← hfg i j, ← hfg j i]
      cases hik : f i k <;> cases hjk : f j k
      · rfl
      · rfl
      · rfl
      · if hij : i = j then
          subst hij; simp [bne]
        else
          rcases hlam i j k hik hjk hij with h | h
          · rw [h]; simp
          · rw [h]; simp
    dsimp only [isBoolLam3Check]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun i _ => h1 i, fun i _ j _ k _ => h2 i j k⟩, fun i _ j _ k _ => h3 i j k⟩
  obtain ⟨a, ha⟩ := forest16_exhaustive_aux _ _ _ _ _ _ hg_check
  exact ⟨a, fun i j => (hfg i j).trans (ha i j)⟩

-- Decidable integer-arithmetic checkers for concrete ℚ circle relations
private def iDistSq (c₁ c₂ : IntCircle) : Int :=
  (c₁.x - c₂.x) * (c₁.x - c₂.x) + (c₁.y - c₂.y) * (c₁.y - c₂.y)

private theorem distSq_intCircle (c₁ c₂ : IntCircle) :
    distSq ratOF c₁.toRat.center c₂.toRat.center = ((iDistSq c₁ c₂ : Int) : Rat) := by
  dsimp only [distSq, Circle.center, IntCircle.toRat, sqF, iDistSq]
  rw [subF_rat_intCast, subF_rat_intCast]
  change ((c₁.x - c₂.x : Int) : Rat) * ((c₁.x - c₂.x : Int) : Rat) +
    ((c₁.y - c₂.y : Int) : Rat) * ((c₁.y - c₂.y : Int) : Rat) = _
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]

private theorem sqF_add_intCircle (c₁ c₂ : IntCircle) :
    sqF ratOF (ratOF.add c₁.toRat.rad c₂.toRat.rad) = (((c₁.r + c₂.r) * (c₁.r + c₂.r) : Int) : Rat) := by
  dsimp only [IntCircle.toRat, sqF]
  change ((c₁.r : Rat) + (c₂.r : Rat)) * ((c₁.r : Rat) + (c₂.r : Rat)) = _
  rw [← Rat.intCast_add, ← Rat.intCast_mul]

private theorem sqF_sub_intCircle (c₁ c₂ : IntCircle) :
    sqF ratOF (subF ratOF c₁.toRat.rad c₂.toRat.rad) = (((c₁.r - c₂.r) * (c₁.r - c₂.r) : Int) : Rat) := by
  dsimp only [IntCircle.toRat, sqF]
  rw [subF_rat_intCast]
  change ((c₁.r - c₂.r : Int) : Rat) * ((c₁.r - c₂.r : Int) : Rat) = _
  rw [← Rat.intCast_mul]

private theorem iHasExtDisj (c₁ c₂ : IntCircle)
    (h : (c₁.r + c₂.r) * (c₁.r + c₂.r) < iDistSq c₁ c₂) :
    HasRel2 c₁.toRat c₂.toRat .extDisj := by
  dsimp only [HasRel2]
  rw [sqF_add_intCircle, distSq_intCircle]
  exact (intCast_lt_iff _ _).mpr h

private theorem iHasTransverse (c₁ c₂ : IntCircle)
    (h1 : (c₁.r - c₂.r) * (c₁.r - c₂.r) < iDistSq c₁ c₂)
    (h2 : iDistSq c₁ c₂ < (c₁.r + c₂.r) * (c₁.r + c₂.r)) :
    HasRel2 c₁.toRat c₂.toRat .transverse := by
  dsimp only [HasRel2]
  rw [sqF_sub_intCircle, sqF_add_intCircle, distSq_intCircle]
  exact ⟨(intCast_lt_iff _ _).mpr h1, (intCast_lt_iff _ _).mpr h2⟩

private theorem iHasNested12 (c₁ c₂ : IntCircle)
    (h1 : c₂.r < c₁.r) (h2 : iDistSq c₁ c₂ < (c₁.r - c₂.r) * (c₁.r - c₂.r)) :
    HasRel2 c₁.toRat c₂.toRat .nested12 := by
  dsimp only [HasRel2]
  rw [sqF_sub_intCircle, distSq_intCircle]
  exact ⟨(intCast_lt_iff _ _).mpr h1, (intCast_lt_iff _ _).mpr h2⟩

private theorem iHasNested21 (c₁ c₂ : IntCircle)
    (h1 : c₁.r < c₂.r) (h2 : iDistSq c₁ c₂ < (c₁.r - c₂.r) * (c₁.r - c₂.r)) :
    HasRel2 c₁.toRat c₂.toRat .nested21 := by
  dsimp only [HasRel2]
  rw [sqF_sub_intCircle, distSq_intCircle]
  exact ⟨(intCast_lt_iff _ _).mpr h1, (intCast_lt_iff _ _).mpr h2⟩

private theorem iHasExtTan (c₁ c₂ : IntCircle)
    (h : iDistSq c₁ c₂ = (c₁.r + c₂.r) * (c₁.r + c₂.r)) :
    HasRel2 c₁.toRat c₂.toRat .extTan := by
  dsimp only [HasRel2]
  rw [sqF_add_intCircle, distSq_intCircle, h]

private theorem iHasIntTan12 (c₁ c₂ : IntCircle)
    (h1 : c₂.r < c₁.r) (h2 : iDistSq c₁ c₂ = (c₁.r - c₂.r) * (c₁.r - c₂.r)) :
    HasRel2 c₁.toRat c₂.toRat .intTan12 := by
  dsimp only [HasRel2]
  rw [sqF_sub_intCircle, distSq_intCircle, h2]
  exact ⟨(intCast_lt_iff _ _).mpr h1, rfl⟩

private theorem iHasIntTan21 (c₁ c₂ : IntCircle)
    (h1 : c₁.r < c₂.r) (h2 : iDistSq c₁ c₂ = (c₁.r - c₂.r) * (c₁.r - c₂.r)) :
    HasRel2 c₁.toRat c₂.toRat .intTan21 := by
  dsimp only [HasRel2]
  rw [sqF_sub_intCircle, distSq_intCircle, h2]
  exact ⟨(intCast_lt_iff _ _).mpr h1, rfl⟩

private def iIsDisjCheck (c₁ c₂ : IntCircle) : Bool :=
  decide ((c₁.r + c₂.r) * (c₁.r + c₂.r) < iDistSq c₁ c₂) ||
  (decide (c₂.r < c₁.r) && decide (iDistSq c₁ c₂ < (c₁.r - c₂.r) * (c₁.r - c₂.r))) ||
  (decide (c₁.r < c₂.r) && decide (iDistSq c₁ c₂ < (c₁.r - c₂.r) * (c₁.r - c₂.r)))

private def iIsNestCheck (c₁ c₂ : IntCircle) : Bool :=
  decide (c₂.r < c₁.r) && decide (iDistSq c₁ c₂ < (c₁.r - c₂.r) * (c₁.r - c₂.r))

private theorem iIsDisjCheck_sound (c₁ c₂ : IntCircle) (h : iIsDisjCheck c₁ c₂ = true) :
    HasRel2 c₁.toRat c₂.toRat .extDisj ∨
    HasRel2 c₁.toRat c₂.toRat .nested12 ∨
    HasRel2 c₁.toRat c₂.toRat .nested21 := by
  dsimp only [iIsDisjCheck] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h1 | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩
  · exact Or.inl (iHasExtDisj c₁ c₂ (of_decide_eq_true h1))
  · exact Or.inr (Or.inl (iHasNested12 c₁ c₂ (of_decide_eq_true h2a) (of_decide_eq_true h2b)))
  · exact Or.inr (Or.inr (iHasNested21 c₁ c₂ (of_decide_eq_true h3a) (of_decide_eq_true h3b)))

private theorem iIsNestCheck_iff (c₁ c₂ : IntCircle) :
    HasRel2 c₁.toRat c₂.toRat .nested12 ↔ iIsNestCheck c₁ c₂ = true := by
  dsimp only [HasRel2, iIsNestCheck]
  rw [sqF_sub_intCircle, distSq_intCircle]
  change ((c₂.r : Rat) < (c₁.r : Rat)) ∧ ((iDistSq c₁ c₂ : Int) : Rat) < (((c₁.r - c₂.r) * (c₁.r - c₂.r) : Int) : Rat) ↔ _
  rw [intCast_lt_iff, intCast_lt_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem forest16_disj_all :
    ∀ (a : Fin 16) (i j : Fin 3), i ≠ j →
      iIsDisjCheck (realizeForest16Int a i) (realizeForest16Int a j) = true := by
  decide

private theorem forest16_nest_all :
    ∀ (a : Fin 16) (i j : Fin 3),
      iIsNestCheck (realizeForest16Int a i) (realizeForest16Int a j) = forest16 a i j := by
  decide

-- Integer-arithmetic formulas for centerDet, radicalRHS, and radicalCenter
private def iCenterDet (c₁ c₂ c₃ : IntCircle) : Int :=
  (c₂.x - c₁.x) * (c₃.y - c₁.y) - (c₃.x - c₁.x) * (c₂.y - c₁.y)

private theorem centerDet_intCircle (c₁ c₂ c₃ : IntCircle) :
    centerDet c₁.toRat c₂.toRat c₃.toRat = ((iCenterDet c₁ c₂ c₃ : Int) : Rat) := by
  dsimp only [centerDet, IntCircle.toRat, iCenterDet]
  rw [subF_rat_intCast, subF_rat_intCast, subF_rat_intCast, subF_rat_intCast]
  change subF ratOF (((c₂.x - c₁.x : Int) : Rat) * ((c₃.y - c₁.y : Int) : Rat))
    (((c₃.x - c₁.x : Int) : Rat) * ((c₂.y - c₁.y : Int) : Rat)) = _
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, subF_rat_intCast]

private def iRadicalRHS (c₁ c₂ : IntCircle) : Int :=
  (c₂.x * c₂.x + c₂.y * c₂.y - c₂.r * c₂.r) - (c₁.x * c₁.x + c₁.y * c₁.y - c₁.r * c₁.r)

private theorem radicalRHS_intCircle (c₁ c₂ : IntCircle) :
    radicalRHS c₁.toRat c₂.toRat = ((iRadicalRHS c₁ c₂ : Int) : Rat) := by
  dsimp only [radicalRHS, IntCircle.toRat, sqF, iRadicalRHS]
  change subF ratOF (subF ratOF ((c₂.x : Rat) * (c₂.x : Rat) + (c₂.y : Rat) * (c₂.y : Rat)) ((c₂.r : Rat) * (c₂.r : Rat)))
    (subF ratOF ((c₁.x : Rat) * (c₁.x : Rat) + (c₁.y : Rat) * (c₁.y : Rat)) ((c₁.r : Rat) * (c₁.r : Rat))) = _
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul,
      ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add, ← Rat.intCast_add,
      subF_rat_intCast, subF_rat_intCast, subF_rat_intCast]

private def iRadDen (c₁ c₂ c₃ : IntCircle) : Int :=
  (2 * (c₂.x - c₁.x)) * (2 * (c₃.y - c₁.y)) - (2 * (c₃.x - c₁.x)) * (2 * (c₂.y - c₁.y))

private def iRadNumX (c₁ c₂ c₃ : IntCircle) : Int :=
  iRadicalRHS c₁ c₂ * (2 * (c₃.y - c₁.y)) - iRadicalRHS c₁ c₃ * (2 * (c₂.y - c₁.y))

private def iRadNumY (c₁ c₂ c₃ : IntCircle) : Int :=
  (2 * (c₂.x - c₁.x)) * iRadicalRHS c₁ c₃ - (2 * (c₃.x - c₁.x)) * iRadicalRHS c₁ c₂

private theorem radicalCenter_intCircle (c₁ c₂ c₃ : IntCircle) :
    radicalCenter c₁.toRat c₂.toRat c₃.toRat =
      (Rat.inv ((iRadDen c₁ c₂ c₃ : Int) : Rat) * ((iRadNumX c₁ c₂ c₃ : Int) : Rat),
       Rat.inv ((iRadDen c₁ c₂ c₃ : Int) : Rat) * ((iRadNumY c₁ c₂ c₃ : Int) : Rat)) := by
  dsimp only [radicalCenter, iRadDen, iRadNumX, iRadNumY]
  rw [radicalRHS_intCircle, radicalRHS_intCircle]
  dsimp only [IntCircle.toRat]
  rw [twoF_rat_intCast, subF_rat_intCast, subF_rat_intCast, subF_rat_intCast, subF_rat_intCast]
  have hmul : ∀ a b : Int, ratOF.mul (a : Rat) (b : Rat) = ((a * b : Int) : Rat) :=
    fun a b => (Rat.intCast_mul a b).symm
  simp only [hmul, subF_rat_intCast]
  rfl

private theorem power_radCenter_scaled (c₁ c₂ c₃ : IntCircle)
    (hD_ne : iRadDen c₁ c₂ c₃ ≠ 0) (hNx : iRadNumX c₁ c₂ c₃ = 0) :
    let D := iRadDen c₁ c₂ c₃
    let Ny := iRadNumY c₁ c₂ c₃
    ratOF.mul (((D * D : Int) : Rat)) (circlePower c₁.toRat (radicalCenter c₁.toRat c₂.toRat c₃.toRat)) =
      ((D * D * (c₁.x * c₁.x) + (Ny - D * c₁.y) * (Ny - D * c₁.y) - D * D * (c₁.r * c₁.r) : Int) : Rat) := by
  intro D Ny
  rw [radicalCenter_intCircle, hNx]
  have hD_rat_ne : ((D : Int) : Rat) ≠ 0 := by
    intro h0; exact hD_ne (Rat.intCast_inj.mp (h0.trans Rat.intCast_zero.symm))
  have hD_inv : ((D : Int) : Rat) * Rat.inv ((D : Int) : Rat) = 1 := Rat.mul_inv_cancel _ hD_rat_ne
  dsimp only [circlePower, distSq, Circle.center, IntCircle.toRat, sqF]
  have h0mul : Rat.inv ((D : Int) : Rat) * ((0 : Int) : Rat) = ((0 : Int) : Rat) := by
    rw [Rat.intCast_zero, Rat.mul_zero]
  rw [h0mul, subF_rat_intCast]
  let dy : Rat := Rat.inv ((D : Int) : Rat) * ((Ny : Int) : Rat) + (-((c₁.y : Int) : Rat))
  have hy_scale : ((D : Int) : Rat) * dy = ((Ny - D * c₁.y : Int) : Rat) := by
    dsimp only [dy]
    rw [Rat.mul_add, ← Rat.mul_assoc, hD_inv, Rat.one_mul, Rat.mul_neg,
        ← Rat.intCast_mul, ← Rat.intCast_neg, ← Rat.intCast_add, Int.sub_eq_add_neg]
  have hy_sq : (((D * D : Int) : Rat)) * (dy * dy) =
      (((Ny - D * c₁.y) * (Ny - D * c₁.y) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.mul_assoc ((D : Int) : Rat),
        ← Rat.mul_assoc ((D : Int) : Rat) dy,
        hy_scale, Rat.mul_comm ((Ny - D * c₁.y : Int) : Rat),
        ← Rat.mul_assoc ((D : Int) : Rat), hy_scale, ← Rat.intCast_mul]
  change (((D * D : Int) : Rat)) *
    ((((0 - c₁.x : Int) : Rat) * ((0 - c₁.x : Int) : Rat) + dy * dy) +
     (-(((c₁.r : Int) : Rat) * ((c₁.r : Int) : Rat)))) = _
  rw [Rat.mul_add, Rat.mul_add, hy_sq, Rat.mul_neg]
  have hx0 : (0 - c₁.x) * (0 - c₁.x) = c₁.x * c₁.x := by
    rw [Int.zero_sub, Int.neg_mul_neg]
  rw [← Rat.intCast_mul, hx0, ← Rat.intCast_mul, ← Rat.intCast_add,
      ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_neg, ← Rat.intCast_add,
      ← Int.sub_eq_add_neg]

private theorem prove_pillar4 : Pillar4ExactEnumerationAndWallCrossing := by
  refine ⟨disjoint_is_laminar, ?_, ?_, ?_, ?_⟩
  · -- All 8 strata of C₂(ℚ) are inhabited
    intro r
    cases r
    · exact ⟨(⟨0, 0, 1, by decide⟩ : IntCircle).toRat, (⟨5, 0, 1, by decide⟩ : IntCircle).toRat,
             iHasExtDisj _ _ (by decide)⟩
    · exact ⟨(⟨0, 0, 2, by decide⟩ : IntCircle).toRat, (⟨2, 0, 2, by decide⟩ : IntCircle).toRat,
             iHasTransverse _ _ (by decide) (by decide)⟩
    · exact ⟨(⟨0, 0, 3, by decide⟩ : IntCircle).toRat, (⟨0, 0, 1, by decide⟩ : IntCircle).toRat,
             iHasNested12 _ _ (by decide) (by decide)⟩
    · exact ⟨(⟨0, 0, 1, by decide⟩ : IntCircle).toRat, (⟨0, 0, 3, by decide⟩ : IntCircle).toRat,
             iHasNested21 _ _ (by decide) (by decide)⟩
    · exact ⟨(⟨0, 0, 1, by decide⟩ : IntCircle).toRat, (⟨2, 0, 1, by decide⟩ : IntCircle).toRat,
             iHasExtTan _ _ (by decide)⟩
    · exact ⟨(⟨0, 0, 3, by decide⟩ : IntCircle).toRat, (⟨2, 0, 1, by decide⟩ : IntCircle).toRat,
             iHasIntTan12 _ _ (by decide) (by decide)⟩
    · exact ⟨(⟨0, 0, 1, by decide⟩ : IntCircle).toRat, (⟨2, 0, 3, by decide⟩ : IntCircle).toRat,
             iHasIntTan21 _ _ (by decide) (by decide)⟩
    · exact ⟨(⟨0, 0, 1, by decide⟩ : IntCircle).toRat, (⟨0, 0, 1, by decide⟩ : IntCircle).toRat,
             ⟨rfl, rfl, rfl⟩⟩
  · -- Exact C₂ codimension stratum count vector (4, 3, 0, 1)
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    intro r; cases r <;> decide
  · -- Exact enumeration and C₃(ℚ) realization of all 16 laminar nesting forests
    refine ⟨forest16, ?_, ?_, forest16_exhaustive, ?_⟩
    · intro a b hab
      have h : ∀ a b : Fin 16, (∀ i j : Fin 3, forest16 a i j = forest16 b i j) → a = b := by decide
      exact h a b hab
    · intro a
      refine ⟨?_, ?_, ?_⟩
      · revert a; decide
      · revert a; decide
      · revert a; decide
    · intro a
      refine ⟨fun i => (realizeForest16Int a i).toRat, ?_, ?_⟩
      · intro i j hij
        exact iIsDisjCheck_sound _ _ (forest16_disj_all a i j hij)
      · intro i j
        rw [iIsNestCheck_iff, forest16_nest_all a i j]
  · -- Concrete codim-1 triple-intersection wall crossing in C₃(ℚ) (all integer radii!)
    let c₁ : IntCircle := ⟨12, 16, 20, by decide⟩
    let c₂ : IntCircle := ⟨-12, 16, 20, by decide⟩
    let c₃ : IntCircle := ⟨0, -20, 20, by decide⟩
    let c₃Neg : IntCircle := ⟨0, -20, 21, by decide⟩
    let c₃Pos : IntCircle := ⟨0, -20, 19, by decide⟩
    have hdet : centerDet c₁.toRat c₂.toRat c₃.toRat ≠ ratOF.zero := by
      rw [centerDet_intCircle]
      intro h0
      have hi : iCenterDet c₁ c₂ c₃ = 0 := Rat.intCast_inj.mp (h0.trans Rat.intCast_zero.symm)
      exact absurd hi (by decide)
    have hdetNeg : centerDet c₁.toRat c₂.toRat c₃Neg.toRat ≠ ratOF.zero := hdet
    have hdetPos : centerDet c₁.toRat c₂.toRat c₃Pos.toRat ≠ ratOF.zero := hdet
    have hpowNeg : ratOF.lt (circlePower c₁.toRat (radicalCenter c₁.toRat c₂.toRat c₃Neg.toRat)) ratOF.zero := by
      have hsc := power_radCenter_scaled c₁ c₂ c₃Neg (by decide) (by decide)
      have hlt_int : ((iRadDen c₁ c₂ c₃Neg * iRadDen c₁ c₂ c₃Neg * (c₁.x * c₁.x) +
          (iRadNumY c₁ c₂ c₃Neg - iRadDen c₁ c₂ c₃Neg * c₁.y) * (iRadNumY c₁ c₂ c₃Neg - iRadDen c₁ c₂ c₃Neg * c₁.y) -
          iRadDen c₁ c₂ c₃Neg * iRadDen c₁ c₂ c₃Neg * (c₁.r * c₁.r) : Int) : Rat) < ((0 : Int) : Rat) :=
        (intCast_lt_iff _ _).mpr (by decide)
      rw [← hsc] at hlt_int
      let d2 : ratOF.carrier := ((iRadDen c₁ c₂ c₃Neg * iRadDen c₁ c₂ c₃Neg : Int) : Rat)
      have hD2_pos : ratOF.lt ratOF.zero d2 := (intCast_lt_iff 0 _).mpr (by decide)
      have hinv_pos := inv_pos ratOF hD2_pos
      have hD2_ne : d2 ≠ ratOF.zero := (lt_ne ratOF hD2_pos).symm
      have hlt_c : ratOF.lt (ratOF.mul d2 (circlePower c₁.toRat (radicalCenter c₁.toRat c₂.toRat c₃Neg.toRat))) ratOF.zero := hlt_int
      have hfin := mul_lt_mul_of_pos_left ratOF hlt_c hinv_pos
      rw [← ratOF.mul_assoc, inv_mul_cancel ratOF hD2_ne, ratOF.one_mul, mul_zero] at hfin
      exact hfin
    have hpowPos : ratOF.lt ratOF.zero (circlePower c₁.toRat (radicalCenter c₁.toRat c₂.toRat c₃Pos.toRat)) := by
      have hsc := power_radCenter_scaled c₁ c₂ c₃Pos (by decide) (by decide)
      have hgt_int : ((0 : Int) : Rat) < ((iRadDen c₁ c₂ c₃Pos * iRadDen c₁ c₂ c₃Pos * (c₁.x * c₁.x) +
          (iRadNumY c₁ c₂ c₃Pos - iRadDen c₁ c₂ c₃Pos * c₁.y) * (iRadNumY c₁ c₂ c₃Pos - iRadDen c₁ c₂ c₃Pos * c₁.y) -
          iRadDen c₁ c₂ c₃Pos * iRadDen c₁ c₂ c₃Pos * (c₁.r * c₁.r) : Int) : Rat) :=
        (intCast_lt_iff _ _).mpr (by decide)
      rw [← hsc] at hgt_int
      let d2 : ratOF.carrier := ((iRadDen c₁ c₂ c₃Pos * iRadDen c₁ c₂ c₃Pos : Int) : Rat)
      have hD2_pos : ratOF.lt ratOF.zero d2 := (intCast_lt_iff 0 _).mpr (by decide)
      have hinv_pos := inv_pos ratOF hD2_pos
      have hD2_ne : d2 ≠ ratOF.zero := (lt_ne ratOF hD2_pos).symm
      have hgt_c : ratOF.lt ratOF.zero (ratOF.mul d2 (circlePower c₁.toRat (radicalCenter c₁.toRat c₂.toRat c₃Pos.toRat))) := hgt_int
      have hfin := mul_lt_mul_of_pos_left ratOF hgt_c hinv_pos
      rw [← ratOF.mul_assoc, inv_mul_cancel ratOF hD2_ne, ratOF.one_mul, mul_zero] at hfin
      exact hfin
    have hon0 : ∀ c : IntCircle, c.x * c.x + c.y * c.y = c.r * c.r →
        OnCircle c.toRat (((0 : Int) : Rat), ((0 : Int) : Rat)) := by
      intro c hc
      dsimp only [OnCircle, distSq, Circle.center, IntCircle.toRat, sqF]
      rw [subF_rat_intCast, subF_rat_intCast]
      change ((0 - c.x : Int) : Rat) * ((0 - c.x : Int) : Rat) +
        ((0 - c.y : Int) : Rat) * ((0 - c.y : Int) : Rat) = ((c.r : Int) : Rat) * ((c.r : Int) : Rat)
      rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add, ← Rat.intCast_mul,
          Int.zero_sub, Int.zero_sub, Int.neg_mul_neg, Int.neg_mul_neg, hc]
    refine ⟨c₁.toRat, c₂.toRat, c₃.toRat, c₃Neg.toRat, c₃Pos.toRat, hdet,
      iHasTransverse c₁ c₂ (by decide) (by decide),
      iHasTransverse c₁ c₃ (by decide) (by decide),
      iHasTransverse c₂ c₃ (by decide) (by decide),
      ⟨(((0 : Int) : Rat), ((0 : Int) : Rat)),
        hon0 c₁ (by decide), hon0 c₂ (by decide), hon0 c₃ (by decide)⟩,
      iHasTransverse c₁ c₃Neg (by decide) (by decide),
      iHasTransverse c₂ c₃Neg (by decide) (by decide),
      hpowNeg, ?_,
      iHasTransverse c₁ c₃Pos (by decide) (by decide),
      iHasTransverse c₂ c₃Pos (by decide) (by decide),
      hpowPos, ?_⟩
    · intro htr
      have h0 := ((prove_pillar2 ratOF c₁.toRat c₂.toRat c₃Neg.toRat).2 hdetNeg).2.2.1.mp htr
      exact lt_ne ratOF hpowNeg h0
    · intro htr
      have h0 := ((prove_pillar2 ratOF c₁.toRat c₂.toRat c₃Pos.toRat).2 hdetPos).2.2.1.mp htr
      exact lt_ne ratOF hpowPos h0.symm

private theorem prove_connected_labels : ConnectedLabels := by
  intro F n T U C conn cont reg t u i j r hij ht
  let P : T → Prop := fun a => HasRel2 (C a i) (C a j) r
  have localLabels : ∀ a : T, ∃ V, U V ∧ V a ∧ ∀ b, V b → (P a ↔ P b) := by
    intro a
    obtain ⟨ε, hε, hs⟩ := prove_pillar3.2.2 F n (C a) (reg a)
    obtain ⟨V, hv, ha, hnear⟩ := cont a ε hε
    refine ⟨V, hv, ha, ?_⟩
    intro b hb
    have fwd := hs (C b) (hnear b hb) i j
    refine ⟨fwd r hij, ?_⟩
    intro hr
    obtain ⟨s, ha', _⟩ := (prove_pillar1 F (C a i) (C a j)).2.2.2.1
    obtain ⟨w, _, hw⟩ := (prove_pillar1 F (C b i) (C b j)).2.2.2.1
    have heq : r = s := (hw r hr).trans (hw s (fwd s hij ha')).symm
    unfold P
    rw [heq]
    exact ha'
  refine conn P ?_ ?_ t u ht
  · intro a ha
    obtain ⟨V, hv, hVa, h⟩ := localLabels a
    exact ⟨V, hv, hVa, fun b hb => (h b hb).mp ha⟩
  · intro a ha
    obtain ⟨V, hv, hVa, h⟩ := localLabels a
    exact ⟨V, hv, hVa, fun b hb hPb => ha ((h b hb).mpr hPb)⟩

end OMA.S_mo_292671

theorem OMA.solution : type_of% @OMA.S_mo_292671.main :=
  ⟨OMA.S_mo_292671.prove_connected_labels,
   OMA.S_mo_292671.prove_pillar1, OMA.S_mo_292671.prove_pillar2,
   OMA.S_mo_292671.prove_pillar3, OMA.S_mo_292671.prove_pillar4⟩
